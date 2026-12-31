import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.DetectionExistence
noncomputable section
namespace ArtinSoluble.R.Setting
open Moduli
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y y' : D.Pt X} {x : D.W} {𝓕 : Filter D.Probe}
  {S : Set (Place p)} {Q Q' Q₀ : Finset D.Probe} {P : D.Probe → Prop} {L B : D.Layer}

attribute [local instance] isCompleteNoetherianLocal_iwasawa

theorem _root_.ArtinSoluble.R.Moduli.near_dual (y : D.Pt X) : D.Near y ((D.VΓ X).dual.base y.asIdeal.ResidueField) :=
  (near_self y).dual

namespace Layer

theorem sufficient_of_detects (hy : D.MemOpenSet y) (hs : L.Splits Q) (hsim : ∀ q ∈ Q, D.Simple y q) (hS : IsLevel B.U S)
    (hle : L ≤ B) (hu : UnramOutside B.U L.U S)
    (h : B.Detects (Iwasawa X.Λbar D.Γ) ((D.VΓ X).base y.asIdeal.ResidueField) S Q)
    (h' : B.Detects (Iwasawa X.Λbar D.Γ) ((D.VΓ X).dual.base y.asIdeal.ResidueField) S Q) : L.Sufficient y Q := by
  have : CharP y.asIdeal.ResidueField p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (Iwasawa X.Λbar D.Γ) _) p (Fact.out : p.Prime).ne_zero
  have hρ := (VΓ_isRep (D := D) (X := X) le_rfl).cont
  exact ⟨hy, hs, hsim,
    Detects.mono (Detects.lift (((rowFixed_VΓ D X).map _).mulVec Q) (φ_mem hs) (fun _ => (near_self y).eq_zero_of_fixed hy L.U) h
      (hρ.base _) hS.stable hle hu) hS.pPlaces_subset subset_rfl,
    Detects.mono (Detects.lift (((rowFixed_dual D X).map _).mulVec Q) (φ_mem hs) (fun _ => (near_dual y).eq_zero_of_fixed hy L.U) h'
      (hρ.dual.base _) hS.stable hle hu) hS.pPlaces_subset subset_rfl⟩

theorem Sufficient.mono (h : L.Sufficient y Q) (hQ : Q ⊆ Q') (hs : L.Splits Q') (hsim : ∀ q ∈ Q', D.Simple y q) :
    L.Sufficient y Q' := ⟨h.inU, hs, hsim, Detects.mono h.detects subset_rfl hQ, Detects.mono h.detects_dual subset_rfl hQ⟩

theorem Sufficient.of_le (h : L.Sufficient y Q) (hle : L ≤ B) : B.Sufficient y Q :=
  ⟨h.inU, h.splits.mono hle, h.simple,
    Detects.of_le (((rowFixed_VΓ D X).map _).mulVec Q) (φ_mem h.splits)
      (fun _ => (near_self y).eq_zero_of_fixed h.inU L.U) h.detects hle,
    Detects.of_le (((rowFixed_dual D X).map _).mulVec Q) (φ_mem h.splits)
      (fun _ => (near_dual y).eq_zero_of_fixed h.inU L.U) h.detects_dual hle⟩

theorem Sufficient.lift (h : B.Sufficient y Q) (hle : L ≤ B) (hu : UnramOutside B.U L.U (pPlaces p)) (hs : L.Splits Q) :
    L.Sufficient y Q := sufficient_of_detects h.inU hs h.simple (isLevel_pPlaces _) hle hu h.detects h.detects_dual

theorem Sufficient.spread (h : L.Sufficient y Q) : ∃ r ∉ y.asIdeal, ∀ (R : Type) [CommRing R] [Algebra (Iwasawa X.Λbar D.Γ) R],
    IsUnit (algebraMap _ R r) → L.Detects (Iwasawa X.Λbar D.Γ) ((D.VΓ X).base R) (pPlaces p) Q ∧
      L.Detects (Iwasawa X.Λbar D.Γ) ((D.VΓ X).dual.base R) (pPlaces p) Q := by
  obtain ⟨a, ha, h1⟩ := detects_spread (VΓ_isRep le_rfl) (rowFixed_VΓ D X) h.splits h.inU (near_self y) h.detects
  obtain ⟨b, hb, h2⟩ := detects_spread (VΓ_isRep le_rfl).dual (rowFixed_dual D X) h.splits h.inU (near_dual y) h.detects_dual
  rw [Ne, Ideal.algebraMap_residueField_eq_zero] at ha hb
  refine ⟨a * b, y.2.mul_notMem ha hb, fun R _ _ hu => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  exact ⟨h1 R hu.1, h2 R hu.2⟩

theorem Sufficient.exists_nhds (h : L.Sufficient y Q) :
    ∃ r ∉ y.asIdeal, ∀ y' : D.Pt X, r ∉ y'.asIdeal → D.MemOpenSet y' → (∀ q ∈ Q, D.Simple y' q) → L.Sufficient y' Q := by
  obtain ⟨r, hr, H⟩ := h.spread
  refine ⟨r, hr, fun y' hr' hy hs => ?_⟩
  have := H y'.asIdeal.ResidueField (isUnit_iff_ne_zero.2 (Ideal.algebraMap_residueField_eq_zero.not.2 hr'))
  exact ⟨hy, h.splits, hs, this.1, this.2⟩

theorem Sufficient.anti (h : L.Sufficient y Q) (hle : y' ≤ y) : L.Sufficient y' Q := by
  obtain ⟨r, hr, H⟩ := h.exists_nhds
  exact H y' (fun e => hr (hle e)) (h.inU.anti hle) fun q hq => (h.simple q hq).anti hle

end Layer

theorem Generic.exists_sufficient_level (h𝓕 : D.Generic X x 𝓕) (hy : D.MemOpenSet y) (hS : IsLevel D.K S) (hP : ∀ᶠ q in 𝓕, P q)
    (hsim : ∀ q, P q → D.Simple y q) (h₀ : (⊤ : D.Layer).Splits Q₀) (hP₀ : ∀ q ∈ Q₀, P q) :
    ∃ Q, Q₀ ⊆ Q ∧ (⊤ : D.Layer).Splits Q ∧ (∀ q ∈ Q, P q) ∧
      ∀ L : D.Layer, (∀ q ∈ Q, q.w.Split D.K L.U) → UnramOutside D.K L.U S → L.Sufficient y Q := by
  have hρ := VΓ_isRep (D := D) (X := X) hS.pPlaces_subset
  have hS' : IsLevel D.Kω S := hS.mono D.Kω_le_K
  obtain ⟨Q₁, a₁, b₁, c₁, d₁⟩ := exists_detects h𝓕 hy (near_self y) (hρ.base _) ((rowFixed_VΓ D X).map _) hS' hP h₀ hP₀
  obtain ⟨Q, a, b, c, d⟩ := exists_detects h𝓕 hy (near_dual y) (hρ.dual.base _) ((rowFixed_dual D X).map _) hS' hP b₁ c₁
  exact ⟨Q, a₁.trans a, b, c, fun L hs hu => Layer.sufficient_of_detects (B := ⊤) hy ⟨b.distinct, hs⟩
    (fun q hq => hsim q (c q hq)) hS' le_top (fun w hw g hg => hu w hw ⟨hg.1, D.Kω_le_K hg.2⟩)
    (Layer.Detects.mono d₁ subset_rfl a) d⟩

theorem Generic.exists_sufficient (h𝓕 : D.Generic X x 𝓕) (hy : D.MemOpenSet y) (hP : ∀ᶠ q in 𝓕, P q)
    (hsim : ∀ q, P q → D.Simple y q) (h₀ : L.Splits Q₀) (hP₀ : ∀ q ∈ Q₀, P q) :
    ∃ Q, Q₀ ⊆ Q ∧ (∀ q ∈ Q, P q) ∧ L.Sufficient y Q := by
  obtain ⟨S, hS, hu⟩ := LimitField.exists_level L.U
  obtain ⟨Q, a, -, c, d⟩ := h𝓕.exists_sufficient_level hy (hS.mono le_top) (hP.and (h𝓕.split L)) (fun q h => hsim q h.1)
    (h₀.mono le_top) fun q hq => ⟨hP₀ q hq, h₀.split q hq⟩
  exact ⟨Q, a, fun q hq => (c q hq).1, d L (fun q hq => (c q hq).2) fun w hw => inf_le_left.trans (hu w hw)⟩

theorem Generic.exists_sufficient_on (h𝓕 : D.Generic X x 𝓕) {Y : Set (D.Pt X)} (hY : ∀ y ∈ Y, D.MemOpenSet y) (hP : ∀ᶠ q in 𝓕, P q)
    (hsim : ∀ y ∈ Y, ∀ q, P q → D.Simple y q) (h₀ : L.Splits Q₀) (hP₀ : ∀ q ∈ Q₀, P q) :
    ∃ Q, Q₀ ⊆ Q ∧ L.Splits Q ∧ (∀ q ∈ Q, P q) ∧ ∀ y ∈ Y, L.Sufficient y Q := by
  obtain ⟨Q, ⟨h1, h2, h3⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT (fun Q => Q₀ ⊆ Q ∧ L.Splits Q ∧ ∀ q ∈ Q, P q)
    (fun Q => PrimeSpectrum.vanishingIdeal {y ∈ Y | ¬ L.Sufficient y Q}) ⟨Q₀, subset_rfl, h₀, hP₀⟩
  refine ⟨Q, h1, h2, h3, fun y hy => by_contra fun hn => ?_⟩
  obtain ⟨Q', a, b, c⟩ := h𝓕.exists_sufficient (hY y hy) hP (hsim y hy) h2 h3
  obtain ⟨r, hr, H⟩ := c.exists_nhds
  have := @hmax Q' ⟨h1.trans a, c.splits, b⟩ (PrimeSpectrum.vanishingIdeal_anti_mono fun z hz =>
    ⟨hz.1, fun e => hz.2 (e.mono a c.splits fun q hq => hsim z hz.1 q (b q hq))⟩) r
    ((PrimeSpectrum.mem_vanishingIdeal _ _).2 fun z hz => by_contra fun e =>
      hz.2 (H z e (hY z hz.1) fun q hq => hsim z hz.1 q (b q hq)))
  exact hr ((PrimeSpectrum.mem_vanishingIdeal _ _).1 this y ⟨hy, hn⟩)

theorem MemOpenSet.exists_sufficient_superset (hy : D.MemOpenSet y) (h₀ : L.Splits Q₀) (hs : ∀ q ∈ Q₀, D.Simple y q) :
    ∃ Q, Q₀ ⊆ Q ∧ L.Sufficient y Q := by
  obtain ⟨x, 𝓕, h𝓕, h⟩ := hy.exists_generic
  exact (h𝓕.exists_sufficient hy h (fun _ => id) h₀ hs).imp fun _ e => ⟨e.1, e.2.2⟩

theorem MemOpenSet.exists_sufficient (hy : D.MemOpenSet y) (L : D.Layer) (hS : IsPrimeSet D.K S) :
    ∃ Q, L.Sufficient y Q ∧ ∀ q ∈ Q, q.w ∉ S ∧ toCl _ S q.φK = 1 := by
  obtain ⟨x, 𝓕, h𝓕, h⟩ := hy.exists_generic
  obtain ⟨Q, -, a, b⟩ := h𝓕.exists_sufficient hy (h.and ((h𝓕.notMem hS).and (h𝓕.cl hS))) (fun _ e => e.1)
    (L := L) (Q₀ := ∅) ⟨by simp, by simp⟩ (by simp)
  exact ⟨Q, b, fun q hq => (a q hq).2⟩

theorem Cover.exists_sufficient {n : ℕ} (C : D.Cover X n) (i : Fin n) (L : D.Layer) (hS : IsPrimeSet D.K S) :
    ∃ Q, L.Splits Q ∧ (∀ q ∈ Q, D.HasDir (C.dir i) q ∧ q.w ∉ S ∧ toCl _ S q.φK = 1) ∧
      ∀ y : D.Pt X, C.f i ∉ y.asIdeal → L.Sufficient y Q := by
  obtain ⟨𝓕, h𝓕⟩ := exists_generic X (C.dir_ne_one i)
  exact (h𝓕.exists_sufficient_on (Y := {y | C.f i ∉ y.asIdeal}) (C.inU i) (h𝓕.dir.and ((h𝓕.notMem hS).and (h𝓕.cl hS)))
    (fun y hy q e => e.1.simple (C.dir_notMem i y hy)) (L := L) (Q₀ := ∅) ⟨by simp, by simp⟩ (by simp)).imp fun _ e => e.2

end ArtinSoluble.R.Setting
