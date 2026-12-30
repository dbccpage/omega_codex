import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.UnramifiedTransport
import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.AlteredDatum
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam
variable [CanP] {B : Base} {D : Datum B}

def car (A : Alt D) (χ : Arith D) : Arith A.dat where
  μ := χ.μ
  δ := χ.δ
  cμ := χ.cμ
  cδ := χ.cδ
  fδ := χ.fδ
  χ := χ.χ
  fχ := χ.fχ
  m := χ.m
  m0 := χ.m0
  eq := χ.eq

def BlkAt (χ : Arith D) (i : Fin D.r) (n m : ℕ) (h : n ≤ m) (w : RamanujanSelberg.Pl D.K) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → (PlaceLiesAbove w (D.qt i m) → V' = V) →
    (¬ PlaceLiesAbove w (D.qt i m) → LocalCorrespondence.WD.IsDual V V') → ∃ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V' ∧
    ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i m)) (LocalCorrespondence.lf w), e.Over → ∀ j : Fin D.N,
      (j.val < B.b + 1 → (U j).Unr ∧
        ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i m) → ChV a (U j) x z → ‖B.iC.symm z - 1‖ < 1) ∧
      (B.b + 1 ≤ j.val →
        (∀ (u : (LocalCorrespondence.lf w).Kˣ) (y : 𝓞 D.F) (t : (𝓞 D.F ⧸ (D.q i m).asIdeal)ˣ), Valued.v (u : (LocalCorrespondence.lf w).K) = 1 →
          (t : 𝓞 D.F ⧸ (D.q i m).asIdeal) = Ideal.Quotient.mk _ y →
          Valued.v (e.nm u - algebraMap D.F ((D.q i m).adicCompletion D.F) (y : D.F)) < 1 →
          ChV a (U j) u (B.iC (χ.dl i n (Multiplicative.toAdd (red B h (D.lg i m t)))))) ∧
        ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i m) → ChV a (U j) x z → ‖B.iC.symm z + 1‖ < 1)

theorem blkAt {χ : Arith D} {i : Fin D.r} {n m : ℕ} (e : m = n) (h : n ≤ m) {w : RamanujanSelberg.Pl D.K}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hb : Blk χ i n w φ) : BlkAt χ i n m h w φ := by
  subst e
  have hr : ∀ z, red B h z = z := fun z => by simp [red, ZMod.castHom_self]
  simp only [BlkAt, hr]
  exact hb

theorem isForm (A : Alt D) {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hn : n ≠ 0 → A.σ n = n) (h : IsForm n χ φ)
    (hU : HasLevelFixedVector A.dat φ) (hu : ∀ w, ¬ A.dat.LiesAbovePlaceSet₂ (↑A.dat.S0) w → D.LiesAbovePlaceSet₂ (↑D.S0) w → UnrAt w φ) :
    IsForm n (car A χ) φ := by
  have hcu := cuspidal_of_isForm h
  obtain ⟨h1, h2, h3, h4, hψ, h6, h7⟩ := h
  have hR : A.dat.AuxiliaryPlaceSet₂ n = D.AuxiliaryPlaceSet₂ n := by
    by_cases h0 : n = 0
    · simp only [Datum.AuxiliaryPlaceSet₂, if_pos h0]; rfl
    · show (if n = 0 then ∅ else Set.range fun i => D.q i (A.σ n)) = _
      rw [hn h0]; rfl
  refine ⟨h1, h2, h3, fun w hw => ?_, hU, h6, fun i w h0 hov => ?_⟩
  · by_cases hD : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w
    · obtain ⟨v, hv, hov⟩ := hD
      rcases hv with hv | hv
      · obtain ⟨a, ψ', hψ', hne, hs⟩ := hu w (fun ⟨v', hv', ho'⟩ => hw ⟨v', Or.inl hv', ho'⟩) ⟨v, hv, hov⟩
        exact ⟨hcu.2, ψ', hψ', hne, a, hs⟩
      · exact absurd ⟨v, Or.inr (hR ▸ hv), hov⟩ hw
    · exact h4 w hD
  · show BlkAt χ i n (A.σ n) (A.le n) w φ
    refine blkAt (hn h0) _ (h7 i w h0 ?_)
    have : PlaceLiesAbove w (D.q i (A.σ n)) := hov
    rwa [hn h0] at this

theorem anchor (A : Alt D) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : Anchor χ φ)
    (hU : HasLevelFixedVector A.dat φ) (hu : ∀ w, ¬ A.dat.LiesAbovePlaceSet₂ (↑A.dat.S0) w → D.LiesAbovePlaceSet₂ (↑D.S0) w → UnrAt w φ) : Anchor (car A χ) φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, ⟨isForm A (fun h => absurd rfl h) h2.1 hU hu, ?_⟩, h3, h4, h5, h6⟩
  filter_upwards [h2.2, A.ev] with n hn hσ
  exact isForm A (fun _ => hσ) hn hU hu

theorem shift_v {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) {y : 𝓞 D.F} (hy : y ∉ v.asIdeal) (x : 𝓞 D.F) :
    Valued.v (baseToCompletion w ((x * y : 𝓞 D.F) : D.F)) = Valued.v (baseToCompletion w (x : D.F)) := by
  obtain ⟨P, hP, hPw, hPv⟩ := h
  have hy1 : algebraMap (𝓞 D.F) (𝓞 D.K) y ∉ w.asIdeal := fun hm => hy (by
    rw [← hPv, Ideal.under_def, Ideal.mem_comap]
    rw [← hPw, Ideal.under_def, Ideal.mem_comap] at hm
    convert hm using 1
    exact Subtype.ext rfl)
  have h1 : Valued.v (baseToCompletion w (y : D.F)) = 1 := by
    rw [baseToCompletion]
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    erw [HeightOneSpectrum.valuation_of_algebraMap (K := D.K) w (algebraMap (𝓞 D.F) (𝓞 D.K) y)]
    exact (HeightOneSpectrum.intValuation_eq_one_iff (v := w)).2 hy1
  simp only [baseToCompletion, map_mul] at h1 ⊢
  rw [h1, mul_one]

def IsAdmissibleAlteration (A : Alt D) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ (w : RamanujanSelberg.Pl D.K) (v : RamanujanSelberg.Pl D.F), PlaceLiesAbove w v → v ∈ A.S0 → v ∉ D.P →
    UnrAt w φ ∨ (v ∈ D.S0 ∧ ∃ y ∉ v.asIdeal, ∀ x ∈ A.nn, x * y ∈ D.nn)

theorem hasLevelFixedVector_altered (hI : AutomorphicInputs) (A : Alt D) {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) (hD : D.LevelSupportedAwayFromP) (hA : A.dat.LevelSupportedAwayFromP)
    (ht : ∀ w, Toral w φ) (hU : HasLevelFixedVector D φ) (hg : IsAdmissibleAlteration A φ) : HasLevelFixedVector A.dat φ := by
  refine (hI.lev B A.dat φ h hA ht).2 fun ar ε r hL w hw V U hV hs u j hx hd => ?_
  obtain ⟨v, ⟨hv, hvP⟩, hov⟩ := hw
  rcases hg w v hov hv hvP with hun | ⟨hv', y, hy, hxy⟩
  · have := ArtinGaloisProofs.F13_zero.sum_unr ((unrAt_iff (Fact.out : B.p.Prime).pos hI h hL hV).1 hun) hs j
    rw [((ArtinGaloisProofs.LocalParameterResInd.unr_iff (U j)).1 this).2 u hd]
    rfl
  · refine (hI.lev B D φ h hD ht).1 hU ar ε r hL w ⟨v, ⟨hv', hvP⟩, hov⟩ V U hV hs u j ?_ hd
    obtain ⟨x, hxn, hle⟩ := hx
    exact ⟨HMul.hMul (α := 𝓞 D.F) (β := 𝓞 D.F) x y, hxy x hxn, hle.trans_eq (shift_v (x := x) hov hy).symm⟩

theorem ico (hI : AutomorphicInputs) {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ) (h : IsAlmostSphericalCuspForm φ) (A : Alt D)
    (hg : IsAdmissibleAlteration A φ) : ∀ w : RamanujanSelberg.Pl D.K, A.dat.LiesAbovePlaceSet₂ (↑A.dat.S0 \ A.dat.P) w → IcO (D := A.dat) c w φ := by
  intro w hw ar ε r hL V hV U hs i x z hx hch
  obtain ⟨v, ⟨hv, hvP⟩, hov⟩ := hw
  rcases hg w v hov hv hvP with hun | ⟨hv', -⟩
  · obtain ⟨g, hgx⟩ := (hL.1 (LocalCorrespondence.lf w)).1 x
    have hd : LocalCorrespondence.LF.deg g = 0 := ArtinGaloisProofs.f42.deg_zero_v hL.1 (by rw [hgx]; exact hx)
    have hz := hch g hgx
    have := ArtinGaloisProofs.F13_zero.sum_unr ((unrAt_iff (Fact.out : B.p.Prime).pos hI h hL hV).1 hun) hs i
    rw [((ArtinGaloisProofs.LocalParameterResInd.unr_iff (U i)).1 this).2 g hd] at hz
    obtain rfl : (1 : ℂ) = z := hz
    rw [map_one]
    exact one_mem _
  · exact 𝓕.ico w ⟨v, ⟨hv', hvP⟩, hov⟩ ar ε r hL V hV U hs i x z hx hch

end ArtinGaloisProofs.F9_two
