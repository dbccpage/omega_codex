import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.Parts
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertialClassConstancy
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def OperatorNonzeroOnCohomology (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L) (h : H) : Prop :=
  ∃ v ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.hY y h D.β *ᵥ v ∉ C.Bc y D.β

def RkH (C : Cx D c H) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (Z : Cmp D c) : Prop :=
  ∀ (χ : Arith D) (x : Z.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ), Z.Cls C χ x → Z.IsApproximantSequence χ x Fs →
  ∀ (h : H) (k : ℕ), (∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i)
      (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) →
  ∀ᶠ n in NatHyperfilter₂, ∀ f f0 : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ (Fs n) f → EvF n χ0 φ0 f0 →
    (OperatorNonzeroOnCohomology C (f.comp (prT D c n)) h ↔ OperatorNonzeroOnCohomology C (f0.comp (prT D c n)) h) ∧
    C.hdim (f.comp (prT D c n)) D.β = C.hdim (f0.comp (prT D c n)) D.β

lemma finite_places_in_S0_sdiff_P : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w}.Finite := by
  have hf : (↑D.S0 : Set (RamanujanSelberg.Pl D.F)).Finite := D.S0.finite_toSet
  have hU : (⋃ v ∈ (↑D.S0 : Set (RamanujanSelberg.Pl D.F)), {w : RamanujanSelberg.Pl D.K | PlaceLiesAbove w v}).Finite := by
    refine hf.biUnion fun v _ => ?_
    have hm : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have hI : Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 D.K)} ≠ 0 := by simpa using hm
    refine (Ideal.finite_factors hI).subset fun w hw => Ideal.dvd_span_singleton.2 ?_
    obtain ⟨P, -, h1, h2⟩ := hw
    have := Ideal.absNorm_mem v.asIdeal
    generalize Ideal.absNorm v.asIdeal = k at this ⊢
    rw [← h2, Ideal.mem_comap, map_natCast] at this
    rw [← h1, Ideal.mem_comap, map_natCast]
    exact this
  refine hU.subset ?_
  rintro w ⟨v, hv, hw⟩
  exact Set.mem_biUnion hv.1 hw

lemma chainHomotopic_mul_self {rk : ℕ → ℕ} {R : Type} [CommRing R] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}
    {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hc : IsChain d t) (h1 : ChainHomotopic d t 1) :
    ChainHomotopic d (fun i => t i * t i) t := by
  obtain ⟨s, h0, hs⟩ := h1
  refine ⟨fun i => s i * t (i + 1), ?_, fun i => ?_⟩
  · have e : t 0 * t 0 - t 0 = (t 0 - 1) * t 0 := by rw [sub_mul, one_mul]
    simp only [Pi.one_apply] at h0
    show t 0 * t 0 - t 0 = s 0 * t (0 + 1) * d 0
    rw [e, h0, Matrix.mul_assoc, hc 0, ← Matrix.mul_assoc]
  · have e : t (i + 1) * t (i + 1) - t (i + 1) = (t (i + 1) - 1) * t (i + 1) := by rw [sub_mul, one_mul]
    have hi := hs i
    simp only [Pi.one_apply] at hi
    show t (i + 1) * t (i + 1) - t (i + 1) = d i * (s i * t (i + 1)) + s (i + 1) * t (i + 1 + 1) * d (i + 1)
    rw [e, hi, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc (s (i + 1)), hc (i + 1), ← Matrix.mul_assoc (s (i + 1))]

lemma sameInertialClass_refl (hS : StrongMultiplicityOneHypothesis) (w : RamanujanSelberg.Pl D.K) (φ : RamanujanSelberg.G D.K D.N → ℂ) (hc : RamanujanSelberg.IsCuspForm φ)
    (hs : ArtinGalois.Aut.Sph φ) : SameInertialClass w φ φ := by
  intro ar ε r hL V V' hV hV'
  have hN : 0 < D.N := by have := B.h7; unfold Datum.N; omega
  obtain ⟨X, -, hX⟩ := ((hS D.K D.N φ hN ⟨hc, hs⟩).1 ar ε r hL w).2.1 V V' hV hV'
  exact ⟨X, fun u _ => hX u⟩


theorem part23 (hS : StrongMultiplicityOneHypothesis) {C : Cx D c H} (hC : C.FamilyComplexHypotheses) {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (hA : Anchor χ0 φ0) (hsph : ArtinGalois.Aut.Sph φ0)
    (hsm : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0)
    (hic : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0)
    {Z : Cmp D c} (hZ : IsLocalFiniteAnchorFamily C χ0 φ0 Z) (hR : RkH C χ0 φ0 Z)
    (χ : Arith D) (x : Z.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (hx : Z.Cls C χ x) (hF : Z.IsApproximantSequence χ x Fs) :
    ∀ᶠ n in NatHyperfilter₂, (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → SameInertialClass w (Fs n) φ0 ∧ (UnrAt w φ0 → UnrAt w (Fs n))) ∧
      ∀ w, Toral w (Fs n) := by
  obtain ⟨-, hOld, hμ0, -, -, hTor⟩ := hA
  obtain ⟨-, -, -, -, x0, ⟨⟨-, f0s, hev0, -⟩, -⟩, -⟩ := hZ
  obtain ⟨fs, hev, -⟩ := hF.1
  have hcusp : RamanujanSelberg.IsCuspForm φ0 := hOld.1.1
  have hb : ∀ w ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w}, ∀ᶠ n in NatHyperfilter₂, ∀ f f0 : AbstractLevelHeckeAlgebra D c n →+* Ql B.p,
      EvF n χ (Fs n) f → EvF n χ0 φ0 f0 → IsForm n χ (Fs n) → IsForm n χ0 φ0 → ArtinGalois.Aut.Sph (Fs n) →
      SameInertialClass w (Fs n) φ0 ∧ (UnrAt w φ0 → UnrAt w (Fs n)) := by
    intro w hw
    obtain ⟨h, k, hh, hi⟩ := hC.bern w hw φ0 hcusp (hTor w) (hic w hw)
    obtain ⟨h', k', hh', hi'⟩ := hC.bernK w hw
    filter_upwards [hR χ x Fs hx hF h k hh, hR χ x Fs hx hF h' k' hh'] with n h1 h2
    intro f f0 ef ef0 fm fm0 sp
    refine ⟨?_, fun hu => ?_⟩
    · have e0 := (hi n χ0 φ0 f0 _ hμ0 fm0 hsph ef0 rfl).2 (sameInertialClass_refl hS w φ0 hcusp hsph)
      exact (hi n χ (Fs n) f _ hx.2.1 fm sp ef rfl).1 ((h1 f f0 ef ef0).1.2 e0)
    · have e0 := (hi' n χ0 φ0 f0 _ hμ0 fm0 hsph ef0 rfl).2 hu
      exact (hi' n χ (Fs n) f _ hx.2.1 fm sp ef rfl).1 ((h2 f f0 ef ef0).1.2 e0)
  obtain ⟨h1, hh1⟩ := hC.hone
  have hh : ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h1 i * C.opH n h1 i)
      (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ 0) • C.opH n h1 i) := by
    intro n
    have := chainHomotopic_mul_self (C.opHc n h1) (hh1 n)
    simpa only [pow_zero, one_smul] using this
  filter_upwards [(Filter.eventually_all_finite finite_places_in_S0_sdiff_P).2 hb, hR χ x Fs hx hF h1 0 hh, hev, hev0, hF.2]
    with n hbn hd ⟨fm, ef⟩ ⟨fm0, ef0⟩ ⟨sp, _⟩
  have hsame : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → SameInertialClass w (Fs n) φ0 ∧ (UnrAt w φ0 → UnrAt w (Fs n)) :=
    fun w hw => hbn w hw (fs n) (f0s n) ef ef0 fm fm0 sp
  exact ⟨hsame, hC.toral n χ χ0 (Fs n) φ0 (fs n) (f0s n) hx.2.1 hμ0 fm fm0 ef ef0 hTor hsm
    (fun w hw => (hsame w hw).1) (hd (fs n) (f0s n) ef ef0).2⟩

end ArtinGaloisProofs.InertialClassConstancy
