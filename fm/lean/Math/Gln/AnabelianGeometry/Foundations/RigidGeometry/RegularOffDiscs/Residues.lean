import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.ResidueInUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.Existence
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem isAlgClosed_baseField {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) : IsAlgClosed Ω := by
  have : IsAlgClosed (algebraicClosure ℚ_[l] ℂ_[l]) := IsAlgClosure.isAlgClosed ℚ_[l]
  have hm : ∀ c, b.j c ∈ algebraicClosure ℚ_[l] ℂ_[l] := fun c =>
    mem_algebraicClosure_iff.mpr ((b.ok.2.2.2 (b.j c)).mp ⟨c, rfl⟩)
  let f : Ω →+* algebraicClosure ℚ_[l] ℂ_[l] := b.j.codRestrict _ hm
  have hb : Function.Bijective f := by
    refine ⟨fun x y h => b.j.injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (b.ok.2.2.2 z.1).mpr (mem_algebraicClosure_iff.mp z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective f hb).symm


theorem residueSumVanishes_reg0 {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F)
    (ρ : KaehlerDifferential k F →ₗ[k] k) (hρ : PadicSections.V.IsResidueMapAt V ρ) (a a' : F) (ha : a ∈ V.1) (ha' : a' ∈ V.1) :
    ρ (a • KaehlerDifferential.D k F a') = 0 := by
  obtain ⟨t, φ, hE, hr⟩ := hρ
  rw [hr]
  unfold PadicSections.V.LaurentResidueMulDeriv
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  have h1 := (hE.2.2 a).mp ((V.1.valuation_le_one_iff a).mpr ha)
  have h2 := (hE.2.2 a').mp ((V.1.valuation_le_one_iff a').mpr ha')
  rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [h2 n hn]; simp
  · subst hn; simp
  · rw [h1 (-n) (by omega)]; simp

theorem coeff_mul_derivative_eq_residue {k : Type} [Field k] (a b : LaurentSeries k) :
    (a * Y.LaurentDerivativeFun b).coeff (-1) = PadicSections.V.LaurentResidueMulDeriv a b := by
  rw [HahnSeries.coeff_mul]
  unfold PadicSections.V.LaurentResidueMulDeriv
  have hinj : Set.InjOn (fun ij : ℤ × ℤ => -ij.1)
      (Finset.antidiagonal a.isPWO_support (Y.LaurentDerivativeFun b).isPWO_support (-1) : Set (ℤ × ℤ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hx hy
    simp only [neg_inj] at hxy
    ext <;> omega
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.antidiagonal a.isPWO_support
    (Y.LaurentDerivativeFun b).isPWO_support (-1)).image fun ij => -ij.1) ?_, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hj : x.2 + 1 = -x.1 := by omega
    rw [Y.laurentDerivativeFun_coeff, hj, neg_neg]; ring
  · intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨(-n, n - 1), ?_, by simp⟩
    rw [Finset.mem_coe, Finset.mem_antidiagonal]
    refine ⟨?_, ?_, by ring⟩
    · rw [HahnSeries.mem_support]; intro h0; apply hn; rw [h0, mul_zero]
    · rw [HahnSeries.mem_support, Y.laurentDerivativeFun_coeff, show n - 1 + 1 = n by ring]
      intro h0; apply hn; rw [h0, zero_mul]

theorem residueSumVanishes_map {k F : Type} [Field k] [Field F] [Algebra k F]
    (φ : F →ₐ[k] LaurentSeries k) : ∃ ρ : KaehlerDifferential k F →ₗ[k] k,
      ∀ f h : F, ρ (f • KaehlerDifferential.D k F h) = PadicSections.V.LaurentResidueMulDeriv (φ f) (φ h) := by
  have hc : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.C c := fun c => by
    rw [HahnSeries.algebraMap_apply']; simp
  let _ : Algebra F (LaurentSeries k) := φ.toRingHom.toAlgebra
  have : IsScalarTower k F (LaurentSeries k) := ⟨fun c f m => by
    show φ (c • f) * m = c • (φ f * m)
    rw [Algebra.smul_def c f, map_mul, φ.commutes, hc, ← HahnSeries.C_mul_eq_smul, mul_assoc]⟩
  let δ : Derivation k F (LaurentSeries k) := (Y.LaurentDerivation (K := k)).compAlgebraMap F
  let L := δ.liftKaehlerDifferential
  have hL : ∀ x : F, L (KaehlerDifferential.D k F x) = Y.LaurentDerivativeFun (φ x) := fun x => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  refine ⟨{ toFun := fun ω => (L ω).coeff (-1)
            map_add' := fun a b => by rw [map_add, HahnSeries.coeff_add]
            map_smul' := fun c ω => ?_ }, fun f h => ?_⟩
  · change (L (c • ω)).coeff (-1) = c • (L ω).coeff (-1)
    rw [← algebraMap_smul F c ω, map_smul]
    change (φ (algebraMap k F c) * L ω).coeff (-1) = _
    rw [φ.commutes, hc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  · change (L (f • KaehlerDifferential.D k F h)).coeff (-1) = _
    rw [map_smul, hL]
    exact coeff_mul_derivative_eq_residue (φ f) (φ h)

theorem residueSumVanishes_coeff {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
    {φ : F →ₐ[k] LaurentSeries k} (hE : PadicSections.V.IsLaurentExpansionAt V t φ) {a : F} {c : ℤ → k} {N : ℕ}
    (hx : ∀ m : ℕ, ∃ y ∈ V.1, t ^ N * a - ∑ n ∈ Finset.range m, algebraMap k F (c ((n : ℤ) - N)) * t ^ n = t ^ m * y)
    (hz : ∀ n < -(N : ℤ), c n = 0) : ∀ i, (φ a).coeff i = c i := by
  have hX : ∀ n : ℕ, φ (t ^ n) = HahnSeries.single (n : ℤ) 1 := by
    intro n; rw [map_pow, hE.2.1]; unfold PadicSections.V.LaurentSeriesX; rw [HahnSeries.single_pow]; simp
  have hsh : ∀ (s : LaurentSeries k) (n : ℕ) (i : ℤ),
      (HahnSeries.single (n : ℤ) (1 : k) * s).coeff i = s.coeff (i - n) := by
    intro s n i
    have := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := s) (a := i - n) (b := (n : ℤ))
    rw [sub_add_cancel, one_mul] at this; exact this
  have hcs : ∀ (d : k) (n : ℕ) (i : ℤ), (φ (algebraMap k F d * t ^ n)).coeff i = if i = n then d else 0 := by
    intro d n i
    rw [map_mul, AlgHom.commutes, hX]
    have hc : algebraMap k (LaurentSeries k) d = HahnSeries.C d := by rw [HahnSeries.algebraMap_apply']; simp
    rw [hc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hy0 : ∀ y ∈ V.1, ∀ n < (0 : ℤ), (φ y).coeff n = 0 := fun y hy =>
    (hE.2.2 y).mp ((V.1.valuation_le_one_iff y).mpr hy)
  intro i
  obtain ⟨y, hy, he⟩ := hx ((i + N).toNat + 1)
  have h2 := congrArg (fun f => (φ f).coeff (i + N)) he
  simp only [map_sub, map_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum] at h2
  rw [map_mul, map_mul, hX, hX, hsh, hsh, hy0 y hy _ (by omega)] at h2
  simp only [hcs] at h2
  have hsum : ∑ n ∈ Finset.range ((i + N).toNat + 1), (if i + (N : ℤ) = (n : ℤ) then c ((n : ℤ) - N) else 0) = c i := by
    by_cases hi : 0 ≤ i + N
    · rw [Finset.sum_eq_single (i + N).toNat]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro n _ hn; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [hz i (by omega)]; apply Finset.sum_eq_zero; intro n _; rw [if_neg (by omega)]
  rw [hsum, show i + (N : ℤ) - N = i by ring] at h2
  exact sub_eq_zero.mp h2

theorem residueSumVanishes_res {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
    {φ : F →ₐ[k] LaurentSeries k} (hE : PadicSections.V.IsLaurentExpansionAt V t φ) {a a' : F} {c c' : ℤ → k} {N N' : ℕ}
    (hx : ∀ m : ℕ, ∃ y ∈ V.1, t ^ N * a - ∑ n ∈ Finset.range m, algebraMap k F (c ((n : ℤ) - N)) * t ^ n = t ^ m * y)
    (hx' : ∀ m : ℕ, ∃ y ∈ V.1, t ^ N' * a' - ∑ n ∈ Finset.range m, algebraMap k F (c' ((n : ℤ) - N')) * t ^ n = t ^ m * y)
    (hz : ∀ n < -(N : ℤ), c n = 0) (hz' : ∀ n < -(N' : ℤ), c' n = 0) :
    PadicSections.V.LaurentResidueMulDeriv (φ a) (φ a') = ∑ᶠ i : ℤ, (i : k) * (c (-i) * c' i) := by
  unfold PadicSections.V.LaurentResidueMulDeriv
  refine finsum_congr fun n => ?_
  rw [residueSumVanishes_coeff hE hx hz, residueSumVanishes_coeff hE hx' hz']
  ring

theorem residueSumGivenPoints_isAwayFromConstantTerms (hC : PolesAtDiscCenters) : ResidueSumGivenPoints := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X Q hQ a a' ha ha' hfa hfa'
  haveI : IsAlgClosed Ω := isAlgClosed_baseField b
  have hF : IsFunField Ω F := M.ff.1
  obtain ⟨hinj, hC'⟩ := hC l Ω κ F b M k τ hG r X Q hQ
  obtain ⟨hpa, hea⟩ := hC' a ha hfa
  obtain ⟨hpa', hea'⟩ := hC' a' ha' hfa'
  have hun : ∀ j, IsUnif (Q j 0) (X.ta j) := by
    intro j
    have := (hQ j 0 (by simp)).2.1
    simpa using this
  choose φ hφ using fun j => PadicSections.V.laurentExpansion_at_places Ω F hF (Q j 0) (X.ta j) (hun j)
  choose ρj hρj using fun j => residueSumVanishes_map (φ j)
  choose ρ0 hρ0 using PadicSections.V.residue_maps_of_expansion PadicSections.V.laurentExpansion_at_places PadicSections.V.laurentExpansion_auxiliary_holds Ω F hF
  let ρ : HPlace Ω F → KaehlerDifferential Ω F →ₗ[Ω] Ω := fun V =>
    if h : ∃ j, V = Q j 0 then ρj h.choose else ρ0 V
  have hρ : ∀ V, PadicSections.V.IsResidueMapAt V (ρ V) := by
    intro V
    by_cases h : ∃ j, V = Q j 0
    · dsimp only [ρ]
      rw [dif_pos h]
      generalize hj : h.choose = j
      have hV : V = Q j 0 := hj ▸ h.choose_spec
      subst hV
      exact ⟨X.ta j, φ j, hφ j, hρj j⟩
    · dsimp only [ρ]
      rw [dif_neg h]
      exact hρ0 V
  have hρQ : ∀ j, ρ (Q j 0) = ρj j := by
    intro j
    have h : ∃ j', Q j 0 = Q j' 0 := ⟨j, rfl⟩
    dsimp only [ρ]
    rw [dif_pos h]
    congr 1
    exact (hinj h.choose_spec).symm
  have hsum := (PadicSections.V.sum_residues_eq_zero Ω F hF ρ hρ (a • KaehlerDifferential.D Ω F a')).2
  have hz : ∀ V, (∀ j, V ≠ Q j 0) → ρ V (a • KaehlerDifferential.D Ω F a') = 0 := fun V hV =>
    residueSumVanishes_reg0 V (ρ V) (hρ V) a a' (hpa V hV) (hpa' V hV)
  have hs : ∑ᶠ V, ρ V (a • KaehlerDifferential.D Ω F a') = ∑ j, ρ (Q j 0) (a • KaehlerDifferential.D Ω F a') := by
    rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image (fun j => Q j 0))]
    · exact Finset.sum_image (fun x _ y _ h => hinj h)
    · intro V hV
      rw [Function.mem_support] at hV
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      by_contra hc
      push_neg at hc
      exact hV (hz V (fun j h => hc j h.symm))
  have ht : ∀ j, b.j (ρ (Q j 0) (a • KaehlerDifferential.D Ω F a')) =
      ∑ᶠ i : ℤ, (i : ℂ_[l]) * (X.e a j (-i) * X.e a' j i) := by
    intro j
    obtain ⟨c, N, hc1, hc2, hc3⟩ := hea j
    obtain ⟨c', N', hc1', hc2', hc3'⟩ := hea' j
    rw [hρQ j, hρj j, residueSumVanishes_res (hφ j) hc3 hc3' hc2 hc2']
    rw [map_finsum b.j]
    · refine finsum_congr fun i => ?_
      simp [hc1, hc1']
    · apply (Set.finite_Icc (-(N' : ℤ)) N).subset
      intro i hi
      rw [Function.mem_support] at hi
      simp only [Set.mem_Icc]
      by_contra hcc
      apply hi
      rcases not_and_or.mp hcc with h1 | h1
      · rw [hc2' i (by omega), mul_zero, mul_zero]
      · rw [hc2 (-i) (by omega), zero_mul, mul_zero]
  have h0 := congrArg b.j hsum
  rw [hs, map_sum, map_zero] at h0
  rw [← h0]
  exact Finset.sum_congr rfl (fun j _ => (ht j).symm)
end PadicSections.G.LocalCurveModels
