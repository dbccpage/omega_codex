module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Vanishing.Main
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.SameType
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.Orbit
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem isThetaSeries_of_mem_formSpan {M d : ℕ} (hM : 0 < M) {G : BaseRing g} (hG : G ∈ formSpan g M d) :
    IsThetaSeries ⊤ M G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact (isThetaSeries_of_mem_momentAlgebra hM (modularRing_le_momentAlgebra g M hF.1)).mono le_top
  | zero => simpa using isThetaSeries_algebraMap (g := g) (L := ⊤) M (Subfield.zero_mem _)
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul (Subfield.mem_top a)

private theorem pullback_eq_of_typeKey_eq_of_mem_formSpan {M d : ℕ} (hM : 0 < M) {Γ Γ' : ThetaSymmetry g M}
    (h : Γ.typeKey = Γ'.typeKey) {G : BaseRing g} (hG : G ∈ formSpan g M d) : Γ.pullback G = Γ'.pullback G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact ThetaSymmetry.pullback_eq_of_typeKey_eq hM h hF.1
  | zero => rw [map_zero, map_zero]
  | add F G _ _ hF hG => rw [map_add, map_add, hF, hG]
  | smul a F _ hF => rw [map_smul, map_smul, hF]

private theorem exists_linearMap_pullback_inv {M d : ℕ} (Γ : ThetaSymmetry g M) :
    ∃ L : formSpan g M d →ₗ[ℂ] formSpan g M d,
      ∀ G F : formSpan g M d, Γ.pullback (G : BaseRing g) = F → L F = G := by
  set P : formSpan g M d →ₗ[ℂ] BaseRing g := Γ.pullback.toLinearMap ∘ₗ (formSpan g M d).subtype
  have hP : Function.Injective P := Γ.pullback_injective.comp Subtype.val_injective
  let p : Submodule ℂ (formSpan g M d) := (LinearMap.range P).comap (formSpan g M d).subtype
  let f : p →ₗ[ℂ] formSpan g M d := (LinearEquiv.ofInjective P hP).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range P) ((formSpan g M d).subtype ∘ₗ p.subtype)
      fun x => Submodule.mem_comap.1 x.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  refine ⟨L, fun G F hGF => ?_⟩
  have hF : F ∈ p := ⟨G, hGF⟩
  have h := LinearMap.congr_fun hL ⟨F, hF⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply]
  simp [P, hGF]

private theorem abs_le_exponentTrace_of_admissible {m : SiegelIndex g → ℤ} (hm : IsAdmissibleExponent m)
    (p : SiegelIndex g) : |m p| ≤ exponentTrace m := by
  have hdiag : ∀ j, 0 ≤ m (diagIndex j) := fun j => by
    have h := hm (diagIndex j)
    change 2 * |m (diagIndex j)| ≤ m (diagIndex j) + m (diagIndex j) at h
    linarith [abs_nonneg (m (diagIndex j)), le_abs_self (m (diagIndex j))]
  have hle : ∀ j, m (diagIndex j) ≤ exponentTrace m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagIndex k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

theorem exists_finrank_formSpan_le_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (formSpan g M d) ∧
      Module.finrank ℂ (formSpan g M d) ≤ C * (d + 1) ^ Fintype.card (SiegelIndex g) := by
  classical
  have hM0 : 0 < M := hL.pos
  obtain ⟨C, hC⟩ := siegel_vanishing_of_levelGood hL
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  let K := Equiv.Perm (Characteristic g M) × (Characteristic g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) ×
    ZMod (8 * M ^ 2)
  set N : ℕ := ⌈C⌉₊
  set n := Fintype.card (SiegelIndex g) with hn
  refine ⟨Fintype.card K * (2 * N + 1) ^ n, fun d => ?_⟩
  set T : ℕ := N * (d + 1) with hT
  have hLin : ∀ k : K, ∃ L : formSpan g M d →ₗ[ℂ] formSpan g M d, ∀ Γ : ThetaSymmetry g M, Γ.typeKey = k →
      ∀ G F : formSpan g M d, Γ.pullback (G : BaseRing g) = F → L F = G := by
    intro k
    by_cases hk : ∃ Γ : ThetaSymmetry g M, Γ.typeKey = k
    · obtain ⟨Γk, hΓk⟩ := hk
      obtain ⟨L, hL⟩ := exists_linearMap_pullback_inv (d := d) Γk
      refine ⟨L, fun Γ hΓ G F hGF => hL G F ?_⟩
      rw [pullback_eq_of_typeKey_eq_of_mem_formSpan hM0 (hΓk.trans hΓ.symm) G.2, hGF]
    · exact ⟨0, fun Γ hΓ => absurd ⟨Γ, hΓ⟩ hk⟩
  choose L hLin using hLin
  let ι := K × (SiegelIndex g → Set.Icc (-(T : ℤ)) T)
  let Φ : formSpan g M d →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i =>
    seriesCoeff M d (fun p => (i.2 p : ℤ)) ∘ₗ (formSpan g M d).subtype ∘ₗ L i.1
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun F hF => Subtype.ext ?_
    refine hC d F.1 F.2 fun Γ G hG hGF m hm => ?_
    by_cases hadm : IsAdmissibleExponent m
    · have htr : exponentTrace m ≤ (T : ℤ) := by
        have h1 : (exponentTrace m : ℝ) ≤ (T : ℝ) := by
          refine hm.trans ?_
          rw [hT, Nat.cast_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
        exact_mod_cast h1
      have hbox : ∀ p, m p ∈ Set.Icc (-(T : ℤ)) T := fun p =>
        abs_le.1 ((abs_le_exponentTrace_of_admissible hadm p).trans htr)
      have hLG : L Γ.typeKey F = ⟨G, hG⟩ := hLin _ Γ rfl ⟨G, hG⟩ F hGF
      have h0 := congr_fun hF (Γ.typeKey, fun p => ⟨m p, hbox p⟩)
      simpa [Φ, hLG] using h0
    · exact (isThetaSeries_of_mem_formSpan hM0 hG).seriesCoeff_eq_zero_of_not_admissible hM0 d hadm
  have : FiniteDimensional ℂ (formSpan g M d) := Module.Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  have hIcc : Fintype.card (Set.Icc (-(T : ℤ)) T) = 2 * T + 1 := by
    have h1 := Int.card_fintype_Icc_of_le (a := -(T : ℤ)) (b := T) (by omega)
    omega
  have hcard : Fintype.card ι = Fintype.card K * (2 * T + 1) ^ n := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, hIcc, hn]
  have hbound : 2 * T + 1 ≤ (2 * N + 1) * (d + 1) := by
    rw [hT]
    nlinarith
  calc Module.finrank ℂ (formSpan g M d) ≤ Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_le_finrank_of_injective hΦ
    _ = Fintype.card K * (2 * T + 1) ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcard]
    _ ≤ Fintype.card K * ((2 * N + 1) * (d + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound n)
    _ = Fintype.card K * (2 * N + 1) ^ n * (d + 1) ^ n := by rw [mul_pow, mul_assoc]

theorem exists_finrank_formSpan_le (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (formSpan g M d) ∧
      Module.finrank ℂ (formSpan g M d) ≤ C * (d + 1) ^ Fintype.card (SiegelIndex g) := by
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 => exists_finrank_formSpan_le_of_levelGood (hM₀ M hM hM0 h4)⟩

end AbcNumberFields.ThetaHeights
