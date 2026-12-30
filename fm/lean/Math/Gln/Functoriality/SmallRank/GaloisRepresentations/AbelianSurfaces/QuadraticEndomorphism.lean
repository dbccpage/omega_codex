import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open Module
noncomputable section
namespace AbelianSurfaceModularity.TraceFreeEndomorphismSquare
variable {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem quad (h4 : finrank K V = 4) (𝓜 : Set (End K V)) (T : End K V) (hc : ∀ M ∈ 𝓜, ∀ v, M (T v) = T (M v))
    (h13 : ∀ W : Submodule K V, (∀ M ∈ 𝓜, ∀ v ∈ W, M v ∈ W) → finrank K W ≠ 1 ∧ finrank K W ≠ 3) :
    ∃ a b : K, T.HasEigenvalue a ∧ T.HasEigenvalue b ∧ (∀ v, T (T v) = (a + b) • T v - (a * b) • v) ∧
      (a = b ∨ LinearMap.trace K V T = 2 * (a + b)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue T
  set A : End K V := T - a • 1 with hA
  have Av : ∀ v, A v = T v - a • v := fun v => by simp [hA]
  have cA : ∀ M ∈ 𝓜, ∀ v, M (A v) = A (M v) := fun M hM v => by simp [Av, hc M hM]
  have hW : ∀ M ∈ 𝓜, ∀ v ∈ LinearMap.ker A, M v ∈ LinearMap.ker A := fun M hM v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← cA M hM, hv, map_zero]
  have hI : ∀ M ∈ 𝓜, ∀ v ∈ LinearMap.range A, M v ∈ LinearMap.range A := fun M hM v hv => by
    obtain ⟨w, rfl⟩ := hv
    exact ⟨M w, (cA M hM w).symm⟩
  have rn := LinearMap.finrank_range_add_finrank_ker A
  have k0 : finrank K (LinearMap.ker A) ≠ 0 := fun h => by
    have : LinearMap.ker A = ⊥ := Submodule.finrank_eq_zero.1 h
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have e : v ∈ LinearMap.ker A := by
      rw [LinearMap.mem_ker, Av, hv.apply_eq_smul, sub_self]
    rw [this] at e
    exact hv.2 (by simpa using e)
  have i1 := h13 _ hI
  have i2 := h13 _ hW
  rw [h4] at rn
  by_cases i0 : finrank K (LinearMap.range A) = 0
  · have A0 : ∀ v, T v = a • v := fun v => by
      have : A v ∈ LinearMap.range A := ⟨v, rfl⟩
      rw [Submodule.finrank_eq_zero.1 i0, Submodule.mem_bot, Av, sub_eq_zero] at this
      exact this
    refine ⟨a, a, ha, ha, fun v => ?_, Or.inl rfl⟩
    rw [A0 (T v), A0 v]; module
  have r2 : finrank K (LinearMap.range A) = 2 := by omega
  set I := LinearMap.range A with hIdef
  have : Nontrivial I := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have TI : ∀ v ∈ I, T v ∈ I := fun v hv => by
    obtain ⟨w, rfl⟩ := hv
    exact ⟨T w, by simp [Av]⟩
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue (T.restrict TI)
  obtain ⟨x, hx⟩ := hb.exists_hasEigenvector
  have hxT : T x = b • (x : V) := by
    have := congrArg Subtype.val hx.apply_eq_smul
    simpa using this
  have x0 : (x : V) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have hbT : T.HasEigenvalue b := Module.End.hasEigenvalue_of_hasEigenvector (x := (x : V))
    ⟨Module.End.mem_eigenspace_iff.2 hxT, x0⟩
  set B : End K V := T - b • 1 with hB
  have Bv : ∀ v, B v = T v - b • v := fun v => by simp [hB]
  have cB : ∀ M ∈ 𝓜, ∀ v, M (B v) = B (M v) := fun M hM v => by simp [Bv, hc M hM]
  have hW' : ∀ M ∈ 𝓜, ∀ v ∈ LinearMap.ker B ⊓ I, M v ∈ LinearMap.ker B ⊓ I := fun M hM v hv => by
    refine ⟨?_, hI M hM v hv.2⟩
    have := hv.1
    rw [SetLike.mem_coe, LinearMap.mem_ker] at this ⊢
    rw [← cB M hM, this, map_zero]
  have w1 := h13 _ hW'
  have w2 : finrank K ↥(LinearMap.ker B ⊓ I) ≤ 2 := r2 ▸ Submodule.finrank_mono inf_le_right
  have w0 : finrank K ↥(LinearMap.ker B ⊓ I) ≠ 0 := fun h => by
    have e : (x : V) ∈ LinearMap.ker B ⊓ I := ⟨by simp [Bv, hxT], x.2⟩
    rw [Submodule.finrank_eq_zero.1 h] at e
    exact x0 (by simpa using e)
  have eq : LinearMap.ker B ⊓ I = I := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  have BA : ∀ v, B (A v) = 0 := fun v => by
    have : A v ∈ LinearMap.ker B ⊓ I := by rw [eq]; exact ⟨v, rfl⟩
    exact this.1
  have qd : ∀ v, T (T v) = (a + b) • T v - (a * b) • v := fun v => by
    have := BA v
    rw [Bv, Av, map_sub, map_smul] at this
    linear_combination (norm := module) this
  refine ⟨a, b, ha, hbT, qd, ?_⟩
  by_cases ab : a = b
  · exact Or.inl ab
  refine Or.inr ?_
  have d0 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm ab)
  have AA : ∀ v, A (A v) = (b - a) • A v := fun v => by
    have := BA v
    rw [Bv] at this
    rw [Av (A v), sub_smul, sub_eq_zero.1 this]
  have pj : LinearMap.IsProj I ((b - a)⁻¹ • A) := ⟨fun v => ⟨(b - a)⁻¹ • v, by simp⟩, fun v hv => by
    obtain ⟨w, rfl⟩ := hv
    simp [AA, smul_smul, inv_mul_cancel₀ d0]⟩
  have tr := pj.trace
  rw [r2, map_smul, hA, map_sub, map_smul] at tr
  have t1 : LinearMap.trace K V (1 : End K V) = 4 := by
    have := LinearMap.trace_id (R := K) (M := V)
    rw [h4] at this
    simpa using this
  rw [t1] at tr
  simp only [smul_eq_mul] at tr
  field_simp at tr
  push_cast at tr
  linear_combination tr
end AbelianSurfaceModularity.TraceFreeEndomorphismSquare
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.TraceFreeEndomorphismSquare
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld}

theorem mem_bot (g : G) : g ∈ Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem r1_val (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val = Matrix.diagonal fun _ => (χ g : Ql l) := rfl

theorem r1_hom {H : Subgroup G} {χ : G → (Ql l)ˣ} (h : IsHom H χ) : IsHom H (WeilDeligneTheory.r1 χ) := fun a ha b hb => by
  apply Units.ext
  simp [r1_val, h a ha b hb, Matrix.diagonal_mul_diagonal]

theorem r1_one {χ : G → (Ql l)ˣ} {g : G} (h : χ g = 1) : WeilDeligneTheory.r1 χ g = 1 := by
  apply Units.ext
  simp [r1_val, h]

theorem r1_cont {H : Set G} {χ : G → (Ql l)ˣ} (h : ContinuousOn (fun g => (χ g : Ql l)) H) :
    ContinuousOn (fun g => (WeilDeligneTheory.r1 χ g).val) H :=
  have c : Continuous fun a : Ql l => (Matrix.diagonal fun _ : Fin 1 => a) :=
    (continuous_pi fun _ => continuous_id).matrix_diagonal
  c.comp_continuousOn h

lemma charpoly_rank_one (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val.charpoly = X - C (χ g : Ql l) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, r1_val]; simp

lemma eq_of_mem_roots_charpoly_character {χ : G → (Ql l)ˣ} {g : G} {z : Ql l} (h : z ∈ (WeilDeligneTheory.r1 χ g).val.charpoly.roots) : z = χ g := by
  rw [charpoly_rank_one, roots_X_sub_C] at h; simpa using h

lemma sp {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (z : K) : z ∈ spectrum K A ↔ A.charpoly.IsRoot z := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, IsRoot, Matrix.eval_charpoly, isUnit_iff_ne_zero, not_not]
  rfl

lemma root_pow {K : Type} [Field K] [IsAlgClosed K] {n f : ℕ} (hf : 0 < f) (A : Matrix (Fin n) (Fin n) K) {z : K}
    (h : (A ^ f).charpoly.IsRoot z) : ∃ y, A.charpoly.IsRoot y ∧ z = y ^ f := by
  rw [← sp, spectrum.map_pow_of_pos A hf] at h
  obtain ⟨y, hy, e⟩ := h
  exact ⟨y, (sp A y).1 hy, e.symm⟩

lemma up_pow (ρ : Rep 4 ℤ_[l]) (g φ : G) (f : ℕ) (h : ρ g = ρ φ ^ f) : (up ρ g).val = (up ρ φ).val ^ f := by
  show (Matrix.GeneralLinearGroup.map (zq l) (ρ g)).val = _
  rw [h, map_pow]; rfl

lemma one_root {K : Type} [Field K] {z : K} (h : ((1 : Matrix (Fin 4) (Fin 4) K)).charpoly.IsRoot z) : z = 1 := by
  rw [Matrix.charpoly_one] at h
  simpa [IsRoot, sub_eq_zero] using h

lemma in_roots {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K} {z : K} (h : A.charpoly.IsRoot z) : z ∈ A.charpoly.roots :=
  (mem_roots A.charpoly_monic.ne_zero).2 h

lemma sqrt_pow_of_nonneg (x : ℝ) (f : ℕ) (hx : 0 ≤ x) : √(x ^ f) = √x ^ f := by
  induction f with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

theorem noCharacterOverRealField_of (hW : T.CharacterTypesAndWeights) (hF : T.UnramifiedAtLFiniteOrder) (hd : T.ORD) : T.NoCharacterOverRealField := by
  intro S l _ k c χ hS hO fd hc hck hχ hcont hr
  obtain ⟨⟨R, W1⟩, O1, -⟩ := (fun h => (⟨h.1, h.2 hO⟩ : _ ∧ _)) (hd S l hS)
  have rp : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ) := ⟨r1_hom hχ, r1_cont hcont, by
    obtain ⟨B, hB⟩ := R.fin
    refine ⟨B, fun P hP hOf g hg => r1_one (Units.ext ?_)⟩
    have e := hB P hP hOf g ⟨hg.1, mem_bot g⟩
    have := hr g hg.2
    rw [e] at this
    exact one_root this⟩
  have wt : IsPureOfWeight₅ 1 k (WeilDeligneTheory.r1 χ) := by
    obtain ⟨B, hB⟩ := W1
    refine ⟨B ∪ S.B ∪ {l}, fun P hP hOf φ hφ z hz ι => ?_⟩
    have o1 : Off B P := fun p hp => hOf p (by simp [hp])
    have o2 : Off S.B P := fun p hp => hOf p (by simp [hp])
    have o3 : (l : Zb) ∉ P := hOf l (by simp) (Fact.out)
    obtain ⟨f, φ₀, f0, hf, eq, hρ⟩ := hS.frk k P φ fd hP o2 hφ
    have e := hr φ hφ.1
    rw [up_pow _ _ _ _ (hρ l o3)] at e
    obtain ⟨y, hy, ey⟩ := root_pow f0 _ e
    have := hB P hP o1 φ₀ hf y (in_roots hy) ι
    rw [eq_of_mem_roots_charpoly_character hz, ey, map_pow, norm_pow, this, eq]
    rw [pow_one, pow_one, Nat.cast_pow, sqrt_pow_of_nonneg _ _ (Nat.cast_nonneg _)]
  have or : InertiaEigenvaluesOneOrCyclotomic k (WeilDeligneTheory.r1 χ) := fun P hP hl g hg z hz => by
    rw [eq_of_mem_roots_charpoly_character hz]
    exact O1 P hP hl g ⟨hg.1, mem_bot g⟩ _ (in_roots (hr g hg.2))
  obtain ⟨m, ty, -⟩ := (hF l k χ fd).2.2.2 hχ or
  obtain ⟨P, hP, hl⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P (Fact.out : l.Prime)
  have a := (hF l k χ fd).2.2.1 hχ m ty c hck P hP hl
  have b := hW l k χ m 1 fd rp ty wt c hc P hP hl
  omega
end AbelianSurfaceModularity.TraceFreeEndomorphismSquare
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.TraceFreeEndomorphismSquare
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld}

lemma nat_zpow {N : ℕ} (h : 1 < N) {a : ℤ} (e : (N : Ql l) ^ a = 1) : a = 0 := by
  have key : ∀ b : ℕ, (N : Ql l) ^ b = 1 → b = 0 := fun b hb => by
    have : N ^ b = 1 := by exact_mod_cast hb
    by_contra b0
    exact absurd this (Nat.one_lt_pow b0 h).ne'
  obtain ⟨b, rfl | rfl⟩ := a.eq_nat_or_neg
  · simpa using key b (by simpa using e)
  · have := key b (by simpa using e)
    simp [this]

lemma padicCyclotomic_map_pow (g : G) (n : ℕ) : ez l (g ^ n) = ez l g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact map_one (cyclotomicCharacter Qb l)
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact map_mul (cyclotomicCharacter Qb l) _ _

lemma isUnit_one_add_natCast_prime : IsUnit (1 + (l : ℤ_[l])) := by
  by_contra h
  have h1 := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 h)
  have h2 : (l : ℤ_[l]) ∣ 1 := (dvd_add_left (dvd_refl _)).1 h1
  exact (PadicInt.prime_p (p := l)).not_isUnit (isUnit_of_dvd_one h2)

lemma ex_g (fd : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    ∃ g ∈ Ine P ⊓ Gal k, ∀ a : ℤ, eps l g ^ a = 1 → a = 0 := by
  obtain ⟨g, hg, e⟩ := EllipticTateModule.ine.2.1 l P hP hl isUnit_one_add_natCast_prime.unit
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional k
  refine ⟨g ^ (Gal k).index.factorial, ⟨pow_mem hg _, Subgroup.pow_mem_of_index_ne_zero_of_dvd
    Subgroup.FiniteIndex.index_ne_zero _ fun m _ _ => Nat.dvd_factorial ‹_› ‹_›⟩, fun a h => ?_⟩
  have v : eps l (g ^ (Gal k).index.factorial) = (((1 + l) ^ (Gal k).index.factorial : ℕ) : Ql l) := by
    show algebraMap ℚ_[l] (Ql l) ((ez l (g ^ (Gal k).index.factorial) : ℤ_[l]) : ℚ_[l]) = _
    rw [padicCyclotomic_map_pow, e]
    simp
  rw [v] at h
  exact nat_zpow (Nat.one_lt_pow (Nat.factorial_ne_zero _)
    (by have := (Fact.out : l.Prime).pos; omega)) h

lemma exists_eq_pow_fin_three_of_infinite_order {K : Type} [Field K] {H : Subgroup G} {χ e : G → K} (hχ : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b)
    (he : ∀ a ∈ H, ∀ b ∈ H, e (a * b) = e a * e b) (e1 : e 1 = 1) (c1 : χ 1 = 1) (e0 : ∀ g, e g ≠ 0)
    (hj : ∀ g ∈ H, ∃ j : Fin 3, χ g = e g ^ (j : ℕ)) {g₀ : G} (h₀ : g₀ ∈ H) (hinf : ∀ a : ℤ, e g₀ ^ a = 1 → a = 0) :
    ∃ i : Fin 3, ∀ h ∈ H, χ h = e h ^ (i : ℕ) := by
  obtain ⟨i, hi⟩ := hj g₀ h₀
  refine ⟨i, fun h hh => ?_⟩
  have pw : ∀ n : ℕ, χ (g₀ ^ n) = e g₀ ^ ((i : ℕ) * n) ∧ e (g₀ ^ n) = e g₀ ^ n := fun n => by
    induction n with
    | zero => simp [e1, c1]
    | succ n ih =>
      rw [pow_succ, hχ _ (pow_mem h₀ n) _ h₀, he _ (pow_mem h₀ n) _ h₀, ih.1, ih.2, hi]
      exact ⟨by ring, by ring⟩
  choose j hjn using fun n : Fin 4 => hj (g₀ ^ (n : ℕ) * h) (mul_mem (pow_mem h₀ _) hh)
  obtain ⟨a, b, hab, hjab⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  have x0 := e0 g₀
  have y0 := e0 h
  have ea := hjn a
  have eb := hjn b
  rw [hχ _ (pow_mem h₀ _) _ hh, he _ (pow_mem h₀ _) _ hh, (pw _).1, (pw _).2, mul_pow, ← pow_mul] at ea eb
  rw [hjab] at ea
  have w0 : χ h ≠ 0 := by
    intro w
    rw [w, mul_zero] at eb
    exact mul_ne_zero (pow_ne_zero _ x0) (pow_ne_zero _ y0) eb.symm
  have q : e g₀ ^ (((i : ℕ) * (a : ℕ) + (b : ℕ) * (j b : ℕ) : ℕ) : ℤ) = e g₀ ^ (((i : ℕ) * (b : ℕ) + (a : ℕ) * (j b : ℕ) : ℕ) : ℤ) := by
    rw [zpow_natCast, zpow_natCast, pow_add, pow_add]
    have : (e g₀ ^ ((i : ℕ) * (a : ℕ)) * χ h) * (e g₀ ^ ((b : ℕ) * (j b : ℕ)) * e h ^ (j b : ℕ)) =
      (e g₀ ^ ((i : ℕ) * (b : ℕ)) * χ h) * (e g₀ ^ ((a : ℕ) * (j b : ℕ)) * e h ^ (j b : ℕ)) := by rw [ea, eb]; ring
    have y1 := pow_ne_zero (j b : ℕ) y0
    apply mul_right_cancel₀ (mul_ne_zero w0 y1)
    linear_combination this
  have r := hinf ((((i : ℕ) * (a : ℕ) + (b : ℕ) * (j b : ℕ) : ℕ) : ℤ) - (((i : ℕ) * (b : ℕ) + (a : ℕ) * (j b : ℕ) : ℕ) : ℤ))
    (by rw [zpow_sub₀ x0, q, div_self (zpow_ne_zero _ x0)])
  have ne : ((a : ℕ) : ℤ) - (b : ℕ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast fun h => hab (Fin.ext h))
  have iJ : ((i : ℕ) : ℤ) = (j b : ℕ) := by
    have : (((i : ℕ) : ℤ) - (j b : ℕ)) * (((a : ℕ) : ℤ) - (b : ℕ)) = 0 := by push_cast at r; linarith
    rcases mul_eq_zero.1 this with h | h
    · omega
    · exact absurd h ne
  have iJ' : (i : ℕ) = (j b : ℕ) := by exact_mod_cast iJ
  rw [← iJ', mul_comm (a : ℕ)] at ea
  exact mul_left_cancel₀ (pow_ne_zero _ x0) ea

lemma two_roots {K : Type} [Field K] [IsAlgClosed K] (A : Matrix (Fin 2) (Fin 2) K) :
    ∃ a b, A.charpoly.roots = {a, b} ∧ A.det = a * b := by
  have c : Multiset.card A.charpoly.roots = 2 := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]; simp
  obtain ⟨a, b, h⟩ := Multiset.card_eq_two.1 c
  exact ⟨a, b, h, by rw [Matrix.det_eq_prod_roots_charpoly, h]; simp⟩

theorem det (hW : T.CharacterTypesAndWeights) (hF : T.UnramifiedAtLFiniteOrder) : T.WeightTwoCharIsCyclotomic := by
  intro l _ k c s fd hc hck hR hO hWt
  set χ : G → (Ql l)ˣ := fun g => Matrix.GeneralLinearGroup.det (s g) with hχd
  have cv : ∀ g, (χ g : Ql l) = (s g).val.det := fun g => rfl
  have hχ : IsHom (Gal k) χ := fun a ha b hb => by simp only [hχd, hR.hom a ha b hb, map_mul]
  have c1 : ContinuousOn (fun g => (χ g : Ql l)) (Gal k) := continuous_id.matrix_det.comp_continuousOn hR.cont
  have rp : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ) := ⟨r1_hom hχ, r1_cont c1, by
    obtain ⟨B, hB⟩ := hR.fin
    exact ⟨B, fun P hP hOf g hg => r1_one (by simp [hχd, hB P hP hOf g hg])⟩⟩
  have wt : IsPureOfWeight₅ 2 k (WeilDeligneTheory.r1 χ) := by
    obtain ⟨B, hB⟩ := hWt
    refine ⟨B, fun P hP hOf φ hφ z hz ι => ?_⟩
    obtain ⟨a, b, hab, hd⟩ := two_roots (s φ).val
    have h := hB P hP hOf φ hφ
    rw [eq_of_mem_roots_charpoly_character hz, cv, hd, map_mul, norm_mul, h a (by simp [hab]) ι, h b (by simp [hab]) ι]
    ring
  have s1 : χ 1 = 1 := by
    have := hR.hom 1 (one_mem _) 1 (one_mem _)
    have e : s 1 = 1 := by simpa using this
    simp [hχd, e]
  have three : ∀ P : Ideal Zb, ∃ i : ℕ, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal k,
      (χ g : Ql l) = eps l g ^ i := fun P => by
    by_cases h : P.IsMaximal ∧ (l : Zb) ∈ P
    · obtain ⟨g₀, h₀, hinf⟩ := ex_g fd h.1 h.2
      obtain ⟨i, hi⟩ := exists_eq_pow_fin_three_of_infinite_order (H := Ine P ⊓ Gal k) (χ := fun g => (χ g : Ql l)) (e := eps l)
        (fun a ha b hb => by simp [hχ a ha.2 b hb.2]) (fun a _ b _ => LocalLiftingRing.B.eps_mul a b) LocalLiftingRing.B.eps_one (by simp [s1])
        AutomorphicRepresentationsGL.eps_ne (fun g hg => by
          obtain ⟨a, b, hab, hd⟩ := two_roots (s g).val
          have ra := hO P h.1 h.2 g hg a (by simp [hab])
          have rb := hO P h.1 h.2 g hg b (by simp [hab])
          have : (χ g : Ql l) = a * b := by rw [cv, hd]
          rcases ra with rfl | rfl <;> rcases rb with rfl | rfl
          · exact ⟨0, by simpa using this⟩
          · exact ⟨1, by simpa using this⟩
          · exact ⟨1, by simpa using this⟩
          · exact ⟨2, by simpa [sq] using this⟩) h₀ hinf
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose m' hm using three
  have ty : HasInertiaType k χ (fun P => (m' P : ℤ)) := fun P hP hl g hg => by simp [hm P hP hl g hg]
  have m1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal k, (χ g : Ql l) = eps l g := fun P hP hl g hg => by
    have a : (m' (c • P) : ℤ) = m' P := (hF l k χ fd).2.2.1 hχ _ ty c hck P hP hl
    have b : (m' P : ℤ) + m' (c • P) = (2 : ℕ) := hW l k χ _ 2 fd rp ty wt c hc P hP hl
    have e : m' P = 1 := by omega
    rw [hm P hP hl g hg, e, pow_one]
  refine ⟨m1, ?_⟩
  set ψ : G → (Ql l)ˣ := fun g => χ g * (Units.mk0 (eps l g) (AutomorphicRepresentationsGL.eps_ne g))⁻¹ with hψd
  have ev : ∀ g, (ψ g : Ql l) = χ g / eps l g := fun g => by simp [hψd, div_eq_mul_inv]
  have hψ : IsHom (Gal k) ψ := fun a ha b hb => Units.ext (by
    rw [Units.val_mul (ψ a), ev (a * b), ev a, ev b, hχ a ha b hb, LocalLiftingRing.B.eps_mul, Units.val_mul, mul_div_mul_comm])
  have rp2 : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 ψ) := ⟨r1_hom hψ, r1_cont (by
    simp only [ev]
    exact c1.div LocalLiftingRing.B.eps_cont.continuousOn fun g _ => AutomorphicRepresentationsGL.eps_ne g), by
    obtain ⟨B, hB⟩ := hR.fin
    refine ⟨B ∪ {l}, fun P hP hOf g hg => r1_one (Units.ext ?_)⟩
    have e := hB P hP (fun p hp => hOf p (by simp [hp])) g hg
    have o3 : (l : Zb) ∉ P := hOf l (by simp) (Fact.out)
    rw [ev, cv, e, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP o3 hg.1]
    simp⟩
  have ty0 : HasInertiaType k ψ 0 := fun P hP hl g hg => by
    rw [ev, m1 P hP hl g hg, div_self (AutomorphicRepresentationsGL.eps_ne g)]
    simp
  obtain ⟨-, N, fN, hN⟩ := (hF l k ψ fd).1 rp2 ty0
  refine ⟨N, fN, fun g hg => ?_⟩
  have e := congrArg Units.val (hN g hg)
  rw [ev, Units.val_one, div_eq_one_iff_eq (AutomorphicRepresentationsGL.eps_ne g)] at e
  exact e

end AbelianSurfaceModularity.TraceFreeEndomorphismSquare
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Module
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.TraceFreeEndomorphismSquare
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld}

lemma no_z (hN : T.NoCharacterOverRealField) {S : Sys} {c : G} (hS : S.SystemConsequences) (hO : S.Ord l) (fd : FiniteDimensional ℚ k) (hc : IsComplexConjugation₄ c)
    (hck : c ∈ Gal k) {z : G → Ql l} (c1 : ContinuousOn z (Gal k)) (m : ∀ a ∈ Gal k, ∀ b ∈ Gal k, z (a * b) = z a * z b)
    (o : z 1 = 1) (hr : ∀ g ∈ Gal k, (up (S.ρ l) g).val.charpoly.IsRoot (z g)) : False := by
  have nz : ∀ g ∈ Gal k, z g ≠ 0 := fun g hg h => by
    have := m g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, o, h, zero_mul] at this
    exact one_ne_zero this
  let χ : G → (Ql l)ˣ := fun g => if h : z g = 0 then 1 else Units.mk0 (z g) h
  have v : ∀ g ∈ Gal k, (χ g : Ql l) = z g := fun g hg => by simp [χ, nz g hg]
  exact hN S l k c χ hS hO fd hc hck
    (fun a ha b hb => Units.ext (by rw [Units.val_mul, v _ (mul_mem ha hb), v a ha, v b hb, m a ha b hb]))
    (c1.congr fun g hg => v g hg) (fun g hg => by rw [v g hg]; exact hr g hg)

lemma sc {K : Type} [Field K] (z : K) (y : Fin 4 → K) : Matrix.scalar (Fin 4) z *ᵥ y = z • y := by
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

lemma root_of {K : Type} [Field K] {A : Matrix (Fin 4) (Fin 4) K} {z : K} {v : Fin 4 → K} (h0 : v ≠ 0)
    (h : A *ᵥ v = z • v) : A.charpoly.IsRoot z := by
  rw [IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, h0, ?_⟩
  rw [Matrix.sub_mulVec, h, sc, sub_self]

lemma finrank_stable_ne_one {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {A : G → Matrix (Fin 4) (Fin 4) K} {H : Subgroup G}
    (cA : ContinuousOn A H) (hm : ∀ a ∈ H, ∀ b ∈ H, A (a * b) = A a * A b) (h1 : A 1 = 1)
    (hno : ∀ z : G → K, ContinuousOn z H → (∀ a ∈ H, ∀ b ∈ H, z (a * b) = z a * z b) → z 1 = 1 →
      (∀ g ∈ H, (A g).charpoly.IsRoot (z g)) → False) {W : Submodule K (Fin 4 → K)}
    (hW : ∀ g ∈ H, ∀ v ∈ W, A g *ᵥ v ∈ W) : finrank K W ≠ 1 := fun h => by
  obtain ⟨⟨v, hv⟩, ne, hgen⟩ := finrank_eq_one_iff'.1 h
  have v0 : v ≠ 0 := fun e => ne (Subtype.ext e)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  have hi' : v i ≠ 0 := hi
  have e : ∀ g ∈ H, A g *ᵥ v = ((A g *ᵥ v) i / v i) • v := fun g hg => by
    obtain ⟨c, hc⟩ := hgen ⟨_, hW g hg v hv⟩
    have hc' : c • v = A g *ᵥ v := congrArg Subtype.val hc
    rw [← hc']
    simp [hi']
  refine hno (fun g => (A g *ᵥ v) i / v i) ?_ (fun a ha b hb => ?_) (by simp [h1, hi']) fun g hg => root_of v0 (e g hg)
  · have c0 : Continuous fun M : Matrix (Fin 4) (Fin 4) K => (M *ᵥ v) i :=
      (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
    exact (c0.comp_continuousOn cA).div_const _
  · show (A (a * b) *ᵥ v) i / v i = _
    rw [hm a ha b hb, ← Matrix.mulVec_mulVec, e b hb, Matrix.mulVec_smul, e a ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

lemma finrank_stable_ne_three {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {A : G → Matrix (Fin 4) (Fin 4) K} {H : Subgroup G}
    (cA : ContinuousOn A H) (hm : ∀ a ∈ H, ∀ b ∈ H, A (a * b) = A a * A b) (h1 : A 1 = 1)
    (hno : ∀ z : G → K, ContinuousOn z H → (∀ a ∈ H, ∀ b ∈ H, z (a * b) = z a * z b) → z 1 = 1 →
      (∀ g ∈ H, (A g).charpoly.IsRoot (z g)) → False) {W : Submodule K (Fin 4 → K)}
    (hW : ∀ g ∈ H, ∀ v ∈ W, A g *ᵥ v ∈ W) : finrank K W ≠ 3 := fun h => by
  have lt : W < ⊤ := lt_top_iff_ne_top.2 fun e => by
    rw [e, finrank_top] at h
    simp at h
  obtain ⟨φ, φ0, hφ⟩ := W.exists_le_ker_of_lt_top lt
  have kk : finrank K (LinearMap.ker φ) + 1 = 4 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero φ0
    simpa using this
  have eW : W = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hφ (by omega)
  obtain ⟨x₀, hx₀⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h'
    push Not at h'
    exact φ0 (LinearMap.ext h')
  obtain ⟨x, hx⟩ : ∃ x, φ x = 1 := ⟨(φ x₀)⁻¹ • x₀, by simp [hx₀]⟩
  have key : ∀ g ∈ H, ∀ w, φ (A g *ᵥ w) = φ (A g *ᵥ x) * φ w := fun g hg w => by
    have m : w - φ w • x ∈ W := by rw [eW, LinearMap.mem_ker]; simp [hx]
    have := hW g hg _ m
    rw [eW, LinearMap.mem_ker, Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub, map_smul, sub_eq_zero] at this
    rw [this, smul_eq_mul, mul_comm]
  refine hno (fun g => φ (A g *ᵥ x)) ?_ (fun a ha b hb => ?_) (by simp [h1, hx]) fun g hg => ?_
  · have c0 : Continuous fun M : Matrix (Fin 4) (Fin 4) K => φ (M *ᵥ x) :=
      (LinearMap.continuous_on_pi φ).comp (continuous_id.matrix_mulVec continuous_const)
    exact c0.comp_continuousOn cA
  · show φ (A (a * b) *ᵥ x) = _
    rw [hm a ha b hb, ← Matrix.mulVec_mulVec, key a ha]
  · rw [IsRoot, Matrix.eval_charpoly]
    by_contra d
    set M := Matrix.scalar (Fin 4) (φ (A g *ᵥ x)) - A g with hM
    have u : IsUnit M.det := isUnit_iff_ne_zero.2 d
    have e : M *ᵥ (M⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ u, Matrix.one_mulVec]
    have f : ∀ y, φ (M *ᵥ y) = 0 := fun y => by
      rw [hM, Matrix.sub_mulVec, map_sub, sc, map_smul, smul_eq_mul, key g hg y, sub_self]
    have f := f (M⁻¹ *ᵥ x)
    rw [e, hx] at f
    exact one_ne_zero f
end AbelianSurfaceModularity.TraceFreeEndomorphismSquare
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Module
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.TraceFreeEndomorphismSquare
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld}

lemma continuous_padicInt_toAlgClosure : Continuous (zq l) := by
  have : Continuous fun x : ℤ_[l] => algebraMap ℚ_[l] (Ql l) (x : ℚ_[l]) :=
    (Isometry.of_dist_eq fun a b => by
      simp only [dist_eq_norm, ← map_sub, ← PadicInt.coe_sub, norm_algebraMap']
      rfl).continuous
  exact this

lemma padicInt_toAlgClosure_injective : Function.Injective (zq l) :=
  (algebraMap ℚ_[l] (Ql l)).injective.comp Subtype.val_injective

def EndomorphismMatrixRingHom (S : Sys) (l : ℕ) [Fact l.Prime] : S.E →+* SquareMatrix₄ 4 (Ql l) := (RingHom.mapMatrix (zq l)).comp (S.τ l)

lemma endomorphismMatrixRingHom_injective {S : Sys} (hS : S.SystemConsequences) : Function.Injective (EndomorphismMatrixRingHom S l) :=
  (Matrix.map_injective padicInt_toAlgClosure_injective).comp (hS.inj l)

lemma up_val (ρ : Rep 4 ℤ_[l]) (g : G) : (up ρ g).val = (ρ g).val.map (zq l) := rfl

lemma trc {R : Type} [CommRing R] [Nontrivial R] {M : Matrix (Fin 4) (Fin 4) R} {f : ℤ[X]}
    (h : M.charpoly = f.map (Int.castRingHom R)) : M.trace = ((-f.coeff 3 : ℤ) : R) := by
  rw [Matrix.trace_eq_neg_charpoly_coeff, h]
  simp

lemma trace_endomorphismMatrixRingHom (S : Sys) (x : S.E) : (EndomorphismMatrixRingHom S l x).trace = zq l (S.τ l x).trace := by
  simp [EndomorphismMatrixRingHom, Matrix.trace, map_sum]

lemma rat_int {z : Ql l} (hi : IsIntegral ℤ z) {q : ℚ} (h : z = algebraMap ℚ (Ql l) q) : ∃ m : ℤ, z = m := by
  have hq : IsIntegral ℤ q := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ (Ql l)).injective).1 (h ▸ hi)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨m, by rw [h, ← hm]; simp⟩

lemma int_mat (m : ℤ) : (m : Ql l) • (1 : SquareMatrix₄ 4 (Ql l)) = (m : SquareMatrix₄ 4 (Ql l)) := by
  rw [Int.cast_smul_eq_zsmul, zsmul_one]

lemma tr_int {R : Type} [CommRing R] (m : ℤ) : ((m : SquareMatrix₄ 4 R)).trace = 4 * m := by
  rw [← zsmul_one, Matrix.trace_smul, Matrix.trace_one]
  simp [mul_comm]

lemma core (hN : T.NoCharacterOverRealField) {S : Sys} {c : G} {u : S.E} (hS : S.SystemConsequences) (hO : S.Ord l) (fd : FiniteDimensional ℚ k) (hc : IsComplexConjugation₄ c)
    (hck : c ∈ Gal k) (hu : ∀ g ∈ Gal k, S.a g u = u) : ∃ a b : Ql l, (EndomorphismMatrixRingHom S l u).charpoly.IsRoot a ∧
      (EndomorphismMatrixRingHom S l u).charpoly.IsRoot b ∧ EndomorphismMatrixRingHom S l u * EndomorphismMatrixRingHom S l u = (a + b) • EndomorphismMatrixRingHom S l u - (a * b) • 1 ∧
      (a = b ∨ (EndomorphismMatrixRingHom S l u).trace = 2 * (a + b)) := by
  set T := EndomorphismMatrixRingHom S l u with hT
  set A : G → SquareMatrix₄ 4 (Ql l) := fun g => (up (S.ρ l) g).val with hA
  have cA : ContinuousOn A (Gal k) := ((hS.cts l).matrix_map continuous_padicInt_toAlgClosure).continuousOn
  have hm : ∀ a ∈ Gal k, ∀ b ∈ Gal k, A (a * b) = A a * A b := fun a _ b _ => by
    simp only [hA, up_val, hS.hom l a trivial b trivial]
    exact Matrix.map_mul
  have r1 : S.ρ l 1 = 1 := by
    have := hS.hom l 1 trivial 1 trivial
    simpa using this
  have h1 : A 1 = 1 := by simp [hA, up_val, r1]
  have hno : ∀ z : G → Ql l, ContinuousOn z (Gal k) → (∀ a ∈ Gal k, ∀ b ∈ Gal k, z (a * b) = z a * z b) → z 1 = 1 →
      (∀ g ∈ Gal k, (A g).charpoly.IsRoot (z g)) → False := fun z a b c' d => no_z hN hS hO fd hc hck a b c' d
  have cm : ∀ g ∈ Gal k, A g * T = T * A g := fun g hg => by
    have := hS.eqv l g u
    rw [hu g hg] at this
    have e := congrArg (RingHom.mapMatrix (zq l)) this
    simp only [map_mul] at e
    exact e.symm
  obtain ⟨a, b, ha, hb, qd, tr⟩ := quad (K := Ql l) (V := Fin 4 → Ql l) (by simp)
    {M | ∃ g ∈ Gal k, M = Matrix.toLin' (A g)} (Matrix.toLin' T)
    (fun M ⟨g, hg, e⟩ v => by
      simp only [e, Matrix.toLin'_apply, Matrix.mulVec_mulVec, cm g hg])
    (fun W hW => by
      have h' : ∀ g ∈ Gal k, ∀ v ∈ W, A g *ᵥ v ∈ W := fun g hg v hv => by
        simpa using hW _ ⟨g, hg, rfl⟩ v hv
      exact ⟨finrank_stable_ne_one cA hm h1 hno h', finrank_stable_ne_three cA hm h1 hno h'⟩)
  have rt : ∀ z : Ql l, Module.End.HasEigenvalue (Matrix.toLin' T) z → T.charpoly.IsRoot z := fun z h => by
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact root_of hv.2 (by simpa using hv.apply_eq_smul)
  refine ⟨a, b, rt a ha, rt b hb, ?_, by simpa using tr⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  have := qd v
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec] at this
  simpa [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec] using this
end AbelianSurfaceModularity.TraceFreeEndomorphismSquare
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Module
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open TraceFreeEndomorphismSquare (core trc trace_endomorphismMatrixRingHom rat_int int_mat tr_int EndomorphismMatrixRingHom endomorphismMatrixRingHom_injective)
set_option linter.unusedSectionVars false

theorem traceFreePartSquare_of_pieces (hN : T.NoCharacterOverRealField) (hP : T.EndomorphismActionPieces) (hs : T.OrdinaryDistinguishedPrimes) : T.TraceFreePartSquare := by
  intro S c u hS ⟨cc, acu, hnil⟩
  obtain ⟨cN, hcN⟩ := hs S ⊥ ∅ hS inferInstance
  obtain ⟨l, lp, -, -, -, hO, -⟩ := hcN 0
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨⟨hfe, -, -, hk⟩, -⟩ := hP S hS
  obtain ⟨k, fd, hk⟩ := hk u
  obtain ⟨a, b, ra, rb, qd, tr⟩ := core (k := k) hN hS hO fd cc ((hk c).2 acu) fun g hg => (hk g).1 hg
  set T := EndomorphismMatrixRingHom S l u with hT
  obtain ⟨f, hf⟩ := hS.chp u
  obtain ⟨f2, hf2⟩ := hS.chp (u * u)
  obtain ⟨t1, ht1⟩ : ∃ t : ℤ, ∀ (l : ℕ) [Fact l.Prime], (S.τ l u).trace = t := ⟨_, fun l _ => trc (hf l)⟩
  obtain ⟨t2, ht2⟩ : ∃ t : ℤ, ∀ (l : ℕ) [Fact l.Prime], (S.τ l (u * u)).trace = t := ⟨_, fun l _ => trc (hf2 l)⟩
  have T1 : T.trace = t1 := by rw [hT, trace_endomorphismMatrixRingHom, ht1, map_intCast]
  have T2 : (T * T).trace = t2 := by rw [hT, ← map_mul, trace_endomorphismMatrixRingHom, ht2, map_intCast]
  have hch : T.charpoly = f.map (Int.castRingHom (Ql l)) := by
    show ((S.τ l u).map (zq l)).charpoly = _
    rw [Matrix.charpoly_map, hf l, Polynomial.map_map]
    congr 1
  have fm : f.Monic := monic_of_injective (f := Int.castRingHom (Ql l)) Int.cast_injective (hch ▸ T.charpoly_monic)
  have integ : ∀ z, T.charpoly.IsRoot z → IsIntegral ℤ z := fun z h => ⟨f, fm, by
    rw [IsRoot, hch, eval_map] at h
    exact h⟩
  have mcast : ∀ m : ℤ, EndomorphismMatrixRingHom S l (m : S.E) = (m : SquareMatrix₄ 4 (Ql l)) := fun m => map_intCast _ m
  by_cases ab : a = b
  · subst ab
    have nil : (T - a • 1) * (T - a • 1) = 0 := by
      rw [sub_mul, mul_sub, mul_sub, qd]
      simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      module
    have tz : (T - a • 1).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by rw [sq]; exact nil⟩).eq_zero
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, T1] at tz
    have a4 : a = algebraMap ℚ (Ql l) ((t1 : ℚ) / 4) := by
      simp only [map_div₀, map_intCast, map_ofNat]
      simp at tz
      linear_combination (-1 / 4 : Ql l) * tz
    obtain ⟨m, hm⟩ := rat_int (integ a ra) a4
    refine absurd ⟨2, endomorphismMatrixRingHom_injective (l := l) hS ?_⟩ (hnil m)
    rw [map_pow, map_sub, mcast, ← hT, map_zero, sq, ← int_mat (l := l) m, ← hm]
    exact nil
  · have tr := tr.resolve_left ab
    rw [T1] at tr
    have s2 : a + b = algebraMap ℚ (Ql l) ((t1 : ℚ) / 2) := by
      simp only [map_div₀, map_intCast, map_ofNat]
      linear_combination (-1 / 2 : Ql l) * tr
    obtain ⟨m, hm⟩ := rat_int ((integ a ra).add (integ b rb)) s2
    have e := congrArg Matrix.trace qd
    rw [T2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, T1] at e
    simp at e
    have p4 : a * b = algebraMap ℚ (Ql l) (((m : ℚ) * t1 - t2) / 4) := by
      simp only [map_div₀, map_sub, map_mul, map_intCast, map_ofNat]
      rw [← hm]
      linear_combination (1 / 4 : Ql l) * e
    obtain ⟨n, hn⟩ := rat_int ((integ a ra).mul (integ b rb)) p4
    have qd' : T * T = (m : SquareMatrix₄ 4 (Ql l)) * T - (n : SquareMatrix₄ 4 (Ql l)) := by
      rw [qd, hm, hn, ← int_mat (l := l) m, ← int_mat (l := l) n, smul_mul_assoc, one_mul]
    have cm : T * (m : SquareMatrix₄ 4 (Ql l)) = (m : SquareMatrix₄ 4 (Ql l)) * T := (Int.cast_commute m T).symm.eq
    have htm : t1 = 2 * m := by
      have : (t1 : Ql l) = ((2 * m : ℤ) : Ql l) := by
        push_cast
        rw [← hm]
        exact tr
      exact_mod_cast this
    refine ⟨u + u - (m : S.E), m ^ 2 - 4 * n, ⟨fun e0 => ?_, endomorphismMatrixRingHom_injective (l := l) hS ?_, fun l' _ => ?_⟩, ?_⟩
    · have : ((m ^ 2 - 4 * n : ℤ) : Ql l) = 0 := by rw [e0]; simp
      push_cast at this
      rw [← hm, ← hn] at this
      exact ab (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linear_combination this : (a - b) ^ 2 = 0)))
    · rw [map_mul, map_sub, map_add, mcast, ← hT, map_intCast]
      have : (T + T - (m : SquareMatrix₄ 4 (Ql l))) * (T + T - (m : SquareMatrix₄ 4 (Ql l))) = (T * T + T * T + T * T + T * T) -
          ((m : SquareMatrix₄ 4 (Ql l)) * T + (m : SquareMatrix₄ 4 (Ql l)) * T + (m : SquareMatrix₄ 4 (Ql l)) * T + (m : SquareMatrix₄ 4 (Ql l)) * T) +
          (m : SquareMatrix₄ 4 (Ql l)) * (m : SquareMatrix₄ 4 (Ql l)) := by
        simp only [add_mul, mul_add, sub_mul, mul_sub, cm]
        abel
      rw [this, qd']
      push_cast
      noncomm_ring
    · rw [map_sub, map_add, map_intCast, Matrix.trace_sub, Matrix.trace_add, ht1, tr_int, htm]
      push_cast
      ring
    · obtain ⟨e', he⟩ := hfe c
      rw [he, map_sub, map_add, map_intCast, ← he, acu]

theorem noCharacterOverRealField_of (hW : T.CharacterTypesAndWeights) (hF : T.UnramifiedAtLFiniteOrder) (hd : T.ORD) : T.NoCharacterOverRealField := TraceFreeEndomorphismSquare.noCharacterOverRealField_of hW hF hd
theorem det (hW : T.CharacterTypesAndWeights) (hF : T.UnramifiedAtLFiniteOrder) : T.WeightTwoCharIsCyclotomic := TraceFreeEndomorphismSquare.det hW hF
end AbelianSurfaceModularity
end
end
