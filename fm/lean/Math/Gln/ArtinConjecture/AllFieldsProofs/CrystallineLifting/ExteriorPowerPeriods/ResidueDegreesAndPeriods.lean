import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExteriorPowerPeriods.DiagonalFrobenius
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExteriorPowerPeriods.UnramifiedQuadraticExtension
noncomputable section
open scoped TensorProduct Matrix IntermediateField Classical
open PadicHodge
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
attribute [-simp] Algebra.TensorProduct.algebraMap_apply
namespace ArtinAllFieldsProofs.CrystallinePeriodCharacters
variable {p : ℕ} [Fact p.Prime]

theorem one_lt_p2 : 1 < p ^ 2 - 1 := by
  have := (Fact.out : p.Prime).two_le
  have : 4 ≤ p ^ 2 := by nlinarith
  omega

theorem K0_le {d : ℕ} {r : PadicAlgCl p} (hp : p ≠ 2) (hd : ¬ IsSquare (-(d : ZMod p))) (hr : r ^ 2 = -(d : PadicAlgCl p)) :
    ArtinAllFieldsProofs.CrystallinePath.K0 p ≤ ℚ_[p]⟮r⟯ := by
  refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
  exact root_mem hp d hd r hr x hx

theorem finDim_K0 : FiniteDimensional ℚ_[p] (ArtinAllFieldsProofs.CrystallinePath.K0 p) := by
  have : Finite {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1} := by
    refine Set.Finite.to_subtype ?_
    refine Set.Finite.subset (Polynomial.nthRoots (p ^ 2 - 1) (1 : PadicAlgCl p)).toFinset.finite_toSet fun x hx => ?_
    simpa [Polynomial.mem_nthRoots (show 0 < p ^ 2 - 1 by have := one_lt_p2 (p := p); omega)] using hx
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem H0_open : IsOpen (ArtinAllFieldsProofs.CrystallinePath.H0 p : Set (Γ p)) := by
  have := finDim_K0 (p := p)
  exact IntermediateField.fixingSubgroup_isOpen _

theorem residueDegreeDvd_top_one : EichlerShimuraIwahori.ResidueFieldDegreeDivides (⊤ : Subgroup (Γ p)) 1 := by
  refine ⟨one_pos, fun x hx h1 => ?_⟩
  have hm : x ∈ (⊥ : IntermediateField ℚ_[p] (Qp p)) := by
    rw [InfiniteGalois.mem_bot_iff_fixed]
    exact fun g => hx g trivial
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hm
  rw [pow_one, ← map_pow, ← map_sub, norm_algebraMap']
  rw [norm_algebraMap'] at h1
  set z : ℤ_[p] := ⟨a, h1⟩ with hz
  change ‖((z ^ p - z : ℤ_[p]) : ℚ_[p])‖ < 1
  rw [← PadicInt.norm_def, PadicInt.norm_lt_one_iff_dvd]
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
    map_pow, ZMod.pow_card, sub_self]

theorem pow_close {a b : Qp p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b by ring]
    refine (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans_lt h
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ih

theorem exists_g0 : ∃ g ∈ ArtinAllFieldsProofs.CrystallinePath.H0 p, Deg g 0 2 := by
  have hT : IsOpen ((⊤ : Subgroup (Γ p)) : Set (Γ p)) := isOpen_univ
  obtain ⟨f, hf⟩ := SemistableCompatibility.ResidueDegreeFrobenius.exists_residueDegree hT
  have hf1 : f = 1 := Nat.dvd_one.1 (hf.2 1 residueDegreeDvd_top_one)
  subst hf1
  obtain ⟨s, -, hs⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hT hf
  have h2 : Deg (s * s) 0 2 := by
    intro x hx
    have hn : ∀ y : Qp p, ‖s y‖ = ‖y‖ := norm_gal s
    have a1 : ‖s x‖ ≤ 1 := by rwa [hn]
    have a2 := hs x hx
    have a3 := hs (s x) a1
    simp only [pow_zero, pow_one] at a2 a3 ⊢
    have a4 := pow_close (by rw [norm_pow, hn]; exact pow_le_one₀ (norm_nonneg _) a1) a1 a3 p
    have e : (s * s) x ^ p ^ 2 - x = ((s (s x) ^ p) ^ p - s x ^ p) + (s x ^ p - x) := by
      rw [AlgEquiv.mul_apply, pow_two, pow_mul]; ring
    rw [e]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt a4 a2)
  refine ⟨s * s, ?_, h2⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    have hp1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt
    have e : ∀ y : Qp p, y ^ (p ^ 2 - 1) = 1 → y ^ p ^ 2 = y := fun y hy => by
      rw [show p ^ 2 = p ^ 2 - 1 + 1 by omega, pow_succ, hy, one_mul]
    have hx' : x ^ (p ^ 2 - 1) = 1 := hx
    have hy : ((s * s) x) ^ (p ^ 2 - 1) = 1 := by rw [← map_pow, hx', map_one]
    by_contra ne
    refine NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far hp1 (SemistableCompatibility.FrobeniusElementResidueDegree.norm_q two_pos) (e _ hy) (e _ hx') ne ?_
    have hn : ‖x‖ ≤ 1 := by
      refine le_of_eq (pow_eq_one_iff_of_nonneg (norm_nonneg x) (show p ^ 2 - 1 ≠ 0 by omega) |>.1 ?_)
      rw [← norm_pow, hx', norm_one]
    have := h2 x hn
    rwa [pow_zero, pow_one, e _ hy] at this
  | algebraMap a => exact AlgEquiv.commutes _ a
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem resDeg_spec (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (hK : ArtinAllFieldsProofs.CrystallinePath.K0 p ≤ K) :
    EichlerShimuraIwahori.ResidueFieldDegreeDivides K.fixingSubgroup (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg K) ∧ 2 ∣ ArtinAllFields.EF.EveryFieldAutomorphy.resDeg K := by
  have hH : IsOpen (K.fixingSubgroup : Set (Γ p)) := IntermediateField.fixingSubgroup_isOpen K
  obtain ⟨f0, hf0⟩ := SemistableCompatibility.ResidueDegreeFrobenius.exists_residueDegree hH
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf0
  have hne : {f | 0 < f ∧ ∃ s ∈ K.fixingSubgroup, ArtinSoluble.L.HasDeg s f}.Nonempty :=
    ⟨f0, hf0.1.1, g, hg, fun x hx => by simpa using hd x hx⟩
  obtain ⟨hpos, s, hs, hsd⟩ := Nat.sInf_mem hne
  refine ⟨SemistableCompatibility.DegreeUniquenessResidue.residueDegree_of_mem_of_deg hs hpos fun x hx => by simpa [ArtinAllFields.EF.EveryFieldAutomorphy.resDeg] using hsd x hx, ?_⟩
  change 2 ∣ sInf _
  set f := sInf {f | 0 < f ∧ ∃ s ∈ K.fixingSubgroup, ArtinSoluble.L.HasDeg s f} with hfdef
  by_contra hodd
  have hp1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt
  have : NeZero (p ^ 2 - 1) := ⟨by omega⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ 2 - 1)
  have hx1 := hx.pow_eq_one
  have e : ∀ y : Qp p, y ^ (p ^ 2 - 1) = 1 → y ^ p ^ 2 = y := fun y hy => by
    rw [show p ^ 2 = p ^ 2 - 1 + 1 by omega, pow_succ, hy, one_mul]
  have hsx : s x = x := (IntermediateField.mem_fixingSubgroup_iff K s).1 hs x
    (hK (IntermediateField.subset_adjoin _ _ hx1))
  have hn : ‖x‖ ≤ 1 := by
    refine le_of_eq (pow_eq_one_iff_of_nonneg (norm_nonneg x) (show p ^ 2 - 1 ≠ 0 by omega) |>.1 ?_)
    rw [← norm_pow, hx1, norm_one]
  have h1 := hsd x hn
  rw [hsx] at h1
  obtain ⟨k, hk⟩ : ∃ k, f = 2 * k + 1 := ⟨f / 2, by omega⟩
  have hit : ∀ k, x ^ (p ^ 2) ^ k = x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, e x hx1]
  rw [hk, pow_succ, pow_mul, pow_mul, hit k] at h1
  have h2 : x ^ p = x := by
    by_contra ne
    refine NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far hp1 (SemistableCompatibility.FrobeniusElementResidueDegree.norm_q two_pos) ?_ (e x hx1) ne h1
    rw [← pow_mul, mul_comm, pow_mul, e x hx1]
  have h3 : x ^ (p - 1) = 1 := by
    have x0 : x ≠ 0 := hx.ne_zero (by omega)
    apply mul_right_cancel₀ x0
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, h2, one_mul]
  have h4 := hx.dvd_of_pow_eq_one _ h3
  have := (Fact.out : p.Prime).two_le
  have : p < p ^ 2 := by nlinarith
  exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)

theorem hasCrystallineCharacterPeriod_cyclotomic {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f : ℕ) :
    HasCrystallineCharacterPeriod H f (fun g => ((DworkFamily.St.localCyclotomicCharacter g : (Qp p)ˣ) : Qp p)) ((p : Qp p) ^ f)⁻¹ := by
  obtain ⟨G, ha, ht, hg, hf, -, -⟩ := exists_injective_equivariant_comparisonMap E
  refine ⟨ht.unit⁻¹, fun h _ => (cyclotomic_period_inv_spec E ha ht hg hf f).1 h, ?_⟩
  have h1 := (cyclotomic_period_inv_spec E ha ht hg hf f).2
  have hu : aQ ((p : Qp p) ^ f) = (p : EichlerShimuraIwahori.BQ p) ^ f := by rw [map_pow, map_natCast]
  have hp0 : ((p : Qp p) ^ f) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  conv_rhs => rw [← h1, ← hu, mul_comm (TensorFrobenius₂^[f] _), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul]

theorem hasCrystallineCharacterPeriod_of_unramified {u : Γ p → (Qp p)ˣ} {z : Qp p} (hu : ArtinAllFieldsProofs.CrystallinePath.IsUnr u z) :
    HasCrystallineCharacterPeriod (ArtinAllFieldsProofs.CrystallinePath.H0 p) 2 (fun g => (u g : Qp p)) z := by
  obtain ⟨g, hg, hd⟩ := exists_g0 (p := p)
  have h := (EichlerShimuraIwahori.laws_holds p).unr 1 (ArtinAllFieldsProofs.CrystallinePath.H0 p) (dgL fun _ : Fin 1 => u) 2 g
    (SemistableCompatibility.DegreeUniquenessResidue.residueDegree_of_mem_of_deg hg two_pos hd) hu.rep (fun a ha ha' => by
      refine Units.ext ?_
      ext i j
      fin_cases i; fin_cases j
      simp [dgL, hu.inert a ha ha']) hg hd
  have e : ((dgL fun _ : Fin 1 => u) g).val = Matrix.scalar (Fin 1) z := by
    ext i j
    fin_cases i; fin_cases j
    simp [dgL, hu.frob g hg hd]
  rw [e] at h
  exact (HasCrystallineCharacterPeriod.hasCrystallineCharacterPeriod_of_frobeniusMatrix h).congr (fun a _ => by simp [dgL]) rfl

theorem hasCrystallineCharacterPeriod_of_isChi {χ : Γ p → (Qp p)ˣ} (h : ArtinAllFieldsProofs.CrystallinePath.IsChi χ) :
    HasCrystallineCharacterPeriod (ArtinAllFieldsProofs.CrystallinePath.H0 p) 2 (fun g => (χ g : Qp p)) (p : Qp p)⁻¹ :=
  (HasCrystallineCharacterPeriod.hasCrystallineCharacterPeriod_of_frobeniusMatrix h.root).congr (fun a _ => by simp [dgL]) rfl

theorem norm_char {H : Subgroup (Γ p)} {u : Γ p → (Qp p)ˣ} (hu : IsRepL H (dgL fun _ : Fin 1 => u)) {g : Γ p}
    (hg : g ∈ H) : ‖(u g : Qp p)‖ = 1 := by
  have e : ∀ a, ((dgL fun _ : Fin 1 => u) a).val 0 0 = (u a : Qp p) := fun a => by simp [dgL]
  have hm : ∀ a ∈ H, ∀ b ∈ H, (u (a * b) : Qp p) = u a * u b := fun a ha b hb => by
    have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (hu.2.1 a ha b hb)
    simpa [Matrix.mul_apply, e] using this
  have hc : ContinuousOn (fun a => ‖(u a : Qp p)‖) (H : Set (Γ p)) := by
    have := ((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))).comp_continuousOn hu.2.2
    simp only [Function.comp_def, e] at this
    exact continuous_norm.comp_continuousOn this
  have hcpt : IsCompact (H : Set (Γ p)) := (Subgroup.isClosed_of_isOpen H hu.1).isCompact
  obtain ⟨B, hB⟩ := (hcpt.image_of_continuousOn hc).bddAbove
  have h1 : (u 1 : Qp p) = 1 := by
    have := hm 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact (mul_eq_left₀ (u 1).ne_zero).1 this.symm
  have le : ∀ a ∈ H, ‖(u a : Qp p)‖ ≤ 1 := by
    intro a ha
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    have hp : ∀ n, (u (a ^ n) : Qp p) = (u a : Qp p) ^ n := fun n => by
      induction n with
      | zero => simpa using h1
      | succ n ih => rw [pow_succ, hm _ (H.pow_mem ha n) _ ha, ih, pow_succ]
    have := hB ⟨a ^ n, H.pow_mem ha n, rfl⟩
    simp only [hp, norm_pow] at this
    linarith
  have h2 := hm g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, h1] at h2
  have h3 := congrArg norm h2
  rw [norm_mul, norm_one] at h3
  nlinarith [le g hg, le g⁻¹ (H.inv_mem hg), norm_nonneg (u g : Qp p), norm_nonneg (u g⁻¹ : Qp p)]

theorem norm_eps (g : Γ p) : ‖((DworkFamily.St.localCyclotomicCharacter g : (Qp p)ˣ) : Qp p)‖ = 1 := by
  change ‖algebraMap ℤ_[p] (Qp p) (PadicHodge.chi g : ℤ_[p])‖ = 1
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), norm_algebraMap']
  exact PadicInt.norm_units (cyclotomicCharacter (Qp p) p g.toRingEquiv)

theorem sep_roots {n : ℕ} (m : ℕ) (hm : 0 < m) (e : Fin n → ℤ) (S T : Finset (Fin n))
    (h : ∏ j ∈ S, (p : Qp p) ^ e j * ((1 + p : Qp p) ^ 2 ^ (j.val + 1)) ^ m =
      ∏ j ∈ T, (p : Qp p) ^ e j * ((1 + p : Qp p) ^ 2 ^ (j.val + 1)) ^ m) : S = T := by
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1p : ‖(1 + p : Qp p)‖ = 1 := by
    have : ‖(1 + p : ℚ_[p])‖ = 1 := by
      rw [show (1 + p : ℚ_[p]) = ((1 + p : ℕ) : ℚ_[p]) by push_cast; rfl, Padic.norm_natCast_eq_one_iff]
      rw [Nat.coprime_add_self_right]; exact Nat.coprime_one_right p
    rw [← this, ← norm_algebraMap' (Qp p) (1 + p : ℚ_[p])]; simp
  have eq : ∀ U : Finset (Fin n), ∏ j ∈ U, (p : Qp p) ^ e j * ((1 + p : Qp p) ^ 2 ^ (j.val + 1)) ^ m =
      (p : Qp p) ^ (∑ j ∈ U, e j) * (1 + p : Qp p) ^ ((∑ j ∈ U, 2 ^ (j.val + 1)) * m) := fun U => by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    congr 1
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hp0]
  rw [eq, eq] at h
  have hn := congrArg norm h
  simp only [norm_mul, norm_zpow, norm_pow, h1p, one_pow, mul_one] at hn
  have hp1 : ‖(p : Qp p)‖ < 1 := DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p)
  have he := (zpow_right_strictAnti₀ (norm_pos_iff.2 hp0) hp1).injective hn
  rw [he] at h
  have h' := mul_left_cancel₀ (zpow_ne_zero _ hp0) h
  have h'' : (1 + p) ^ ((∑ j ∈ S, 2 ^ (j.val + 1)) * m) = (1 + p) ^ ((∑ j ∈ T, 2 ^ (j.val + 1)) * m) := by
    have : ((((1 + p) ^ ((∑ j ∈ S, 2 ^ (j.val + 1)) * m) : ℕ)) : Qp p) =
        (((1 + p) ^ ((∑ j ∈ T, 2 ^ (j.val + 1)) * m) : ℕ) : Qp p) := by push_cast; exact h'
    exact_mod_cast this
  have h3 := Nat.eq_of_mul_eq_mul_right hm (Nat.pow_right_injective (by have := (Fact.out : p.Prime).two_le; omega) h'')
  have r : ∀ U : Finset (Fin n), ∑ j ∈ U, 2 ^ (j.val + 1) = 2 * ∑ k ∈ U.map Fin.valEmbedding, 2 ^ k := fun U => by
    rw [Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; rfl
  rw [r, r] at h3
  exact Finset.map_injective _ (Finset.geomSum_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left two_pos h3))

theorem diag_ex {n : ℕ} (A : Matrix (Fin n) (Fin n) (Qp p)) (α : Fin n → Qp p) (hα : Function.Injective α)
    (h : A.charpoly = ∏ a, (Polynomial.X - Polynomial.C (α a))) :
    ∃ Y : GL (Fin n) (Qp p), A * Y.val = Y.val * Matrix.diagonal α := by
  have hv : ∀ a, ∃ v : Fin n → Qp p, v ≠ 0 ∧ (Matrix.scalar (Fin n) (α a) - A) *ᵥ v = 0 := fun a => by
    refine Matrix.exists_mulVec_eq_zero_iff.2 ?_
    rw [← Matrix.eval_charpoly, h, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
  choose v v0 hv using hv
  have hev : ∀ a, A *ᵥ v a = α a • v a := fun a => by
    have := hv a
    rw [Matrix.sub_mulVec, sub_eq_zero] at this
    rw [← this]
    funext k
    simp [Matrix.mulVec_diagonal]
  have li := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) α hα v fun a =>
    ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hev]), v0 a⟩
  let Y : Matrix (Fin n) (Fin n) (Qp p) := Matrix.of fun k a => v a k
  have hY : IsUnit Y := Matrix.linearIndependent_cols_iff_isUnit.1 li
  refine ⟨hY.unit, ?_⟩
  ext k a
  rw [IsUnit.unit_spec, Matrix.mul_diagonal]
  have := congrFun (hev a) k
  simpa [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this

theorem exists_diagonal_frobenius_of_frobeniusMatrix {n f : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (hA : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) {α : Fin n → Qp p} (hα : Function.Injective α)
    (h : A.charpoly = ∏ a, (Polynomial.X - Polynomial.C (α a))) :
    ∃ P : GL (Fin n) (EichlerShimuraIwahori.BQ p), (∀ h ∈ H, (ρ h).val.map aQ * P.val.map (TensorGaloisAction₂ h) = P.val) ∧
      P.val.map TensorFrobenius₂^[f] = P.val * Matrix.diagonal (fun a => aQ (α a)) := by
  obtain ⟨W, hW, hφ⟩ := hA
  obtain ⟨Y, hY⟩ := diag_ex A α hα h
  let Y' : GL (Fin n) (EichlerShimuraIwahori.BQ p) := Matrix.GeneralLinearGroup.map aQ Y
  have fixY : ∀ F : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p, Y'.val.map F = Y'.val := fun F => by
    ext a b; exact F.commutes _
  refine ⟨W * Y', fun g hg => ?_, ?_⟩
  · rw [Units.val_mul, Matrix.map_mul, fixY, ← mul_assoc]
    congr 1
    exact hW g hg
  · have e1 : (W.val * Y'.val).map TensorFrobenius₂^[f] = W.val.map TensorFrobenius₂^[f] * Y'.val.map TensorFrobenius₂^[f] := by
      rw [← AlgHom.coe_pow, Matrix.map_mul]
    have e2 : Y'.val.map TensorFrobenius₂^[f] = Y'.val := by ext a b; exact frobenius_iterate_algebraMap₃ f _
    rw [Units.val_mul, e1, e2]
    refine (congrArg (· * Y'.val) hφ).trans ?_
    rw [mul_assoc, mul_assoc]
    congr 1
    change A.map aQ * Y.val.map aQ = Y.val.map aQ * _
    rw [← Matrix.map_mul, hY, Matrix.map_mul, Matrix.diagonal_map (map_zero _)]

theorem gl_ex {n : ℕ} (E : PadicCoeffField p) (X : Matrix (Fin n) (Fin n) (Qp p)) (hE : ∀ a b, X a b ∈ E)
    (h1 : ∀ a b, ‖(X - 1) a b‖ ≤ ‖(p : Qp p)‖) : ∃ Y : GL (Fin n) (OE E), Y.val.map Subtype.val = X := by
  have hp1 : ‖(p : Qp p)‖ < 1 := DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p)
  have hb : ∀ a b, ‖X a b‖ ≤ 1 := fun a b => by
    have e : X a b = (X - 1) a b + (1 : Matrix (Fin n) (Fin n) (Qp p)) a b := by simp
    rw [e]
    refine (PadicAlgCl.isNonarchimedean p _ _).trans (max_le ((h1 a b).trans hp1.le) ?_)
    rw [Matrix.one_apply]; split <;> simp
  let Y : Matrix (Fin n) (Fin n) (OE E) := fun a b => ⟨X a b, hE a b, hb a b⟩
  have hY : Y.map (OE E).val = X := rfl
  let I : Ideal (O1 p) := M1 p
  let X' : Matrix (Fin n) (Fin n) (O1 p) := fun a b => ⟨X a b, hb a b⟩
  have hX' : X'.map (Ideal.Quotient.mk I) = 1 := by
    have e : X'.map (Ideal.Quotient.mk I) = (1 : Matrix (Fin n) (Fin n) (O1 p)).map (Ideal.Quotient.mk I) := by
      ext a b
      rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      change ‖((X' a b - (1 : Matrix (Fin n) (Fin n) (O1 p)) a b : O1 p) : Qp p)‖ < 1
      refine lt_of_le_of_lt (le_of_eq_of_le ?_ (h1 a b)) hp1
      congr 1
      simp only [AddSubgroupClass.coe_sub, Matrix.sub_apply, Matrix.one_apply]
      split <;> rfl
    rw [e, Matrix.map_one _ (map_zero _) (map_one _)]
  have hd : ‖((X'.det : O1 p) : Qp p)‖ = 1 := by
    have h2 : Ideal.Quotient.mk I X'.det = 1 := by
      rw [RingHom.map_det]; exact (congrArg Matrix.det hX').trans Matrix.det_one
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h2
    refine le_antisymm X'.det.2 ?_
    by_contra hlt
    push Not at hlt
    have h3 := I.sub_mem (show X'.det ∈ I from hlt) h2
    rw [sub_sub_cancel] at h3
    exact absurd (show ‖((1 : O1 p) : Qp p)‖ < 1 from h3) (by simp)
  have e : ((Y.det : OE E) : Qp p) = ((X'.det : O1 p) : Qp p) :=
    ((OE E).val.toRingHom.map_det Y).trans ((O1 p).subtype.map_det X').symm
  have hu : IsUnit Y.det := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(Y.det.val)⁻¹, E.inv_mem Y.det.2.1, ?_⟩, Subtype.ext ?_⟩
    · show ‖_‖ ≤ 1
      rw [norm_inv, e, hd, inv_one]
    · simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
      refine mul_inv_cancel₀ fun h0 => ?_
      rw [← e, h0, norm_zero] at hd; exact zero_ne_one hd
  exact ⟨((Matrix.isUnit_iff_isUnit_det Y).2 hu).unit, hY⟩

theorem unit_ex (E : PadicCoeffField p) (x : (Qp p)ˣ) (hE : (x : Qp p) ∈ E) (h : ‖(x : Qp p)‖ = 1) :
    ∃ y : (OE E)ˣ, ((y : OE E) : Qp p) = x :=
  ⟨⟨⟨x, hE, h.le⟩, ⟨(x : Qp p)⁻¹, E.inv_mem hE, le_of_eq (by rw [norm_inv, h, inv_one])⟩,
    Subtype.ext (mul_inv_cancel₀ x.ne_zero), Subtype.ext (inv_mul_cancel₀ x.ne_zero)⟩, rfl⟩

end ArtinAllFieldsProofs.CrystallinePeriodCharacters
