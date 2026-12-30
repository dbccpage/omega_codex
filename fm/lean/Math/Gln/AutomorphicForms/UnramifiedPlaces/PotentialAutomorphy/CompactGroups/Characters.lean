import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Chebotarev.CompactGroupLemmas

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical ComplexConjugate Kronecker

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.AlgA
open LawA

theorem eq_of_powerSums {a b : Multiset ℂ} (h : ∀ k : ℕ, (a.map (· ^ k)).sum = (b.map (· ^ k)).sum) : a = b := by
  have poly (p : ℂ[X]) : (a.map fun z => p.eval z).sum = (b.map fun z => p.eval z).sum := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, Multiset.sum_map_add, hp, hq]
    | monomial k c => simp only [eval_monomial, Multiset.sum_map_mul_left, h]
  ext z
  let p : ℂ[X] := ∏ y ∈ (a + b).toFinset.erase z, (X - C y)
  have ne : p.eval z ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (Finset.ne_of_mem_erase hy).symm
  have cnt (c : Multiset ℂ) (le : c ≤ a + b) : (c.map fun z => p.eval z).sum = c.count z * p.eval z := by
    rw [Multiset.sum_map_eq_nsmul_single z, nsmul_eq_mul]
    intro y hy mem
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy, Multiset.mem_toFinset.2 (Multiset.mem_of_le le mem)⟩) (sub_self y)
  have e := poly p
  rw [cnt a (Multiset.le_add_right a b), cnt b (Multiset.le_add_left b a)] at e
  exact_mod_cast mul_right_cancel₀ ne e

theorem map_finsum' {ι α β : Type} (f : α → β) (s : Finset ι) (m : ι → Multiset α) : (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) m s

section
variable {H : Type} [Group H] [TopologicalSpace H] {d e : ℕ}

def Schur (σ : URep H d) : Prop := ∀ M, (∀ g, Commute M (σ g).val) → ∃ c : ℂ, M = c • 1

theorem val_mul (σ : URep H d) (g h : H) : (σ (g * h)).val = (σ g).val * (σ h).val := by rw [map_mul]; rfl
theorem val_one (σ : URep H d) : (σ 1).val = 1 := by rw [map_one]; rfl
theorem val_inv (σ : URep H d) (g : H) : (σ g⁻¹).val = star (σ g).val := by rw [map_inv]; rfl

theorem eig_sum (σ : URep H d) (g : H) : (eig σ g).sum = (σ g).val.trace := (trace_eq_sum_roots_charpoly _).symm
theorem eig_prod (σ : URep H d) (g : H) : (eig σ g).prod = (σ g).val.det := (det_eq_prod_roots_charpoly _).symm
theorem eig_card (σ : URep H d) (g : H) : (eig σ g).card = d := by
  rw [eig, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem trace_conj (σ : URep H d) (g h : H) : (σ (h * g * h⁻¹)).val.trace = (σ g).val.trace := by
  rw [val_mul, trace_mul_comm, ← val_mul, inv_mul_cancel_left]

theorem exists_rep {n : Type} [Fintype n] [DecidableEq n] (f : H → Matrix n n ℂ) (c : Continuous f) (m : ∀ g h, f (g * h) = f g * f h) (o : f 1 = 1)
    (s : ∀ g, f g⁻¹ = star (f g)) : ∃ σ : URep H (Fintype.card n), ∀ g, eig σ g = (f g).charpoly.roots := by
  let r := reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)
  have mem g : r (f g) ∈ unitaryGroup (Fin (Fintype.card n)) ℂ := by
    have : star (r (f g)) = r (star (f g)) := rfl
    rw [mem_unitaryGroup_iff, this, ← map_mul, ← s, ← m, mul_inv_cancel, o, map_one]
  exact ⟨⟨MonoidHom.mk' (fun u => ⟨_, mem u⟩) fun g h => Subtype.ext (by rw [Submonoid.coe_mul]; dsimp only; rw [m, map_mul]),
    (c.matrix_reindex _ _).subtype_mk _⟩, fun g => congrArg roots (charpoly_reindex _ _)⟩

theorem exists_hermitian (ρ : URep H d) (n : ¬ Schur ρ) : ∃ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian ∧ (∀ g, Commute A (ρ g).val) ∧ ¬ ∃ c : ℂ, A = c • 1 := by
  by_contra! h
  refine n fun M k => ?_
  have k' g : Commute (star M) (ρ g).val := by
    have := (k g⁻¹).star_star
    rwa [val_inv, star_star] at this
  obtain ⟨a, ha⟩ := h (M + star M) (isHermitian_add_transpose_self M) fun g => (k g).add_left (k' g)
  obtain ⟨b, hb⟩ := h (Complex.I • M + star (Complex.I • M)) (isHermitian_add_transpose_self _) fun g => by
    rw [star_smul]; exact ((k g).smul_left _).add_left ((k' g).smul_left _)
  refine ⟨(a - Complex.I * b) / 2, ?_⟩
  rw [div_eq_inv_mul, mul_smul, sub_smul, mul_smul, ← ha, ← hb, star_smul, smul_add, smul_smul, smul_smul]
  have : Complex.I * star Complex.I = 1 := by simp
  rw [this, Complex.I_mul_I]
  module

theorem exists_blocks (ρ : URep H d) (n : ¬ Schur ρ) : ∃ (s : Finset ℝ) (σ : ℝ → Σ e, URep H e), (∀ a, (σ a).1 < d) ∧ ∀ g, eig ρ g = ∑ a ∈ s, eig (σ a).2 g := by
  obtain ⟨A, hA, k, ns⟩ := exists_hermitian ρ n
  let U := hA.eigenvectorUnitary.val
  let b := hA.eigenvalues
  have u1 : U * star U = 1 := hA.eigenvectorUnitary.2.2
  have u2 : star U * U = 1 := hA.eigenvectorUnitary.2.1
  have sp : A = U * diagonal (fun i => (b i : ℂ)) * star U := hA.spectral_theorem
  have sp' : diagonal (fun i => (b i : ℂ)) = star U * A * U := by
    conv_rhs => rw [sp]
    simp only [← mul_assoc, u2, one_mul]
    rw [mul_assoc, u2, mul_one]
  have mul X Y : star U * (X * Y) * U = star U * X * U * (star U * Y * U) := by
    simp only [← mul_assoc]
    rw [mul_assoc _ U, u1, mul_one]
  let f g := star U * (ρ g).val * U
  have zero g i j (ne : b i ≠ b j) : f g i j = 0 := by
    have : diagonal (fun i => (b i : ℂ)) * f g = f g * diagonal fun i => (b i : ℂ) := by
      rw [sp', ← mul, ← mul, (k g).eq]
    have := congrFun₂ this i j
    rw [diagonal_mul, mul_diagonal, mul_comm] at this
    by_contra z
    exact ne (by exact_mod_cast mul_left_cancel₀ z this)
  have ex a : ∃ σ : URep H (Fintype.card {i // b i = a}), ∀ g, eig σ g = ((f g).toSquareBlock b a).charpoly.roots := by
    refine exists_rep _ ?_ (fun g h => ?_) ?_ fun g => ?_
    · exact ((continuous_const.mul (cont ρ)).mul continuous_const).matrix_submatrix _ _
    · ext i j
      have : f (g * h) = f g * f h := by simp only [f]; rw [val_mul, mul]
      simp only [toSquareBlock_def, of_apply, this, mul_apply]
      refine .trans (Finset.sum_subset (Finset.filter_subset (fun i => b i = a) _) fun l _ hl => ?_).symm (Finset.sum_subtype _ (by simp) fun l => f g i l * f h l j)
      rw [zero g i l fun z => hl (by simp [← z, i.2]), zero_mul]
    · ext i j
      simp [toSquareBlock_def, f, u2, one_apply, Subtype.ext_iff]
    · have : f g⁻¹ = star (f g) := by simp only [f]; rw [val_inv, star_mul, star_mul, star_star, mul_assoc]
      rw [this]; rfl
  choose σ hσ using ex
  refine ⟨Finset.univ.image b, fun a => ⟨_, σ a⟩, fun a => ?_, fun g => ?_⟩
  · by_contra le
    refine ns ⟨a, ?_⟩
    have all i : b i = a := by
      by_contra z
      exact le ((Fintype.card_subtype_lt (p := fun i => b i = a) z).trans_eq (Fintype.card_fin d))
    rw [sp]
    simp only [all]
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, u1]
  · have t : (f g).BlockTriangular b := fun i j lt => zero g i j lt.ne'
    have c : (ρ g).val.charpoly = (f g).charpoly := by rw [charpoly_mul_comm, ← mul_assoc, u1, one_mul]
    rw [eig, c, t.charpoly, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun a _ => (charpoly_monic _).ne_zero)]
    simp only [hσ]
    rfl

theorem exists_multiset (ρ : URep H d) : ∃ m : Multiset (Σ e, URep H e), (∀ σ ∈ m, 0 < σ.1 ∧ Schur σ.2) ∧ ∀ g, eig ρ g = (m.map fun σ => eig σ.2 g).sum := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rcases d.eq_zero_or_pos with rfl | d0
  · exact ⟨0, by simp, fun g => Multiset.card_eq_zero.1 (eig_card ρ g)⟩
  by_cases n : Schur ρ
  · exact ⟨{⟨d, ρ⟩}, by simp [d0, n], by simp⟩
  obtain ⟨s, σ, lt, e⟩ := exists_blocks ρ n
  choose m irr hm using fun a => ih _ (lt a) (σ a).2
  refine ⟨∑ a ∈ s, m a, fun τ mem => ?_, fun g => ?_⟩
  · obtain ⟨a, -, ha⟩ := (Multiset.mem_sum).1 mem
    exact irr a τ ha
  · rw [e, map_finsum', Multiset.sum_sum]
    exact Finset.sum_congr rfl fun a _ => hm a g

theorem exists_split (ρ : URep H d) : ∃ (r : ℕ) (e : Fin r → ℕ) (σ : ∀ t, URep H (e t)), (∀ t, 0 < e t ∧ Schur (σ t)) ∧ ∀ g, eig ρ g = ∑ t, eig (σ t) g := by
  obtain ⟨⟨l⟩, irr, e⟩ := exists_multiset ρ
  refine ⟨l.length, fun t => l[t].1, fun t => l[t].2, fun t => irr _ (List.getElem_mem _), fun g => (e g).trans ?_⟩
  exact (Fin.sum_univ_fun_getElem l fun σ => eig σ.2 g).symm

theorem roots_scalar (c : ℂ) : (c • (1 : Matrix (Fin d) (Fin d) ℂ)).charpoly.roots = Multiset.replicate d c := by
  rw [smul_one_eq_diagonal, charpoly_diagonal]
  simp [Multiset.nsmul_singleton]

theorem eig_pow (ρ : URep H d) (g : H) (k : ℕ) : eig ρ (g ^ k) = (eig ρ g).map (· ^ k) := by
  let τ : URep (Multiplicative ℤ) d := ⟨ρ.toMonoidHom.comp (zpowersHom H g), continuous_of_discreteTopology⟩
  obtain ⟨r, e, σ, irr, h⟩ := exists_split τ
  have one : τ (.ofAdd 1) = ρ g := congrArg ρ (zpow_one g)
  have a : eig ρ (g ^ k) = eig τ (.ofAdd 1 ^ k) := by rw [eig, eig, map_pow, map_pow, one]
  have b : eig ρ g = eig τ (.ofAdd 1) := by rw [eig, eig, one]
  rw [a, b, h, h, map_finsum']
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨c, hc⟩ := (irr t).2 (σ t (.ofAdd 1)).val fun y => by rw [Commute, SemiconjBy, ← val_mul, ← val_mul, mul_comm]
  rw [eig, eig, map_pow, SubmonoidClass.coe_pow, hc, _root_.smul_pow, one_pow, roots_scalar, roots_scalar, Multiset.map_replicate]

theorem eig_norm (ρ : URep H d) (g : H) : ∀ z ∈ eig ρ g, ‖z‖ = 1 := fun z hz =>
  open Matrix.Norms.L2Operator in spectrum.norm_eq_one_of_unitary (ρ g).2 (mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz))

theorem eig_eq (ρ : URep H d) (σ : URep H e) (h : ∀ g, (ρ g).val.trace = (σ g).val.trace) (g : H) : eig ρ g = eig σ g :=
  eq_of_powerSums fun k => by rw [← eig_pow, ← eig_pow, eig_sum, eig_sum, h]

theorem exists_tensor (ρ : URep H d) (σ : URep H e) : ∃ (n : ℕ) (τ : URep H n), ∀ g, eig τ g = tens (eig ρ g) (eig σ g) := by
  obtain ⟨τ, h⟩ := exists_rep (fun g => (ρ g).val ⊗ₖ (σ g).val)
    (continuous_matrix fun i j => ((cont ρ).matrix_elem i.1 j.1).mul ((cont σ).matrix_elem i.2 j.2))
    (fun g h => by rw [val_mul, val_mul, mul_kronecker_mul]) (by rw [val_one, val_one, one_kronecker_one])
    fun g => by rw [val_inv, val_inv]; exact (conjTranspose_kronecker _ _).symm
  refine ⟨_, τ, fun g => eq_of_powerSums fun k => ?_⟩
  rw [← eig_pow, h, ← trace_eq_sum_roots_charpoly, trace_kronecker, ← eig_sum, ← eig_sum, eig_pow, eig_pow]
  simp only [tens, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem exists_dual (ρ : URep H d) : ∃ (n : ℕ) (τ : URep H n), ∀ g, eig τ g = (eig ρ g).map conj := by
  obtain ⟨τ, h⟩ := exists_rep (fun g => (ρ g).val.map conj) ((cont ρ).matrix_map Complex.continuous_conj)
    (fun g h => by rw [val_mul, Matrix.map_mul]) (by rw [val_one]; simp) fun g => by rw [val_inv]; rfl
  refine ⟨_, τ, fun g => ?_⟩
  rw [h, charpoly_map, (IsAlgClosed.splits _).roots_map, eig]

theorem exists_det (ρ : URep H d) : ∃ (n : ℕ) (τ : URep H n), ∀ g, eig τ g = {(eig ρ g).prod} := by
  obtain ⟨τ, h⟩ := exists_rep (fun g => (ρ g).val.det • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ((cont ρ).matrix_det.smul continuous_const)
    (fun g h => by rw [val_mul, det_mul, smul_mul_smul_comm, one_mul]) (by rw [val_one]; simp)
    fun g => by rw [val_inv, star_smul, star_one, star_eq_conjTranspose, det_conjTranspose]
  exact ⟨_, τ, fun g => by rw [h, roots_scalar, eig_prod]; rfl⟩

theorem exists_untwisted {pos : H → ℝ} (m : ∀ g h, pos (g * h) = pos g + pos h) : ∃ c : (H → ℂ) → H → Multiset ℂ, ∀ (d : ℕ) (σ : URep H d) (χ : H → ℂ) (τ : ℝ),
    (∀ z, (σ z).val.trace = χ z * Complex.exp (τ * pos z * Complex.I)) → ∀ z, eig σ z = (c χ z).map (· * Complex.exp (τ * pos z * Complex.I)) := by
  have pw z (k : ℕ) : pos (z ^ k) = k * pos z := by
    induction k with
    | zero => have := m 1 1; rw [mul_one] at this; rw [pow_zero, Nat.cast_zero, zero_mul]; linarith
    | succ k ih => rw [pow_succ, m, ih]; push_cast; ring
  refine ⟨fun χ z => Classical.epsilon fun a : Multiset ℂ => ∀ k : ℕ, (a.map (· ^ k)).sum = χ (z ^ k), fun d σ χ τ h z => ?_⟩
  have ps (k : ℕ) : ((eig σ z).map (· ^ k)).sum = χ (z ^ k) * Complex.exp (τ * pos z * Complex.I) ^ k := by
    rw [← eig_pow, eig_sum, h, pw, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have sp := Classical.epsilon_spec (p := fun a : Multiset ℂ => ∀ k : ℕ, (a.map (· ^ k)).sum = χ (z ^ k))
    ⟨(eig σ z).map (· * (Complex.exp (τ * pos z * Complex.I))⁻¹), fun k => by
      simp only [Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right, ps]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow, mul_one]⟩
  refine eq_of_powerSums fun k => ?_
  simp only [Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right, ps, sp]
end

theorem exp_eq {q : ℝ} (q0 : 0 < q) (τ : ℝ) : Complex.exp (τ * Real.log q * Complex.I) = (q : ℂ) ^ (-(((-τ : ℝ) : ℂ) * Complex.I)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 q0.ne'), ← Complex.ofReal_log q0.le]
  congr 1; push_cast; ring

theorem exists_one {r : ℕ} {a : Fin r → ℕ} (h : (1 : ℂ) = ∑ t, (a t : ℂ)) : ∃ t, a t = 1 := by
  have h' : ∑ t, a t = 1 := by exact_mod_cast h.symm
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h'.trans_ne one_ne_zero)
  have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  exact ⟨t, by omega⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {d e : ℕ}

omit [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] in
theorem int {f : G → ℂ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_nat (ρ : URep G d) : ∃ m : ℕ, ∫ g, (ρ g).val.trace ∂μ = m := by
  obtain ⟨r, e, σ, irr, h⟩ := exists_split ρ
  have one t : ∃ m : ℕ, ∫ g, (σ t g).val.trace ∂μ = m := by
    by_cases z : (fun g => (σ t g).val.trace) = 1
    · exact ⟨1, by simp only [congrFun z]; simp⟩
    · exact ⟨0, (integral_schur μ _ (irr t).1 (irr t).2 z).trans Nat.cast_zero.symm⟩
  choose m hm using one
  refine ⟨∑ t, m t, ?_⟩
  have s g : (ρ g).val.trace = ∑ t, (σ t g).val.trace := by simp only [← eig_sum, h, Multiset.sum_sum]
  simp only [s, Nat.cast_sum, ← hm]
  exact integral_finset_sum _ fun t _ => int μ (cont _).matrix_trace

theorem integral_trace_mul_conj_eq_natCast (ρ : URep G d) (σ : URep G e) : ∃ m : ℕ, ∫ g, (ρ g).val.trace * conj (σ g).val.trace ∂μ = m := by
  obtain ⟨_, σ', h'⟩ := exists_dual σ
  obtain ⟨_, τ, h⟩ := exists_tensor ρ σ'
  obtain ⟨m, hm⟩ := integral_nat μ τ
  refine ⟨m, .trans (congrArg _ (funext fun g => ?_)) hm⟩
  rw [← eig_sum, ← eig_sum, ← eig_sum, h, map_multiset_sum, ← h']
  have s (a : ℂ) : ((eig σ' g).map (a * ·)).sum = a * (eig σ' g).sum := by rw [Multiset.sum_map_mul_left, Multiset.map_id']
  simp only [tens, Multiset.sum_bind, s]
  rw [Multiset.sum_map_mul_right, Multiset.map_id']

theorem integral_one (σ : URep G d) (d0 : 0 < d) (irr : Schur σ) : ∫ g, (σ g).val.trace * conj (σ g).val.trace ∂μ = 1 := by
  let avg (F : G → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := .of fun i j => ∫ g, F g i j ∂μ
  have left F (c : Continuous F) X : X * avg F = avg fun g => X * F g := by
    ext i j
    simp only [avg, mul_apply, of_apply]
    rw [integral_finset_sum _ fun k _ => (int μ (c.matrix_elem k j)).const_mul _]
    simp only [integral_const_mul]
  have right F (c : Continuous F) X : avg F * X = avg fun g => F g * X := by
    ext i j
    simp only [avg, mul_apply, of_apply]
    rw [integral_finset_sum _ fun k _ => (int μ (c.matrix_elem i k)).mul_const _]
    simp only [integral_mul_const]
  have key (E : Matrix (Fin d) (Fin d) ℂ) : avg (fun g => (σ g).val * E * star (σ g).val) = (E.trace / d) • 1 := by
    have c : Continuous fun g => (σ g).val * E * star (σ g).val := ((cont σ).mul continuous_const).mul (cont σ).star
    obtain ⟨a, ha⟩ := irr (avg fun g => (σ g).val * E * star (σ g).val) fun h => by
      rw [Commute, SemiconjBy, left _ c, right _ c]
      ext i j
      refine (integral_mul_left_eq_self (μ := μ) (fun g => ((σ g).val * E * star (σ g).val * (σ h).val) i j) h).symm.trans (congrArg _ (funext fun g => ?_))
      have u : star (σ h).val * (σ h).val = 1 := (σ h).2.1
      simp only [val_mul, star_mul, mul_assoc, u, mul_one]
    have t : (avg fun g => (σ g).val * E * star (σ g).val).trace = ∫ g, ((σ g).val * E * star (σ g).val).trace ∂μ :=
      (integral_finset_sum _ fun i _ => int μ (c.matrix_elem i i)).symm
    have t' g : ((σ g).val * E * star (σ g).val).trace = E.trace := by
      have u : star (σ g).val * (σ g).val = 1 := (σ g).2.1
      rw [trace_mul_comm, ← mul_assoc, u, one_mul]
    simp only [t', ha] at t
    have t'' : a * d = E.trace := by simpa using t
    rw [ha, ← t'', mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 d0.ne')]
  have ent i j : ∫ g, (σ g).val i i * conj ((σ g).val j j) ∂μ = if i = j then (d : ℂ)⁻¹ else 0 := by
    have := congrFun₂ (key (single i j 1)) i j
    simp only [avg, of_apply] at this
    refine .trans (congrArg _ (funext fun g => ?_)) (this.trans ?_)
    · simp [mul_apply, single, ite_and]
    · split_ifs with h
      · subst h; simp
      · simp [h]
  have ce i j : Integrable (fun g => (σ g).val i i * conj ((σ g).val j j)) μ :=
    int μ (((cont σ).matrix_elem i i).mul (Complex.continuous_conj.comp ((cont σ).matrix_elem j j)))
  simp only [trace, diag, map_sum, Finset.sum_mul_sum]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ce i j]
  simp only [integral_finset_sum _ fun j _ => ce _ j, ent]
  simp [d0.ne']

omit [IsTopologicalGroup G] in
theorem eq_zero_of_integral {f : G → ℂ} (c : Continuous f) (h : ∫ g, f g * conj (f g) ∂μ = 0) (g : G) : f g = 0 := by
  have c' : Continuous fun g => Complex.normSq (f g) := Complex.continuous_normSq.comp c
  simp only [Complex.mul_conj] at h
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun g => Complex.normSq_nonneg _)
    (c'.integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  exact Complex.normSq_eq_zero.1 (congrFun ((c'.ae_eq_iff_eq μ continuous_zero).1 h) g)

end UnramifiedPlaces.PotentialAutomorphy.AlgA
