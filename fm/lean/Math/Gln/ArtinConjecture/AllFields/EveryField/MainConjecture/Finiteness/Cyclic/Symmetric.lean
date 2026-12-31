import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
open ArtinSoluble Gal ArtinSoluble.CA MvPolynomial
variable {O A B L σ τ : Type} [CommRing O] [CommRing A] [CommRing B] [CommRing L] [Algebra O L] {n : ℕ}

theorem series_ext [Fintype σ] (I : Ideal L) [IsHausdorff I L] {φ ψ : MvPowerSeries σ O →ₐ[O] L} (e : ∀ i, φ (.X i) = ψ (.X i)) (m : ∀ i, ψ (.X i) ∈ I) (f) : φ f = ψ f := by
  refine sub_eq_zero.1 (eq_zero_of_mem_pow I fun k => ?_)
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, h⟩ := Ideal.mem_span_range_iff_exists_fun.1 (ker_constantCoeff.le (show f - algebraMap O _ f.constantCoeff ∈ _ by simp [MvPowerSeries.algebraMap_apply]))
    rw [← add_eq_of_eq_sub h]
    simp only [map_add, AlgHom.commutes, add_sub_add_right_eq_sub, map_sum, map_mul, e, ← Finset.sum_sub_distrib, ← sub_mul, pow_succ]
    exact sum_mem fun i _ => Ideal.mul_mem_mul (ih _) (m i)

theorem eq_of_integral [IsDomain B] {φ : A →+* B} (ρ : B →+* L) (h : ∀ a, ρ (φ a) = 0 → φ a = 0) {x y : B} (hx : φ.IsIntegralElem x) (hy : φ.IsIntegralElem y) (e : ρ x = ρ y) : x = y := by
  let _ := φ.toAlgebra
  by_contra ne
  exact (Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A) (I := ⊥) (J := RingHom.ker ρ) bot_le ⟨(RingHom.sub_mem_ker_iff ρ).2 e, sub_ne_zero.2 ne⟩ (IsIntegral.sub hx hy)).not_ge h

section
variable [Finite σ] {w : σ → ℕ} (hw : ∀ s, w s ≠ 0)
def part (f : MvPowerSeries σ O) (d : ℕ) : MvPolynomial σ O := ∑ m ∈ (Finsupp.finite_of_nat_weight_le w hw d).toFinset with m.weight w = d, monomial m (f.coeff m)
theorem coeff_part (f : MvPowerSeries σ O) (d m) : (part hw f d).coeff m = if m.weight w = d then f.coeff m else 0 := by
  classical
  by_cases e : m.weight w = d <;> simp [part, coeff_sum, e]
include hw in
theorem exists_gr (v : σ → L) : ∃ g : MvPowerSeries σ O →ₐ[O] PowerSeries L, (∀ s, g (.X s) = PowerSeries.C (v s) * PowerSeries.X ^ w s) ∧
    ∀ f d, PowerSeries.coeff d (g f) = aeval v (part hw f d) := by
  have h : MvPowerSeries.HasSubst fun s => (PowerSeries.C (v s) * PowerSeries.X ^ w s : PowerSeries L) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => show PowerSeries.constantCoeff (PowerSeries.C (v s) * PowerSeries.X ^ w s) = 0 by simp [hw]
  refine ⟨MvPowerSeries.substAlgHom h, MvPowerSeries.substAlgHom_X h, fun f d => ?_⟩
  rw [MvPowerSeries.substAlgHom_apply]
  have (m : σ →₀ ℕ) : MvPowerSeries.coeff (.single () d) (m.prod fun s e => (PowerSeries.C (v s) * PowerSeries.X ^ w s : PowerSeries L) ^ e) =
      if m.weight w = d then m.prod fun s e => v s ^ e else 0 := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul', Finset.prod_pow_eq_pow_sum]
    exact (PowerSeries.coeff_C_mul_X_pow _ _ _).trans (if_congr eq_comm rfl rfl)
  refine (MvPowerSeries.coeff_subst h f _).trans ?_
  simp only [this]
  rw [finsum_eq_sum_of_support_subset (s := (Finsupp.finite_of_nat_weight_le w hw d).toFinset), part, map_sum, Finset.sum_filter]
  · simp [aeval_monomial, Algebra.smul_def]
  · intro m; simp +contextual

theorem hom_monomial {w' : τ → ℕ} {v : σ → MvPolynomial τ O} (h : ∀ s, (v s).IsWeightedHomogeneous w' (w s)) (m) (c : O) :
    (aeval v (monomial m c)).IsWeightedHomogeneous w' (m.weight w) := by
  rw [aeval_monomial]; exact (IsWeightedHomogeneous.prod m.support _ _ fun s _ => (h s).pow (m s)).C_mul c
end

def es (k : ℕ) (M : Mat n A) : A := ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k, (M.submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det
theorem charpoly_coeff_eq_elementarySymmetric {k} (h : k ≤ n + 1) (M : Mat n A) : M.charpoly.coeff (n + 1 - k) = (-1) ^ k * es k M := by
  simpa only [Fintype.card_fin, es] using M.charpoly_coeff_eq_sum_minors k (by simpa)
theorem es_eq_of_charpoly_eq {M M' : Mat n A} (e : M.charpoly = M'.charpoly) (i : Fin (n + 1)) : es (i + 1) M = es (i + 1) M' :=
  (isUnit_neg_one.pow (i.1 + 1)).mul_left_cancel (by rw [← charpoly_coeff_eq_elementarySymmetric i.2, ← charpoly_coeff_eq_elementarySymmetric i.2, e])
theorem map_elementarySymmetric_matrix (f : A →+* B) (k) (M : Mat n A) : f (es k M) = es k (M.map f) := by simp only [es, map_sum, RingHom.map_det]; rfl
theorem elementarySymmetric_smul_matrix (a : A) (k) (M : Mat n A) : es k (a • M) = es k M * a ^ k := by
  rw [es, es, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s m => by simp [Matrix.submatrix_smul, (Finset.mem_powersetCard.1 m).2, mul_comm]
theorem es_diagonal_eq_esymm (k) : es k (.diagonal X) = esymm (Fin (n + 1)) O k := Finset.sum_congr rfl fun s _ => by
  rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]; exact s.prod_coe_sort X
theorem toMat_diag (t : Fin n → A) (d) : toMat t (.diagonal d) = .diagonal d := by ext i k; by_cases e : i = k <;> simp [toMat_apply, e]

abbrev V (n : ℕ) (τ : Type) : Type := Fin n ⊕ Fin (n + 1) × Fin (n + 1) ⊕ τ
def vt (v : V n τ → A) : Fin n → A := fun j => v (.inl j)
def vz (v : V n τ → A) : Mat n A := .of fun i k => v (.inr (.inl (i, k)))
def vm (v : V n τ → A) : Mat n A := toMat (vt v) (vz v)
theorem map_matrixOfValues (f : A →+* B) (v : V n τ → A) : (vm v).map f = vm (f ∘ v) := map_toMat ..
def vv (τ) (t : A) (Z : Mat n A) : V n τ → A | .inl _ => t | .inr (.inl i) => Z i.1 i.2 | .inr (.inr _) => 0
theorem comp_valuesOfMatrix (f : A →+* B) (t) (Z : Mat n A) : f ∘ vv τ t Z = vv τ (f t) (f.mapMatrix Z) := by ext (_ | _ | _) <;> simp [vv]
theorem vm_vv_eq_toMat (t) (Z : Mat n A) : vm (vv τ t Z) = toMat (fun _ => t) Z := rfl

theorem exists_weights (n τ) : ∃ w : V n τ → ℕ, (∀ s, w s ≠ 0) ∧ (∀ i, w (.inr (.inl (i, i))) = n + 1) ∧
    ∀ {A : Type} [CommRing A] (v : V n τ → A) (T : A), vm (fun s => v s * T ^ w s) = T ^ (n + 1) • vm v := by
  let c (i k : Fin (n + 1)) := Finset.card {j : Fin n | k.1 ≤ j.1 ∧ j.1 < i.1}
  have le (i k) : c i k < n + 1 := Nat.lt_succ_of_le (card_finset_fin_le _)
  refine ⟨Sum.elim 1 (Sum.elim (fun i => n + 1 - c i.1 i.2) 1), ?_, fun i => ?_, fun v T => Matrix.ext fun i k => ?_⟩
  · rintro (_ | _ | _); exacts [one_ne_zero, Nat.sub_ne_zero_of_lt (le _ _), one_ne_zero]
  · simp [show c i i = 0 by simp [c]]
  · rw [← pow_sub_mul_pow T (le i k).le]
    simp only [vm, vt, vz, toMat_apply, Gal.wt, ← Finset.prod_filter, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, pow_one, Finset.prod_mul_distrib, Finset.prod_const,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, c]
    ring

theorem symm_of_paths {β : Type} (Φ : L → Mat n L → β) (h : ∀ (t : Polynomial L) Z χ, (toMat (fun _ => t) Z).charpoly = Polynomial.map Polynomial.C χ →
    Φ (t.eval 1) ((Polynomial.evalRingHom 1).mapMatrix Z) = Φ (t.eval 0) ((Polynomial.evalRingHom 0).mapMatrix Z)) (e : Equiv.Perm (Fin (n + 1))) (d) :
    Φ 0 (.diagonal (d ∘ e)) = Φ 0 (.diagonal d) := by
  have one (d) : Φ 1 (.diagonal d) = Φ 0 (.diagonal d) := by
    simpa using h .X (.diagonal fun i => .C (d i)) (Matrix.diagonal d).charpoly (by simp [toMat_diag, ← Matrix.charpoly_map])
  induction e using Equiv.Perm.swap_induction_on generalizing d with
  | one => rfl
  | swap_mul e a b ne ih =>
  refine (ih (d ∘ Equiv.swap a b)).trans ?_
  have tr {a b} (ne : a ≠ b) (c : L) {Z Z' : Mat n L} (e : Matrix.transvection a b c * Z = Z' * Matrix.transvection a b c) : Φ 1 Z' = Φ 1 Z := by
    have t1 (Z : Mat n (Polynomial L)) : toMat (fun _ => 1) Z = Z := Matrix.ext (by simp [toMat_apply, Gal.wt])
    have := h 1 (Matrix.transvection a b (Polynomial.C c * .X) * Polynomial.C.mapMatrix Z * Matrix.transvection a b (-(Polynomial.C c * .X))) Z.charpoly (by
      rw [t1, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.transvection_mul_transvection_same _ _ ne]; simp [Matrix.charpoly_map])
    have m (f : Polynomial L →+* L) (x) : f.mapMatrix (Matrix.transvection a b x) = Matrix.transvection a b (f x) := by rw [Matrix.transvection, map_add, map_one]; simp [Matrix.transvection]
    have z (x : L) : (Polynomial.evalRingHom x).mapMatrix (Polynomial.C.mapMatrix Z) = Z := Matrix.ext (by simp)
    simp only [map_mul, m, z] at this
    simpa [e, mul_assoc, Matrix.transvection_mul_transvection_same _ _ ne] using this
  rw [← one, ← one]
  refine (tr ne 1 (Z := .diagonal (d ∘ Equiv.swap a b) + .single a b (d b - d a)) ?_).trans ((tr ne.symm (-1) (Z := .diagonal d + .single a b (d b - d a)) ?_).trans (tr ne 1 ?_))
  all_goals
    have l (a b i k) (c : L) (Z : Mat n L) : (Matrix.single a b c * Z : Mat n L) i k = if i = a then c * Z b k else 0 := by split_ifs with h <;> simp [h]
    have r (a b i k) (c : L) (Z : Mat n L) : (Z * Matrix.single a b c : Mat n L) i k = if k = b then Z i a * c else 0 := by split_ifs with h <;> simp [h]
    rw [Matrix.transvection, one_add_mul, mul_one_add]
    ext i k
    simp only [Matrix.add_apply, l, r]
    clear * - ne
    have t (i) : i = a ∨ i = b ∨ i ≠ a ∧ i ≠ b ∧ a ≠ i ∧ b ≠ i := by omega
    obtain hi | hi | hi := t i <;> obtain hk | hk | hk := t k <;> simp [hi, hk, ne, ne.symm, Matrix.diagonal_apply, Equiv.swap_apply_def]

theorem closed [IsDomain O] [Finite τ] (ι : MvPowerSeries (Fin (n + 1)) O →ₐ[O] MvPowerSeries (V n τ) O) (hι : ∀ i, ι (.X i) = es (i + 1) (vm MvPowerSeries.X)) {r}
    (int : ι.toRingHom.IsIntegralElem r) : ∃ f, r = ι f := by
  obtain ⟨w, hw, wd, sc⟩ := exists_weights n τ
  have h0 (i : Fin (n + 1)) : (n + 1) * (i.1 + 1) ≠ 0 := by simp
  have gr {L : Type} [CommRing L] [Algebra O L] (v : V n τ → L) : ∃ g : MvPowerSeries (V n τ) O →+* PowerSeries L, (∀ d, PowerSeries.coeff d (g r) = aeval v (part hw r d)) ∧
      ∀ f d, PowerSeries.coeff d (g (ι f)) = aeval (fun i : Fin (n + 1) => es (i + 1) (vm v)) (part h0 f d) := by
    obtain ⟨g, gX, gc⟩ := exists_gr (O := O) hw v
    obtain ⟨g', gX', gc'⟩ := exists_gr (O := O) h0 fun i => es (i + 1) (vm v)
    refine ⟨g.toRingHom, gc r, fun f d => .trans (congrArg _ (series_ext (.span {PowerSeries.X}) (φ := g.comp ι) (fun i => ?_) (fun i => ?_) f)) (gc' f d)⟩
    · change g.toRingHom (ι _) = _
      rw [hι, map_elementarySymmetric_matrix, map_matrixOfValues, show g.toRingHom ∘ MvPowerSeries.X = _ from funext gX, sc, elementarySymmetric_smul_matrix, gX', pow_mul, map_elementarySymmetric_matrix, map_matrixOfValues]; rfl
    · rw [gX']; exact Ideal.mem_span_singleton.2 ((dvd_pow_self _ (h0 i)).mul_left _)
  have sym (d) {L : Type} [CommRing L] [IsDomain L] [Algebra O L] := symm_of_paths (L := L) (fun t Z => aeval (vv τ t Z) (part hw r d)) fun t Z χ e => by
    obtain ⟨g, g1, g2⟩ := gr (vv τ t Z)
    let ev (x : L) := (Polynomial.aeval (R := L) x).restrictScalars O
    let ρ := (IsScalarTower.toAlgHom O L (Polynomial L)).comp (ev 0)
    have ρC : ρ.toRingHom.comp Polynomial.C = Polynomial.C := RingHom.ext (by simp [ρ, ev])
    have fix : (PowerSeries.map ρ.toRingHom).comp (g.comp ι.toRingHom) = g.comp ι.toRingHom := RingHom.ext fun f => PowerSeries.ext fun d => by
      change ρ (PowerSeries.coeff d (g (ι f))) = PowerSeries.coeff d (g (ι f))
      rw [g2, comp_aeval_apply]
      refine congrArg (aeval · _) (funext fun i => (map_elementarySymmetric_matrix ρ.toRingHom _ _).trans (es_eq_of_charpoly_eq ?_ i))
      rw [Matrix.charpoly_map, vm_vv_eq_toMat, e, Polynomial.map_map, ρC]
    have := eq_of_integral (PowerSeries.map ρ.toRingHom) (fun f h => (RingHom.congr_fun fix f).symm.trans h) (int.map g)
      (by have := (int.map g).map (PowerSeries.map ρ.toRingHom); rwa [fix] at this) (y := PowerSeries.map ρ.toRingHom (g r)) (PowerSeries.ext (by simp [ρ, ev]))
    have k (x : L) : aeval (vv τ (t.eval x) ((Polynomial.evalRingHom x).mapMatrix Z)) (part hw r d) = ev x (PowerSeries.coeff d (g r)) := by
      rw [g1, comp_aeval_apply]; exact congrArg (aeval · _) (comp_valuesOfMatrix (Polynomial.evalRingHom x) t Z).symm
    simp only [k]
    rw [this]; simp [ρ, ev]
  obtain ⟨g, g1, g2⟩ := gr (vv τ (0 : MvPolynomial (Fin (n + 1)) O) (.diagonal X))
  simp only [vm_vv_eq_toMat, toMat_diag, es_diagonal_eq_esymm] at g2
  have ex (d) : ∃ s : MvPolynomial (Fin (n + 1)) O, aeval (fun i : Fin (n + 1) => esymm _ O (i + 1)) s = PowerSeries.coeff d (g r) := by
    refine ((esymmAlgHom_fin_bijective O (n + 1)).2 ⟨PowerSeries.coeff d (g r), fun e => ?_⟩).imp fun s h => (esymmAlgHom_apply s).symm.trans (congrArg Subtype.val h)
    rw [g1, comp_aeval_apply]
    refine .trans (congrArg (aeval · _) ((comp_valuesOfMatrix (τ := τ) (rename (R := O) ⇑e).toRingHom 0 (Matrix.diagonal X)).trans ?_)) (sym d e X)
    rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (RingHom.map_zero _)]
    simp [Function.comp_def]
  choose s hs using ex
  obtain ⟨f, hf⟩ : ∃ f : MvPowerSeries (Fin (n + 1)) O, ∀ d, part h0 f d = weightedHomogeneousComponent (fun i : Fin (n + 1) => (n + 1) * (i.1 + 1)) d (s d) :=
    ⟨fun m => (s (m.weight fun i : Fin (n + 1) => (n + 1) * (i.1 + 1))).coeff m, fun d => MvPolynomial.ext _ _ fun m => (coeff_part ..).trans (by
      rw [coeff_weightedHomogeneousComponent]; split_ifs with h; exacts [h ▸ rfl, rfl])⟩
  have : IsDomain (MvPowerSeries (V n τ) O) := NoZeroDivisors.to_isDomain _
  refine ⟨f, eq_of_integral g (fun f (h : g (ι f) = 0) => ?_) int ι.toRingHom.isIntegralElem_map (PowerSeries.ext fun d => ?_)⟩
  · have this (d) : part h0 f d = 0 := (esymmAlgHom_fin_bijective O (n + 1)).1 (Subtype.ext (by rw [esymmAlgHom_apply, ← g2, h]; simp))
    rw [show f = 0 from MvPowerSeries.ext fun m => ((coeff_part h0 f _ m).trans (if_pos rfl)).symm.trans (by simp [this]), map_zero]
  have hom : (PowerSeries.coeff d (g r)).IsWeightedHomogeneous (fun _ => n + 1) d := by
    rw [g1, part, map_sum]
    refine .sum _ _ _ fun m h => (Finset.mem_filter.1 h).2 ▸ hom_monomial ?_ m _
    rintro (_ | ⟨i, k⟩ | _) <;> simp only [vv, isWeightedHomogeneous_zero]
    obtain rfl | e := eq_or_ne i k
    · rw [wd, Matrix.diagonal_apply_eq]; exact isWeightedHomogeneous_X O _ i
    · simp [e, isWeightedHomogeneous_zero]
  rw [← hom.weightedHomogeneousComponent_same, ← hs, g2, hf]
  induction s d using MvPolynomial.induction_on' with
  | add a b x y => simp only [map_add, x, y]
  | monomial m c =>
    have (i : Fin (n + 1)) : (esymm (Fin (n + 1)) O (i + 1)).IsWeightedHomogeneous (fun _ => n + 1) ((n + 1) * (i.1 + 1)) := .sum _ _ _ fun s h => by
      simpa [(Finset.mem_powersetCard.1 h).2, mul_comm] using IsWeightedHomogeneous.prod s _ _ fun i _ => isWeightedHomogeneous_X O (fun _ => n + 1) i
    rw [weightedHomogeneousComponent_of_mem (hom_monomial this m c), weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial _ m c rfl)]
    split_ifs; exacts [rfl, (map_zero _).symm]

end ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
