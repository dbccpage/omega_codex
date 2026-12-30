import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace Simple
variable {n : ℕ}

def disc {S : Type*} [CommRing S] (M : Matrix (Fin n) (Fin n) S) : S :=
  resultant M.charpoly (derivative M.charpoly) n (n - 1)

lemma disc_map {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (M : Matrix (Fin n) (Fin n) S) :
    disc (M.map φ) = φ (disc M) := by
  rw [disc, charpoly_map, derivative_map, resultant_map_map, disc]

lemma disc_eq_zero {K : Type*} [Field K] [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    disc M = 0 ↔ ¬ M.charpoly.Separable := by
  have h1 : M.charpoly.natDegree = n := by simp
  have h2 : (derivative M.charpoly).natDegree = n - 1 := by rw [natDegree_derivative, h1]
  have h := resultant_eq_zero_iff (f := M.charpoly) (g := derivative M.charpoly)
  rw [h1, h2] at h
  rw [disc, h, separable_def]
  exact ⟨fun h => h.2, fun h => ⟨Or.inl M.charpoly_monic.ne_zero, h⟩⟩

lemma disc_zero_iff (M : Matrix (Fin n) (Fin n) ℂ) : disc M = 0 ↔ ¬ M.charpoly.roots.Nodup := by
  rw [disc_eq_zero, nodup_roots_iff_of_splits M.charpoly_monic.ne_zero (IsAlgClosed.splits _)]

def univ (n : ℕ) : MvPolynomial (Fin n × Fin n) ℂ := disc (Matrix.of fun i j => MvPolynomial.X (i, j))

lemma disc_univ {S : Type*} [CommRing S] [Algebra ℂ S] (M : Matrix (Fin n) (Fin n) S) :
    disc M = MvPolynomial.aeval (fun p : Fin n × Fin n => M p.1 p.2) (univ n) := by
  have h := disc_map (MvPolynomial.aeval (R := ℂ) (fun p : Fin n × Fin n => M p.1 p.2)).toRingHom
    (Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℂ))
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp

lemma disc_cont : Continuous (disc : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
  have : (disc : Matrix (Fin n) (Fin n) ℂ → ℂ) =
      (fun x => MvPolynomial.eval x (univ n)) ∘ fun M (p : Fin n × Fin n) => M p.1 p.2 := by
    ext M
    rw [disc_univ]
    rfl
  rw [this]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

lemma deg_aeval {σ τ : Type*} (u : σ → MvPolynomial τ ℂ) (hu : ∀ s, (u s).totalDegree ≤ 1) (F : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval u F).totalDegree ≤ F.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  refine Finset.sum_le_sum fun s _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m s) (hu s)

def gen (g : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  diagonal MvPolynomial.X * g.map MvPolynomial.C

lemma gen_apply (g : Matrix (Fin n) (Fin n) ℂ) (i j) : gen g i j = MvPolynomial.X i * MvPolynomial.C (g i j) := by
  simp [gen]

lemma gen_eval (g : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) : (gen g).map (MvPolynomial.eval t) = diagonal t * g := by
  ext i j
  simp [gen_apply]

lemma deg_gen (g : Matrix (Fin n) (Fin n) ℂ) : (disc (gen g)).totalDegree ≤ (univ n).totalDegree := by
  rw [disc_univ]
  refine deg_aeval _ (fun p => ?_) _
  rw [gen_apply]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

lemma det_gen (g : Matrix (Fin n) (Fin n) ℂ) :
    (gen g).det = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => 1) g.det := by
  rw [gen, det_mul, det_diagonal, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  congr 1
  · exact (RingHom.map_det _ _).symm
  · simp

lemma sq_dvd {a : MvPolynomial (Fin n) ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : a * a ∣ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => 1) c) : MvPolynomial.eval 0 a ≠ 0 := by
  obtain ⟨m, b, -, hb, rfl⟩ := (MvPolynomial.dvd_monomial_iff_exists hc).1 ((dvd_mul_right a a).trans h)
  have hb0 : b ≠ 0 := ne_zero_of_dvd_ne_zero hc hb
  obtain ⟨m', b', hm, -, e⟩ := (MvPolynomial.dvd_monomial_iff_exists hc).1 h
  rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_eq_monomial_iff] at e
  have e' : m + m = m' := by
    rcases e with e | e
    · exact e.1
    · exact absurd e.1 (mul_ne_zero hb0 hb0)
  have : m = 0 := by
    ext i
    have := hm i
    rw [← e'] at this
    simp at this
    simp
    omega
  subst this
  simpa [MvPolynomial.eval_monomial] using hb0

lemma disc_gen_ne {g : Matrix (Fin n) (Fin n) ℂ} (hg : g.det ≠ 0) : disc (gen g) ≠ 0 := by
  intro h0
  let R := MvPolynomial (Fin n) ℂ
  let K := FractionRing R
  have h1 : disc ((gen g).map (algebraMap R K)) = 0 := by rw [disc_map, h0, map_zero]
  rw [disc_eq_zero, PerfectField.separable_iff_squarefree, charpoly_map] at h1
  apply h1
  have hP := (gen g).charpoly_monic
  intro A hA
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact (hP.map (algebraMap R K)).ne_zero (by simpa using hA)
  obtain ⟨A', hA'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hP ((dvd_mul_right A A).trans hA)
  have hl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hA0
  have hm : A'.Monic := by
    apply monic_of_injective (IsFractionRing.injective R K)
    have := congrArg leadingCoeff hA'
    rw [leadingCoeff_mul, leadingCoeff_C] at this
    exact (mul_eq_right₀ hl).1 this
  have hd : A' * A' ∣ (gen g).charpoly := by
    refine hP.dvd_of_fraction_map_dvd_fraction_map (K := K) (hm.mul hm) (dvd_trans ?_ hA)
    rw [Polynomial.map_mul]
    exact mul_dvd_mul ⟨_, hA'.symm⟩ ⟨_, hA'.symm⟩
  have h2 : A'.coeff 0 * A'.coeff 0 ∣ (gen g).det := by
    obtain ⟨B, hB⟩ := hd
    rw [Matrix.det_eq_sign_charpoly_coeff, hB, mul_coeff_zero, mul_coeff_zero]
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  rw [det_gen] at h2
  have h3 := sq_dvd hg h2
  have h4 : A'.map (MvPolynomial.eval 0) ∣ X ^ n := by
    have := Polynomial.map_dvd (MvPolynomial.eval (0 : Fin n → ℂ)) ((dvd_mul_right _ _).trans hd)
    rw [← charpoly_map, gen_eval] at this
    have e : diagonal (0 : Fin n → ℂ) * g = 0 := by ext i j; simp
    simpa [e] using this
  have h5 : IsUnit (A'.map (MvPolynomial.eval 0)) := by
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X n).1 h4
    rcases i with _ | i
    · exact associated_one_iff_isUnit.1 (by simpa using hi)
    · exfalso
      have : X ∣ A'.map (MvPolynomial.eval 0) := (dvd_pow_self X i.succ_ne_zero).trans hi.symm.dvd
      rw [X_dvd_iff, coeff_map] at this
      exact h3 this
  have h6 : A' = 1 := by
    have := natDegree_eq_zero_of_isUnit h5
    rw [hm.natDegree_map] at this
    exact eq_one_of_monic_natDegree_zero hm this
  rw [← hA', h6, Polynomial.map_one, one_mul]
  exact isUnit_C.2 hl.isUnit

def Sep (M : ℕ) (γ : Fin n → ℂ) : Prop :=
  ∀ κ κ' : Fin n → ℕ, (∀ i, κ i < M) → (∀ i, κ' i < M) → ∏ i, γ i ^ κ i = ∏ i, γ i ^ κ' i → κ = κ'

lemma vanish {M : ℕ} {γ : Fin n → ℂ} (hγ : Sep M γ) (p : MvPolynomial (Fin n) ℂ) (hp : ∀ i, p.degreeOf i < M)
    (h : ∀ k < M ^ n, MvPolynomial.eval (fun i => γ i ^ k) p = 0) : p = 0 := by
  have hlt : ∀ m ∈ p.support, ∀ i, m i < M := fun m hm i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (hp i)
  have hc : p.support.card ≤ M ^ n := by
    have := Fintype.card_le_of_injective (fun (m : p.support) (i : Fin n) => (⟨m.1 i, hlt _ m.2 i⟩ : Fin M)) (by
      intro m m' e
      ext i
      simpa using congrFun e i)
    simpa using this
  let e := p.support.equivFin.symm
  have := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun j => ∏ i, γ i ^ (e j).1 i) (v := fun j => p.coeff (e j).1)
    (fun j j' hj => e.injective (Subtype.ext (DFunLike.coe_injective (hγ _ _ (hlt _ (e j).2) (hlt _ (e j').2) hj)))) (fun k => by
      rw [← h k (k.2.trans_le hc), MvPolynomial.eval_eq', ← Finset.sum_coe_sort p.support, ← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun i _ => pow_right_comm _ _ _)
  ext m
  by_contra hm
  have hm' : m ∈ p.support := by simpa using hm
  have := congrFun this (e.symm ⟨m, hm'⟩)
  simp at this
  exact hm (by simpa using this)

lemma count {L D : ℕ} (hL : 0 < L) {γ : Fin n → ℂ} (hγ : Sep (L + D) γ) (f : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0) (hD : f.totalDegree ≤ D) :
    L ^ n ≤ ((Finset.range ((L + D) ^ n)).filter fun k => MvPolynomial.eval (fun i => γ i ^ k) f ≠ 0).card := by
  set S := (Finset.range ((L + D) ^ n)).filter fun k => MvPolynomial.eval (fun i => γ i ^ k) f ≠ 0 with hS
  let ex : (Fin n → Fin L) → (Fin n →₀ ℕ) := fun a => Finsupp.equivFunOnFinite.symm fun i => a i
  have hex : Function.Injective ex := by
    intro a b e
    ext i
    simpa [ex] using DFunLike.congr_fun e i
  have li : LinearIndependent ℂ fun (a : Fin n → Fin L) (k : S) =>
      MvPolynomial.eval (fun i => γ i ^ k.1) (MvPolynomial.monomial (ex a) (1 : ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    let q : MvPolynomial (Fin n) ℂ := ∑ a, MvPolynomial.monomial (ex a) (c a)
    have hq : q * f = 0 := by
      refine vanish hγ _ (fun i => ?_) fun k hk => ?_
      · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans_lt
          (add_lt_add_of_lt_of_le ?_ ((MvPolynomial.degreeOf_le_totalDegree f i).trans hD))
        refine (MvPolynomial.degreeOf_sum_le _ _ _).trans_lt ((Finset.sup_lt_iff hL).2 fun b _ => ?_)
        by_cases hb : c b = 0
        · simpa [hb] using hL
        · rw [MvPolynomial.degreeOf_monomial_eq _ _ hb]
          simp [ex]
      · rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
        intro hk'
        have := congrFun hc ⟨k, by simp [hS, hk, hk']⟩
        simpa [q, MvPolynomial.eval_monomial] using this
    have hq0 : q = 0 := (mul_eq_zero.1 hq).resolve_right hf
    have := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff (ex a)) hq0
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hex.eq_iff] using this
  simpa using li.fintype_card_le_finrank

lemma nodup_of_smul {c : ℂ} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℂ) (h : (c • M).charpoly.roots.Nodup) :
    M.charpoly.roots.Nodup := by
  have h1 : ((c • M).charpoly.roots.map (c⁻¹ * ·)).Nodup := h.map (mul_right_injective₀ (inv_ne_zero hc))
  have h2 : (c • M).charpoly.roots.map (c⁻¹ * ·) ⊆ M.charpoly.roots := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    rw [mem_roots (charpoly_monic _).ne_zero, IsRoot, eval_charpoly] at hx ⊢
    have : scalar (Fin n) (c⁻¹ * x) - M = c⁻¹ • (scalar (Fin n) x - c • M) := by
      ext i j
      by_cases e : i = j <;> simp [e, diagonal_apply, mul_sub, hc]
    rw [this, det_smul, hx, mul_zero]
  rwa [← Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset h1).2 h2)]
  simp [IsAlgClosed.card_roots_eq_natDegree]

lemma exists_mul_eq_mul_diagonal (y : Matrix (Fin n) (Fin n) ℂ) (α : Fin n → ℂ) (hα : Function.Injective α)
    (h : ∀ i, y.charpoly.IsRoot (α i)) : ∃ U : Matrix (Fin n) (Fin n) ℂ, IsUnit U ∧ y * U = U * diagonal α := by
  have : ∀ i, ∃ v, Module.End.HasEigenvector (toLin' y) (α i) v := fun i =>
    Module.End.HasEigenvalue.exists_hasEigenvector (by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']; exact h i)
  choose v hv using this
  refine ⟨(Matrix.of v)ᵀ, linearIndependent_cols_iff_isUnit.1 (Module.End.eigenvectors_linearIndependent' _ α hα v hv), ?_⟩
  ext i j
  have := congrFun (hv j).apply_eq_smul i
  rw [mul_diagonal, mul_apply]
  simpa [mulVec, dotProduct, mul_comm] using this

open scoped Matrix.Norms.L2Operator in
lemma norm_root (y : unitaryGroup (Fin n) ℂ) {z : ℂ} (hz : y.val.charpoly.IsRoot z) : ‖z‖ = 1 :=
  spectrum.norm_eq_one_of_unitary (𝕜 := ℂ) y.2 (Matrix.mem_spectrum_iff_isRoot_charpoly.2 hz)

lemma sep_of_gen {M : ℕ} {α : Fin n → ℂ} (h1 : ∀ i, ‖α i‖ = 1) (h : Gen M (Finset.univ.val.map α)) :
    Sep M fun i => 2 * α i := by
  intro κ κ' hκ hκ' e
  have h0 : ∀ i, α i ≠ 0 := fun i e => by simpa [e] using h1 i
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at e
  have e1 : ∑ i, κ i = ∑ i, κ' i := by
    have := congrArg norm e
    simpa [h1] using this
  rw [e1] at e
  have e2 := mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) e
  by_contra hne
  refine h n α rfl (fun i => κ i - κ' i) (fun e => hne ?_) ?_ (fun i => ?_) ?_
  · ext i
    have := congrFun e i
    simp only [Pi.zero_apply] at this
    omega
  · rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast e1
  · have := hκ i
    have := hκ' i
    rw [abs_le]
    constructor <;> omega
  · simp only [zpow_sub₀ (h0 _), zpow_natCast, Finset.prod_div_distrib]
    rw [e2, div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i))]

lemma inj_of_sep {M : ℕ} (hM : 1 < M) {γ : Fin n → ℂ} (h : Sep M γ) : Function.Injective γ := by
  intro i j e
  have hb : ∀ i l : Fin n, (Pi.single i 1 : Fin n → ℕ) l < M := fun i l => by
    rw [Pi.single_apply]; split_ifs <;> omega
  have := h (Pi.single i 1) (Pi.single j 1) (hb i) (hb j) (by simp [Pi.single_apply, e])
  have := congrFun this i
  by_contra hne
  simp [hne] at this

lemma most {L : ℕ} (hL : 1 < L) (y g : unitaryGroup (Fin n) ℂ) (hy : Gen (L + (univ n).totalDegree) y.val.charpoly.roots) :
    L ^ n ≤ ((Finset.range ((L + (univ n).totalDegree) ^ n)).filter fun k => (y ^ k * g).val.charpoly.roots.Nodup).card := by
  obtain ⟨α, hα⟩ : ∃ α : Fin n → ℂ, Finset.univ.val.map α = y.val.charpoly.roots := by
    have hc : y.val.charpoly.roots.card = n := by simp [IsAlgClosed.card_roots_eq_natDegree]
    generalize y.val.charpoly.roots = s at hc
    induction s using Quotient.inductionOn with
    | h l =>
      obtain rfl : l.length = n := hc
      exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  have hr : ∀ i, y.val.charpoly.IsRoot (α i) := fun i =>
    isRoot_of_mem_roots (hα ▸ Multiset.mem_map_of_mem α (Finset.mem_univ_val i))
  have hs := sep_of_gen (fun i => norm_root y (hr i)) (hα ▸ hy)
  have hi : Function.Injective α := fun i j e => inj_of_sep (by omega) hs (by simp [e])
  obtain ⟨U, ⟨U, rfl⟩, hU⟩ := exists_mul_eq_mul_diagonal y.val α hi hr
  have hg : (U⁻¹.val * g.val * U.val).det ≠ 0 := by
    refine ((isUnit_iff_isUnit_det _).1 ((U⁻¹.isUnit.mul ?_).mul U.isUnit)).ne_zero
    exact (Unitary.toUnits g).isUnit
  refine (count (by omega) hs _ (disc_gen_ne hg) (deg_gen _)).trans (Finset.card_le_card ?_)
  refine Finset.monotone_filter_right _ fun k _ hk => ?_
  rw [← disc_map, gen_eval, Ne, disc_zero_iff, not_not] at hk
  have e1 : diagonal (fun i => (2 * α i) ^ k) = (2 : ℂ) ^ k • diagonal α ^ k := by
    rw [diagonal_pow, ← diagonal_smul]
    congr 1
    ext i
    simp [mul_pow]
  rw [e1, smul_mul_assoc] at hk
  have hk2 := nodup_of_smul (pow_ne_zero _ two_ne_zero) _ hk
  have e2 : U.val * diagonal α ^ k = y.val ^ k * U.val := (SemiconjBy.pow_right hU.symm k).eq
  rw [← mul_assoc, charpoly_mul_comm, ← mul_assoc, e2, mul_assoc, Units.mul_inv_cancel_left] at hk2
  simpa using hk2

lemma exists_L (n D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ L : ℕ, 1 < L ∧ (1 - ε) * ((L + D : ℕ) : ℝ) ^ n ≤ (L : ℝ) ^ n := by
  have h := (tendsto_natCast_div_add_atTop (D : ℝ)).pow n
  rw [one_pow] at h
  obtain ⟨L, h1, h2⟩ := ((eventually_gt_atTop 1).and (h.eventually_const_lt (sub_lt_self 1 hε))).exists
  refine ⟨L, h1, ?_⟩
  have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  rw [div_pow, lt_div_iff₀ (by positivity)] at h2
  exact_mod_cast h2.le

end Simple
open Simple

theorem s_simple : St_simple := by
  intro n ε hε
  obtain ⟨L, hL, hLε⟩ := exists_L n (univ n).totalDegree hε
  refine ⟨L + (univ n).totalDegree, fun G _ _ _ _ _ _ _ _ μ _ _ σ y hy => ?_⟩
  set K := (L + (univ n).totalDegree) ^ n with hK
  have hK0 : (0 : ℝ) < K := by
    have : 0 < K := pow_pos (by omega) _
    exact_mod_cast this
  let A : Set G := {g | (eig σ g).Nodup}
  have hA : MeasurableSet A := by
    have : A = {g | disc (σ g).val ≠ 0} := by
      ext g
      simp [A, disc_zero_iff, eig]
    rw [this]
    exact (isOpen_ne_fun (disc_cont.comp (continuous_subtype_val.comp σ.continuous_toFun)) continuous_const).measurableSet
  have hm : ∀ k : ℕ, MeasurableSet ((y ^ k * ·) ⁻¹' A) := fun k => hA.preimage (measurable_const_mul _)
  have hi : ∀ k : ℕ, Integrable (((y ^ k * ·) ⁻¹' A).indicator (1 : G → ℝ)) μ := fun k => (integrable_const 1).indicator (hm k)
  have h1 : ∫ g, ∑ k ∈ Finset.range K, ((y ^ k * ·) ⁻¹' A).indicator (1 : G → ℝ) g ∂μ = K * μ.real A := by
    rw [integral_finsetSum _ fun k _ => hi k]
    simp [integral_indicator_one (hm _), Measure.real, measure_preimage_mul]
  have h2 : (L : ℝ) ^ n ≤ K * μ.real A := by
    rw [← h1]
    refine le_trans (by simp) (integral_mono (integrable_const ((L : ℝ) ^ n)) (integrable_finsetSum _ fun k _ => hi k) fun g => ?_)
    have := most hL (σ y) (σ g) hy
    rw [Finset.card_filter] at this
    have h3 : ((L ^ n : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 this
    push_cast at h3
    refine h3.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    have e : g ∈ (y ^ k * ·) ⁻¹' A ↔ (σ y ^ k * σ g).val.charpoly.roots.Nodup := by
      rw [← map_pow, ← map_mul]
      rfl
    by_cases hk : g ∈ (y ^ k * ·) ⁻¹' A
    · rw [Set.indicator_of_mem hk, Pi.one_apply]
      exact if_pos (e.1 hk)
    · rw [Set.indicator_of_notMem hk]
      exact if_neg fun h => hk (e.2 h)
  have h4 : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
  have h5 : (1 - ε) * K ≤ μ.real A * K := by
    rw [mul_comm (μ.real A)]
    exact le_trans (by rw [hK]; exact_mod_cast hLε) h2
  have h6 := le_of_mul_le_mul_right h5 hK0
  change μ.real Aᶜ ≤ ε
  linarith

end UnramifiedPlaces.PotentialAutomorphy
