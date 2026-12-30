import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.ResidueSymbol

noncomputable section
open Matrix Filter Topology Function

namespace ArtinSoluble.Z.K.Fr
variable {J : Type} [Fintype J] {x y : J → ℂ}

def AnalyticAtSubalgebra (x : J → ℂ) : Subalgebra ℂ ((J → ℂ) → ℂ) where
  carrier := {F | AnalyticAt ℂ F x}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const

theorem an (F : AnalyticAtSubalgebra x) : AnalyticAt ℂ F.1 x := F.2

def Og (x : J → ℂ) : Type := AnalyticAtSubalgebra x ⧸ RingHom.ker ((Germ.coeRingHom (𝓝 x)).comp (AnalyticAtSubalgebra x).val.toRingHom)
deriving CommRing, Algebra ℂ

def gm : AnalyticAtSubalgebra x →ₐ[ℂ] Og x := Ideal.Quotient.mkₐ ℂ _

theorem gm_surj : Surjective (gm (x := x)) := Ideal.Quotient.mk_surjective

theorem gm_eq {F G : AnalyticAtSubalgebra x} : gm F = gm G ↔ ∀ᶠ z in 𝓝 x, F.1 z = G.1 z :=
  Ideal.Quotient.eq.trans ((RingHom.sub_mem_ker_iff _).trans Germ.coe_eq)

theorem exists_comp {f : (J → ℂ) → J → ℂ} (h : AnalyticAt ℂ f y) (e : f y = x) :
    ∃ φ : Og x →ₐ[ℂ] Og y, ∀ (F : AnalyticAtSubalgebra x) (G : AnalyticAtSubalgebra y), (∀ z, F.1 (f z) = G.1 z) → φ (gm F) = gm G := by
  subst e
  let c : AnalyticAtSubalgebra (f y) →ₐ[ℂ] AnalyticAtSubalgebra y := ⟨⟨⟨⟨fun F => ⟨F.1 ∘ f, (an F).comp h⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  exact ⟨Ideal.Quotient.liftₐ _ (gm.comp c) fun F m => (gm_eq (F := c F) (G := 0)).2 (h.continuousAt.eventually (Germ.coe_eq.1 m)),
    fun F G k => (gm_eq (F := c F)).2 (.of_forall k)⟩

theorem analyticAt_coord_sub (j : J) : AnalyticAt ℂ (fun z : J → ℂ => z j - x j) x :=
  ((ContinuousLinearMap.proj j : (J → ℂ) →L[ℂ] ℂ).analyticAt x).sub analyticAt_const

variable (x) in
@[simps] def W (j : J) : AnalyticAtSubalgebra x := ⟨fun z => z j - x j, analyticAt_coord_sub j⟩

abbrev Ent : Type := {f : ℂ → ℂ // Differentiable ℂ f}

variable (x) in
@[simps] def one (j : J) (f : Ent) : AnalyticAtSubalgebra x := ⟨fun z => f.1 (z j - x j), (f.2.analyticAt _).comp (analyticAt_coord_sub j)⟩

variable (x) in
def ExponentialGerm (u : J → ℂ) : AnalyticAtSubalgebra x := ∏ j, one x j ⟨fun t => Complex.exp (-u j * t), by fun_prop⟩

theorem Ex_apply (u z) : (ExponentialGerm x u).1 z = Complex.exp (-(u ⬝ᵥ (z - x))) := by simp [ExponentialGerm, ← Complex.exp_sum, dotProduct]

variable [DecidableEq J]

theorem hadamard (F : AnalyticAtSubalgebra x) : ∃ G : J → AnalyticAtSubalgebra x, (∀ j, (G j).1 x = fderiv ℂ F.1 x (Pi.single j 1)) ∧
    ∑ j, gm (G j) * gm (W x j) = gm F - F.1 x • 1 := by
  obtain ⟨p, r, h⟩ := an F
  have k := (p.shift.hasFPowerSeriesOnBall (by simpa using h.radius_pos)).comp_sub x
  rw [zero_add] at k
  generalize (fun z => p.shift.sum (z - x)) = g at k
  refine ⟨fun j => ⟨fun z => g z (Pi.single j 1),
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : J → ℂ)).analyticAt _).comp k.analyticAt⟩, fun j => ?_, ?_⟩
  · rw [h.hasFPowerSeriesAt.fderiv_eq]; exact congrArg (· (Pi.single j 1)) (k.coeff_zero 0).symm
  rw [← _root_.map_one gm]
  simp only [← _root_.map_mul, ← map_sum, ← _root_.map_smul, ← _root_.map_sub, gm_eq]
  filter_upwards [h.eventually_hasSum_sub, k.eventually_hasSum_sub] with z a b
  have e : g z (z - x) = F.1 z - F.1 x := (b.mapL (ContinuousLinearMap.apply ℂ ℂ (z - x))).unique (by
    have := (hasSum_nat_add_iff' 1).2 a
    rw [Finset.sum_range_one, h.coeff_zero] at this
    exact this.congr_fun fun n => congrArg (p (n + 1)) (Fin.snoc_init_self fun _ => z - x))
  rw [pi_eq_sum_univ' (z - x)] at e
  simpa [mul_comm] using e

theorem exists_der (j : J) : ∃ D : Derivation ℂ (Og x) (Og x),
    ∀ i f, D (gm (one x i f)) = if i = j then gm (one x i ⟨_, f.2.deriv⟩) else 0 := by
  obtain ⟨d, hd⟩ : ∃ d : AnalyticAtSubalgebra x → AnalyticAtSubalgebra x, ∀ F z, (d F).1 z = fderiv ℂ F.1 z (Pi.single j 1) :=
    ⟨fun F => ⟨_, ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : J → ℂ)).analyticAt _).comp (an F).fderiv⟩, fun _ _ => rfl⟩
  obtain ⟨D, e⟩ : ∃ D : Og x → Og x, ∀ F, D (gm F) = gm (d F) := ⟨gm ∘ d ∘ surjInv gm_surj, fun F => gm_eq.2
    ((EventuallyEq.fderiv (𝕜 := ℂ) (gm_eq.1 (surjInv_eq gm_surj (gm F)))).mono fun z h => by simp [hd, h])⟩
  have df : ∀ F : AnalyticAtSubalgebra x, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ F.1 z := fun F => (an F).eventually_analyticAt.mono fun _ h => h.differentiableAt
  refine ⟨.mk' ⟨⟨D, gm_surj.forall₂.2 fun F G => ?_⟩, fun c => gm_surj.forall.2 fun F => ?_⟩ (gm_surj.forall₂.2 fun F G => ?_),
    fun i f => (e _).trans ?_⟩
  · simp only [← _root_.map_add, e, gm_eq]
    filter_upwards [df F, df G] with z a b; simp [hd, fderiv_add a b]
  · simp only [← _root_.map_smul, e, gm_eq]
    filter_upwards [df F] with z a; simp [hd, fderiv_const_smul a]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, ← _root_.map_mul, ← _root_.map_add, e, gm_eq]
    filter_upwards [df F, df G] with z a b; simp [hd, fderiv_mul a b]
  rw [← _root_.map_zero gm, ← apply_ite]
  refine gm_eq.2 (.of_forall fun z => ?_)
  have : HasFDerivAt (one x i f).1 _ z := (f.2 _).hasDerivAt.comp_hasFDerivAt z ((hasFDerivAt_apply (𝕜 := ℂ) i z).sub_const (x i))
  rw [hd, this.fderiv]; split_ifs with h <;> simp [h]

theorem exists_coeff (m : J → ℕ) : ∃ t : Og x →ₗ[ℂ] ℂ, (∀ j g, t (g * gm (W x j) ^ (m j + 1)) = 0) ∧
    ∀ f : J → Ent, t (∏ j, gm (one x j (f j))) = ∏ j, iteratedDeriv (m j) (f j).1 0 := by
  obtain ⟨s, rfl⟩ : ∃ s : Multiset J, (s.count ·) = m := ⟨(Finsupp.equivFunOnFinite.symm m).toMultiset, by simp⟩
  induction s using Multiset.induction with
  | empty =>
    obtain ⟨t, e⟩ : ∃ t : Og x →ₐ[ℂ] ℂ, ∀ F, t (gm F) = F.1 x :=
      ⟨Ideal.Quotient.liftₐ _ ((Pi.evalAlgHom ℂ _ x).comp (AnalyticAtSubalgebra x).val) fun F m => (Germ.coe_eq.1 m).eq_of_nhds, fun _ => rfl⟩
    exact ⟨t.toLinearMap, by simp [e]⟩
  | cons j s ih =>
    obtain ⟨t, a, b⟩ := ih
    obtain ⟨D, hD⟩ := exists_der (x := x) j
    refine ⟨t ∘ₗ D.toLinearMap, fun i g => ?_, fun f => ?_⟩
    · obtain rfl | h := eq_or_ne i j
      · refine (congrArg t ?_).trans (a i (g * (s.count i + 2) * D (gm (W x i)) + gm (W x i) * D g))
        simp; ring
      · refine (congrArg t ?_).trans (a i (D g))
        simp [h, show D (gm (W x i)) = 0 from (hD i ⟨_, differentiable_id⟩).trans (if_neg h), mul_comm]
    have z : D (∏ i ∈ {j}ᶜ, gm (one x i (f i))) = 0 :=
      Finset.prod_induction _ (D · = 0) (by simp +contextual) (by simp) (by simp +contextual [hD])
    refine (congrArg t ?_).trans ((b (update f j ⟨_, (f j).2.deriv⟩)).trans ?_) <;>
      simp only [Fintype.prod_eq_mul_prod_compl j, update_self]
    · rw [Derivation.coeFn_coe, D.leibniz, z, smul_zero, zero_add, hD, if_pos rfl, smul_eq_mul, mul_comm]
      exact congrArg _ (Finset.prod_congr rfl (by simp +contextual))
    · rw [Multiset.count_cons_self, iteratedDeriv_succ']
      exact congrArg _ (Finset.prod_congr rfl (by simp +contextual))

variable (x) in
theorem exists_top (r : ℕ) : ∃ t : Og x →ₗ[ℂ] ℂ, (∀ j g, t (g * gm (W x j) ^ (r + 1)) = 0) ∧
    ∀ k u, t (mon (gm ∘ W x) k * gm (ExponentialGerm x u)) = ∏ j, r.choose (k j) * (k j).factorial * (-u j) ^ (r - k j) / r.factorial := by
  obtain ⟨t, a, b⟩ := exists_coeff (x := x) fun _ => r
  refine ⟨(∏ _ : J, (r.factorial : ℂ))⁻¹ • t, by simp [a], fun k u => ?_⟩
  rw [Finset.prod_div_distrib, div_eq_inv_mul, ExponentialGerm, map_prod, mon, ← Finset.prod_mul_distrib]
  simp only [Function.comp, ← _root_.map_pow, ← _root_.map_mul]
  refine congrArg (_ * ·) ((b fun j => ⟨fun t => t ^ k j * Complex.exp (-u j * t), by fun_prop⟩).trans (Finset.prod_congr rfl fun j _ => ?_))
  dsimp only
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_cexp_const_mul, iteratedDeriv_fun_pow_zero]
  simp +contextual [Nat.choose_eq_zero_of_lt]

variable (x) in
def co : Coord J (Og x) where
  w := gm ∘ W x
  top r := (exists_top x r).choose
  top_mem {r F} h := by obtain ⟨c, rfl⟩ := mem_spanRange_iff.1 h; rw [map_sum]; exact Finset.sum_eq_zero fun _ _ => (exists_top x r).choose_spec.1 _ _
  top_mon r k := by
    have := (exists_top x r).choose_spec.2 k 0
    rw [show ExponentialGerm x 0 = 1 by ext; simp [Ex_apply], _root_.map_one, mul_one] at this
    rw [this]
    split_ifs with h
    · simp [h, Nat.factorial_ne_zero]
    obtain ⟨j, h⟩ := not_forall.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [Nat.choose_eq_zero_iff]; omega
  had := gm_surj.forall.2 fun F => ⟨_, mem_spanRange_iff.2 ⟨_, (hadamard F).choose_spec.2⟩⟩
  scale := (exists_comp (x := x) (y := x) (f := fun z => z + z - x) (by fun_prop) (by simp)).imp fun s h j =>
    (h _ ((2 : ℂ) • W x j) fun z => by simp; ring).trans (_root_.map_smul ..)

theorem co_w : (co x).w = gm ∘ W x := rfl

theorem top_exp {r : ℕ} {m : J → ℕ} (h : ∀ j, m j ≤ r) (u) :
    (∏ j, (-1) ^ m j * ((m j).factorial : ℂ)) * (co x).top r (mon (co x).w (r - m ·) * gm (ExponentialGerm x u)) = ∏ j, u j ^ m j := by
  refine (congrArg _ ((exists_top x r).choose_spec.2 _ u)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := by simp [Nat.factorial_ne_zero]
  rw [Nat.choose_symm (h j), Nat.cast_choose _ (h j), Nat.sub_sub_self (h j)]
  conv_rhs => rw [← neg_neg (u j), neg_pow]
  field_simp [this]

end ArtinSoluble.Z.K.Fr
