import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ChartDerivatives

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.D
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {y : Fin n → ℂ}

theorem function_is_analytic (h : Pre Φ) (hy : y ∈ Φ.T) (i) : AnalyticEverywhere (Φ.θ i y) := fun z =>
  AnalyticAt.comp (f := fun z => (y, z)) (h.an.2.2 i _ ⟨hy, trivial⟩) (analyticAt_const.prod analyticAt_id)

theorem analytic_foldr_partialDeriv {f : Fn g} (hf : AnalyticEverywhere f) (L : List (Fin g)) : AnalyticEverywhere (L.foldr pd f) := by
  induction L with
  | nil => exact hf
  | cons k L ih => exact ih.pd k

theorem fold_sum {J : Type} [Fintype J] {G : J → Fn g} (hG : ∀ j, AnalyticEverywhere (G j)) (c : J → ℂ) (L : List (Fin g)) :
    L.foldr pd (fun z => ∑ j, c j * G j z) = fun z => ∑ j, c j * L.foldr pd (G j) z := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    funext z
    rw [List.foldr_cons, ih]
    simpa using partialDeriv_linearRelation (f := fun z => ∑ j, c j * L.foldr pd (G j) z) (A := 1) (B := c)
      (fun z => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analytic_foldr_partialDeriv (hG j) L z))
      (fun j => analytic_foldr_partialDeriv (hG j) L) (by simp) k z

variable (Φ) in
def J2 : Prop := (∀ i, (fun y => Φ.θ i y 0) ∈ RegularFunctionSubring Φ) ∧ (∀ i k, (fun y => pd k (Φ.θ i y) 0) ∈ RegularFunctionSubring Φ) ∧
  (∀ i k l, (fun y => pd k (pd l (Φ.θ i y)) 0) ∈ RegularFunctionSubring Φ) ∧ (fun _ => 2⁻¹) ∈ RegularFunctionSubring Φ

theorem j2_of {l} (b : Bas Φ l) (R : Rel Φ Φ.Reg) (N : Nrm Φ) : J2 Φ := by
  obtain ⟨c, r, e⟩ := R.1
  refine ⟨fun i => ⟨c i, fun y t => (e y t).1 i⟩, fun i k => ?_, fun i k l => ?_, ?_⟩
  · obtain ⟨c, _, e⟩ := N.2 i k k
    exact ⟨c, fun y t => (e y t).1⟩
  · obtain ⟨_, c, e⟩ := N.2 i k l
    exact ⟨c, fun y t => (e y t).2⟩
  · obtain ⟨m, hm⟩ := (dvd_mul_right 2 l).trans b.b_dvd.2.2.1
    have b0 := b.b_dvd.2.1
    have : (2⁻¹ : ℂ) ∈ IntegersAwayFrom₂ K₀ Φ.b := by
      have m0 : (m : ℂ) ≠ 0 := by rintro k; simp_all
      have e : (2⁻¹ : ℂ) = m * (Φ.b : ℂ)⁻¹ := by rw [hm]; push_cast; field_simp
      rw [e]
      exact mul_mem (natCast_mem _ m) (Subring.subset_closure (.inl rfl))
    exact mem_regularOnBase_of_regular (Φ.Reg.algebraMap_mem ⟨_, this⟩)

variable (Φ) in
def WronskianAuxCondition (F : (Fin n → ℂ) → Fn g) : Prop :=
  ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, F y z = ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)

theorem quadratic_iteratedDeriv_reflectedProduct (h : Pre Φ) (R : Rel Φ Φ.Reg) (L : List (Fin g)) {a : Fn n} (ha : a ∈ RegularFunctionSubring Φ)
    (k : ∀ s t, (fun y => L.foldr pd (fun w => Φ.θ s y w * Φ.θ t y w) 0) ∈ RegularFunctionSubring Φ) (i j) :
    WronskianAuxCondition Φ fun y z => a y * L.foldr pd (reflectedProduct (Φ.θ i y) (Φ.θ j y) z) 0 := by
  obtain ⟨c, e⟩ := R.2.2 i j
  obtain ⟨a', ha⟩ := ha
  choose d hd using k
  refine ⟨fun p => ∑ s, ∑ t, a' * ⟨_, (c (p.1, p.2, s, t)).2⟩ * d s t, fun y hy z => ?_⟩
  have : reflectedProduct (Φ.θ i y) (Φ.θ j y) z = fun w => ∑ s, ((c s).1 y * (Φ.θ s.1 y z * Φ.θ s.2.1 y z)) * (Φ.θ s.2.2.1 y w * Φ.θ s.2.2.2 y w) :=
    funext fun w => by simp only [reflectedProduct, e y hy, mul_assoc]
  simp only [this]
  rw [fold_sum fun s w => (function_is_analytic h hy _ w).fun_mul (function_is_analytic h hy _ w)]
  simp only [Fintype.sum_prod_type, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum,
    MulMemClass.coe_mul, Pi.mul_apply, ← fun s t => hd s t y hy, ha y hy]
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

section
variable (h : Pre Φ) (R : Rel Φ Φ.Reg) (J : J2 Φ)
include h R J
theorem quadratic_wronskian (k i j) : WronskianAuxCondition Φ fun y z => pd k (Φ.θ i y) z * Φ.θ j y z - Φ.θ i y z * pd k (Φ.θ j y) z := by
  obtain ⟨c, e⟩ := quadratic_iteratedDeriv_reflectedProduct h R [k] (one_mem _) (fun s t => regularOnBase_congr (add_mem (mul_mem (J.2.1 s k) (J.1 t)) (mul_mem (J.1 s) (J.2.1 t k)))
    fun y hy => partialDeriv_mul (function_is_analytic h hy s 0).differentiableAt (function_is_analytic h hy t 0).differentiableAt k) i j
  exact ⟨c, fun y hy z => by simpa [partialDeriv_reflectedProduct_zero (function_is_analytic h hy i) (function_is_analytic h hy j)] using e y hy z⟩

theorem quadratic_second_order_wronskian (k l i j) : WronskianAuxCondition Φ fun y z => 2⁻¹ * (pd k (pd l (Φ.θ i y)) z * Φ.θ j y z - pd l (Φ.θ i y) z * pd k (Φ.θ j y) z
      - (pd k (Φ.θ i y) z * pd l (Φ.θ j y) z - Φ.θ i y z * pd k (pd l (Φ.θ j y)) z)) := by
  obtain ⟨c, e⟩ := quadratic_iteratedDeriv_reflectedProduct h R [k, l] J.2.2.2 (fun s t => regularOnBase_congr (add_mem (add_mem (mul_mem (J.2.2.1 s k l) (J.1 t))
    (mul_mem (J.2.1 s l) (J.2.1 t k))) (add_mem (mul_mem (J.2.1 s k) (J.2.1 t l)) (mul_mem (J.1 s) (J.2.2.1 t k l)))) fun y hy => by
      have a := fun s z => (function_is_analytic h hy s z).differentiableAt
      have b := fun s => ((function_is_analytic h hy s).pd l 0).differentiableAt
      simp only [List.foldr, funext fun z => partialDeriv_mul (a s z) (a t z) l]
      rw [partialDeriv_add ((b s).fun_mul (a t 0)) ((a s 0).fun_mul (b t)), partialDeriv_mul (b s) (a t 0), partialDeriv_mul (a s 0) (b t)]
      rfl) i j
  exact ⟨c, fun y hy z => by simpa only [List.foldr, partialDeriv_partialDeriv_reflectedProduct_zero (function_is_analytic h hy i) (function_is_analytic h hy j)] using e y hy z⟩

theorem quadratic_logHessian_numerator (k l i) : WronskianAuxCondition Φ fun y z => Φ.θ i y z * pd k (pd l (Φ.θ i y)) z - pd k (Φ.θ i y) z * pd l (Φ.θ i y) z := by
  obtain ⟨c, e⟩ := quadratic_second_order_wronskian h R J k l i i
  exact ⟨c, fun y hy z => by rw [← e y hy z]; ring⟩
end

variable (Φ) in
def GermsAtOrigin (S : Subring ((Fin n → ℂ) → Fn g)) : Subring ((Fin n → ℂ) → Fn g) where
  carrier := {F | ∃ G ∈ S, ∀ y ∈ Φ.T, F y =ᶠ[𝓝 0] G y}
  mul_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, mul_mem p r, fun y t => (q y t).mul (s y t)⟩
  add_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, add_mem p r, fun y t => (q y t).add (s y t)⟩
  neg_mem' := fun ⟨_, p, q⟩ => ⟨_, neg_mem p, fun y t => (q y t).neg⟩
  one_mem' := ⟨1, one_mem _, fun _ _ => .rfl⟩
  zero_mem' := ⟨0, zero_mem _, fun _ _ => .rfl⟩
theorem gm_congr {S F G} (h : G ∈ GermsAtOrigin Φ S) (e : ∀ y ∈ Φ.T, F y =ᶠ[𝓝 0] G y) : F ∈ GermsAtOrigin Φ S :=
  h.imp fun _ k => ⟨k.1, fun y t => (e y t).trans (k.2 y t)⟩

theorem jets (h : Pre Φ) (R : Rel Φ Φ.Reg) (J : J2 Φ) (i) (L : List (Fin g)) : (fun y => L.foldr pd (Φ.θ i y) 0) ∈ RegularFunctionSubring Φ := by
  obtain ⟨c, r, e⟩ := R.1
  let u : (Fin n → ℂ) → Fn g := fun y z => ∑ j, (r j).1 y * Φ.θ j y z
  have u0 : ∀ y ∈ Φ.T, u y 0 = 1 := fun y t => by simp only [u, (e y t).1, (e y t).2]
  have ua : ∀ y ∈ Φ.T, AnalyticEverywhere (u y) := fun y t z => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (function_is_analytic h t j z)
  have un : ∀ y ∈ Φ.T, ∀ᶠ z in 𝓝 0, u y z ≠ 0 := fun y t => (ua y t 0).continuousAt.eventually_ne (by simp [u0 y t])
  let S := Subring.closure {G : (Fin n → ℂ) → Fn g | (∃ f ∈ RegularFunctionSubring Φ, G = fun y _ => f y) ∨ (∃ i, G = Φ.θ i) ∨
    (∃ i k, G = fun y => pd k (Φ.θ i y)) ∨ G = fun y z => (u y z)⁻¹}
  have m : ∀ G ∈ S, G ∈ GermsAtOrigin Φ S := fun G k => ⟨G, k, fun _ _ => .rfl⟩
  have m0 : ∀ f ∈ RegularFunctionSubring Φ, (fun y _ => f y) ∈ GermsAtOrigin Φ S := fun f k => m _ (Subring.subset_closure (.inl ⟨f, k, rfl⟩))
  have mr := fun j => m0 _ (mem_regularOnBase_of_regular (r j).2)
  have m1 : ∀ i, Φ.θ i ∈ GermsAtOrigin Φ S := fun i => m _ (Subring.subset_closure (.inr (.inl ⟨i, rfl⟩)))
  have m2 : ∀ i k, (fun y => pd k (Φ.θ i y)) ∈ GermsAtOrigin Φ S := fun i k => m _ (Subring.subset_closure (.inr (.inr (.inl ⟨i, k, rfl⟩))))
  have m3 : (fun y z => (u y z)⁻¹) ∈ GermsAtOrigin Φ S := m _ (Subring.subset_closure (.inr (.inr (.inr rfl))))
  have dv : ∀ F : (Fin n → ℂ) → Fn g, F * u ∈ GermsAtOrigin Φ S → F ∈ GermsAtOrigin Φ S := fun F k =>
    gm_congr (mul_mem k m3) fun y t => (un y t).mono fun z k => by simp [k]
  have m4 : ∀ k l i, (fun y => pd k (pd l (Φ.θ i y))) ∈ GermsAtOrigin Φ S := fun k l => by
    let H : Φ.ι → (Fin n → ℂ) → Fn g := fun i y => pd k (pd l (Φ.θ i y))
    let ρ : Φ.ι → (Fin n → ℂ) → Fn g := fun j y _ => (r j).1 y
    have eu : u = ∑ j, ρ j * Φ.θ j := by funext y z; simp [u, ρ]
    have a : ∀ i j, H i * Φ.θ j + Φ.θ i * H j ∈ GermsAtOrigin Φ S := fun i j => by
      obtain ⟨c, e⟩ := quadratic_second_order_wronskian h R J k l i j
      have q := sum_mem (t := Finset.univ) fun p _ => mul_mem (m0 _ (mem_regularOnBase_of_regular (c p).2)) (mul_mem (m1 p.1) (m1 p.2))
      refine gm_congr (add_mem (add_mem q q) (add_mem (mul_mem (m2 i l) (m2 j k)) (mul_mem (m2 i k) (m2 j l))))
        fun y t => .of_forall fun z => ?_
      simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, ← e y t z, H]
      ring
    have b : ∀ i, H i * u + Φ.θ i * ∑ j, ρ j * H j ∈ GermsAtOrigin Φ S := fun i => by
      convert sum_mem (t := Finset.univ) fun j _ => mul_mem (mr j) (a i j) using 1
      simp only [eu, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [ρ]; ring
    have d : ∑ j, ρ j * H j ∈ GermsAtOrigin Φ S := dv _ (by
      convert mul_mem (m0 _ J.2.2.2) (sum_mem (t := Finset.univ) fun i _ => mul_mem (mr i) (b i)) using 1
      simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [← eu]
      funext y z
      simp only [Pi.add_apply, Pi.mul_apply, ρ]
      ring)
    exact fun i => dv _ (by simpa using sub_mem (b i) (mul_mem (m1 i) d))
  have A : ∀ G ∈ S, (∀ y ∈ Φ.T, AnalyticAt ℂ (G y) 0) ∧ (fun y => G y 0) ∈ RegularFunctionSubring Φ ∧ ∀ k, (fun y => pd k (G y)) ∈ GermsAtOrigin Φ S := by
    have c0 : ∀ f ∈ RegularFunctionSubring Φ, (∀ y ∈ Φ.T, AnalyticAt ℂ (fun _ : Fin g → ℂ => f y) 0) ∧ f ∈ RegularFunctionSubring Φ ∧
        ∀ k, (fun y => pd k fun _ => f y) ∈ GermsAtOrigin Φ S := fun f k =>
      ⟨fun _ _ => analyticAt_const, k, fun k => gm_congr (zero_mem _) fun y t => .of_forall fun z => by simp [pd]⟩
    intro G hG
    induction hG using Subring.closure_induction with
    | mem G k =>
      rcases k with ⟨f, k, rfl⟩ | ⟨i, rfl⟩ | ⟨i, k, rfl⟩ | rfl
      · exact c0 f k
      · exact ⟨fun y t => function_is_analytic h t i 0, J.1 i, m2 i⟩
      · exact ⟨fun y t => (function_is_analytic h t i).pd k 0, J.2.1 i k, fun l => m4 l k i⟩
      · refine ⟨fun y t => (ua y t 0).inv (by simp [u0 y t]), regularOnBase_congr (one_mem _) fun y t => by simp [u0 y t], fun k => ?_⟩
        refine gm_congr (neg_mem (mul_mem (pow_mem m3 2) (sum_mem (t := Finset.univ) fun j _ => mul_mem (mr j) (m2 j k))))
          fun y t => (un y t).mono fun z hz => ?_
        have e1 : pd k (u y) z = _ := congrFun (fold_sum (function_is_analytic h t) (fun j => (r j).1 y) [k]) z
        have e2 : HasFDerivAt (fun z => (u y z)⁻¹) _ z := (hasDerivAt_inv hz).comp_hasFDerivAt z ((ua y t).has z)
        simp only [List.foldr] at e1
        simp only [Pi.neg_apply, Pi.mul_apply, Finset.sum_apply, ← e1, Pi.pow_apply]
        simp [pd, e2.fderiv]
    | zero => exact c0 0 (zero_mem _)
    | one => exact c0 1 (one_mem _)
    | add F G _ _ a b =>
      refine ⟨fun y t => (a.1 y t).add (b.1 y t), add_mem a.2.1 b.2.1, fun k => gm_congr (add_mem (a.2.2 k) (b.2.2 k)) fun y t => ?_⟩
      filter_upwards [(a.1 y t).eventually_analyticAt, (b.1 y t).eventually_analyticAt] with z p q
      exact partialDeriv_add p.differentiableAt q.differentiableAt k
    | neg F _ a =>
      exact ⟨fun y t => (a.1 y t).neg, neg_mem a.2.1, fun k => gm_congr (neg_mem (a.2.2 k)) fun y t => .of_forall fun z => by
        simp [pd, fderiv_neg]⟩
    | mul F G f1 g1 a b =>
      refine ⟨fun y t => (a.1 y t).mul (b.1 y t), mul_mem a.2.1 b.2.1, fun k => gm_congr
        (add_mem (mul_mem (a.2.2 k) (m _ g1)) (mul_mem (m _ f1) (b.2.2 k))) fun y t => ?_⟩
      filter_upwards [(a.1 y t).eventually_analyticAt, (b.1 y t).eventually_analyticAt] with z p q
      exact partialDeriv_mul p.differentiableAt q.differentiableAt k
  have B : (fun y => L.foldr pd (Φ.θ i y)) ∈ GermsAtOrigin Φ S := by
    induction L with
    | nil => exact m1 i
    | cons k L ih =>
      obtain ⟨G, p, q⟩ := ih
      exact gm_congr ((A G p).2.2 k) fun y t => ((q y t).fderiv (𝕜 := ℂ)).mono fun z e => DFunLike.congr_fun e _
  obtain ⟨G, p, q⟩ := B
  exact regularOnBase_congr (A G p).2.1 fun y t => (q y t).eq_of_nhds

end MumfordTateTateForms.LG.LevelRing.D
