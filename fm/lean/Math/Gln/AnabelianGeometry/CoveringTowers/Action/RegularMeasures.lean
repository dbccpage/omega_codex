import Gln.AnabelianGeometry.CoveringTowers.Action.Rees
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Integral

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

open Iwasawa Topology

theorem isLocallyConstant_curry {T K A : Type} [TopologicalSpace T] [TopologicalSpace K] [CompactSpace K]
    {f : T × K → A} (hf : IsLocallyConstant f) : IsLocallyConstant fun t x => f (t, x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun t' x => f (t', x) = f (t, x))
    fun x _ => ?_).mono fun _ h => funext fun x => h x trivial
  filter_upwards [hf.eventually_eq (t, x), (hf.comp_continuous
    (f := fun z : T × K => (t, z.2)) (by fun_prop)).eventually_eq (t, x)] with z h h' using h.trans h'.symm

variable {p : ℕ} [Fact p.Prime] {D Y : Type} [Group D] [Group Y] [TopologicalSpace Y]
  [IsTopologicalGroup Y] [CompactSpace Y] [MulAction D Y] {S : Set D} {Z : Set Y}

structure IsTestFunction (S : Set D) (Z : Set Y) (f : C(Y, ℤ_[p])) : Prop where
  isLocallyConstant : IsLocallyConstant f
  invariant : ∀ d ∈ S, ∀ y, f (d • y) = f y
  eq_zero : ∀ y ∈ Z, f y = 0

variable (p S Z) in
def testAnnihilator : Submodule ℤ_[p] (Iwasawa p Y) :=
  ⨅ (f : C(Y, ℤ_[p])) (_ : IsTestFunction S Z f), LinearMap.ker (integral p f).toLinearMap

theorem mem_testAnnihilator {a : Iwasawa p Y} :
    a ∈ testAnnihilator p S Z ↔ ∀ f : C(Y, ℤ_[p]), IsTestFunction S Z f → integral p f a = 0 := by
  simp [testAnnihilator]

theorem isClosed_testAnnihilator : IsClosed (testAnnihilator p S Z : Set (Iwasawa p Y)) := by
  simp only [testAnnihilator, Submodule.coe_iInf]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => (integral p f).isClosed_ker

theorem of_mem_testAnnihilator {y : Y} (hy : y ∈ Z) : of p y ∈ testAnnihilator p S Z :=
  mem_testAnnihilator.2 fun f hf => (integral_of f y).trans (hf.eq_zero y hy)

theorem of_sub_mem_testAnnihilator {d : D} (hd : d ∈ S) (y : Y) :
    of p (d • y) - of p y ∈ testAnnihilator p S Z :=
  mem_testAnnihilator.2 fun f hf => by simp [hf.invariant d hd]

theorem testAnnihilator_le_of_isOpen {J : Submodule ℤ_[p] (Iwasawa p Y)}
    (hJ : IsOpen (J : Set (Iwasawa p Y))) (hS : ∀ d ∈ S, ∀ y : Y, of p (d • y) - of p y ∈ J)
    (hZ : ∀ y ∈ Z, of p y ∈ J) : testAnnihilator p S Z ≤ J := by
  classical
  have : DiscreteTopology (Iwasawa p Y ⧸ J) := QuotientAddGroup.discreteTopology hJ
  have : Finite (Iwasawa p Y ⧸ J) := J.toAddSubgroup.quotient_finite_of_isOpen hJ
  have := Fintype.ofFinite (Iwasawa p Y ⧸ J)
  have hq : Continuous J.mkQ := continuous_quot_mk
  have hl (v) : IsLocallyConstant fun y : Y => if J.mkQ (of p y) = v then (1 : ℤ_[p]) else 0 :=
    ((IsLocallyConstant.iff_continuous _).2 (hq.comp continuous_of)).comp
      fun w => if w = v then (1 : ℤ_[p]) else 0
  have key (a : Iwasawa p Y) : J.mkQ a = ∑ v, integral p ⟨_, (hl v).continuous⟩ a • v := by
    induction a using induction_on with
    | closed => exact isClosed_eq hq (by fun_prop)
    | of y => simp [-Submodule.mkQ_apply]
    | add a b ha hb => simp only [map_add, ha, hb, add_smul, Finset.sum_add_distrib]
  refine fun a ha => (Submodule.Quotient.mk_eq_zero J).1 <| (key a).trans <|
    Finset.sum_eq_zero fun v _ => ?_
  obtain rfl | hv := eq_or_ne 0 v
  · exact smul_zero _
  rw [mem_testAnnihilator.1 ha _ ⟨hl v, fun d hd y => ?_, fun y hy => ?_⟩, zero_smul]
  · exact if_congr ((Submodule.Quotient.eq J).2 (hS d hd y)).congr_left rfl rfl
  · simp [(Submodule.Quotient.mk_eq_zero J).2 (hZ y hy), hv]

theorem testAnnihilator_le {J : Submodule ℤ_[p] (Iwasawa p Y)}
    (hJ : IsClosed (J : Set (Iwasawa p Y))) (hS : ∀ d ∈ S, ∀ y : Y, of p (d • y) - of p y ∈ J)
    (hZ : ∀ y ∈ Z, of p y ∈ J) : testAnnihilator p S Z ≤ J := by
  refine fun a ha => hJ.closure_subset <|
    (mem_closure_iff_nhds_basis (hasBasis_nhds_zero.nhds_of_zero a)).2 fun i _ => ?_
  let W := (openIdeal p i.1 i.2).restrictScalars ℤ_[p]
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 <| testAnnihilator_le_of_isOpen (J := J ⊔ W)
    (Submodule.isOpen_mono le_sup_right (isOpen_openIdeal i.1 i.2))
    (fun d hd y => Submodule.mem_sup_left (hS d hd y)) (fun y hy => Submodule.mem_sup_left (hZ y hy)) ha
  exact ⟨b, hb, by simpa [W] using hc⟩

theorem testAnnihilator_insert {d : D} {t : Module.End ℤ_[p] (Iwasawa p Y)} (hc : Continuous t)
    (ht : ∀ y, t (of p y) = of p (d • y)) :
    testAnnihilator p (insert d S) Z = LinearMap.range (t - 1) ⊔ testAnnihilator p S Z := by
  have hc' : Continuous ⇑(t - 1) := hc.sub continuous_id
  refine le_antisymm (testAnnihilator_le ?_ ?_ fun y hy => ?_) (sup_le ?_ ?_)
  · rw [Submodule.coe_sup]
    exact isClosed_testAnnihilator.add_left_of_isCompact (isCompact_range hc')
  · rintro d (rfl | hd) y
    · exact Submodule.mem_sup_left ⟨of p y, by simp [ht]⟩
    · exact Submodule.mem_sup_right (of_sub_mem_testAnnihilator hd y)
  · exact Submodule.mem_sup_right (of_mem_testAnnihilator hy)
  · rintro _ ⟨a, rfl⟩
    induction a using induction_on with
    | closed => exact isClosed_testAnnihilator.preimage hc'
    | of y => simpa [ht] using of_sub_mem_testAnnihilator (Set.mem_insert d S) y
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · exact biInf_mono fun f hf => ⟨hf.1, fun d hd => hf.2 d (.inr hd), hf.3⟩

variable [TopologicalSpace D] [CompactSpace D] [ContinuousSMul D Y] [TotallyDisconnectedSpace Y]

theorem exists_equivariant_function {A : Type} [CommGroup A] (χ : D →* A) (hχ : IsOpen (χ.ker : Set D))
    {K : Set Y} (hK : IsClosed K) (hfree : ∀ d : D, ∀ y ∈ K, d • y = y → χ d = 1) :
    ∃ θ : Y → A, IsLocallyConstant θ ∧ ∀ d : D, ∀ y ∈ K, θ (d • y) = χ d * θ y := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((hχ.isClosed_compl.prod hK).isCompact.image
      (f := fun z : D × Y => (z.1 • z.2)⁻¹ * z.2) (by fun_prop)).isClosed.isOpen_compl
    fun ⟨z, hz, h⟩ => hz.1 (hfree _ _ hz.2 (inv_mul_eq_one.1 h))
  let Φ (y : Y) (d : D) : Y ⧸ N.toSubgroup := (d • y : Y)
  have hΦ : IsLocallyConstant Φ := isLocallyConstant_curry (f := fun z : Y × D => Φ z.1 z.2) <|
    (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp (by fun_prop))
  have smul (d : D) {y y' : Y} (h : Φ y = Φ y') : Φ (d • y) = Φ (d • y') :=
    funext fun d' => by simpa only [Φ, mul_smul] using congrFun h (d' * d)
  let r (u : D → Y ⧸ N.toSubgroup) : Y := Classical.epsilon fun y => ∃ d : D, Φ (d • y) = u
  let s (u : D → Y ⧸ N.toSubgroup) : D := Classical.epsilon fun d => Φ (d • r u) = u
  have hs (y : Y) : Φ (s (Φ y) • r (Φ y)) = Φ y := Classical.epsilon_spec <|
    Classical.epsilon_spec (p := fun y' => ∃ d : D, Φ (d • y') = Φ y) ⟨y, 1, by rw [one_smul]⟩
  refine ⟨fun y => χ (s (Φ y)), hΦ.comp fun u => χ (s u), fun d y hy => ?_⟩
  have hr : r (Φ (d • y)) = r (Φ y) := congrArg Classical.epsilon <| funext fun y' => propext
    ⟨fun ⟨e, h⟩ => ⟨d⁻¹ * e, by rw [mul_smul, smul _ h, inv_smul_smul]⟩,
      fun ⟨e, h⟩ => ⟨d * e, by rw [mul_smul, smul _ h]⟩⟩
  have h : Φ ((s (Φ y) * (s (Φ (d • y)))⁻¹ * d) • y) = Φ y := by
    rw [mul_smul, ← smul _ (hs (d • y)), mul_smul, inv_smul_smul, hr, hs]
  have : χ (s (Φ y) * (s (Φ (d • y)))⁻¹ * d) = 1 := by_contra fun hne =>
    hN (QuotientGroup.eq.1 (congrFun h 1)) ⟨(_, y), ⟨hne, hy⟩, by simp only [one_smul]⟩
  rwa [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_eq_one, mul_comm, eq_comm] at this

variable [SMulCommClass D D Y]

theorem mem_testAnnihilator_of_sub_mem (hZ : ∀ d : D, ∀ y ∈ Z, d • y ∈ Z)
    (χ : D →ₜ* Multiplicative ℤ_[p]) (hS : ∀ d ∈ S, χ d = 1)
    (hfree : ∀ d : D, ∀ y ∉ Z, d • y = y → χ d = 1) {d : D} (hd : χ d ≠ 1)
    {t : Module.End ℤ_[p] (Iwasawa p Y)} (hc : Continuous t) (ht : ∀ y, t (of p y) = of p (d • y))
    {a : Iwasawa p Y} (ha : t a - a ∈ testAnnihilator p S Z) : a ∈ testAnnihilator p S Z := by
  rw [mem_testAnnihilator] at ha ⊢
  let T (e : D) : C(Y, Y) := ⟨(e • ·), continuous_const_smul e⟩
  have hpow (f : C(Y, ℤ_[p])) (hf : IsTestFunction S Z f) (m : ℕ) :
      integral p (f.comp (T (d ^ m))) a = integral p f a := by
    induction m with
    | zero => congr 2; ext; simp [T]
    | succ m ih =>
      have := ha (f.comp (T (d ^ m))) ⟨hf.1.comp_continuous (T _).continuous,
        fun e he y => by simp [T, smul_comm _ e, hf.2 e he], fun y hy => hf.3 _ (hZ _ y hy)⟩
      rw [map_sub, sub_eq_zero, ih] at this
      exact (eq_integral ((integral p (f.comp (T (d ^ m)))).continuous.comp hc) (by simp)
        (by simp [ht, T, pow_succ, mul_smul]) a).symm.trans this
  intro f hf
  obtain ⟨m, hm, hfm⟩ : ∃ m : ℕ, m ≠ 0 ∧ ∀ y, f (d ^ m • y) = f y := by
    obtain ⟨i, j, hij, h⟩ := (isLocallyConstant_curry (T := D)
      (hf.1.comp_continuous continuous_smul)).range_finite.exists_lt_map_eq_of_forall_mem
        fun i : ℕ => Set.mem_range_self (d ^ i)
    exact ⟨j - i, by omega, fun y => by
      simpa [pow_sub d hij.le, mul_smul] using congrFun h.symm ((d ^ i)⁻¹ • y)⟩
  suffices (χ (d ^ m)).toAdd * integral p f a = 0 by simpa [hm, hd] using this
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have hW : IsOpen (RingHom.ker (PadicInt.toZModPow (p := p) n) : Set ℤ_[p]) := by
    rw [PadicInt.ker_toZModPow, ← Ideal.span_singleton_pow, ← PadicInt.maximalIdeal_eq_span_p]
    exact IsLocalRing.isOpen_maximalIdeal_pow _ n
  obtain ⟨θ, hθ, hθχ⟩ := exists_equivariant_function
    ((PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp χ.toMonoidHom)
    (hW.preimage (continuous_toAdd.comp χ.continuous)) (hf.1.isOpen_fiber 0).isClosed_compl
    fun e y hy h => by simp [hfree e y (mt (hf.3 y) hy) h]
  have hl : IsLocallyConstant fun y => ((θ y).toAdd.val : ℤ_[p]) * f y :=
    (hθ.comp fun c => (c.toAdd.val : ℤ_[p])).mul hf.1
  let u : C(Y, ℤ_[p]) := ⟨_, hl.continuous⟩
  have hu : IsTestFunction S Z u := by
    refine ⟨hl, fun e he y => ?_, fun y hy => by simp [u, hf.3 y hy]⟩
    by_cases hy : f y = 0
    · simp [u, hf.2 e he, hy]
    · simp [u, hf.2 e he, hθχ e y hy, hS e he]
  have := integral_mem (p := p) (f := (χ (d ^ m)).toAdd • f + u - u.comp (T (d ^ m)))
    ((RingHom.ker (PadicInt.toZModPow n)).toAddSubgroup.isClosed_of_isOpen hW) (fun y => by
      by_cases hy : f y = 0
      · simp [u, T, hfm, hy]
      · simp [-ZMod.natCast_val, ZMod.natCast_zmod_val, u, T, hfm, hθχ _ y hy, add_mul]) a
  simpa [integral_sub, integral_add, integral_smul, hpow u hu] using this

theorem hasRegularSequence_measures {n : ℕ} (hZ : ∀ d : D, ∀ y ∈ Z, d • y ∈ Z)
    (φ : D →ₜ* Multiplicative (Fin n → ℤ_[p])) (hφ : Function.Surjective φ)
    (hfree : ∀ d : D, ∀ y ∉ Z, d • y = y → φ d = 1) (τ : D → Module.End ℤ_[p] (Iwasawa p Y))
    (hc : ∀ d, Continuous (τ d)) (hτ : ∀ d y, τ d (of p y) = of p (d • y)) :
    HasRegularSequence τ n (Submodule.span ℤ_[p] (of p '' Z)).topologicalClosure := by
  have key (i : ℕ) (hi : i ≤ n) (S : Set D) (hS : ∀ d ∈ S, ∀ j : Fin n, j < i → (φ d).toAdd j = 0) :
      HasRegularSequence τ i (testAnnihilator p S Z) := by
    induction i generalizing S with
    | zero => trivial
    | succ i ih =>
      obtain ⟨d, hd⟩ := hφ (.ofAdd (Pi.single ⟨i, hi⟩ 1))
      let χ : D →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun e => .ofAdd ((φ e).toAdd ⟨i, hi⟩)) (by simp),
        continuous_ofAdd.comp ((continuous_apply _).comp (continuous_toAdd.comp φ.continuous))⟩
      have hχ (e : D) : χ e = 1 ↔ (φ e).toAdd ⟨i, hi⟩ = 0 := Iff.rfl
      refine ⟨d, fun a => mem_testAnnihilator_of_sub_mem hZ χ (fun e he => hS e he _ i.lt_succ_self)
        (fun e y hy h => by simp [hχ, hfree e y hy h]) (by simp [hχ, hd]) (hc d) (hτ d), ?_⟩
      rw [← testAnnihilator_insert (hc d) (hτ d)]
      refine ih (by omega) _ ?_
      rintro e (rfl | he) j hj
      · simp [hd, Fin.ext_iff, hj.ne]
      · exact hS e he j (by omega)
  convert key n le_rfl ∅ (by simp)
  exact le_antisymm (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => of_mem_testAnnihilator)) isClosed_testAnnihilator)
    (testAnnihilator_le (Submodule.isClosed_topologicalClosure _) (by simp)
      fun y hy => subset_closure (Submodule.subset_span ⟨y, hy, rfl⟩))

end MainClauses.AnabelianReciprocity.Tower.Action
