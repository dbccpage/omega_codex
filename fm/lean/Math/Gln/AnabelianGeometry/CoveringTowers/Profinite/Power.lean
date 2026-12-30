import Gln.AnabelianGeometry.CoveringTowers.Profinite.Definitions

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem Profinite.padic_ext {X : Type*} [TopologicalSpace X] [T2Space X] {f f' : ℤ_[p] → X}
    (hf : Continuous f) (hf' : Continuous f') (h : ∀ n : ℕ, f n = f' n) (a : ℤ_[p]) : f a = f' a :=
  congrFun (PadicInt.denseRange_natCast.equalizer hf hf' (funext h)) a

theorem Profinite.map_padic_smul {M N F : Type*} [AddCommMonoid M] [Module ℤ_[p] M] [TopologicalSpace M]
    [ContinuousSMul ℤ_[p] M] [AddCommMonoid N] [Module ℤ_[p] N] [TopologicalSpace N]
    [ContinuousSMul ℤ_[p] N] [T2Space N] [FunLike F M N] [AddMonoidHomClass F M N] (f : F)
    (hf : Continuous f) (a : ℤ_[p]) (x : M) : f (a • x) = a • f x := by
  revert a
  exact padic_ext (by fun_prop) (by fun_prop) fun n => by simp only [Nat.cast_smul_eq_nsmul, map_nsmul]

theorem Profinite.tendsto_appr (a : ℤ_[p]) : Tendsto (fun n => (a.appr n : ℤ_[p])) atTop (𝓝 a) := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp))
  rw [norm_sub_rev]
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (PadicInt.appr_spec n a)

variable {H H' : Type*} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']

def padicPow (x : H) (a : ℤ_[p]) : H := limUnder atTop fun n => x ^ a.appr n

theorem padicPow_eq_of_continuous [T2Space H] {x : H} {f : ℤ_[p] → H} (hf : Continuous f)
    (h : ∀ n : ℕ, f n = x ^ n) (a : ℤ_[p]) : padicPow x a = f a :=
  (((hf.tendsto a).comp (Profinite.tendsto_appr a)).congr fun _ => h _).limUnder_eq

@[simp]
theorem toAdd_padicPow {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [ContinuousSMul ℤ_[p] M] [T2Space M] (x : Multiplicative M) (a : ℤ_[p]) :
    (padicPow x a).toAdd = a • x.toAdd :=
  have : T2Space (Multiplicative M) := ‹T2Space M›
  padicPow_eq_of_continuous (x := x) (f := fun a : ℤ_[p] => .ofAdd (a • x.toAdd))
    (continuous_ofAdd.comp (by fun_prop)) (fun n => by simp [Nat.cast_smul_eq_nsmul]) a

@[simp]
theorem one_padicPow [T2Space H] (a : ℤ_[p]) : padicPow (1 : H) a = 1 :=
  padicPow_eq_of_continuous (f := fun _ => 1) continuous_const (by simp) a

omit [TopologicalSpace H] in
private theorem eventually_pow_appr {x : H} {m n : ℕ} (hx : x ^ p ^ m = 1) {a : ℤ_[p]}
    (h : PadicInt.toZModPow m a = n) : ∀ᶠ k in atTop, x ^ a.appr k = x ^ n := by
  filter_upwards [eventually_ge_atTop m] with k hk
  exact pow_eq_pow_of_modEq (((Nat.modEq_iff_dvd' (a.appr_mono hk)).2
    (a.dvd_appr_sub_appr m k hk)).symm.trans ((ZMod.natCast_eq_natCast_iff _ _ _).1 h)) hx

variable (p) in
omit [Fact p.Prime] in
private theorem exists_mk_pow_eq_one [IsProP p H] (N : OpenNormalSubgroup H) (x : H) :
    ∃ m, (x : H ⧸ N.toSubgroup) ^ p ^ m = 1 :=
  ((IsProP.tendsto_pow (p := p) x).eventually_mem (N.isOpen.mem_nhds N.one_mem)).exists.imp
    fun _ => (QuotientGroup.eq_one_iff (N := N.toSubgroup) _).2

variable [IsTopologicalGroup H]

private theorem isClopen_fibre (N : OpenNormalSubgroup H) (c : H ⧸ N.toSubgroup) :
    IsClopen {y : H | (y : H ⧸ N.toSubgroup) = c} :=
  have := QuotientGroup.discreteTopology N.isOpen
  (isClopen_discrete {c}).preimage QuotientGroup.continuous_mk

variable [CompactSpace H] [TotallyDisconnectedSpace H]

private theorem tendsto_of_mk {α : Type*} {l : Filter α} {f : α → H} {y : H}
    (h : ∀ N : OpenNormalSubgroup H, ∀ᶠ i in l, (f i : H ⧸ N.toSubgroup) = y) : Tendsto f l (𝓝 y) := by
  refine tendsto_nhds.2 fun s hs hy => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hs.preimage (by fun_prop : Continuous (y * ·))) (by simpa)
  filter_upwards [h N] with i hi
  simpa using hN (QuotientGroup.eq.1 hi.symm)

variable [IsProP p H]

theorem tendsto_padicPow (x : H) (a : ℤ_[p]) :
    Tendsto (fun n => x ^ a.appr n) atTop (𝓝 (padicPow x a)) := by
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun n => x ^ a.appr n) atTop)
  refine tendsto_nhds_limUnder ⟨y, tendsto_of_mk fun N => ?_⟩
  obtain ⟨m, hm⟩ := exists_mk_pow_eq_one p N x
  have h := eventually_pow_appr hm (a := a) (n := a.appr m) rfl
  have hy' : (y : H ⧸ N.toSubgroup) = (x : H ⧸ N.toSubgroup) ^ a.appr m :=
    (isClopen_fibre N _).isClosed.mem_of_mapClusterPt hy h
  rwa [hy']

theorem mk_padicPow (N : OpenNormalSubgroup H) {x : H} {m n : ℕ}
    (hx : (x : H ⧸ N.toSubgroup) ^ p ^ m = 1) {a : ℤ_[p]} (h : PadicInt.toZModPow m a = n) :
    (QuotientGroup.mk (padicPow x a) : H ⧸ N.toSubgroup) = (x : H ⧸ N.toSubgroup) ^ n :=
  (isClopen_fibre N _).isClosed.mem_of_tendsto (tendsto_padicPow x a) (eventually_pow_appr hx h)

theorem continuous_padicPow : Continuous fun z : H × ℤ_[p] => padicPow z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨x, a⟩ => tendsto_of_mk fun N => ?_
  obtain ⟨m, hm⟩ := exists_mk_pow_eq_one p N x
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  filter_upwards [prod_mem_nhds ((isClopen_fibre N x).isOpen.mem_nhds rfl)
    (Metric.closedBall_mem_nhds a (zpow_pos hp (-m)))]
  rintro ⟨y, b⟩ ⟨hy : (y : H ⧸ N.toSubgroup) = x, hb⟩
  rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.sub_mem_ker_iff] at hb
  exact (mk_padicPow N (x := y) (n := a.appr m) (by rwa [hy]) hb).trans
    (hy ▸ (mk_padicPow N hm rfl).symm)

theorem continuous_padicPow_right (x : H) : Continuous fun a : ℤ_[p] => padicPow x a :=
  continuous_padicPow.comp (.prodMk_right x)

@[simp]
theorem padicPow_natCast (x : H) (n : ℕ) : padicPow x (n : ℤ_[p]) = x ^ n :=
  tendsto_nhds_unique (tendsto_padicPow x _) <| tendsto_of_mk fun N =>
    (exists_mk_pow_eq_one p N x).elim fun _ hm => eventually_pow_appr hm (map_natCast _ n)

@[simp]
theorem padicPow_zero (x : H) : padicPow x (0 : ℤ_[p]) = 1 := by
  simpa using padicPow_natCast (p := p) x 0

@[simp]
theorem padicPow_one (x : H) : padicPow x (1 : ℤ_[p]) = x := by
  simpa using padicPow_natCast (p := p) x 1

theorem padicPow_add (x : H) (a b : ℤ_[p]) : padicPow x (a + b) = padicPow x a * padicPow x b := by
  have h := continuous_padicPow_right (p := p) x
  refine PadicInt.denseRange_natCast.induction_on₂
    (p := fun a b : ℤ_[p] => padicPow x (a + b) = padicPow x a * padicPow x b)
    (isClosed_eq (h.comp continuous_add) (h.fst'.mul h.snd')) (fun m n => ?_) a b
  simp only [← Nat.cast_add, padicPow_natCast, pow_add]

theorem padicPow_neg (x : H) (a : ℤ_[p]) : padicPow x (-a) = (padicPow x a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← padicPow_add])

@[simp]
theorem padicPow_intCast (x : H) (n : ℤ) : padicPow x (n : ℤ_[p]) = x ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [padicPow_neg]

theorem padicPow_mul (x : H) (a b : ℤ_[p]) : padicPow x (a * b) = padicPow (padicPow x a) b := by
  refine (padicPow_eq_of_continuous (f := fun b => padicPow x (a * b))
    ((continuous_padicPow_right x).comp (by fun_prop)) (fun n => ?_) b).symm
  induction n with
  | zero => simp
  | succ n ih => simp [mul_add, padicPow_add, ih, pow_succ]

theorem mul_padicPow {x y : H} (h : Commute x y) (a : ℤ_[p]) :
    padicPow (x * y) a = padicPow x a * padicPow y a :=
  padicPow_eq_of_continuous ((continuous_padicPow_right x).mul (continuous_padicPow_right y))
    (by simp [h.mul_pow]) a

theorem map_padicPow [T2Space H'] {F : Type*} [FunLike F H H'] [MonoidHomClass F H H']
    [ContinuousMapClass F H H'] (f : F) (x : H) (a : ℤ_[p]) : f (padicPow x a) = padicPow (f x) a :=
  (padicPow_eq_of_continuous ((map_continuous f).comp (continuous_padicPow_right x)) (by simp) a).symm

variable {T : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [TotallyDisconnectedSpace T] [IsProP p T] {ι : Type*} [Fintype ι]

variable (p) in
def padicCombination (x : ι → T) : Multiplicative (ι → ℤ_[p]) →ₜ* T :=
  ⟨.mk' (fun a => ∏ i, padicPow (x i) (a.toAdd i)) (by simp [padicPow_add, Finset.prod_mul_distrib]),
    continuous_finsetProd _ fun i _ =>
      (continuous_padicPow_right (x i)).comp ((continuous_apply i).comp continuous_toAdd)⟩

theorem padicCombination_apply (x : ι → T) (a : Multiplicative (ι → ℤ_[p])) :
    padicCombination p x a = ∏ i, padicPow (x i) (a.toAdd i) := rfl

@[simp]
theorem padicCombination_single [DecidableEq ι] (x : ι → T) (i : ι) (a : ℤ_[p]) :
    padicCombination p x (.ofAdd (Pi.single i a)) = padicPow (x i) a := by
  rw [padicCombination_apply, Fintype.prod_eq_single i fun j hj => by simp [hj]]
  simp

variable (p T) in
abbrev padicModule : Module ℤ_[p] (Additive T) where
  smul a x := .ofMul (padicPow x.toMul a)
  one_smul x := padicPow_one x.toMul
  mul_smul a b x := mul_comm b a ▸ padicPow_mul x.toMul b a
  smul_zero := one_padicPow (H := T)
  smul_add a x y := mul_padicPow (.all x.toMul y.toMul) a
  add_smul a b x := padicPow_add x.toMul a b
  zero_smul x := padicPow_zero x.toMul

end MainClauses.AnabelianReciprocity.Tower
