import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.InvariantMean
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
open Filter Topology
attribute [local irreducible] PS.K0
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N c n : ℕ} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {χ χ' : UpperBorel K N →* R}

def Ind (χ : UpperBorel K N →* R) : Submodule R (GL (Fin N) K → R) where
  carrier := {f | (∀ᶠ c in atTop, HasCongruenceLevel c f) ∧ ∀ (b : UpperBorel K N) g, f (b * g) = χ b * f g}
  zero_mem' := ⟨.of_forall fun _ _ _ _ => rfl, by simp⟩
  add_mem' a b := ⟨(a.1.and b.1).mono fun _ h u m g => congrArg₂ (· + ·) (h.1 u m g) (h.2 u m g), by simp [a.2, b.2, mul_add]⟩
  smul_mem' r _ a := ⟨a.1.mono fun _ h u m g => congrArg (r * ·) (h u m g), by simp [a.2, mul_left_comm]⟩

theorem lv (f : Ind χ) : HasCongruenceLevel f.2.1.exists.choose f.1 := f.2.1.exists.choose_spec

def tr (y : GL (Fin N) K) : Ind χ →ₗ[R] Ind χ := (LinearMap.funLeft R R (· * y)).restrict fun f h =>
  ⟨(eventually_conj y⁻¹ _).mono fun _ => (lv ⟨f, h⟩).shift, fun b g => (congrArg f (mul_assoc _ _ _)).trans (h.2 b _)⟩

@[simp] theorem tr_apply (y g) (f : Ind χ) : (tr y f).1 g = f.1 (g * y) := rfl
@[simp] theorem tr_tr (y g) (f : Ind χ) : tr y (tr g f) = tr (y * g) f := by ext; simp [mul_assoc]
@[simp] theorem tr_one (f : Ind χ) : tr 1 f = f := by ext; simp

theorem hasLevel_translate₂ (f : Ind χ) : HasCongruenceLevel f.2.1.exists.choose (tr · f) := fun u m g => by ext; simp [← mul_assoc, lv f u m]

def Good (χ : UpperBorel K N →* R) (c : ℕ) : Prop := ∀ b : UpperBorel K N, b.1 ∈ CongruenceSubgroupOfDepth K N c → χ b = 1

theorem good_of {f : Ind χ} {x} (u : IsUnit (f.1 x)) (h : HasCongruenceLevel c f.1) : Good χ c := fun b m => by
  obtain ⟨a, k, hk, rfl⟩ := iwasawa x
  exact (isUnit_of_mul_isUnit_right (f.2.2 a k ▸ u)).mul_right_cancel (by simpa [f.2.2] using h.K0 hk _ m 1)

theorem exists_cellFn {J : Subgroup _} (κ : J →* R) (le : CongruenceSubgroupOfDepth K N c ≤ J) (sm : ∀ u : J, u.1 ∈ CongruenceSubgroupOfDepth K N c → κ u = 1)
    (h : ∀ (b : UpperBorel K N) (k : J), b.1 = k → χ b = κ k) :
    ∃ f : Ind χ, f.1 1 = 1 ∧ (∀ g (k : J), f.1 (g * k) = f.1 g * κ k) ∧ ∀ g ∉ cell J, f.1 g = 0 := by
  obtain ⟨f, e, z⟩ : ∃ f : GL (Fin N) K → R, (∀ (b : UpperBorel K N) (k : J), f (b * k) = χ b * κ k) ∧ ∀ g ∉ cell J, f g = 0 := by
    refine ⟨Function.extend (fun z : UpperBorel K N × J => z.1.1 * z.2.1) (fun z => χ z.1 * κ z.2) 0,
      fun b k => Function.FactorsThrough.extend_apply (f := fun z : UpperBorel K N × J => z.1.1 * z.2.1) (fun x y e => ?_) _ (b, k),
      fun g n => Function.extend_apply' _ _ _ fun ⟨z, e⟩ => n ⟨z.1, _, z.2.2, e.symm⟩⟩
    have := congrArg (χ y.1 * · * κ x.2) (h (y.1⁻¹ * x.1) (y.2 * x.2⁻¹) (by simpa [mul_assoc] using congrArg (y.1.1⁻¹ * · * x.2.1⁻¹) e))
    rwa [← map_mul, mul_inv_cancel_left, mul_assoc, ← map_mul, inv_mul_cancel_right] at this
  have k : ∀ (b : UpperBorel K N) g (k : J), f (b * g * k) = χ b * f g * κ k := fun b g k => by
    by_cases m : g ∈ cell J
    · obtain ⟨a, u, m, rfl⟩ := m
      rw [e a ⟨u, m⟩]; simpa [mul_assoc] using e (b * a) (⟨u, m⟩ * k)
    · rw [z g m, z _ (by rwa [cell_right k.2, cell_left])]; simp
  exact ⟨⟨f, HasCongruenceLevel.eventually (c := c) fun u m g => by simpa [sm ⟨u, le m⟩ m] using k 1 g ⟨u, le m⟩, fun b g => by simpa using k b g 1⟩,
    by simpa using e 1 1, fun g u => by simpa using k 1 g u, z⟩

def bump (χ : UpperBorel K N →* R) (c : ℕ) : Ind χ := Classical.epsilon fun f => f.1 1 = 1 ∧ HasCongruenceLevel c f.1 ∧ ∀ g ∉ cell (CongruenceSubgroupOfDepth K N c), f.1 g = 0

theorem Good.spec (h : Good χ c) : (bump χ c).1 1 = 1 ∧ HasCongruenceLevel c (bump χ c).1 ∧ ∀ g ∉ cell (CongruenceSubgroupOfDepth K N c), (bump χ c).1 g = 0 := by
  obtain ⟨f, a, b, z⟩ := exists_cellFn (χ := χ) (c := c) 1 le_rfl (fun _ _ => rfl) fun b k e => h b (e ▸ k.2)
  exact Classical.epsilon_spec (p := fun f : Ind χ => f.1 1 = 1 ∧ HasCongruenceLevel c f.1 ∧ ∀ g ∉ cell (CongruenceSubgroupOfDepth K N c), f.1 g = 0)
    ⟨f, a, fun u m g => (b g ⟨u, m⟩).trans (mul_one _), z⟩

theorem Good.expand (h : Good χ c) {x : Fin n → K0 K N} (hx : ∀ g, ∃! i, g * (x i).1⁻¹ ∈ cell (CongruenceSubgroupOfDepth K N c)) {f : Ind χ} (l : HasCongruenceLevel c f.1) :
    f = ∑ i, f.1 (x i) • tr (x i).1⁻¹ (bump χ c) := by
  ext g
  obtain ⟨i, ⟨b, u, m, e⟩, un⟩ := hx g
  rw [Submodule.coe_sum, Finset.sum_apply, Fintype.sum_eq_single i fun j n => by exact mul_eq_zero_of_right _ (h.spec.2.2 _ (mt (un j) n))]
  show _ = _ * (bump χ c).1 (g * (x i).1⁻¹)
  rw [e, h.spec.2.1 u m, ← mul_one b.1, (bump χ c).2.2, h.spec.1, mul_one, mul_comm, ← f.2.2, mul_inv_eq_iff_eq_mul.1 e]
  exact l.K0 (x i).2 u m b

variable [Algebra ℂ_[p] R]

def proj (c : ℕ) (f : Ind χ) : Ind χ := avg p fun u : CongruenceSubgroupOfDepth K N c => tr u.1 f

theorem level_proj (f : Ind χ) : HasCongruenceLevel c (proj c f).1 := fun u m g =>
  have l := (hasLevel_translate₂ f).lc fun u : CongruenceSubgroupOfDepth K N c => u
  congrArg (·.1 g) ((lin_avg (p := p) l (tr u)).trans (avg_shift l ⟨u, m⟩ 1 (by simp)))

def Fixed (c : ℕ) (l : Ind χ →ₗ[R] M) : Prop := ∀ u ∈ CongruenceSubgroupOfDepth K N c, ∀ f, l (tr u f) = l f

theorem Fixed.proj {l : Ind χ →ₗ[R] M} (h : Fixed c l) (f) : l (proj c f) = l f := by
  let _ := Module.compHom M (algebraMap ℂ_[p] R)
  have : IsScalarTower ℂ_[p] R M := .of_algebraMap_smul fun _ _ => rfl
  exact (lin_avg ((hasLevel_translate₂ f).lc fun u : CongruenceSubgroupOfDepth K N c => u) l).trans ((congrArg (avg p) (funext fun u => h _ u.2 f)).trans (avg_const _))

structure Dual (χ χ' : UpperBorel K N →* R) : Prop where
  eq : ∀ b, χ b * χ' b = algebraMap ℂ_[p] R (delta b)

def dirac (χ : UpperBorel K N →* R) (c : ℕ) : Ind χ := (share (CongruenceSubgroupOfDepth K N c) (K0 K N))⁻¹ • bump χ c

theorem dirac_apply (g) : (dirac χ c).1 g = (share (CongruenceSubgroupOfDepth K N c) (K0 K N))⁻¹ • (bump χ c).1 g := rfl

theorem Good.lv (h : Good χ c) : HasCongruenceLevel c (dirac χ c).1 := fun u m g => by rw [dirac_apply, dirac_apply, h.spec.2.1 u m]

theorem lc_mul (f : Ind χ) (f' : Ind χ') : IsLocallyConstant fun k : K0 K N => f.1 k * f'.1 k :=
  ((lv f).lc fun k : K0 K N => k).mul ((lv f').lc fun k : K0 K N => k)

def pair : Ind χ →ₗ[R] Ind χ' →ₗ[R] R := .mk₂ R (fun f f' => avg p fun k : K0 K N => f.1 k * f'.1 k)
  (fun a b c => by rw [← Periodic.avg_add (.of_locConst (lc_mul a c)) (.of_locConst (lc_mul b c))]; simp [add_mul])
  (fun r a b => by rw [smul_eq_mul, mul_avg (lc_mul a b)]; simp [mul_assoc])
  (fun a b c => by rw [← Periodic.avg_add (.of_locConst (lc_mul a b)) (.of_locConst (lc_mul a c))]; simp [mul_add])
  fun r a b => by rw [smul_eq_mul, mul_avg (lc_mul a b)]; simp [mul_left_comm]

theorem pair_apply (f : Ind χ) (f' : Ind χ') : pair f f' = avg p fun k : K0 K N => f.1 k * f'.1 k := rfl

theorem pair_comm (f : Ind χ) (f' : Ind χ') : pair f f' = pair f' f := by simp only [pair_apply, mul_comm]

namespace Dual
variable (D : Dual χ χ')
include D

theorem symm : Dual χ' χ := ⟨fun b => (mul_comm _ _).trans (D.eq b)⟩

theorem good (h : Good χ c) : Good χ' c := fun b m => by simpa [h b m, delta_K0 (congruenceSubgroupOfDepth_le_K0 m)] using D.eq b

theorem left (f : Ind χ) (f' : Ind χ') (b : UpperBorel K N) (g) : (f.1 * f'.1) (b * g) = delta b • (f.1 * f'.1) g := by
  rw [Pi.mul_apply, f.2.2, f'.2.2, mul_mul_mul_comm, D.eq, Algebra.smul_def]; rfl

theorem adj (y) (f : Ind χ) (f' : Ind χ') : pair (tr y f) f' = pair f (tr y⁻¹ f') := by
  obtain ⟨c, a, b⟩ := (f.2.1.and (tr y⁻¹ f').2.1).exists
  simpa [pair_apply] using mean_invariant (D.left f (tr y⁻¹ f')) (fun u m g => congrArg₂ (· * ·) (a u m g) (b u m g)) y

theorem value (h : Good χ c) {f : Ind χ'} (l : HasCongruenceLevel c f.1) : pair (dirac χ c) f = f.1 1 := by
  refine (mean_cell (D.left (dirac χ c) f) isOpen_congruenceSubgroupOfDepth congruenceSubgroupOfDepth_le_K0 (fun u m g => congrArg₂ (· * ·) (h.lv u m g) (l u m g))
    fun g n => by simp [dirac_apply, h.spec.2.2 g n]).trans ?_
  rw [Pi.mul_apply, dirac_apply, h.spec.1, smul_one_mul, smul_inv_smul₀ (share_ne isOpen_congruenceSubgroupOfDepth le_rfl)]

theorem value_at (h : Good χ c) {f : Ind χ'} (l : HasCongruenceLevel c f.1) (k : K0 K N) : pair (tr k.1⁻¹ (dirac χ c)) f = f.1 k := by
  rw [D.adj, inv_inv, D.value h (l.K0 k.2), tr_apply, one_mul]

theorem proj_apply (h : Good χ c) (f : Ind χ') (k : K0 K N) : (proj c f).1 k = pair (tr k.1⁻¹ (dirac χ c)) f := by
  rw [← D.value_at h (level_proj f)]
  refine Fixed.proj (fun u m f => ?_) f
  rw [← inv_inv u, ← D.adj]
  exact congrArg (pair · f) (Subtype.ext (funext (h.lv.K0 k⁻¹.2 u⁻¹ (Subgroup.inv_mem _ m))))

theorem congr (h : Good χ c) {l : Ind χ →ₗ[R] M} (hl : Fixed c l) {v w : Ind χ} (e : ∀ f : Ind χ', HasCongruenceLevel c f.1 → pair v f = pair w f) : l v = l w := by
  rw [← hl.proj v, ← hl.proj w]
  refine congrArg l (Subtype.ext (funext fun g => ?_))
  obtain ⟨b, k, m, rfl⟩ := iwasawa g
  rw [(proj c v).2.2, (proj c w).2.2, D.symm.proj_apply (D.good h) v ⟨k, m⟩, D.symm.proj_apply (D.good h) w ⟨k, m⟩, pair_comm _ v, pair_comm _ w,
    e (tr k⁻¹ (dirac χ' c)) ((D.good h).lv.K0 (Subgroup.inv_mem _ m))]

theorem edge (h : Good χ c) (h' : Good χ n) {l : Ind χ →ₗ[R] M} (b : UpperBorel K N) (hl : Fixed c l) (hl' : Fixed n (l ∘ₗ tr b.1)) :
    l (tr b.1 (dirac χ n)) = χ' b⁻¹ • l (dirac χ c) := by
  obtain ⟨m, le, cj⟩ := ((eventually_ge_atTop n).and (eventually_conj b.1⁻¹⁻¹ c)).exists
  have g : Good χ m := fun b a => h' b (Kc_antitone le a)
  rw [← map_smul]
  refine (D.congr h' hl' (w := dirac χ m) fun f a => ?_).trans (D.congr h hl fun f a => ?_)
  · rw [D.value h' a, D.value g fun u m => a u (Kc_antitone le m)]
  · rw [D.adj, D.value g (a.shift cj), map_smul, LinearMap.smul_apply, D.value h a]
    simpa using f.2.2 b⁻¹ 1
end Dual

variable (η : Fin N → Kˣ →* Rˣ)

def chi : UpperBorel K N →* R where
  toFun b := borel η true (dg · b)
  map_one' := by simp only [borel, modul_eq]; simp
  map_mul' a b := by simp only [borel, modul_eq, ← Finset.prod_mul_distrib, smul_mul_smul_comm]; simp [mul_pow]

theorem chi_apply (b) : chi η b = ∏ i : Fin N, md (dg i b) ^ (i.rev : ℕ) • (η i (dg i b) : R) := rfl

theorem inPrincipalSeries_iff {f} : InPrincipalSeries η f ↔ f ∈ Ind (chi η) :=
  ⟨fun ⟨⟨c, a⟩, h⟩ => ⟨HasCongruenceLevel.eventually (c := c) fun u m => congrFun (a u m), fun b => h _ _ (upper b)⟩,
    fun h => ⟨h.1.exists.imp fun _ a u m => funext (a u m), fun _ _ u => by obtain ⟨b, rfl, rfl⟩ := of_upper u; exact h.2 b⟩⟩

def opp (i : Fin N) : Kˣ →* Rˣ := ((algebraMap ℂ_[p] R).toMonoidHom.comp (md (K := K) ^ (N - 1)) |>.toHomUnits |> (· * η i)).comp invMonoidHom

theorem opp_apply (i u) : (opp η i u : R) = md u⁻¹ ^ (N - 1) • (η i u⁻¹ : R) := (Algebra.smul_def _ _).symm

theorem chi_opp (b) : chi (opp η) b = ∏ i : Fin N, md (dg i b⁻¹) ^ (i : ℕ) • (η i (dg i b⁻¹) : R) := by
  refine (chi_apply _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [opp_apply, smul_smul, show N - 1 = i.rev + i.1 by simp; omega, pow_add]; simp

theorem dual : Dual (chi (opp η)) (chi η) := ⟨fun b => by
  rw [chi_opp, chi_apply, delta_eq, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [smul_mul_smul_comm, Algebra.algebraMap_eq_smul_one]; simp [div_eq_inv_mul]⟩

end ArtinSoluble.L.Multivectors.PS
