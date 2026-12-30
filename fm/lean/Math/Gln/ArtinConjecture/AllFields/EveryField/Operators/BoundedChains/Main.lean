import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.SimplexFlow
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.FlowExistence
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestOperator
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.BoundedChains
open _root_.ArtinAllFields.Cx Filter Topology Function
open Ch (GeneralLinearOver SubspaceFlagVertex Deg IsHom)
open Ch.DifferentialGrading (d)
open ArtinSoluble.Z.K (cob cob_cons map_cob)
variable {p N N' M M' : ℕ} [Fact p.Prime] {K R W W₀ R' W' W₀' Y Z : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W₀] [Module R W₀]
  [CommRing R'] [AddCommGroup W'] [Module R' W'] [AddCommGroup W₀'] [Module R' W₀']
  (X : Side p K) (P : Subgroup (GA K N)) (𝒮 : Submodule R (GA K N → W)) (e : W →ₗ[R] W₀) (𝒜 : Set (Pos K))

def ct (φ : GA K N → ℤ) (f : GA K N → W) : GA K N → W := Classical.epsilon fun f' => f' ∈ 𝒮 ∧ ∀ a, e (f' a) = φ a • e (f a)
def cap (n : GA K N → ListChains (SubspaceFlagVertex K N)) (f : GA K N → W) : (X.sys 𝒮 𝒜).Ch := ∑ᶠ r, (X.sys 𝒮 𝒜).of r (ct 𝒮 e (n · r) f)
def operatorDatum (n : List (SubspaceFlagVertex K N) → GA K N → ListChains (SubspaceFlagVertex K N)) : Module.End R (X.sys 𝒮 𝒜).Ch := (X.sys 𝒮 𝒜).desc fun s => cap X 𝒮 e 𝒜 (n s)
def theFlow := Classical.epsilon fun h => ∃ D, IsPair X P h D

def ret (m : ℕ) : Module.End R (X.sys 𝒮 𝒜).Ch := ∑ i ∈ .range m, operatorDatum X 𝒮 e 𝒜 (theFlow X P i)

variable {P 𝒮 e 𝒜} {φ : GA K N → ℤ} {n n' : GA K N → ListChains (SubspaceFlagVertex K N)} {f f' : GA K N → W}

theorem Cell.comp {q : GA K N → Y} (h : Cell P q) (F : Y → Z) : Cell P fun a => F (q a) := ⟨h.1.comp F, fun b m a => congrArg F (h.2 b m a)⟩
theorem Cell.at (h : Cell P n) (r) : Cell P (n · r) := h.comp (· r)
theorem Cell.sub (h : Cell P n) (k : Cell P n') : Cell P fun a => n a - n' a := ⟨h.1.sub k.1, fun b m a => by simp only [h.2 b m, k.2 b m]⟩

namespace IsCut
variable (h : IsCut p P M 𝒮 e)
include h

theorem valid : (X.sys 𝒮 𝒜).Valid := TestVectors₂.valid_base fun _ => h.left _
theorem eq (m : f ∈ 𝒮) (m' : f' ∈ 𝒮) (k : ∀ a, e (f a) = e (f' a)) : f = f' := sub_eq_zero.1 (h.inj _ (sub_mem m m') (by simp [k]))
theorem cut_mem₂ (c : Cell P n) (m : f ∈ 𝒮) (r) : ct 𝒮 e (n · r) f ∈ 𝒮 := (Classical.epsilon_spec (h.cut _ (c.at r) f m)).1
theorem apply_cut_eq_smul (c : Cell P n) (m : f ∈ 𝒮) (r a) : e (ct 𝒮 e (n · r) f a) = n a r • e (f a) := (Classical.epsilon_spec (h.cut _ (c.at r) f m)).2 a

theorem cut_eq_of_eq_smul (m : f' ∈ 𝒮) (k : ∀ a, e (f' a) = φ a • e (f a)) : ct 𝒮 e φ f = f' :=
  have s := Classical.epsilon_spec (p := fun f' => f' ∈ 𝒮 ∧ ∀ a, e (f' a) = φ a • e (f a)) ⟨f', m, k⟩
  h.eq s.1 m fun a => (s.2 a).trans (k a).symm

variable (𝒜) in
theorem cap_map (c : Cell P n) (m : f ∈ 𝒮) (L : ListChains (SubspaceFlagVertex K N) →+ ListChains (SubspaceFlagVertex K N)) : ∀ᶠ T in atTop,
    cap X 𝒮 e 𝒜 (fun a => L (n a)) f = ∑ r ∈ T, lin ((X.sys 𝒮 𝒜).of · (ct 𝒮 e (n · r) f)) (L (gen r)) := by
  obtain ⟨C, cp, su⟩ := h.supp f m
  filter_upwards [(lc_finite c.1 cp).eventually_all.2 fun z _ => eventually_ge_atTop z.support] with T le
  have this (s) : (X.sys 𝒮 𝒜).of s (ct 𝒮 e (fun a => L (n a) s) f) = ∑ r ∈ T, L (gen r) s • (X.sys 𝒮 𝒜).of s (ct 𝒮 e (n · r) f) := by
    let o : 𝒮 →ₗ[R] _ := ((X.sys 𝒮 𝒜).isCo_of.lin s).lm
    refine .trans (congrArg _ (h.cut_eq_of_eq_smul (∑ r ∈ T, L (gen r) s • (⟨_, h.cut_mem₂ c m r⟩ : 𝒮)).2 fun a => ?_)) ((map_sum o _ T).trans (by simp only [map_zsmul]; rfl))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul, h.apply_cut_eq_smul c m, smul_smul, ← Finset.sum_smul]
    by_cases z : e (f a) = 0; · simp only [z, smul_zero]
    obtain ⟨x, mx, b, mb, rfl⟩ := su a z
    rw [c.2 b mb]
    conv_rhs => rw [← lin_self (n x), lin_eq, Finset.sum_subset (le _ ⟨x, mx, rfl⟩) (by simp +contextual)]
    simp [mul_comm]
  simp only [cap, this]
  rw [finsum_sum_comm _ _ fun r _ => (L (gen r)).finite_support.subset fun _ => left_ne_zero_of_smul]
  exact Finset.sum_congr rfl fun r _ => finsum_eq_sum_of_support_subset _ fun _ k => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul k)

variable (𝒜) in
theorem cap_eq (c : Cell P n) (m : f ∈ 𝒮) : ∀ᶠ T in atTop, cap X 𝒮 e 𝒜 n f = ∑ r ∈ T, (X.sys 𝒮 𝒜).of r (ct 𝒮 e (n · r) f) := by
  simpa only [AddMonoidHom.id_apply, lin_gen] using h.cap_map X 𝒜 c m (.id _)

theorem cap_sub (c : Cell P n) (c' : Cell P n') (m : f ∈ 𝒮) : cap X 𝒮 e 𝒜 (fun a => n a - n' a) f = cap X 𝒮 e 𝒜 n f - cap X 𝒮 e 𝒜 n' f := by
  obtain ⟨T, x, y, z⟩ := ((h.cap_eq X 𝒜 (c.sub c') m).and ((h.cap_eq X 𝒜 c m).and (h.cap_eq X 𝒜 c' m))).exists
  rw [x, y, z, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => .trans ?_ (((X.sys 𝒮 𝒜).isCo_of.lin r).lm.map_sub ⟨_, h.cut_mem₂ c m r⟩ ⟨_, h.cut_mem₂ c' m r⟩)
  exact congrArg ((X.sys 𝒮 𝒜).of r) (h.cut_eq_of_eq_smul (sub_mem (h.cut_mem₂ c m r) (h.cut_mem₂ c' m r)) (by simp [h.apply_cut_eq_smul c m, h.apply_cut_eq_smul c' m, sub_smul]))

theorem cap_cob {n : List (SubspaceFlagVertex K N) → GA K N → ListChains (SubspaceFlagVertex K N)} (c : ∀ s, Cell P (n s)) (m : f ∈ 𝒮) (s) :
    Cell P (fun a => cob (n · a) s) ∧ cap X 𝒮 e 𝒜 (fun a => cob (n · a) s) f = cob (fun t => cap X 𝒮 e 𝒜 (n t) f) s := by
  induction s generalizing n with
  | nil => exact ⟨(c []).comp fun _ => 0, by simpa using h.cap_sub X (𝒜 := 𝒜) (c []) (c []) m⟩
  | cons j s ih => have k := ih fun t => c (j :: t); exact ⟨(c s).sub k.1, (h.cap_sub X (c s) k.1 m).trans (by rw [k.2]; rfl)⟩

theorem d_cap (c : Cell P n) (m : f ∈ 𝒮) : d (cap X 𝒮 e 𝒜 n f) = cap X 𝒮 e 𝒜 (fun a => bd (n a)) f := by
  obtain ⟨T, x, y⟩ := ((h.cap_eq X 𝒜 c m).and (h.cap_map X 𝒜 c m bd)).exists
  rw [x, y, map_sum]
  exact Finset.sum_congr rfl fun r _ => ((h.valid X).d_of (h.cut_mem₂ c m r)).trans (by simp only [bd_gen, map_cob, lin_gen])

theorem cap_bdd {n : ℕ → GA K N → ListChains (SubspaceFlagVertex K N)} (c : ∀ m, Cell P (n m)) (l : EventuallyMovesFlagLittle X P M M' n) (mf : f ∈ 𝒮) : ∀ᶠ m in atTop, cap X 𝒮 e 𝒜 (n m) f ∈ Bdd X M' _ := by
  obtain ⟨C, cp, su⟩ := h.supp f mf
  filter_upwards [l C cp _ (ev_conj cp.inv (h.smooth f mf))] with m l
  refine finsum_induction (· ∈ _) (zero_mem _) (fun _ _ => add_mem) fun r => ?_
  obtain rfl | ne := eq_or_ne r []; · simp
  obtain ⟨j, mj⟩ := r.exists_mem_of_ne_nil ne
  have mg := h.cut_mem₂ (c m) mf r
  have eg := h.apply_cut_eq_smul (c m) mf r
  generalize ct 𝒮 e (n m · r) f = g at mg eg ⊢
  have key {a u} (z : e (g a) ≠ 0) (nr : IsWildOfLevelInFrame p M' (X.emb j.g) u) : (∀ i ∈ r, IsWildOfLevelInFrame p p (X.emb i.g) u) ∧ e (g (u * a)) = e (g a) := by
    rw [eg] at z
    obtain ⟨x, mx, b, mb, rfl⟩ := su a (right_ne_zero_of_smul z)
    obtain ⟨fr, ξ, sm, b', mb', k, mk, nk, eq, same⟩ := l x mx r ((c m).2 b mb x ▸ left_ne_zero_of_smul z) j mj u nr
    refine ⟨fr, ?_⟩
    rw [eg, eg, ← mul_assoc, (c m).2 b mb, (c m).2 b mb, ← same, ← eq, (c m).2 k mk,
      ← h.lev _ (mul_mem (inv_mem mb) mb') _ (mul_mem (mul_mem (inv_mem mb) mk) (inv_mem (inv_mem mb))) (nk.conj b⁻¹) f mf,
      ← sm x⁻¹ (by simpa) (x * b), inv_inv x, ← eq]
    exact congrArg (fun a => n m (u * x) r • e (f a)) (by group)
  by_cases! z : ∀ a, e (g a) = 0; · simp [h.inj g mg z]
  obtain ⟨a₀, z⟩ := z
  refine Submodule.subset_span ⟨_, _, h.left _ g mg, (X.sys 𝒮 𝒜).isCo_of.inv j.g⁻¹ r g mg (h.left _ g mg), fun u mu wu => ?_⟩
  have nr {u} (mu : u ∈ cong M' K N) (wu : part (wild p K) u = u) : IsWildOfLevelInFrame p M' (X.emb j.g) (X.emb j.g * u * (X.emb j.g)⁻¹) := by
    simpa only [mul_one] using IsWildOfLevelInFrame.conj (M := M') (g := 1) ⟨wu, by simpa⟩ (X.emb j.g)
  refine ⟨congrFun (h.eq (h.left u _ (h.left _ g mg)) (h.left _ g mg) fun a => ?_), List.forall_mem_map.2 fun i mi => ?_⟩
  · rw [map_inv, inv_inv]
    by_cases z : e (g (X.emb j.g * a)) = 0
    · by_contra ne
      exact ne ((key (z ▸ ne) (nr (inv_mem mu) (by rw [map_inv, wu]))).2.symm.trans (congrArg (fun a => e (g a)) (by rw [mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel_left])))
    · simpa only [mul_assoc, inv_mul_cancel_left] using (key z (nr mu wu)).2
  · change (X.emb (j.g⁻¹ * i.g))⁻¹ * u * X.emb (j.g⁻¹ * i.g) ∈ _
    simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc] using ((key z (nr mu wu)).1 i mi).2

variable {X} (hA : 𝒜 = ∅ ∨ 𝒜 = .univ) {k : ℕ} {n : List (SubspaceFlagVertex K N) → GA K N → ListChains (SubspaceFlagVertex K N)}
include hA

theorem opr_of_eq_cap (c : IsAdm X P k n) (m : f ∈ 𝒮) (s) : operatorDatum X 𝒮 e 𝒜 n ((X.sys 𝒮 𝒜).of s f) = cap X 𝒮 e 𝒜 (n s) f := by
  have E (s) {f} := h.cap_eq X 𝒜 (f := f) (c.cell s)
  have mem (s) {f} := h.cut_mem₂ (f := f) (c.cell s)
  have co := (X.sys 𝒮 𝒜).isCo_of
  refine Ch.Sys.IsCo.desc_of ⟨fun f => finsum_eq_zero_of_forall_eq_zero fun r => ?_, fun s => ⟨fun f m f' m' => ?_, fun x f m => ?_⟩,
    fun s f m z => finsum_eq_zero_of_forall_eq_zero fun r => Ch.Sys.of_null (Ch.mem_vanish.2 fun a al => ?_), fun γ s f m m' => ?_⟩ m
  · obtain _ | ⟨j, r⟩ := r; · simp
    rw [h.cut_eq_of_eq_smul (zero_mem _) fun a => by simp [show n [] a (j :: r) = 0 from not_not.1 fun z => by simpa using (c.car _ _ _ z).2 j], Ch.Sys.of_zero]
  · obtain ⟨T, x, y, z⟩ := ((E s (𝒮.add_mem m m')).and ((E s m).and (E s m'))).exists
    rw [x, y, z, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => .trans (congrArg _ (h.cut_eq_of_eq_smul (add_mem (mem s m r) (mem s m' r)) (by simp [h.apply_cut_eq_smul (c.cell s) m, h.apply_cut_eq_smul (c.cell s) m'])))
      ((co.lin r).add _ (mem s m r) _ (mem s m' r))
  · obtain ⟨T, y, z⟩ := ((E s (𝒮.smul_mem x m)).and (E s m)).exists
    rw [y, z, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => .trans (congrArg _ (h.cut_eq_of_eq_smul (𝒮.smul_mem x (mem s m r)) (by simp [h.apply_cut_eq_smul (c.cell s) m, smul_comm x]))) ((co.lin r).smul x _ (mem s m r))
  · refine congrFun (h.cut_eq_of_eq_smul (zero_mem _) fun b => ?_) a
    by_cases y : n s b r = 0; · simp [y]
    rw [Ch.mem_vanish.1 z b fun F sh => ?_]; · simp
    have := al F fun j mj => let ⟨i, mi, e⟩ := (c.car _ _ _ y).2 j mj; e ▸ sh i mi
    obtain rfl | rfl := hA <;> simpa [Side.Allows] using this
  · have bij := (MulAction.bijective (β := SubspaceFlagVertex K N) γ).list_map
    refine (finsum_eq_of_bijective _ bij fun r => (co.inv γ r _ (mem s m r) (h.left _ _ (mem s m r))).symm.trans
      (congrArg _ (h.cut_eq_of_eq_smul (h.left _ _ (mem s m r)) fun a => ?_).symm)).symm
    have := c.eqv γ s ((X.emb γ)⁻¹ * a)
    rw [mul_inv_cancel_left] at this
    refine (h.apply_cut_eq_smul (c.cell s) m r _).trans (congrArg (· • _) ((DFunLike.congr_fun this (r.map (γ • ·))).trans ?_).symm)
    simp only [psh, lin_eq, gen, Finsupp.smul_single_one]
    exact Finsupp.mapDomain_apply_of_injective bij.1 _ _

theorem deg_opr_of_isAdm (c : IsAdm X P k n) : Deg k (operatorDatum X 𝒮 e 𝒜 n) := fun _ _ => Ch.Sys.mem_of_deg _ fun s f m l => by
  rw [h.opr_of_eq_cap hA c m]
  refine finsum_induction (· ∈ _) (zero_mem _) (fun _ _ => add_mem) fun r => ?_
  by_cases! z : ∀ a, n s a r = 0
  · rw [h.cut_eq_of_eq_smul (zero_mem _) (by simp [z])]; simp
  · exact Ch.Sys.of_mem (by have := (c.car _ _ _ z.choose_spec).1; omega)

theorem eventually_opr_mem_bdd {n : ℕ → _} (c : ∀ m, IsAdm X P k (n m)) (l : ∀ s, EventuallyMovesFlagLittle X P M M' (n · s)) (x) : ∀ᶠ m in atTop, operatorDatum X 𝒮 e 𝒜 (n m) x ∈ Bdd X M' _ := by
  induction x using Ch.Sys.Ch.ind with
  | of s f m => simpa only [h.opr_of_eq_cap hA (c _) m] using h.cap_bdd X (fun m => (c m).cell s) (l s) m
  | add x y a b => exact (a.and b).mono fun _ k => by rw [map_add]; exact add_mem k.1 k.2

theorem ret_eq {D} (q : IsPair X P (theFlow X P) D) (i x) : x - d (ret X P 𝒮 e 𝒜 i x) - ret X P 𝒮 e 𝒜 i (d x) = operatorDatum X 𝒮 e 𝒜 (D i) x := by
  induction x using Ch.Sys.Ch.ind with
  | add x y a b => simp only [map_add, ← a, ← b]; abel
  | of s f m =>
  rw [h.opr_of_eq_cap hA (q.adm' i) m]
  induction i with
  | zero =>
    rw [cap, finsum_eq_single _ s fun r ne => by rw [h.cut_eq_of_eq_smul (zero_mem _) (by simp [q.zero, gen, ne])]; simp, h.cut_eq_of_eq_smul m (by simp [q.zero, gen])]; simp [ret]
  | succ i ih =>
    have k := h.d_cap X (𝒜 := 𝒜) ((q.adm i).cell s) m
    have b := h.cap_cob X (𝒜 := 𝒜) (q.adm i).cell m s
    have c (i) := (q.adm' i).cell s
    simp only [q.eq] at k
    rw [h.cap_sub X ((c _).sub (c _)) b.1 m, h.cap_sub X (c _) (c _) m, b.2, ← ih] at k
    rw [ret, Finset.sum_range_succ, ← ret]
    simp only [LinearMap.add_apply, map_add, h.opr_of_eq_cap hA (q.adm i) m, k, (h.valid X (𝒜 := 𝒜)).d_of m, map_cob, ArtinSoluble.Z.K.cob_add]
    abel
end IsCut

theorem IsRet.null {X : Side p K} {Ψ : OrdinaryCoefficientSystem N K R W} {H} (h : IsRet X M Ψ H) [AddCommGroup Y] [Module R Y] [Ch.DifferentialGrading Y] {T : Ψ.Ch →ₗ[R] Y} (hom : IsHom 0 T)
    (z : Bdd X M Ψ ≤ T.ker) : ∃ G : Ψ.Ch →ₗ[R] Y, Deg 1 G ∧ (∀ x, T x = d (G x) + G (d x)) ∧ ∀ x, ∀ᶠ m in atTop, G x = T (H m x) := by
  have this (x) : ∃ y, ∀ᶠ m in atTop, y = T (H m x) := by
    obtain ⟨m, k⟩ := eventually_atTop.1 (h.step x)
    exact ⟨T (H m x), eventually_atTop.2 ⟨m, Nat.le_induction rfl fun i l e => e.trans (LinearMap.sub_mem_ker_iff.1 (z (k i l))).symm⟩⟩
  choose G hG using this
  refine ⟨⟨⟨G, fun x y => ?_⟩, fun r x => ?_⟩, fun i x mem => ?_, fun x => ?_, hG⟩
  · obtain ⟨m, k⟩ := ((hG (x + y)).and ((hG x).and (hG y))).exists; simp [k]
  · obtain ⟨m, k⟩ := ((hG (r • x)).and (hG x)).exists; simp [k]
  · obtain ⟨m, k⟩ := (hG x).exists; simpa [k] using hom.deg (h.deg m mem)
  · obtain ⟨m, a, k⟩ := ((h.mem x).and ((hG x).and (hG (d x)))).exists
    simpa [k, hom.comm, sub_sub, sub_eq_zero] using z a

variable {B : Sh.Blk N N' K} (le : B.V ⊆ wild p K)
include le

theorem isPair : ∃ D, IsPair X (stab p B) (theFlow X (stab p B)) D := by
  choose rep hr using exists_rep (N := N) X
  obtain ⟨ι, _, t, ht, mv, a, g⟩ := exists_geo B X le rep
  exact Classical.epsilon_spec (g.exists_pair X hr)

theorem exists_ret {n : ℕ} (ne : n ≠ 0) : ∃ M ≠ 0, ∀ {R W W₀ : Type} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W₀] [Module R W₀] {𝒮} {e : W →ₗ[R] W₀} {𝒜},
    IsCut p (stab p B) n 𝒮 e → 𝒜 = ∅ ∨ 𝒜 = .univ → IsRet X M _ (ret X (stab p B) 𝒮 e 𝒜) := by
  obtain ⟨D, q⟩ := isPair X le
  obtain ⟨M, ne, l⟩ := q.late n ne
  refine ⟨M, ne, fun h hA => ⟨fun m i x mem => ?_, fun x => ?_, fun x => ?_⟩⟩
  · rw [ret, LinearMap.sum_apply]; exact sum_mem fun i _ => h.deg_opr_of_isAdm hA (q.adm i) mem
  · simpa only [h.ret_eq hA q] using h.eventually_opr_mem_bdd hA q.adm' (fun s => (l s).2) x
  · simpa only [ret, Finset.sum_range_succ, LinearMap.add_apply, add_sub_cancel_left] using h.eventually_opr_mem_bdd hA q.adm (fun s => (l s).1) x

theorem ret_nat {𝒮'} {e' : W' →ₗ[R'] W₀'} {𝒜'} (h : IsCut p (stab p B) M 𝒮 e) (h' : IsCut p (stab p B) M' 𝒮' e') (hA : 𝒜 = ∅ ∨ 𝒜 = .univ) (hA' : 𝒜' = ∅ ∨ 𝒜' = .univ)
    (w : (GA K N → W) → GA K N → W') (w₀ : W₀ →+ W₀') (mem : ∀ f ∈ 𝒮, w f ∈ 𝒮') (ov : ∀ f ∈ 𝒮, ∀ a, e' (w f a) = w₀ (e (f a)))
    (Φ : (X.sys 𝒮 𝒜).Ch →+ (X.sys 𝒮' 𝒜').Ch) (of : ∀ s, ∀ f ∈ 𝒮, Φ ((X.sys 𝒮 𝒜).of s f) = (X.sys 𝒮' 𝒜').of s (w f)) (m x) :
    ret X (stab p B) 𝒮' e' 𝒜' m (Φ x) = Φ (ret X (stab p B) 𝒮 e 𝒜 m x) := by
  obtain ⟨D, q⟩ := isPair X le
  simp only [ret, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction x using Ch.Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s f m =>
  have c := (q.adm i).cell s
  obtain ⟨T, a, b⟩ := ((h.cap_eq X 𝒜 c m).and (h'.cap_eq X 𝒜' c (mem f m))).exists
  rw [of s f m, h.opr_of_eq_cap hA (q.adm i) m, h'.opr_of_eq_cap hA' (q.adm i) (mem f m), a, b, map_sum]
  exact Finset.sum_congr rfl fun r _ => by
    rw [of _ _ (h.cut_mem₂ c m r), h'.cut_eq_of_eq_smul (mem _ (h.cut_mem₂ c m r)) fun a => by rw [ov _ (h.cut_mem₂ c m r), h.apply_cut_eq_smul c m, map_zsmul, ov f m]]

end ArtinAllFields.EF.Op.BoundedChains
