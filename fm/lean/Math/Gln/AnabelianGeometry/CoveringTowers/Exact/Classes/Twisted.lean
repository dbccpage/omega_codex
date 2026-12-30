import Gln.AnabelianGeometry.CoveringTowers.Exact.Defs
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Basic
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Derived

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Classes

open Filter Matrix Topology

section Abstract

variable {U R : Type} [Group U]

def twistedInduction [AddCommMonoid R] (H : Subgroup U) (α : MulAut U) (f : U → R) (x : U) : R :=
  ∑ᶠ y : U ⧸ H, f (y.out⁻¹ * x * α y.out)

def twistedClass (α : MulAut U) (N : Subgroup U) : Set (U ⧸ N) :=
  Set.range fun y : U => QuotientGroup.mk (y * α y⁻¹)

theorem out_inv_mul_mem (H : Subgroup U) (x : U) : (x : U ⧸ H).out⁻¹ * x ∈ H :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

theorem out_inv_mul_mem_iff {H : Subgroup U} {y : U ⧸ H} {x : U} : y.out⁻¹ * x ∈ H ↔ y = x := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']

theorem mk_mem_twistedClass {α : MulAut U} {N : Subgroup U} [hN : N.Normal] {x : U} :
    (x : U ⧸ N) ∈ twistedClass α N ↔ ∃ y, y⁻¹ * x * α y ∈ N :=
  exists_congr fun y => by rw [QuotientGroup.eq, hN.mem_comm_iff (b := α y)]; simp [mul_assoc]

theorem card_fixed_le_index [Finite U] (α : U →* U) (N : Subgroup U)
    (h : ∀ n : N, ∃ y, y⁻¹ * n * α y = 1) : Nat.card {y // α y = y} ≤ N.index := by
  choose y hy using h
  have key (n : N) (z : {y // α y = y}) : y n * z * (α (y n * z))⁻¹ = n := by
    rw [map_mul, z.2, eq_inv_of_mul_eq_one_right (hy n)]; group
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := N))
  rw [N.card_mul_index, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun z => y z.1 * z.2) ?_
  rintro ⟨n, z⟩ ⟨n', z'⟩ (he : y n * z = y n' * z')
  obtain rfl : n = n' := Subtype.ext (by rw [← key n z, he, key])
  rw [Subtype.ext (mul_left_cancel he)]

open Classical in
theorem exists_card_eq (α : MulAut U) {M N : Subgroup U} [M.Normal] [N.Normal] (hMN : M ≤ N)
    (hα : ∀ x ∈ M, α x ∈ M) (hN : ∀ n ∈ N, ∃ y, y⁻¹ * n * α y ∈ M) {ι : Type} [Finite ι] (s : ι → U)
    (hs : Function.Bijective fun i => (s i : U ⧸ M)) :
    ∃ c, 0 < c ∧ c ≤ N.index ∧ ∀ x : U, Nat.card {i // (s i)⁻¹ * x * α (s i) ∈ M} =
      if (x : U ⧸ N) ∈ twistedClass α N then c else 0 := by
  have := Finite.of_surjective _ hs.2
  let β := QuotientGroup.map M M α.toMonoidHom hα
  have hβ (x y : U) : y⁻¹ * x * α y ∈ M ↔ (y : U ⧸ M)⁻¹ * x * β y = 1 :=
    (QuotientGroup.eq_one_iff _).symm
  have : Nonempty {y // β y = y} := ⟨1, map_one _⟩
  refine ⟨Nat.card {y // β y = y}, Nat.card_pos, ?_, fun x => ?_⟩
  · rw [← N.index_map_eq (QuotientGroup.mk'_surjective M) (by simpa)]
    refine card_fixed_le_index β _ ?_
    rintro ⟨_, n, hn, rfl⟩
    obtain ⟨y, hy⟩ := hN n hn
    exact ⟨y, (hβ _ _).1 hy⟩
  split_ifs with hx <;> rw [mk_mem_twistedClass] at hx
  · obtain ⟨y, hy⟩ : ∃ y, y⁻¹ * x * α y ∈ M := by
      obtain ⟨y, hy⟩ := hx
      obtain ⟨z, hz⟩ := hN _ hy
      exact ⟨y * z, by simpa [mul_assoc] using hz⟩
    refine Nat.card_congr (((Equiv.ofBijective _ hs).trans (.mulLeft (y : U ⧸ M)⁻¹)).subtypeEquiv
      fun i => (hβ _ _).trans ?_)
    change _ ↔ β ((y : U ⧸ M)⁻¹ * s i) = (y : U ⧸ M)⁻¹ * s i
    rw [map_mul, map_inv, eq_inv_of_mul_eq_one_right ((hβ _ _).1 hy), inv_inv, mul_assoc, mul_assoc,
      mul_right_inj, inv_mul_eq_one, eq_comm]
  · exact Nat.card_eq_zero.2 (.inl ⟨fun i => hx ⟨_, hMN i.2⟩⟩)

end Abstract

section Ambient

variable {E R : Type} [Group E] {Q U L N : Subgroup E}

open Classical in
def extendByZero [Zero R] (Q : Subgroup E) (f : L → R) (x : Q) : R :=
  if h : x.1 ∈ L then f ⟨x, h⟩ else 0

theorem extendByZero_of_mem [Zero R] (f : L → R) {x : Q} (h : x.1 ∈ L) :
    extendByZero Q f x = f ⟨x, h⟩ := dite_eq_left h

theorem extendByZero_of_notMem [Zero R] (f : L → R) {x : Q} (h : x.1 ∉ L) :
    extendByZero Q f x = 0 := dite_eq_right h

def cosetInduction [AddCommMonoid R] (Q : Subgroup E) [Q.Normal] (e : E) (f : L → R) : Q → R :=
  twistedInduction (L.subgroupOf Q) (MulAut.conjNormal e) (extendByZero Q f)

theorem bijective_out_mul_out (hU : U ≤ L) (hL : L ≤ Q) (r : L → U) (hr : ∀ l, (r l).1⁻¹ * l ∈ N) :
    Function.Bijective fun i : (Q ⧸ L.subgroupOf Q) × (U ⧸ (N ⊓ U).subgroupOf U) =>
      ((i.1.out * Subgroup.inclusion (hU.trans hL) i.2.out : Q) : Q ⧸ (L ⊓ N).subgroupOf Q) := by
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ he
    obtain ⟨h₁, h₂⟩ : (i.out.1 * j.out)⁻¹ * (i'.out * j'.out) ∈ L ∧
        (i.out.1 * j.out)⁻¹ * (i'.out * j'.out) ∈ N := QuotientGroup.eq.1 he
    obtain rfl : i = i' := by
      rw [← i'.out_eq', ← out_inv_mul_mem_iff]
      simpa [mul_assoc, Subgroup.mem_subgroupOf] using
        mul_mem (mul_mem (hU j.out.2) h₁) (inv_mem (hU j'.out.2))
    refine Prod.ext rfl (?_ : j = j')
    rw [← j'.out_eq', ← out_inv_mul_mem_iff]
    exact ⟨by simpa [mul_assoc] using h₂, (j.out⁻¹ * j'.out).2⟩
  · rintro ⟨x⟩
    let l : L := ⟨_, out_inv_mul_mem (L.subgroupOf Q) x⟩
    refine ⟨(x, r l), QuotientGroup.eq.2 ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨L.mul_mem (inv_mem (hU (Subtype.mem _))) l.2, ?_⟩
    have := N.mul_mem (out_inv_mul_mem ((N ⊓ U).subgroupOf U) (r l)).1 (hr l)
    rwa [map_mul, mul_assoc, Subgroup.subtype_apply (r l), mul_inv_cancel_left] at this

open Classical in
theorem exists_cosetInduction_eq [AddCommMonoidWithOne R] [Q.Normal] [U.Normal] [N.Normal]
    [(L.subgroupOf Q).Normal] [(L.subgroupOf Q).FiniteIndex] [((N ⊓ U).subgroupOf U).FiniteIndex]
    (e : E) (hU : U ≤ L) (hL : L ≤ Q) (he : ∀ x ∈ L, e * x * e⁻¹ ∈ L) (r : L → U)
    (hr : ∀ l, (r l).1⁻¹ * l ∈ N) (hN : ∀ n ∈ N, ∃ y ∈ Q, y⁻¹ * n * (e * y * e⁻¹) ∈ N ⊓ U) :
    ∃ c : ℕ, 0 < c ∧ c ≤ N.relIndex Q ∧
      cosetInduction Q e (fun l => cosetInduction U e (fun _ : ↥(N ⊓ U) => (1 : R)) (r l)) =
        fun x : Q => if ↑x ∈ twistedClass (MulAut.conjNormal e) (N.subgroupOf Q) then (c : R) else 0 := by
  have : ((L ⊓ N).subgroupOf Q).Normal := Subgroup.normal_inf_normal (L.subgroupOf Q) (N.subgroupOf Q)
  obtain ⟨c, hc, hle, h⟩ := exists_card_eq (MulAut.conjNormal e) (M := (L ⊓ N).subgroupOf Q)
    (N := N.subgroupOf Q) (fun _ h => h.2) (fun x h => ⟨he _ h.1, ‹N.Normal›.conj_mem _ h.2 e⟩)
    (fun n hn => let ⟨y, hy, h⟩ := hN n hn; ⟨⟨y, hy⟩, hU h.2, h.1⟩) _ (bijective_out_mul_out hU hL r hr)
  refine ⟨c, hc, hle, funext fun x => ?_⟩
  have := Fintype.ofFinite (Q ⧸ L.subgroupOf Q)
  have := Fintype.ofFinite (U ⧸ (N ⊓ U).subgroupOf U)
  rw [← Nat.cast_zero (R := R), ← Nat.cast_ite, ← h, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.natCast_card_filter, Fintype.sum_prod_type, cosetInduction, twistedInduction,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  set l := i.out⁻¹ * x * MulAut.conjNormal e i.out with hl
  have key (j : U) : (i.out * Subgroup.inclusion (hU.trans hL) j)⁻¹ * x *
      MulAut.conjNormal e (i.out * Subgroup.inclusion (hU.trans hL) j) ∈ (L ⊓ N).subgroupOf Q ↔
        l.1 ∈ L ∧ j.1⁻¹ * l * (e * j * e⁻¹) ∈ N := by
    rw [← L.mul_mem_cancel_left (inv_mem (hU j.2)), ← L.mul_mem_cancel_right (he _ (hU j.2))]
    simp [Subgroup.mem_subgroupOf, hl, mul_assoc]
  clear_value l
  simp only [key]
  by_cases hl : l.1 ∈ L
  · rw [extendByZero_of_mem _ hl, cosetInduction, twistedInduction, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [extendByZero, dite_eq_ite, Subgroup.mem_inf, SetLike.coe_mem, and_true, hl, true_and]
    refine if_congr ?_ rfl rfl
    simp only [← QuotientGroup.eq_one_iff (N := N), Subgroup.coe_mul, QuotientGroup.mk_mul,
      QuotientGroup.eq.2 (hr ⟨l, hl⟩), MulAut.conjNormal_apply, Subgroup.coe_inv]
  · simp [extendByZero_of_notMem _ hl, hl]

end Ambient

variable {p g : ℕ} [Fact p.Prime]

section Sums

variable {H : Type} [Group H] [TopologicalSpace H]

def riemannSum (a : Iwasawa p H) (N : OpenNormalSubgroup H) (f : H → PadicAlgCl p) : PadicAlgCl p :=
  (Iwasawa.proj p N a).coeff.sum fun x c => c • f x.out

theorem riemannSum_comp_mk (a : Iwasawa p H) {N N' : OpenNormalSubgroup H} (h : N ≤ N')
    (f : H ⧸ N'.toSubgroup → PadicAlgCl p) :
    riemannSum a N (fun x => f x) = (Iwasawa.proj p N' a).coeff.sum fun x c => c • f x := by
  rw [← Iwasawa.mapDomain_proj (N := N) h]
  refine .symm ((Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])).trans
    (Finsupp.sum_congr fun x _ => ?_))
  congr 2
  conv_lhs => rw [← x.out_eq']
  rfl

theorem riemannSum_trace {n : ℕ} (a : Iwasawa p H) {θ : H →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
    (hθ : IsOpen (θ.ker : Set H)) {N : OpenNormalSubgroup H} (h : N.toSubgroup ≤ θ.ker)
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    riemannSum a N (fun x => (θ x * B).trace) = (Iwasawa.eval p θ hθ a * B).trace := by
  refine (riemannSum_comp_mk a le_rfl fun x => (QuotientGroup.lift _ θ h x * B).trace).trans ?_
  simp [Iwasawa.eval_eq_lift_proj θ hθ N h, MonoidAlgebra.lift_apply, Finsupp.sum, Finset.sum_mul]

end Sums

variable {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

open Classical in
theorem eventually_riemannSum_class (a : Iwasawa p Φ.kernel) (e : Φ.group) {N : Subgroup Φ.group}
    [N.Normal] (h : IsOpenIn N Φ.kernel) (c : PadicAlgCl p) : ∀ᶠ O in atBot,
      riemannSum a O (fun x => if ↑x ∈ twistedClass (MulAut.conjNormal e) (N.subgroupOf Φ.kernel) then c
        else 0) = classMass Φ a e N h • c := by
  let N' : OpenNormalSubgroup Φ.kernel := ⟨⟨_, h.isOpen⟩, Subgroup.normal_subgroupOf⟩
  filter_upwards [eventually_le_atBot N'] with O hO
  refine (riemannSum_comp_mk a hO fun x =>
    if x ∈ twistedClass (MulAut.conjNormal e) N'.toSubgroup then c else 0).trans ?_
  have : classMass Φ a e N h = ∑ x ∈ (Iwasawa.proj p N' a).coeff.support with
      x ∈ twistedClass (MulAut.conjNormal e) N'.toSubgroup, (Iwasawa.proj p N' a).coeff x :=
    finsum_cond_eq_sum_of_cond_iff _ fun hx =>
      ⟨fun h => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hx, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
  simp [this, Finsupp.sum, Finset.sum_smul, Finset.sum_filter]

theorem eventually_dvd {d : ℤ_[p]} (hd : d ≠ 0) : ∀ᶠ x in 𝓝 0, d ∣ x := by
  filter_upwards [Metric.ball_mem_nhds 0 (norm_pos_iff.2 hd)] with x hx
  refine (ValuationRing.dvd_total d x).resolve_right ?_
  rintro ⟨y, rfl⟩
  exact (mul_le_of_le_one_right (norm_nonneg x) y.norm_le_one).not_gt (by simpa using hx)

theorem exists_forall_conj_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Φ.kernel →ₜ* Multiplicative (ι → ℤ_[p])) (hf : Function.Surjective f)
    (hker : ∀ x, f x = 1 → x.1 ∈ derived Φ.kernel 1) {e : Φ.group} {A : Matrix ι ι ℤ_[p]}
    (hA : ∀ x, (f (MulAut.conjNormal e x)).toAdd = A *ᵥ (f x).toAdd) (hdet : (A - 1).det ≠ 0)
    {N : Subgroup Φ.group} [hN : N.Normal] (h : IsOpenIn N Φ.kernel) :
    ∃ N₀ ≤ N, N₀.Normal ∧ IsOpenIn N₀ Φ.kernel ∧ N ⊓ derived Φ.kernel 1 ≤ N₀ ∧
      ∀ n ∈ N₀, ∃ y ∈ Φ.kernel, y⁻¹ * n * (e * y * e⁻¹) ∈ N ⊓ derived Φ.kernel 1 := by
  have hk := h.relIndex_ne_zero (Profinite.isClosed_ker Φ.proj)
  have : ∀ᶠ x : Φ.kernel in 𝓝 1, ∀ i, N.relIndex Φ.kernel * (A - 1).det ∣ (f x).toAdd i :=
    eventually_all.2 fun i => (((continuous_apply i).comp
      (continuous_toAdd.comp (map_continuous f))).tendsto' 1 0 (by simp)).eventually
        (eventually_dvd (mul_ne_zero (Nat.cast_ne_zero.2 hk) hdet))
  obtain ⟨s, hs, hsub⟩ := (mem_nhds_subtype _ _ _).1 this
  obtain ⟨O, hO⟩ := Profinite.exists_openNormal_subset hs
  have hle : O.toSubgroup ⊓ N ⊔ N ⊓ derived Φ.kernel 1 ≤ N := sup_le inf_le_right inf_le_left
  refine ⟨_, hle, inferInstance, ((IsOpenIn.of_isOpen O.isOpen N).mono le_sup_left hle).trans h,
    le_sup_right, fun n hn => ?_⟩
  obtain ⟨o, ho, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hn
  choose v hv using @hsub ⟨o, h.le ho.2⟩ (hO ho.1)
  obtain ⟨z, hz⟩ := hf (.ofAdd (-((A - 1).adjugate *ᵥ v)))
  obtain ⟨y, hy, hfy⟩ : ∃ y : Φ.kernel, y.1 ∈ N ∧ (A - 1) *ᵥ (f y).toAdd = -(f ⟨o, h.le ho.2⟩).toAdd := by
    refine ⟨z ^ N.relIndex Φ.kernel, (N.subgroupOf Φ.kernel).pow_index_mem z, ?_⟩
    rw [map_pow, hz, toAdd_pow, toAdd_ofAdd, mulVec_smul, mulVec_neg, mulVec_mulVec, mul_adjugate,
      smul_mulVec, one_mulVec]
    ext i
    simp [hv, mul_assoc]
  have h₁ : y.1⁻¹ * o * (e * y * e⁻¹) ∈ N ⊓ derived Φ.kernel 1 := by
    refine ⟨N.mul_mem (N.mul_mem (inv_mem hy) ho.2) (hN.conj_mem _ hy e),
      hker (y⁻¹ * ⟨o, h.le ho.2⟩ * MulAut.conjNormal e y) (Multiplicative.toAdd.injective ?_)⟩
    rw [sub_mulVec, one_mulVec] at hfy
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hA, toAdd_one]
    linear_combination hfy
  refine ⟨y, y.2, ?_⟩
  convert mul_mem h₁ (Subgroup.Normal.conj_mem' inferInstance _ hw (e * y * e⁻¹)) using 1
  group

end MainClauses.AnabelianReciprocity.Tower.Exact.Classes
