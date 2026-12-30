import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Filter MonoidAlgebra

variable {k : Type} [Field k] {T : Type} [CommGroup T]

open Classical in
private def slice (φ : k[T × T]) (q r : T × T → T) (z : T) : k[T] :=
  ∑ x ∈ φ.coeff.support, if q x = z then single (r x) (φ.coeff x) else 0

private theorem slice_ne_zero {φ : k[T × T]} {q r : T × T → T} {x : T × T} (hx : x ∈ φ.coeff.support)
    (h : ∀ y, q y = q x → r y = r x → y = x) : slice φ q r (q x) ≠ 0 := by
  classical
  refine ne_of_apply_ne (·.coeff (r x)) ?_
  rw [slice, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem x hx]
  · simpa using hx
  · intro y _ hy
    split_ifs with hq
    · simp [mt (h y hq) hy]
    · simp

def push {T' : Type} [CommGroup T'] (e : T →* T') : k[T] →ₐ[k] k[T'] := mapDomainAlgHom k k e

@[simp]
theorem push_single {T' : Type} [CommGroup T'] (e : T →* T') (x : T) (c : k) :
    push e (single x c) = single (e x) c := mapDomain_single

theorem push_ne_zero {T' : Type} [CommGroup T'] {e : T →* T'} (he : Function.Injective e) {a : k[T]}
    (ha : a ≠ 0) : push e a ≠ 0 :=
  (map_ne_zero_iff (push e) (mapDomain_injective he)).2 ha

def tensor (a b : k[T]) : k[T × T] := push (.inl T T) a * push (.inr T T) b

theorem tensor_ne_zero [UniqueProds T] {a b : k[T]} (ha : a ≠ 0) (hb : b ≠ 0) : tensor a b ≠ 0 :=
  mul_ne_zero (push_ne_zero (Prod.mk_left_injective 1) ha) (push_ne_zero (Prod.mk_right_injective 1) hb)

variable [TopologicalSpace T]

def mulBy : LocallyConstant T k →ₐ[k] Module.End k (LocallyConstant T k) := Algebra.lmul k _

omit [CommGroup T] in
@[simp]
theorem mulBy_apply (f f' : LocallyConstant T k) : mulBy f f' = f * f' := rfl

variable [IsTopologicalGroup T]

abbrev convolution : k[T] →ₐ[k] Module.End k (LocallyConstant T k) := (regular k).asAlgebraHom

variable (k) in
abbrev cut (U : OpenSubgroup T) : Module.End k (LocallyConstant T k) := mulBy (indicator k U)

def twoSided (e : T →* T) : k[T × T] →ₐ[k] Module.End k (Module.End k (LocallyConstant T k)) :=
  lift k _ _
    { toFun x := LinearMap.mulLeftRight k (regular k (e x.1), regular k (e x.2))
      map_one' := LinearMap.ext fun X => by simp
      map_mul' x y := LinearMap.ext fun X => by simp [mul_comm x.2 y.2, mul_assoc] }

theorem twoSided_apply (e : T →* T) (φ : k[T × T]) (X : Module.End k (LocallyConstant T k)) :
    twoSided e φ X = φ.coeff.sum fun x c => c • (regular k (e x.1) * X * regular k (e x.2)) := by
  simp [twoSided, lift_apply]

theorem twoSided_tensor_mul (e : T →* T) (a b : k[T]) (φ : k[T × T])
    (X : Module.End k (LocallyConstant T k)) :
    twoSided e (tensor a b * φ) X = convolution (push e a) * twoSided e φ X * convolution (push e b) := by
  have h (a : k[T]) (Y) : twoSided e (push (.inl T T) a) Y = convolution (push e a) * Y ∧
      twoSided e (push (.inr T T) a) Y = Y * convolution (push e a) := by
    induction a using induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, add_mul, mul_add]
    | single x c => simp [twoSided_apply]
  simp only [tensor, map_mul, Module.End.mul_apply, h, mul_assoc]

variable [CompactSpace T] [TotallyDisconnectedSpace T]

open Classical in
variable (k) in
theorem eventually_cut_regular (x : T) :
    ∀ᶠ U in atBot, cut k U * regular k x * cut k U = if x = 1 then cut k U else 0 := by
  split_ifs with hx
  · refine .of_forall fun U => ?_
    ext f y
    simp +contextual [hx, indicator_apply]
  · obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_ne (x := x)) (Ne.symm hx)
    filter_upwards [eventually_le_atBot V.toOpenSubgroup] with U hU
    have : x ∉ U := fun h => hV (hU h) rfl
    ext f y
    by_cases hy : y ∈ U <;> simp [indicator_apply, hy, mul_mem_cancel_right, this]

theorem eventually_cut_convolution (a : k[T]) :
    ∀ᶠ U in atBot, cut k U * convolution a * cut k U = a.coeff 1 • cut k U := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb =>
    filter_upwards [ha, hb] with U ha hb
    simp [mul_add, add_mul, add_smul, ha, hb]
  | single x c =>
    filter_upwards [eventually_cut_regular k x] with U hU
    rw [Representation.asAlgebraHom_single, mul_smul_comm, smul_mul_assoc, hU]
    split_ifs with hx <;> simp [hx]

theorem exists_cut_eq [UniqueProds T] {a b : k[T]} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ z : k[T],
    ∀ᶠ U in atBot, cut k U * (convolution a * convolution z * convolution b) * cut k U = cut k U := by
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 (mt coeff_eq_zero.1 (mul_ne_zero ha hb))
  refine ⟨single x⁻¹ ((a * b).coeff x)⁻¹, ?_⟩
  filter_upwards [eventually_cut_convolution (a * b * single x⁻¹ ((a * b).coeff x)⁻¹)] with U hU
  rwa [coeff_mul_single_apply, one_mul, inv_inv, mul_inv_cancel₀ hx, one_smul, mul_right_comm a, map_mul,
    map_mul] at hU

theorem exists_twoSided_mul_twoSided [UniqueProds T] {φ : k[T × T]} (hφ : φ ≠ 0) :
    ∃ (a b : k[T]) (z : T), a ≠ 0 ∧ b ≠ 0 ∧ ∀ e : T →* T, Function.Injective e → ∀ᶠ U in atBot,
      twoSided e φ (cut k U) * regular k (e z) * twoSided e φ (cut k U) =
        convolution (push e a) * cut k U * convolution (push e b) := by
  classical
  have hS : φ.coeff.support.Nonempty := by simpa
  obtain ⟨_, hu', _, hv', h⟩ := UniqueProds.uniqueMul_of_nonempty (hS.image Prod.snd) (hS.image Prod.fst)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
  obtain ⟨z, hz⟩ : ∃ z, ∀ x ∈ φ.coeff.support, ∀ y ∈ φ.coeff.support,
      x.2 * z * y.1 = 1 ↔ x.2 = u.2 ∧ y.1 = v.1 := by
    refine ⟨(u.2 * v.1)⁻¹, fun x hx y hy => ?_⟩
    rw [mul_right_comm, mul_inv_eq_one]
    exact ⟨h (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy), fun h => by rw [h.1, h.2]⟩
  refine ⟨slice φ Prod.snd Prod.fst u.2, slice φ Prod.fst Prod.snd v.1, z,
    slice_ne_zero hu fun _ h h' => Prod.ext h' h, slice_ne_zero hv fun _ => Prod.ext, fun e he => ?_⟩
  filter_upwards [φ.coeff.support.eventually_all.2 fun x _ => φ.coeff.support.eventually_all.2 fun y _ =>
    eventually_cut_regular k (e (x.2 * z * y.1))] with U hU
  simp only [twoSided_apply, Finsupp.sum, slice, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => ?_
  trans φ.coeff y • φ.coeff x •
    (regular k (e x.1) * (cut k U * regular k (e (x.2 * z * y.1)) * cut k U) * regular k (e y.2))
  · simp only [map_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  simp only [hU x hx y hy, map_eq_one_iff e he, hz x hx y hy]
  by_cases h₁ : x.2 = u.2 <;> by_cases h₂ : y.1 = v.1 <;> simp [h₁, h₂]

theorem exists_cut_twoSided {φ : k[T × T]} (hφ : φ ≠ 0) :
    ∃ (ν : k[T]) (z : T), ν ≠ 0 ∧ ∀ e : T →* T, Function.Injective e → ∀ᶠ U in atBot, ∀ f,
      cut k U * (twoSided e φ (mulBy f) * regular k (e z)) * cut k U =
        mulBy (convolution (push e ν) f) * cut k U := by
  classical
  obtain ⟨u, hu⟩ : φ.coeff.support.Nonempty := by simpa
  obtain ⟨z, hz⟩ : ∃ z, ∀ x, x * z = 1 ↔ x = u.1 * u.2 := ⟨_, fun _ => mul_inv_eq_one⟩
  refine ⟨slice φ (fun x => x.1 * x.2) Prod.fst (u.1 * u.2), z,
    slice_ne_zero (q := fun x => x.1 * x.2) hu fun _ h h' => Prod.ext h' (by simpa [h'] using h),
    fun e he => ?_⟩
  filter_upwards [φ.coeff.support.eventually_all.2 fun x _ =>
    eventually_cut_regular k (e (x.1 * x.2 * z))] with U hU f
  simp only [twoSided_apply, Finsupp.sum, slice, map_sum, Finset.sum_mul, Finset.mul_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  trans φ.coeff x • (mulBy (regular k (e x.1) f) * (cut k U * regular k (e (x.1 * x.2 * z)) * cut k U))
  · ext f' y
    simp [mul_left_comm (indicator k U y)]
  simp only [hU x hx, map_eq_one_iff e he, hz]
  split_ifs <;> simp

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
