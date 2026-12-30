import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Defs
import Gln.AnabelianGeometry.CoveringTowers.Traces.Reidemeister

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix Traces
open scoped Kronecker

section Averages

variable {K H : Type} [Field K] [Group H] {N : Subgroup H} [N.Normal]

theorem average_of_support {f : H → K} (hf : Periodic N f) (h₀ : ∀ x ∉ N, f x = 0) :
    average K N f = (N.index : K)⁻¹ * f 1 := by
  rw [average, finsum_eq_single _ 1 fun x hx => h₀ _ (by
    rwa [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']), hf.eq (y := 1) (QuotientGroup.out_eq' 1),
    smul_eq_mul]

theorem exists_action_on_invariants [CharZero K] [TopologicalSpace K] [IsTopologicalRing K] [N.FiniteIndex]
    {E ι : Type} [Group E] [TopologicalSpace E] [Fintype ι] [DecidableEq ι] (R : E →ₜ* Matrix ι ι K)
    (j : H →* Matrix ι ι K) (hN : N ≤ j.ker) (hj : ∀ a x, ∃ y, j x * R a = R a * j y) :
    ∃ (m : ℕ) (s : E →ₜ* Matrix (Fin m) (Fin m) K), (∀ a x (t : K), R a = t • j x → s a = t • 1) ∧
      ∀ a, average K N (fun x => (j x * R a).trace) = (s a).trace := by
  have h₁ (x : H) : j x * average K N j = average K N j := by
    simpa only [mul_average, map_mul] using average_mul_left (K := K) (periodic_of_le_ker hN) x
  have h₂ (a : E) : average K N j * (R a * average K N j) = R a * average K N j := by
    choose y hy using hj a
    simp only [average_mul j, ← mul_assoc (j _), hy, mul_assoc (R a), h₁, average_const]
  obtain ⟨m, A, B, hAB, hBA⟩ := exists_mul_eq_of_idempotent (P := average K N j) (by simpa using h₂ 1)
  refine ⟨m, ⟨⟨⟨fun a => B * R a * A, by simp [hBA]⟩, fun a b => ?_⟩,
    (continuous_const.matrix_mul R.continuous).matrix_mul continuous_const⟩, fun a x t h => ?_, fun a => ?_⟩
  · simpa [← hAB, Matrix.mul_assoc, hBA] using (congrArg (B * R a * · * A) (h₂ b)).symm
  · change B * R a * A = _
    simpa [h, ← hAB, Matrix.mul_assoc, hBA] using congrArg (fun C => t • (B * C * A)) (h₁ x)
  · change _ = (B * R a * A).trace
    rw [trace_mul_cycle, hAB, average_mul, ← traceLinearMap_apply _ K, map_average]
    rfl

end Averages

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {V W : Family p Φ.group} {N N' : Subgroup Φ.group}
  {f : Φ.kernel → PadicAlgCl p} {e : Φ.group} {χ : Φ.kernel →* PadicAlgCl p}
  {θ θ' : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} {B B' : Matrix (Fin n) (Fin n) (PadicAlgCl p)}

omit [Fact p.Prime] in
theorem normalCore_subgroupOf_le (U : Subgroup Φ.kernel) :
    (U.map Φ.kernel.subtype).normalCore.subgroupOf Φ.kernel ≤ U := fun _ hx =>
  (Subgroup.mem_map_iff_mem Φ.kernel.subtype_injective).1 (Subgroup.normalCore_le _ hx)

omit [Fact p.Prime] in
theorem exists_normal_le {U : Subgroup Φ.kernel} (hU : IsOpen (U : Set Φ.kernel)) :
    ∃ N : Subgroup Φ.group, N.Normal ∧ IsOpenIn N Φ.kernel ∧ N.subgroupOf Φ.kernel ≤ U :=
  ⟨_, inferInstance, (IsOpenIn.map_subtype hU).normalCore, normalCore_subgroupOf_le U⟩

omit [Fact p.Prime] in
theorem isOpen_fixer {A : Type*} [Monoid A] {θ : Φ.kernel →* A} (hθ : IsOpen (θ.ker : Set Φ.kernel)) :
    IsOpen (fixer θ : Set Φ.group) := by
  obtain ⟨U, hU⟩ := (IsOpenIn.map_subtype hθ).exists_openNormal_commutator_le
  refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun c hc x => ?_) U.isOpen
  have : θ (MulAut.conjNormal c x * x⁻¹) = 1 :=
    (Subgroup.mem_map_iff_mem (K := θ.ker) Φ.kernel.subtype_injective).1
      (hU (Subgroup.commutator_mem_commutator hc x.2))
  rw [← inv_mul_cancel_right (MulAut.conjNormal c x) x, map_mul θ, this, one_mul]

omit [Fact p.Prime] in
theorem derived_le_map_ker {A : Type*} [Monoid A] {θ : Φ.kernel →* A} (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (hc : ∀ x y, Commute (θ x) (θ y)) : derived Φ.kernel 1 ≤ θ.ker.map Φ.kernel.subtype := by
  have h (x y : Φ.kernel) : θ (x * y * x⁻¹ * y⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, hc x y]
    simp only [← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one]
  exact (derived_one_le_iff ((IsOpenIn.map_subtype hθ).isClosed Φ.isClosed_kernel)).2 fun x hx y hy =>
    ⟨_, h ⟨x, hx⟩ ⟨y, hy⟩, rfl⟩

variable (χ θ) in
theorem inf_ker_le_ker_twistBy : χ.ker ⊓ θ.ker ≤ (twistBy χ θ).ker := fun x hx =>
  show χ x • θ x = 1 by rw [χ.mem_ker.1 hx.1, θ.mem_ker.1 hx.2, one_smul]

theorem isOpen_ker_twistBy (hχ : IsOpen (χ.ker : Set Φ.kernel)) (hθ : IsOpen (θ.ker : Set Φ.kernel)) :
    IsOpen ((twistBy χ θ).ker : Set Φ.kernel) :=
  Subgroup.isOpen_mono (inf_ker_le_ker_twistBy χ θ) (hχ.inter hθ)

theorem span_twistBy (χ : Φ.kernel →* PadicAlgCl p) (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) :
    Submodule.span (PadicAlgCl p) (Set.range (twistBy χ θ)) = ⊤ :=
  top_unique <| hs.ge.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun x =>
    (Submodule.smul_mem_iff _ ((Group.isUnit x).map χ).ne_zero).1 (Submodule.subset_span ⟨x, rfl⟩)

theorem ne_one_of_one_lt (hn : 1 < n) (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) : θ ≠ 1 := by
  rintro rfl
  obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one hs (a := .of fun _ _ => 1) (by simp)
  obtain ⟨i, j, h⟩ := (Fin.nontrivial_iff_two_le.2 hn).exists_pair_ne
  simpa [h] using congr($hc i j)

theorem average_eq_zero [N.Normal] (hN : IsOpenIn N Φ.kernel) (hNθ : N.subgroupOf Φ.kernel ≤ θ.ker)
    (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) (h₁ : θ ≠ 1) :
    average (PadicAlgCl p) (N.subgroupOf Φ.kernel) θ = 0 := by
  have := hN.finiteIndex Φ.isClosed_kernel
  have hl (x) := average_mul_left (K := PadicAlgCl p) (periodic_of_le_ker hNθ) x
  have hr (x) := average_mul_right (K := PadicAlgCl p) (periodic_of_le_ker hNθ) x
  simp only [map_mul, ← mul_average, ← average_mul] at hl hr
  obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one hs
    (Set.forall_mem_range.2 fun x => (hl x).trans (hr x).symm)
  obtain rfl | h := eq_or_ne c 0
  · rw [hc, zero_smul]
  exact (h₁ (MonoidHom.ext fun x => smul_right_injective _ h (by simpa [hc] using hl x))).elim

theorem average_trace_eq_zero [N.Normal] (hN : IsOpenIn N Φ.kernel) (hNθ : N.subgroupOf Φ.kernel ≤ θ.ker)
    (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) (h₁ : θ ≠ 1) :
    average (PadicAlgCl p) (N.subgroupOf Φ.kernel) (fun x => (θ x * B).trace) = 0 := by
  have := hN.finiteIndex Φ.isClosed_kernel
  refine (map_average (traceLinearMap (Fin n) (PadicAlgCl p) (PadicAlgCl p)) (θ · * B)).symm.trans ?_
  rw [← average_mul, average_eq_zero hN hNθ hs h₁, zero_mul, map_zero]

variable (θ) in
def fixerToIntertwiners : fixer θ →ₜ* intertwiners θ where
  toFun c := ⟨(c.1, 1), fun x => by rw [Units.val_one, mul_one, one_mul]; exact c.2 x⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_one _).symm)
  continuous_toFun := by fun_prop

variable (θ) in
theorem inner_mem_intertwiners (x : Φ.kernel) : (x.1, θ.toHomUnits x) ∈ intertwiners θ := fun y => by
  change θ (x * y * x⁻¹) * θ x = θ x * θ y
  rw [← map_mul, inv_mul_cancel_right, map_mul]

def IsTwistedClassFunction (e : Φ.group) (f : Φ.kernel → PadicAlgCl p) : Prop :=
  ∀ y x, f (y * x * MulAut.conjNormal e y⁻¹) = f x

theorem isTwistedClassFunction_trace (hB : ∀ x, θ (MulAut.conjNormal e x) * B = B * θ x) :
    IsTwistedClassFunction e fun x => (θ x * B).trace := fun y x => by
  dsimp only
  rw [map_mul θ, mul_assoc, hB, ← mul_assoc, trace_mul_cycle, ← map_mul θ, inv_mul_cancel_left]

theorem periodic_trace (hNθ : N.subgroupOf Φ.kernel ≤ θ.ker) (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    Periodic (N.subgroupOf Φ.kernel) fun x => (θ x * B).trace :=
  fun y hy x => congrArg (fun A => (A * B).trace) (periodic_of_le_ker hNθ y hy x)

theorem pairing_eq_average (V : Family p Φ.group) (N : Subgroup Φ.group) (f : Φ.kernel → PadicAlgCl p)
    (e : Φ.group) :
    pairing V N f e = average (PadicAlgCl p) (N.subgroupOf Φ.kernel) fun x => f x * V N (x * e) := rfl

theorem pairing_congr (h : ∀ x ∈ Φ.kernel, V N (x * e) = W N (x * e)) (f : Φ.kernel → PadicAlgCl p) :
    pairing V N f e = pairing W N f e := by
  simp only [pairing_eq_average, fun x : Φ.kernel => h x x.2]

theorem pairing_const_mul (t : PadicAlgCl p) (f : Φ.kernel → PadicAlgCl p) :
    pairing V N (fun x => t * f x) e = t * pairing V N f e := by
  simp only [pairing, mul_assoc, ← mul_finsum, mul_left_comm _ t]

theorem pairing_sum (hN : IsOpenIn N Φ.kernel) {ι : Type*} (s : Finset ι) (f : ι → Φ.kernel → PadicAlgCl p) :
    pairing V N (fun x => ∑ i ∈ s, f i x) e = ∑ i ∈ s, pairing V N (f i) e := by
  have := hN.finiteIndex Φ.isClosed_kernel
  simp only [pairing_eq_average, Finset.sum_mul, average_sum]

theorem pairing_lefschetz (hN : IsOpenIn N Φ.kernel) (f : Φ.kernel → PadicAlgCl p) :
    pairing (lefschetz ρ V) N f e = pairing V N f e - average (PadicAlgCl p) (N.subgroupOf Φ.kernel) f *
      (1 + algebraMap ℚ_[p] _ (ρ.multiplier (Φ.proj e) : ℤ_[p])) := by
  have := hN.finiteIndex Φ.isClosed_kernel
  have h (x : Φ.kernel) : Φ.proj (x * e) = Φ.proj e := by rw [map_mul, Φ.mem_kernel.1 x.2, one_mul]
  simp only [pairing_eq_average, lefschetz, h, sub_sub, mul_sub, average_sub, average_mul]

theorem memberTrace_smul (t : PadicAlgCl p) : memberTrace V θ (t • B) e = t * memberTrace V θ B e := by
  simp only [memberTrace, mul_smul_comm, trace_smul, smul_eq_mul, pairing_const_mul]

theorem memberTrace_eq_of_intertwines {C : Matrix (Fin n) (Fin n) (PadicAlgCl p)} (hC : IsUnit C)
    (h : ∀ x, θ' x * C = C * θ x) (hB : B' * C = C * B) : memberTrace V θ' B' = memberTrace V θ B := by
  have hk : θ'.ker = θ.ker := Subgroup.ext fun x => by
    rw [MonoidHom.mem_ker, ← hC.mul_eq_right, h, hC.mul_eq_left, MonoidHom.mem_ker]
  obtain ⟨C, rfl⟩ := hC
  have ht (x) : θ' x * B' = C.1 * (θ x * B) * C⁻¹.1 := by
    rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, hB, ← mul_assoc, h, mul_assoc]
  simp only [memberTrace, hk, ht, trace_units_conj]

def integral (hN : IsOpenIn N Φ.kernel) [N.Normal] (f : Φ.kernel → PadicAlgCl p) (a : Iwasawa p Φ.kernel) :
    PadicAlgCl p :=
  ∑ᶠ x : Φ.kernel ⧸ N.subgroupOf Φ.kernel,
    (Iwasawa.proj p ⟨⟨N.subgroupOf Φ.kernel, hN.isOpen⟩, Subgroup.normal_subgroupOf⟩ a).coeff x • f x.out

theorem continuous_integral [N.Normal] (hN : IsOpenIn N Φ.kernel) (f : Φ.kernel → PadicAlgCl p) :
    Continuous (integral hN f) := by
  have := Subgroup.fintypeOfIndexNeZero (hN.relIndex_ne_zero Φ.isClosed_kernel)
  unfold integral
  simp only [finsum_eq_sum_of_fintype, ← algebraMap_smul (R := ℤ_[p]) ℚ_[p] _ (f _)]
  exact continuous_finsetSum _ fun x _ =>
    (continuous_subtype_val.comp (Iwasawa.continuous_coeff _ _)).smul continuous_const

theorem integral_sum [N.Normal] (hN : IsOpenIn N Φ.kernel) (hf : Periodic (N.subgroupOf Φ.kernel) f)
    {ι : Type} [Fintype ι] (a : ι → ℤ_[p]) (x : ι → Φ.kernel) :
    integral hN f (∑ i, a i • Iwasawa.of p (x i)) = ∑ i, a i • f (x i) := by
  classical
  have := Subgroup.fintypeOfIndexNeZero (hN.relIndex_ne_zero Φ.isClosed_kernel)
  simp only [integral, finsum_eq_sum_of_fintype, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← hf.eq (y := x i) (QuotientGroup.out_eq' _), map_smul, Iwasawa.proj_of]
  simp [Finsupp.single_apply]

variable (ρ) in
def IsClassMeasure (V : Family p Φ.group) (e : Φ.group) (a : Iwasawa p Φ.kernel) : Prop :=
  ∀ (N : Subgroup Φ.group) [N.Normal] (hN : IsOpenIn N Φ.kernel) (f : Φ.kernel → PadicAlgCl p),
    Periodic (N.subgroupOf Φ.kernel) f → IsTwistedClassFunction e f →
      integral hN f a = pairing (lefschetz ρ V) N f e

namespace IsIntegralOn

variable (hV : IsIntegralOn ρ Φ V)
include hV

theorem isClassFunction [N.Normal] (hN : IsOpenIn N Φ.kernel) : IsClassFunction N (V N) := by
  obtain ⟨_, r, hr, h⟩ := hV.character N hN
  exact ⟨fun y hy x => by simp [h, hr y hy], fun a b => by simp only [h, map_mul, (r a).trace_mul_comm]⟩

theorem isClassFunction_lefschetz [N.Normal] (hN : IsOpenIn N Φ.kernel) :
    IsClassFunction N (lefschetz ρ V N) :=
  ⟨fun y hy x => by simp [lefschetz, (hV.isClassFunction hN).periodic y hy, Φ.mem_kernel.1 (hN.le hy)],
    fun a b => by
      simp only [lefschetz, (hV.isClassFunction hN).comm a, map_mul, mul_comm (ρ.multiplier (Φ.proj a))]⟩

theorem continuous [N.Normal] (hN : IsOpenIn N Φ.kernel) : Continuous (V N) := by
  obtain ⟨_, r, -, h⟩ := hV.character N hN
  exact r.continuous.matrix_trace.congr fun e => (h e).symm

theorem periodic_summand [N.Normal] (hN : IsOpenIn N Φ.kernel) (hf : Periodic (N.subgroupOf Φ.kernel) f)
    (e : Φ.group) : Periodic (N.subgroupOf Φ.kernel) fun x => f x * V N (x * e) :=
  hf.mul ((hV.isClassFunction hN).periodic_mul _ e)

theorem pairing_eq_of_le [N.Normal] [N'.Normal] (hN : IsOpenIn N Φ.kernel) (hN' : IsOpenIn N' Φ.kernel)
    (h : N' ≤ N) (hf : Periodic (N.subgroupOf Φ.kernel) f) : pairing V N f = pairing V N' f := by
  ext e
  have := hN.finiteIndex Φ.isClosed_kernel
  have := hN'.finiteIndex Φ.isClosed_kernel
  have := (hN'.of_le h hN.le).finiteIndex (hN.isClosed Φ.isClosed_kernel)
  have hs := hV.periodic_summand hN hf e
  rw [pairing_eq_average, ← average_comp (N := N'.subgroupOf Φ.kernel) (.id _) Function.surjective_id
    (fun y hy => hs y (h hy)) hs]
  simp only [MonoidHom.id_apply, hV.invariants N' N hN' h hN.le, eigenspaceTrace_eq_average, mul_average]
  rw [average_comm, ← average_const (K := PadicAlgCl p) (N := N'.subgroupOf N) (pairing V N' f e)]
  congr 1 with y
  rw [pairing_eq_average,
    ← average_mul_left (hV.periodic_summand hN' (fun y hy => hf y (h hy)) e) ⟨y, hN.le y.2⟩]
  simp only [hf ⟨y, hN.le y.2⟩ y.2, MonoidHom.one_apply, one_mul, Subgroup.coe_mul, mul_assoc]

theorem pairing_eq [N.Normal] [N'.Normal] (hN : IsOpenIn N Φ.kernel) (hN' : IsOpenIn N' Φ.kernel)
    (hf : Periodic (N.subgroupOf Φ.kernel) f) (hf' : Periodic (N'.subgroupOf Φ.kernel) f) :
    pairing V N f = pairing V N' f :=
  (hV.pairing_eq_of_le hN (hN.inf hN') inf_le_left hf).trans
    (hV.pairing_eq_of_le hN' (hN.inf hN') inf_le_right hf').symm

theorem pairing_lefschetz_eq [N.Normal] [N'.Normal] (hN : IsOpenIn N Φ.kernel) (hN' : IsOpenIn N' Φ.kernel)
    (hf : Periodic (N.subgroupOf Φ.kernel) f) (hf' : Periodic (N'.subgroupOf Φ.kernel) f) :
    pairing (lefschetz ρ V) N f = pairing (lefschetz ρ V) N' f := by
  ext e
  have := hN.finiteIndex Φ.isClosed_kernel
  have := hN'.finiteIndex Φ.isClosed_kernel
  rw [pairing_lefschetz hN, pairing_lefschetz hN', hV.pairing_eq hN hN' hf hf',
    ← average_comp (.id _) Function.surjective_id hf hf']
  rfl

theorem pairing_conj [N.Normal] (hN : IsOpenIn N Φ.kernel) (hf : Periodic (N.subgroupOf Φ.kernel) f)
    (a e : Φ.group) :
    pairing V N f (a * e * a⁻¹) = pairing V N (fun x => f (MulAut.conjNormal a x)) e := by
  have := hN.finiteIndex Φ.isClosed_kernel
  have hs := hV.periodic_summand hN hf (a * e * a⁻¹)
  rw [pairing_eq_average, ← average_comp (N := N.subgroupOf Φ.kernel) (MulAut.conjNormal a).toMonoidHom
    (MulEquiv.surjective _) (fun y hy x => ?_) hs, pairing_eq_average]
  · congr 1 with x
    rw [← (hV.isClassFunction hN).conj a (x * e), ← conj_mul]
    rfl
  · simp only [map_mul]
    exact hs _ (‹N.Normal›.conj_mem y.1 hy a) _

theorem pairing_one [N.Normal] (hN : IsOpenIn N Φ.kernel) (hf : Periodic (N.subgroupOf Φ.kernel) f) :
    pairing V N f 1 = (2 * g - 2) * f 1 + 2 * average (PadicAlgCl p) (N.subgroupOf Φ.kernel) f := by
  have := hN.finiteIndex Φ.isClosed_kernel
  have hi := (Nat.cast_ne_zero (R := PadicAlgCl p)).2 (hN.relIndex_ne_zero Φ.isClosed_kernel)
  rw [← sub_eq_iff_eq_add, pairing_eq_average, mul_average, ← average_sub, average_of_support
    (fun y hy x => congrArg₂ (· - 2 * ·) (hV.periodic_summand hN hf 1 y hy x) (hf y hy x))
    fun x hx => by rw [mul_one, (hV.deck N hN x x.2).2 hx, mul_comm, sub_self], mul_one, Subgroup.coe_one,
    (hV.deck N hN 1 (one_mem _)).1 (one_mem _), ← Subgroup.relIndex, inv_mul_eq_iff_eq_mul₀ hi]
  ring

theorem memberTrace_eq_pairing [N.Normal] (hN : IsOpenIn N Φ.kernel) (hNθ : N.subgroupOf Φ.kernel ≤ θ.ker)
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    memberTrace V θ B = pairing V N fun x => (θ x * B).trace :=
  hV.pairing_eq (IsOpenIn.map_subtype (Subgroup.isOpen_mono hNθ hN.isOpen)).normalCore hN
    (periodic_trace (normalCore_subgroupOf_le _) B) (periodic_trace hNθ B)

theorem memberTrace_eq_pairing_lefschetz [N.Normal] (hN : IsOpenIn N Φ.kernel)
    (hNθ : N.subgroupOf Φ.kernel ≤ θ.ker) (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) (h₁ : θ ≠ 1)
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    memberTrace V θ B = pairing (lefschetz ρ V) N fun x => (θ x * B).trace := by
  ext e
  rw [pairing_lefschetz hN, average_trace_eq_zero hN hNθ hs h₁, zero_mul, sub_zero,
    hV.memberTrace_eq_pairing hN hNθ]

theorem continuous_memberTrace (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) : Continuous (memberTrace V θ B) := by
  obtain ⟨N, _, hN, hNθ⟩ := exists_normal_le hθ
  have := Subgroup.fintypeOfIndexNeZero (hN.relIndex_ne_zero Φ.isClosed_kernel)
  have := hV.continuous hN
  rw [hV.memberTrace_eq_pairing hN hNθ]
  unfold pairing
  simp only [finsum_eq_sum_of_fintype]
  fun_prop

theorem memberTrace_conj (hθ : IsOpen (θ.ker : Set Φ.kernel)) {a : Φ.group}
    (h : ∀ x, θ (MulAut.conjNormal a x) = θ' x) (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) (e : Φ.group) :
    memberTrace V θ B (a * e * a⁻¹) = memberTrace V θ' B e := by
  obtain ⟨N, hn, hN, hNθ⟩ := exists_normal_le hθ
  rw [hV.memberTrace_eq_pairing hN hNθ, hV.pairing_conj hN (periodic_trace hNθ B),
    hV.memberTrace_eq_pairing hN fun x hx =>
      (h x).symm.trans (hNθ (x := MulAut.conjNormal a x) (hn.conj_mem x.1 hx a))]
  simp only [h]

theorem memberTrace_one (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) (h₁ : θ ≠ 1)
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) : memberTrace V θ B 1 = (2 * g - 2) * B.trace := by
  obtain ⟨N, _, hN, hNθ⟩ := exists_normal_le hθ
  rw [hV.memberTrace_eq_pairing hN hNθ, hV.pairing_one hN (periodic_trace hNθ B),
    average_trace_eq_zero hN hNθ hs h₁, map_one, one_mul, mul_zero, add_zero]

theorem exists_invariants (hθ : IsOpen (θ.ker : Set Φ.kernel)) :
    ∃ (m : ℕ) (r : intertwiners θ →ₜ* Matrix (Fin m) (Fin m) (PadicAlgCl p)),
      (∀ (a : intertwiners θ) (x : Φ.kernel) (t : PadicAlgCl p), a.1.1 = x → a.1.2.1 = t • θ x → r a = t • 1) ∧
        ∀ a : intertwiners θ, memberTrace V θ a.1.2 a.1.1 = (r a).trace := by
  obtain ⟨N, _, hN, hNθ⟩ := exists_normal_le hθ
  have := hN.finiteIndex Φ.isClosed_kernel
  obtain ⟨d, r, hr, ht⟩ := hV.character N hN
  obtain ⟨R, hR⟩ : ∃ R : intertwiners θ →ₜ* Matrix (Fin n × Fin d) (Fin n × Fin d) (PadicAlgCl p),
      ∀ a, R a = a.1.2.1 ⊗ₖ r a.1.1 :=
    ⟨⟨⟨⟨fun a => a.1.2.1 ⊗ₖ r a.1.1, by simp⟩, fun _ _ => by simp [mul_kronecker_mul]⟩,
      continuous_matrix fun i j =>
        ((Units.continuous_val.comp continuous_subtype_val.snd).matrix_elem i.1 j.1).mul
          ((r.continuous.comp continuous_subtype_val.fst).matrix_elem i.2 j.2)⟩, fun _ => rfl⟩
  let j := (Φ.kernel.subtype.prod θ.toHomUnits).codRestrict _ (inner_mem_intertwiners θ)
  have hj (x) : R (j x) = θ x ⊗ₖ r x := hR _
  obtain ⟨m, s, hs, h⟩ := exists_action_on_invariants (N := N.subgroupOf Φ.kernel) R (R.toMonoidHom.comp j)
    (fun x hx => (hj x).trans (by rw [hNθ hx, hr x hx, one_kronecker_one]))
    fun a => (MulAut.conjNormal a.1.1).surjective.forall.2 fun x => ⟨x, by
      change R (j _) * _ = _ * R (j _)
      rw [hj, hj, hR, ← mul_kronecker_mul, ← mul_kronecker_mul, a.2, ← map_mul r, ← map_mul r,
        MulAut.conjNormal_apply, inv_mul_cancel_right]⟩
  refine ⟨m, s, fun a x t h₁ h₂ => hs a x t ?_, fun a => ?_⟩
  · rw [hR, h₁, h₂, smul_kronecker, ← hj]
    rfl
  · rw [← h, hV.memberTrace_eq_pairing hN hNθ, pairing_eq_average]
    congr 1 with x
    rw [ht, ← trace_kronecker, map_mul r, mul_kronecker_mul, ← hj, hR a]
    rfl

theorem exists_representation (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) (h₁ : θ ≠ 1) :
    ∃ r : intertwiners θ →ₜ* Matrix (Fin ((2 * g - 2) * n)) (Fin ((2 * g - 2) * n)) (PadicAlgCl p),
      (∀ (a : intertwiners θ) (x : Φ.kernel) (t : PadicAlgCl p), a.1.1 = x → a.1.2.1 = t • θ x → r a = t • 1) ∧
        ∀ a : intertwiners θ, memberTrace V θ a.1.2 a.1.1 = (r a).trace := by
  obtain ⟨m, r, hr, ht⟩ := hV.exists_invariants hθ
  have hm := (hV.memberTrace_one hθ hs h₁ 1).symm.trans (ht 1)
  simp only [map_one, trace_one, Fintype.card_fin, sub_mul, sub_eq_iff_eq_add] at hm
  obtain rfl : (2 * g - 2) * n = m := by
    rw [Nat.sub_mul]
    exact Nat.sub_eq_of_eq_add (mod_cast hm)
  exact ⟨r, hr, ht⟩

theorem exists_representation_fixer (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) (h₁ : θ ≠ 1) :
    ∃ r : fixer θ →ₜ* Matrix (Fin ((2 * g - 2) * n)) (Fin ((2 * g - 2) * n)) (PadicAlgCl p),
      ∀ c : fixer θ, memberTrace V θ 1 c = (r c).trace := by
  obtain ⟨r, -, ht⟩ := hV.exists_representation hθ hs h₁
  exact ⟨r.comp (fixerToIntertwiners θ), fun c => ht (fixerToIntertwiners θ c)⟩

theorem memberTrace_of_commute (hθ : IsOpen (θ.ker : Set Φ.kernel)) (hc : ∀ x y, Commute (θ x) (θ y))
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    memberTrace V θ B = memberTrace (homologyTrace p) θ B :=
  funext fun _ => pairing_congr (fun _ _ => congrFun (hV.abelian _ (IsOpenIn.map_subtype hθ).normalCore
    (Subgroup.normal_le_normalCore.2 (derived_le_map_ker hθ hc))) _) _

theorem memberTrace_twistBy_one (hχ : IsOpen (χ.ker : Set Φ.kernel))
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    memberTrace V (twistBy χ 1) B = memberTrace (homologyTrace p) (twistBy χ 1) B :=
  hV.memberTrace_of_commute (isOpen_ker_twistBy hχ (by simp))
    (fun x _ => (Commute.one_left _).smul_left (χ x)) B

theorem exists_pairing_eq_sum [N.Normal] (hN : IsOpenIn N Φ.kernel) (e : Φ.group) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Φ.kernel) (a : ι → ℤ_[p]), ∀ f : Φ.kernel → PadicAlgCl p,
      Periodic (N.subgroupOf Φ.kernel) f → IsTwistedClassFunction e f →
        pairing (lefschetz ρ V) N f e = ∑ i, a i • f (x i) := by
  have := hN.finiteIndex Φ.isClosed_kernel
  obtain ⟨ι, _, x, a, h⟩ := (hV.isClassFunction_lefschetz hN).exists_measure (le_refl Φ.kernel)
    (fun e => (hV.congruence N hN e).imp fun a ha => by
      simp only [lefschetz, ha, ← PadicInt.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      rw [map_add, map_add, map_one, map_mul, map_natCast, Algebra.smul_def]
      ring) (Φ.kernel.normalizer_eq_top.ge (Subgroup.mem_top e))
  refine ⟨ι, ‹_›, fun i => (x i)⁻¹, a, fun f hf hc => ?_⟩
  rw [h _ hf.inv fun y u => (congrArg f (Subtype.ext (by simp [mul_assoc]))).trans (hc y u⁻¹)]
  simp only [inv_inv, pairing_eq_average]

theorem norm_pairing_le [N.Normal] (hN : IsOpenIn N Φ.kernel) (hf : Periodic (N.subgroupOf Φ.kernel) f)
    (hc : IsTwistedClassFunction e f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖pairing (lefschetz ρ V) N f e‖ ≤ C := by
  obtain ⟨ι, _, x, a, h⟩ := hV.exists_pairing_eq_sum hN e
  rw [h f hf hc]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hC 1)) fun i _ => ?_
  rw [← algebraMap_smul ℚ_[p], norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (a i).2).trans (hC _)

theorem exists_isClassMeasure (e : Φ.group) : ∃ a, IsClassMeasure ρ V e a := by
  let I := {N : Subgroup Φ.group // N.Normal ∧ IsOpenIn N Φ.kernel}
  have : Nonempty I := ⟨⟨Φ.kernel, inferInstance, .refl _⟩⟩
  let Z (M : I) := {a : Iwasawa p Φ.kernel | ∀ (N : Subgroup Φ.group) (_ : N.Normal)
    (hN : IsOpenIn N Φ.kernel), M.1 ≤ N → ∀ f, Periodic (N.subgroupOf Φ.kernel) f →
      IsTwistedClassFunction e f → integral hN f a = pairing (lefschetz ρ V) N f e}
  have hZ (M) : IsClosed (Z M) := by
    simp only [Z, Set.ofPred_forall]
    iterate 7 refine isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_integral _ _) continuous_const
  refine (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z ?_ ?_
    (fun M => (hZ M).isCompact) hZ).imp fun a ha N hn hN =>
      (Set.mem_iInter (s := Z)).1 ha ⟨N, hn, hN⟩ N hn hN le_rfl
  · rintro ⟨M, _, hM⟩ ⟨M', _, hM'⟩
    exact ⟨⟨M ⊓ M', inferInstance, hM.inf hM'⟩, fun a ha N hn hN h => ha N hn hN (inf_le_left.trans h),
      fun a ha N hn hN h => ha N hn hN (inf_le_right.trans h)⟩
  rintro ⟨M, _, hM⟩
  obtain ⟨ι, _, x, a, h⟩ := hV.exists_pairing_eq_sum hM e
  refine ⟨∑ i, a i • Iwasawa.of p (x i), fun N _ hN hle f hf hc => ?_⟩
  have hf' : Periodic (M.subgroupOf Φ.kernel) f := fun y hy => hf y (hle hy)
  rw [hV.pairing_lefschetz_eq hN hM hf hf', h f hf' hc, integral_sum hN hf]

theorem trace_eval {a : Iwasawa p Φ.kernel} (ha : IsClassMeasure ρ V e a) (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) (h₁ : θ ≠ 1)
    (hB : ∀ x, θ (MulAut.conjNormal e x) * B = B * θ x) :
    (Iwasawa.eval p θ hθ a * B).trace = memberTrace V θ B e := by
  obtain ⟨N, _, hN, hNθ⟩ := exists_normal_le hθ
  have := Subgroup.fintypeOfIndexNeZero (hN.relIndex_ne_zero Φ.isClosed_kernel)
  rw [hV.memberTrace_eq_pairing_lefschetz hN hNθ hs h₁,
    ← ha N hN _ (periodic_trace hNθ B) (isTwistedClassFunction_trace hB),
    Iwasawa.eval_eq_sum θ hθ ⟨⟨N.subgroupOf Φ.kernel, hN.isOpen⟩, Subgroup.normal_subgroupOf⟩ hNθ]
  simp only [integral, finsum_eq_sum_of_fintype, Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul]

end IsIntegralOn

theorem IsTwist.eventually_memberTrace_twistBy (hV : IsTwist ρ Φ V) [N.Normal] (hN : IsOpenIn N Φ.kernel) :
    ∀ᶠ c in large p Φ.group, ∀ (n : ℕ) (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      N.subgroupOf Φ.kernel ≤ θ.ker → ∀ χ : Φ.kernel →* PadicAlgCl p, IsOpen (χ.ker : Set Φ.kernel) →
        ∀ B, memberTrace V (twistBy χ θ) B c = memberTrace (homologyTrace p) (twistBy χ θ) B c := by
  filter_upwards [hV.germ N hN] with c hc n θ hNθ χ hχ B
  refine pairing_congr (hc _ (IsOpenIn.map_subtype
    (isOpen_ker_twistBy hχ (Subgroup.isOpen_mono hNθ hN.isOpen))).normalCore
      (Subgroup.normal_le_normalCore.2 fun x hx => ?_)) _
  obtain ⟨x, h, rfl⟩ := derived_le_map_ker hχ (fun _ _ => .all _ _) hx.2
  exact ⟨x, inf_ker_le_ker_twistBy χ θ ⟨h, hNθ hx.1⟩, rfl⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
