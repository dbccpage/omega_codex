import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Residue
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Defs
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Integral
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Kernel

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Span

open Iwasawa Topology

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CompactSpace T] [CommGroup T'] [TopologicalSpace T'] [IsTopologicalGroup T'] [CompactSpace T']

@[irreducible]
def integralMod (f : C(T, ZMod p)) : Iwasawa p T →+ ZMod p :=
  .mk' (fun a => (integral p (.comp ⟨fun c : ZMod p => (c.val : ℤ_[p]), continuous_of_discreteTopology⟩ f)
    a).toZMod) fun _ _ => by simp only [map_add]

@[simp]
theorem integralMod_of (f : C(T, ZMod p)) (x : T) : integralMod f (of p x) = f x := by
  simp only [integralMod, AddMonoidHom.mk'_apply, integral_of, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, map_natCast, ZMod.natCast_zmod_val]

@[fun_prop]
theorem continuous_integralMod (f : C(T, ZMod p)) : Continuous (integralMod f) := by
  unfold integralMod
  exact continuous_toZMod.comp (integral p _).continuous

theorem continuous_integralMod_mul (f : C(T, ZMod p)) (b : Iwasawa p T) :
    Continuous fun a => integralMod f (a * b) :=
  (continuous_integralMod f).comp (continuous_mul_const b)

theorem integralMod_add (f f' : C(T, ZMod p)) (a : Iwasawa p T) :
    integralMod (f + f') a = integralMod f a + integralMod f' a := by
  induction a using Iwasawa.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | of x => simp
  | add a b ha hb => simp only [map_add, ha, hb]; ring

theorem integralMod_smul (f : C(T, ZMod p)) (c : ℤ_[p]) (a : Iwasawa p T) :
    integralMod f (c • a) = c.toZMod * integralMod f a := by
  simp only [integralMod, AddMonoidHom.mk'_apply, map_smul, smul_eq_mul, map_mul]

theorem integralMod_map (f : C(T', ZMod p)) (e : T →ₜ* T') (a : Iwasawa p T) :
    integralMod f (map p e a) = integralMod (f.comp e) a := by
  induction a using Iwasawa.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | of x => simp
  | add a b ha hb => simp only [map_add, ha, hb]

def convolve (a : Iwasawa p T) (f : C(T, ZMod p)) : C(T, ZMod p) :=
  ⟨fun x => integralMod f (a * of p x), by fun_prop⟩

theorem integralMod_mul (f : C(T, ZMod p)) (a b : Iwasawa p T) :
    integralMod f (a * b) = integralMod (convolve a f) b := by
  induction b using Iwasawa.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | of x => simp [convolve]
  | add a b ha hb => simp only [mul_add, map_add, ha, hb]

open Classical in
variable (p) in
def indicator (L : OpenNormalSubgroup T) (x : T ⧸ L.toSubgroup) : C(T, ZMod p) :=
  .comp ⟨fun y => if y = x then 1 else 0, continuous_of_discreteTopology⟩ ⟨_, QuotientGroup.continuous_mk⟩

theorem dvd_of_integralMod {a : Iwasawa p T} (h : ∀ f, integralMod f a = 0) : (p : Iwasawa p T) ∣ a := by
  classical
  have key (L x) (b : Iwasawa p T) : ((proj p L b).coeff x).toZMod = integralMod (indicator p L x) b := by
    induction b using Iwasawa.induction_on with
    | closed => exact isClosed_eq (continuous_toZMod.comp (continuous_coeff L x)) (by fun_prop)
    | of y => simp [indicator, Finsupp.single_apply]
    | add a b ha hb => simp [ha, hb]
  obtain ⟨b, rfl⟩ : a ∈ LinearMap.range ((p : ℤ_[p]) • LinearMap.id (R := ℤ_[p]) (M := Iwasawa p T)) := by
    refine mem_of_forall_proj_mem (isCompact_range (continuous_const_smul (p : ℤ_[p]))).isClosed fun L => ?_
    obtain ⟨b, hb⟩ := exists_proj_eq_smul fun x => toZMod_eq_zero_iff.1 ((key L x a).trans (h _))
    exact ⟨_, ⟨b, rfl⟩, hb.symm⟩
  exact ⟨b, by simp [Algebra.smul_def]⟩

theorem exists_level (S : Finset C(T, ZMod p)) :
    ∃ L : OpenNormalSubgroup T, ∀ f ∈ S, ∀ x : T, f (x : T ⧸ L.toSubgroup).out = f x := by
  obtain ⟨L, hL⟩ := exists_forall_sub_mem (.pi fun f : S => f.1) ⟨⊥, isOpen_discrete _⟩
  exact ⟨L, fun f hf x => sub_eq_zero.1 (congrFun (AddSubgroup.mem_bot.1 (hL x)) ⟨f, hf⟩)⟩

@[simps]
def tensor (f f' : C(T, ZMod p)) : C(T × T, ZMod p) := ⟨fun x => f x.1 * f' x.2, by fun_prop⟩

def doubleIntegral (f f' : C(T, ZMod p)) : SquareRing p T →+ ZMod p :=
  QuotientAddGroup.lift (Ideal.span {(p : Iwasawa p (T × T))}).toAddSubgroup (integralMod (tensor f f'))
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [AddMonoidHom.mem_ker, ← nsmul_eq_mul, map_nsmul]
      simp

@[simp]
theorem doubleIntegral_reduce (f f' : C(T, ZMod p)) (a : Iwasawa p (T × T)) :
    doubleIntegral f f' (reduce p a) = integralMod (tensor f f') a := rfl

theorem ext_doubleIntegral {r r' : SquareRing p T}
    (h : ∀ f f', doubleIntegral f f' r = doubleIntegral f f' r') : r = r' := by
  classical
  obtain ⟨a, ha⟩ := reduce_surjective p (r - r')
  rw [← sub_eq_zero, ← ha, reduce_eq_zero]
  refine dvd_of_integralMod fun F => ?_
  obtain ⟨N, hN⟩ := exists_level {F}
  let L := preimage (.inl T T) N
  let _ := Fintype.ofFinite (T ⧸ L.toSubgroup)
  have hF : F = ∑ x, tensor (indicator p L x) (F.curry x.out) := by
    ext ⟨x, y⟩
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L.toSubgroup x
    have := hN F (by simp) ((x, y) * (l.1, 1))
    rw [QuotientGroup.mk_mul_of_mem _ (show (l.1, 1) ∈ N.toSubgroup from l.2), hN F (by simp)] at this
    simpa [indicator, hl] using this
  rw [hF]
  refine (map_sum (AddMonoidHom.mk' (integralMod · a) fun _ _ => integralMod_add _ _ a) _ _).trans
    (Finset.sum_eq_zero fun x _ => ?_)
  rw [AddMonoidHom.mk'_apply, ← doubleIntegral_reduce, ha, map_sub, h, sub_self]

theorem exists_doubleIntegral (B : C(T, ZMod p) →ₗ[ZMod p] C(T, ZMod p) →ₗ[ZMod p] ZMod p) :
    ∃ r : SquareRing p T, ∀ f f', doubleIntegral f f' r = B f f' := by
  classical
  suffices (⋂ f : C(T, ZMod p) × C(T, ZMod p), {a | integralMod (tensor f.1 f.2) a = B f.1 f.2}).Nonempty by
    obtain ⟨a, ha⟩ := this
    exact ⟨reduce p a, fun f f' => Set.mem_iInter.1 ha (f, f')⟩
  refine CompactSpace.iInter_nonempty (fun _ => isClosed_eq (by fun_prop) (by fun_prop)) fun S => ?_
  obtain ⟨L, hL⟩ := exists_level (S.image Prod.fst ∪ S.image Prod.snd)
  let _ := Fintype.ofFinite (T ⧸ L.toSubgroup)
  have key : ∀ f ∈ S.image Prod.fst ∪ S.image Prod.snd, f = ∑ x, f x.out • indicator p L x :=
    fun f hf => by ext x; simp [indicator, hL f hf]
  refine ⟨∑ y, ∑ x, (B (indicator p L x) (indicator p L y)).val • of p (x.out, y.out),
    Set.mem_iInter₂.2 fun f hf => ?_⟩
  rw [Set.mem_ofPred]
  conv_rhs => rw [key f.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)),
    key f.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))]
  simp only [map_sum, map_nsmul, map_smul, integralMod_of, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [tensor_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem doubleIntegral_legMap_zero (f f' : C(T, ZMod p)) (a : Iwasawa p T) (r : SquareRing p T) :
    doubleIntegral f f' (legMap p T 0 a * r) = doubleIntegral (convolve a f) f' r := by
  obtain ⟨b, rfl⟩ := reduce_surjective p r
  rw [legMap_apply, ← map_mul, doubleIntegral_reduce, doubleIntegral_reduce, integralMod_mul]
  refine congrArg (integralMod · b) (ContinuousMap.ext fun x => ?_)
  simp only [convolve, ContinuousMap.coe_mk, tensor_apply]
  induction a using Iwasawa.induction_on with
  | closed =>
    exact isClosed_eq ((continuous_integralMod_mul _ _).comp (continuous_map _))
      ((continuous_integralMod_mul _ _).mul_const _)
  | of y => simp [← map_mul, leg]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]

theorem doubleIntegral_legMap_one (f f' : C(T, ZMod p)) (a : Iwasawa p T) (r : SquareRing p T) :
    doubleIntegral f f' (legMap p T 1 a * r) = doubleIntegral f (convolve a f') r := by
  obtain ⟨b, rfl⟩ := reduce_surjective p r
  rw [legMap_apply, ← map_mul, doubleIntegral_reduce, doubleIntegral_reduce, integralMod_mul]
  refine congrArg (integralMod · b) (ContinuousMap.ext fun x => ?_)
  simp only [convolve, ContinuousMap.coe_mk, tensor_apply]
  induction a using Iwasawa.induction_on with
  | closed =>
    exact isClosed_eq ((continuous_integralMod_mul _ _).comp (continuous_map _))
      ((continuous_integralMod_mul _ _).const_mul _)
  | of y => simp [← map_mul, leg]
  | add a b ha hb => simp only [add_mul, mul_add, map_add, ha, hb]

theorem doubleIntegral_squareMap (f f' : C(T, ZMod p)) (e : T →ₜ* T) (r : SquareRing p T) :
    doubleIntegral f f' (squareMap p e r) = doubleIntegral (f.comp e) (f'.comp e) r := by
  obtain ⟨b, rfl⟩ := reduce_surjective p r
  exact integralMod_map (tensor f f') (e.prodMap e) b

theorem continuous_doubleIntegral (f f' : C(T, ZMod p)) (r : SquareRing p T) :
    Continuous fun a => doubleIntegral f f' (reduce p a * r) := by
  obtain ⟨b, rfl⟩ := reduce_surjective p r
  simp only [← map_mul, doubleIntegral_reduce]
  exact continuous_integralMod_mul _ _

theorem exists_finite_approximation (S : Finset C(T, ZMod p)) (r : SquareRing p T) :
    ∃ a ∈ AddSubgroup.closure (Set.range (of p (H := T × T))), ∀ f ∈ S, ∀ f' ∈ S, ∀ r',
      doubleIntegral f f' (reduce p a * r') = doubleIntegral f f' (r * r') := by
  obtain ⟨b, rfl⟩ := reduce_surjective p r
  have : ∀ᶠ a in 𝓝 (0 : Iwasawa p (T × T)), ∀ f ∈ S, ∀ f' ∈ S, integralMod (tensor f f') a = 0 := by
    simp only [Filter.eventually_all_finset]
    exact fun f _ f' _ => by simpa using (continuous_integralMod (tensor f f')).tendsto 0
  obtain ⟨i, -, hi⟩ := hasBasis_nhds_zero.eventually_iff.1 this
  have hb : b ∈ AddSubgroup.closure (Set.range (of p)) ⊔ (openIdeal p i.1 i.2).toAddSubgroup := by
    induction b using Iwasawa.induction_on with
    | closed =>
      exact AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_mono le_sup_right (isOpen_openIdeal i.1 i.2))
    | of x => exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨x, rfl⟩)
    | add a b ha hb => exact add_mem ha hb
  obtain ⟨a, ha, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 hb
  refine ⟨a, ha, fun f hf f' hf' r' => ?_⟩
  obtain ⟨d, rfl⟩ := reduce_surjective p r'
  simp only [← map_mul, doubleIntegral_reduce]
  rw [add_mul, map_add, hi (Ideal.mul_mem_right d _ hc) f hf f' hf', add_zero]

end MainClauses.AnabelianReciprocity.Tower.Exact.Span
