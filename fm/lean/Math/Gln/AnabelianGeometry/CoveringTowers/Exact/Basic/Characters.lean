import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Defs
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Frattini
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Layer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Characters

open Tower.Profinite Topology

variable {p : ℕ} {E : Type} [Group E] [TopologicalSpace E] {U U' : Subgroup E}

def mk (f : U → ZMod p) (hf : Continuous f) (h : ∀ x y, f (x * y) = f x + f y) : Characters p U :=
  ⟨f, hf, h⟩

@[simp]
theorem coe_mk (f : U → ZMod p) (hf : Continuous f) (h : ∀ x y, f (x * y) = f x + f y) :
    ⇑(mk f hf h) = f := rfl

@[ext]
protected theorem ext {s t : Characters p U} (h : ∀ x, s x = t x) : s = t := DFunLike.ext _ _ h

variable (s t : Characters p U)

@[fun_prop]
protected theorem continuous : Continuous s := s.2.1

@[simp]
protected theorem map_mul (x y : U) : s (x * y) = s x + s y := s.2.2 x y

def toHom : U →ₜ* Multiplicative (ZMod p) :=
  ⟨.mk' (fun x => .ofAdd (s x)) s.map_mul, s.continuous⟩

@[simp]
theorem toHom_apply (x : U) : s.toHom x = .ofAdd (s x) := rfl

def ofHom (f : U →ₜ* Multiplicative (ZMod p)) : Characters p U :=
  mk (fun x => (f x).toAdd) f.continuous (map_mul f)

@[simp]
theorem ofHom_apply (f : U →ₜ* Multiplicative (ZMod p)) (x : U) : ofHom f x = (f x).toAdd := rfl

@[simp]
protected theorem map_one : s 1 = 0 := map_one s.toHom

@[simp]
protected theorem map_inv (x : U) : s x⁻¹ = -s x := map_inv s.toHom x

@[simp]
protected theorem map_pow (x : U) (n : ℕ) : s (x ^ n) = n * s x :=
  (congrArg Multiplicative.toAdd (map_pow s.toHom x n)).trans (nsmul_eq_mul n (s x))

@[simp]
protected theorem zero_apply (x : U) : (0 : Characters p U) x = 0 := rfl

@[simp]
protected theorem add_apply (x : U) : (s + t) x = s x + t x := rfl

@[simp]
protected theorem neg_apply (x : U) : (-s) x = -s x := rfl

@[simp]
protected theorem sub_apply (x : U) : (s - t) x = s x - t x := rfl

@[simp]
protected theorem smul_apply (a : ZMod p) (x : U) : (a • s) x = a * s x := rfl

variable (p) in
def evalAt (x : U) : Characters p U →ₗ[ZMod p] ZMod p where
  toFun s := s x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalAt_apply (x : U) : evalAt p x s = s x := rfl

@[simp]
protected theorem sum_apply {ι : Type*} (S : Finset ι) (f : ι → Characters p U) (x : U) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := map_sum (evalAt p x) f S

@[simp]
protected theorem comap_apply (f : U' →ₜ* U) (x : U') : comap f s x = s (f x) := rfl

@[simp]
protected theorem restrict_apply (h : U' ≤ U) (x : U') : restrict h s x = s ⟨x, h x.2⟩ := rfl

protected def ker : Subgroup E := s.toHom.toMonoidHom.ker.map U.subtype

protected theorem mem_ker {x : U} : x.1 ∈ s.ker ↔ s x = 0 :=
  Subgroup.mem_map_iff_mem U.subtype_injective

theorem isOpenIn_ker : IsOpenIn s.ker U :=
  .map_subtype ((isOpen_discrete {0}).preimage s.continuous)

instance instFiniteOfNeZeroNatOfIsTopologicallyFGSubtypeMemSubgroup [NeZero p] [IsTopologicallyFG U] : Finite (Characters p U) :=
  have : T2Space (Multiplicative (ZMod p)) := inferInstanceAs (T2Space (ZMod p))
  have : Finite (U →ₜ* Multiplicative (ZMod p)) := IsTopologicallyFG.finite_hom
  .of_surjective ofHom fun s => ⟨s.toHom, rfl⟩

variable [IsTopologicalGroup E]

theorem apply_eq_zero_of_mem_derived {x : U} (hx : x.1 ∈ derived U 1) : s x = 0 :=
  have : T1Space (Multiplicative (ZMod p)) := inferInstanceAs (T1Space (ZMod p))
  Layer.apply_eq_one s.toHom hx

theorem proPFrattini_le_ker (hU : IsClosed (U : Set E)) : proPFrattini p U ≤ s.ker :=
  (proPFrattini_le_iff (s.isOpenIn_ker.isClosed hU)).2
    ⟨fun x hx => (s.mem_ker (x := ⟨x, hx⟩ ^ p)).2 (by rw [s.map_pow]; simp),
      Subgroup.commutator_le.2 fun x hx y hy =>
        (s.mem_ker (x := ⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹)).2
          (by simp only [s.map_mul, s.map_inv]; ring)⟩

theorem exists_apply_ne_zero [Fact p.Prime] [CompactSpace E] [TotallyDisconnectedSpace E]
    {V : Subgroup E} (hV : IsClosed (V : Set E)) (h : proPFrattini p U ≤ V) {x : U} (hx : x.1 ∉ V) :
    ∃ s : Characters p U, s x ≠ 0 ∧ ∀ y : U, y.1 ∈ V → s y = 0 := by
  obtain ⟨N, hN⟩ := not_forall.1 (mt (mem_of_forall_mem_sup hV) hx)
  let K := (V ⊔ N.toSubgroup).subgroupOf U
  have hK : ∀ y : U, y.1 ∈ V → y ∈ K := fun y hy => Subgroup.mem_sup_left (T := N.toSubgroup) hy
  have hc : ∀ a b : U, a * b * a⁻¹ * b⁻¹ ∈ K := fun a b =>
    hK _ (h (derived_one_le_proPFrattini U (commutator_mem_derived a.2 b.2)))
  have : K.Normal := ⟨fun b hb a => by simpa using K.mul_mem (hc a b) hb⟩
  have : DiscreteTopology (U ⧸ K) := QuotientGroup.discreteTopology
    ((Subgroup.isOpen_mono (le_sup_right (a := V)) N.isOpen).preimage continuous_subtype_val)
  let _ : CommGroup (U ⧸ K) :=
    { mul_comm := by
        rintro ⟨a⟩ ⟨b⟩
        refine (QuotientGroup.eq (a := a * b) (b := b * a)).2 ?_
        simpa [mul_assoc] using hc b⁻¹ a⁻¹ }
  have hp : ∀ a : Additive (U ⧸ K), p • a = 0 := by
    rintro ⟨a⟩
    exact (QuotientGroup.eq_one_iff (a ^ p)).2 (hK _ (h (pow_mem_proPFrattini a.2)))
  have dual (A : Type) [AddCommGroup A] (hA : ∀ a : A, p • a = 0) {a : A} (ha : a ≠ 0) :
      ∃ f : A →+ ZMod p, f a ≠ 0 := by
    obtain ⟨_⟩ : Nonempty (Module (ZMod p) A) := ⟨AddCommGroup.zmodModule hA⟩
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) ha
    exact ⟨f.toAddMonoidHom, hf⟩
  obtain ⟨f, hf⟩ := dual (Additive (U ⧸ K)) hp (a := .ofMul (x : U ⧸ K))
    (mt (QuotientGroup.eq_one_iff x).1 hN)
  refine ⟨mk (fun y => f (.ofMul (y : U ⧸ K)))
    ((continuous_of_discreteTopology (f := fun y : U ⧸ K => f (.ofMul y))).comp
      QuotientGroup.continuous_mk) fun a b => by simp, hf, fun y hy => ?_⟩
  simp [(QuotientGroup.eq_one_iff y).2 (hK y hy)]

theorem mem_proPFrattini_iff [Fact p.Prime] [CompactSpace E] [TotallyDisconnectedSpace E]
    (hU : IsClosed (U : Set E)) {x : U} : x.1 ∈ proPFrattini p U ↔ ∀ s : Characters p U, s x = 0 := by
  refine ⟨fun h s => s.mem_ker.1 (s.proPFrattini_le_ker hU h), fun h => by_contra fun hx => ?_⟩
  obtain ⟨s, hs, -⟩ := exists_apply_ne_zero (isClosed_proPFrattini U) le_rfl hx
  exact hs (h s)

theorem finite_setOf_le_ker [NeZero p] [CompactSpace U] (h : IsOpenIn U' U) :
    {s : Characters p U | U' ≤ s.ker}.Finite := by
  have := finiteIndex_of_isOpen h.isOpen
  refine .of_finite_image (f := fun s (x : U ⧸ U'.subgroupOf U) => s x.out) (Set.toFinite _)
    fun s hs t ht e => Characters.ext fun x => ?_
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (U'.subgroupOf U) x
  simpa [hy, s.mem_ker.1 (hs y.2), t.mem_ker.1 (ht y.2)] using congrFun e x

variable [U.Normal] {e : E}

theorem act_inv_apply (e : E) (x : U) : act e⁻¹ s x = s (MulAut.conjNormal e x) := by
  rw [act_apply, inv_inv]

theorem act_apply_conjNormal (e : E) (x : U) : act e s (MulAut.conjNormal e x) = s x := by
  rw [act_apply, map_inv, MulAut.inv_apply_self]

theorem act_eq_self_iff : act e s = s ↔ ∀ x, s (MulAut.conjNormal e x) = s x := by
  rw [eq_comm, Characters.ext_iff, (MulAut.conjNormal e).surjective.forall]
  simp only [act_apply_conjNormal]

theorem act_eq_self_iff_mem_ker : act e s = s ↔ ∀ x ∈ U, e * x * e⁻¹ * x⁻¹ ∈ s.ker := by
  rw [act_eq_self_iff, Subtype.forall]
  refine forall₂_congr fun x hx => ?_
  rw [← add_neg_eq_zero, ← s.map_inv, ← s.map_mul, ← s.mem_ker]
  rfl

theorem act_of_mem (he : e ∈ U) : act e s = s :=
  s.act_eq_self_iff.2 fun x => show s (⟨e, he⟩ * x * ⟨e, he⟩⁻¹) = _ by simp

protected def stabilizer : Subgroup E where
  carrier := {e | act e s = s}
  one_mem' := by simp
  mul_mem' {a b} (ha : _ = _) (hb : _ = _) := by simp [ha, hb]
  inv_mem' {a} (ha : _ = _) := (congrArg (act a⁻¹) ha.symm).trans (act.inv_self_apply a s)

@[simp]
protected theorem mem_stabilizer : e ∈ s.stabilizer ↔ act e s = s := Iff.rfl

variable [CompactSpace E] [TotallyDisconnectedSpace E]

protected theorem isOpen_stabilizer : IsOpen (s.stabilizer : Set E) := by
  obtain ⟨N, hN⟩ := s.isOpenIn_ker.exists_openNormal_commutator_le
  exact Subgroup.isOpen_mono (H₁ := N.toSubgroup) (fun e he => s.act_eq_self_iff_mem_ker.2
    fun x hx => hN (Subgroup.commutator_mem_commutator he hx)) N.isOpen

theorem eventually_act_eq : ∀ᶠ e in 𝓝 (1 : E), act e s = s :=
  s.isOpen_stabilizer.mem_nhds s.stabilizer.one_mem

theorem exists_openNormal_act_eq {S : Set (Characters p U)} (hS : S.Finite) :
    ∃ N : OpenNormalSubgroup E, ∀ e ∈ N, ∀ s ∈ S, act e s = s :=
  exists_openNormal_subset (hS.eventually_all.2 fun s _ => s.eventually_act_eq)

theorem isLocallyConstant_act : IsLocallyConstant fun e : E => act e s := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun e => ?_
  rw [← map_mul_left_nhds_one, Filter.eventually_map]
  exact s.eventually_act_eq.mono fun c hc => by simp [hc]

end MainClauses.AnabelianReciprocity.Tower.Exact.Characters
