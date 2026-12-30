import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
open Rigidity WithZero

variable (k E : Type) [Field k] [CommRing E] [Algebra k E]

@[ext] structure Component (k E : Type) [Field k] [CommRing E] [Algebra k E] where
  ideal : Ideal E
  [isMaximal : ideal.IsMaximal]

attribute [instance] Component.isMaximal

namespace Component
variable {k E} (c : Component k E) {K : Type} [Field K] [Algebra k K]

def F : Type := E ⧸ c.ideal

attribute [local instance] Ideal.Quotient.field in
instance instFieldF : Field c.F := inferInstanceAs (Field (E ⧸ c.ideal))

instance instAlgebraF : Algebra k c.F := inferInstanceAs (Algebra k (E ⧸ c.ideal))

def restrict : E →ₐ[k] c.F := Ideal.Quotient.mkₐ k c.ideal

theorem restrict_surjective : Function.Surjective c.restrict := Ideal.Quotient.mk_surjective

theorem mem_ideal {f : E} : f ∈ c.ideal ↔ c.restrict f = 0 := Ideal.Quotient.eq_zero_iff_mem.symm

def ofHom (π : E →ₐ[k] K) (hπ : Function.Surjective π) : Component k E where
  ideal := RingHom.ker π
  isMaximal := RingHom.ker_isMaximal_of_surjective π hπ

def equivOfHom (π : E →ₐ[k] K) (hπ : Function.Surjective π) : (ofHom π hπ).F ≃ₐ[k] K :=
  Ideal.quotientKerAlgEquivOfSurjective hπ

@[simp] theorem equivOfHom_restrict (π : E →ₐ[k] K) (hπ : Function.Surjective π) (f : E) :
    equivOfHom π hπ ((ofHom π hπ).restrict f) = π f := rfl

theorem restrict_ofHom_eq_zero {π : E →ₐ[k] K} {hπ : Function.Surjective π} {f : E} :
    (ofHom π hπ).restrict f = 0 ↔ π f = 0 := (mem_ideal _).symm

theorem eq_of_restrict {c c' : Component k E} (h : ∀ f, c.restrict f = 0 → c'.restrict f = 0) : c = c' :=
  Component.ext <| c.isMaximal.eq_of_le c'.isMaximal.ne_top fun f => by simpa only [mem_ideal] using h f

variable (k) in
theorem isUnit_iff {f : E} : IsUnit f ↔ ∀ c : Component k E, c.restrict f ≠ 0 := by
  refine ⟨fun h c => (h.map c.restrict).ne_zero, fun h => by_contra fun hf => ?_⟩
  obtain ⟨I, _, hI⟩ := exists_max_ideal_of_mem_nonunits hf
  exact h ⟨I⟩ ((mem_ideal _).1 hI)

variable {G : Type} [Group G] [MulSemiringAction G E] [SMulCommClass G k E]

theorem restrict_comp_surjective (γ : G) :
    Function.Surjective (c.restrict.comp (MulSemiringAction.toAlgHom k E γ)) :=
  c.restrict_surjective.comp (MulAction.surjective γ)

instance instSMul : SMul G (Component k E) := ⟨fun γ c => ofHom _ (c.restrict_comp_surjective γ⁻¹)⟩

theorem smul_restrict_eq_zero (γ : G) (f : E) : (γ • c).restrict f = 0 ↔ c.restrict (γ⁻¹ • f) = 0 :=
  restrict_ofHom_eq_zero

instance instMulAction : MulAction G (Component k E) where
  one_smul c := eq_of_restrict fun f => by simp [smul_restrict_eq_zero]
  mul_smul γ δ c := eq_of_restrict fun f => by simp [smul_restrict_eq_zero, mul_smul]

def translate (γ : G) : c.F ≃ₐ[k] (γ • c).F := (equivOfHom _ (c.restrict_comp_surjective γ⁻¹)).symm

@[simp] theorem translate_restrict (γ : G) (f : E) :
    c.translate γ (c.restrict f) = (γ • c).restrict (γ • f) :=
  (AlgEquiv.symm_apply_eq _).2 (congrArg c.restrict (inv_smul_smul γ f).symm)

instance instSMulSubtypeMemSubgroupStabilizerF : SMul (MulAction.stabilizer G c) c.F :=
  ⟨fun γ f => c.restrict (γ.1 • (c.restrict_surjective f).choose)⟩

@[simp] theorem smul_restrict (γ : MulAction.stabilizer G c) (f : E) :
    γ • c.restrict f = c.restrict (γ.1 • f) := by
  have (f : E) (h : c.restrict f = 0) : γ.1 • f ∈ (γ.1 • c).ideal := by
    rwa [mem_ideal, smul_restrict_eq_zero, inv_smul_smul]
  rw [show γ.1 • c = c from γ.2] at this
  change c.restrict _ = _
  rw [← sub_eq_zero, ← map_sub, ← smul_sub, ← mem_ideal]
  exact this _ (by rw [map_sub, (c.restrict_surjective _).choose_spec, sub_self])

instance instMulSemiringActionSubtypeMemSubgroupStabilizerF : MulSemiringAction (MulAction.stabilizer G c) c.F where
  one_smul := c.restrict_surjective.forall.2 fun f => by simp
  mul_smul γ δ := c.restrict_surjective.forall.2 fun f => by simp [mul_smul]
  smul_zero γ := by simpa using c.smul_restrict γ 0
  smul_one γ := by simpa using c.smul_restrict γ 1
  smul_add γ := c.restrict_surjective.forall₂.2 fun f h => by simpa using c.smul_restrict γ (f + h)
  smul_mul γ := c.restrict_surjective.forall₂.2 fun f h => by simpa using c.smul_restrict γ (f * h)

instance instSMulCommClassSubtypeMemSubgroupStabilizerF : SMulCommClass (MulAction.stabilizer G c) k c.F :=
  ⟨fun γ a => c.restrict_surjective.forall.2 fun f => by
    simpa [smul_comm γ.1 a] using c.smul_restrict γ (a • f)⟩

end Component

class IsFunctionRing : Prop where
  finite : Finite (Component k E)
  isFunctionField : ∀ c : Component k E, IsFunctionField k c.F
  eq_zero : ∀ f : E, (∀ c : Component k E, c.restrict f = 0) → f = 0

structure Point where
  component : Component k E
  place : Place k component.F

variable {E}

def IsNonconstant (x : E) : Prop := ∀ c : Component k E, Transcendental k (c.restrict x)

variable {k}

theorem IsNonconstant.isUnit_aeval {x : E} (hx : IsNonconstant k x) {p : Polynomial k} (hp : p ≠ 0) :
    IsUnit (Polynomial.aeval x p) :=
  (Component.isUnit_iff k).2 fun c h => hx c ⟨p, hp, by rwa [Polynomial.aeval_algHom_apply]⟩

section family
variable {ι : Type} [Finite ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  (π : ∀ i, E →ₐ[k] K i) (hπ : ∀ i, Function.Surjective (π i)) (h : ∀ f, (∀ i, π i f = 0) → f = 0)
include h

theorem Component.exists_ofHom_eq (c : Component k E) : ∃ i, ofHom (π i) (hπ i) = c := by
  have := Fintype.ofFinite ι
  obtain ⟨i, -, hi⟩ := (c.isMaximal.isPrime.inf_le' (s := .univ) (f := fun i => RingHom.ker (π i))).1
    fun f hf => by rw [h f (by simpa using hf)]; exact zero_mem _
  exact ⟨i, eq_of_restrict fun f hf => c.mem_ideal.1 (hi (restrict_ofHom_eq_zero.1 hf))⟩

include hπ in
theorem IsFunctionRing.of_family [∀ i, IsFunctionField k (K i)] : IsFunctionRing k E where
  finite := .of_surjective _ (Component.exists_ofHom_eq π hπ h)
  isFunctionField c := by
    obtain ⟨i, rfl⟩ := c.exists_ofHom_eq π hπ h
    have e := (Component.equivOfHom (π i) (hπ i)).symm
    obtain ⟨_, h₂⟩ := (isFunctionField_iff k (K i)).1 inferInstance
    exact (isFunctionField_iff ..).2 ⟨.of_surjective e.toAlgHom e.surjective, e.trdeg_eq ▸ h₂⟩
  eq_zero f hf := h f fun i => Component.restrict_ofHom_eq_zero.1 (hf (.ofHom _ (hπ i)))

end family

instance instIsFunctionRingOfIsFunctionField {K : Type} [Field K] [Algebra k K] [IsFunctionField k K] : IsFunctionRing k K :=
  .of_family (fun _ : Unit => AlgHom.id k K) (fun _ => Function.surjective_id) fun _ h => h ()

variable [IsFunctionRing k E]

instance instFintypeComponent : Fintype (Component k E) := @Fintype.ofFinite _ IsFunctionRing.finite

instance instIsFunctionFieldF (c : Component k E) : IsFunctionField k c.F := IsFunctionRing.isFunctionField c

variable (k) in
theorem ext_restrict {f h : E} (e : ∀ c : Component k E, c.restrict f = c.restrict h) : f = h :=
  sub_eq_zero.1 <| IsFunctionRing.eq_zero (k := k) _ fun c => by simp [e]

theorem exists_restrict_eq (a : ∀ c : Component k E, c.F) : ∃ f : E, ∀ c : Component k E, c.restrict f = a c :=
  Ideal.pi_quotient_surjective (I := fun c : Component k E => c.ideal)
    (fun _ _ h => Ideal.isCoprime_of_isMaximal (mt Component.ext h)) a

variable (k) in
theorem exists_derivation (x : E) : ∃ D : Derivation k E E, ∀ (c : Component k E) f,
    c.restrict (D f) = derivative k (c.restrict x) (c.restrict f) := by
  choose D hD using fun f : E => exists_restrict_eq (k := k) fun c => derivative k (c.restrict x) (c.restrict f)
  refine ⟨.mk' ⟨⟨D, fun _ _ => ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, fun c f => hD f c⟩ <;>
    exact ext_restrict k fun c => by simp [hD]

variable (k) in
def derivation (x : E) : Derivation k E E := (exists_derivation k x).choose

@[simp] theorem restrict_derivation (c : Component k E) (x f : E) :
    c.restrict (derivation k x f) = derivative k (c.restrict x) (c.restrict f) :=
  (exists_derivation k x).choose_spec c f

namespace Point
variable (P : Point k E) {K : Type} [Field K] [Algebra k K] [IsFunctionField k K] {f : E} {m : ℤ}

def valuation : Valuation E ℤᵐ⁰ := P.place.valuation.comap (P.component.restrict : E →+* _)

theorem valuation_apply (f : E) : P.valuation f = P.place.valuation (P.component.restrict f) := rfl

def stalk (m : ℤ) : Submodule k E := (P.place.stalk m).comap P.component.restrict.toLinearMap

variable {P} in
theorem mem_stalk : f ∈ P.stalk m ↔ P.valuation f ≤ exp m := .rfl

theorem ext_valuation {P Q : Point k E} (h : ∀ f, P.valuation f = Q.valuation f) : P = Q := by
  obtain ⟨c, v⟩ := P
  obtain ⟨c', w⟩ := Q
  simp only [valuation_apply] at h
  obtain rfl : c = c' := Component.eq_of_restrict fun f hf => by simpa [hf] using (h f).symm
  congr 1
  ext f
  obtain ⟨f, rfl⟩ := c.restrict_surjective f
  simp only [← Place.valuation_le_one_iff, h]

def ofPlace (π : E →ₐ[k] K) (hπ : Function.Surjective π) (v : Place k K) : Point k E :=
  ⟨.ofHom π hπ, v.comap (Component.equivOfHom π hπ).toAlgHom⟩

theorem valuation_comap_equiv {K' : Type} [Field K'] [Algebra k K'] [IsFunctionField k K'] (e : K' ≃ₐ[k] K)
    (v : Place k K) (f : K') : (v.comap e.toAlgHom).valuation f = v.valuation (e f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have := Place.ord_map e.toAlgHom v f
  rw [Place.ramificationIndex_eq_one_of_surjective (φ := e.toAlgHom) e.surjective] at this
  rw [Place.valuation_eq_exp _ hf, Place.valuation_eq_exp _ (by simpa)]
  simpa using this.symm

@[simp] theorem valuation_ofPlace (π : E →ₐ[k] K) (hπ : Function.Surjective π) (v : Place k K) (f : E) :
    (ofPlace π hπ v).valuation f = v.valuation (π f) := valuation_comap_equiv ..

theorem exists_ofPlace_eq {π : E →ₐ[k] K} {hπ : Function.Surjective π} (h : P.component = .ofHom π hπ) :
    ∃ v, ofPlace π hπ v = P := by
  obtain ⟨c, w⟩ := P
  subst h
  obtain ⟨v, rfl⟩ := Place.comap_surjective (Component.equivOfHom π hπ).toAlgHom w
  exact ⟨v, rfl⟩

section action
variable {G : Type} [Group G] [MulSemiringAction G E] [SMulCommClass G k E]

instance instSMul : SMul G (Point k E) := ⟨fun γ P => ofPlace _ (P.component.restrict_comp_surjective γ⁻¹) P.place⟩

@[simp] theorem smul_valuation (γ : G) (f : E) : (γ • P).valuation f = P.valuation (γ⁻¹ • f) :=
  valuation_ofPlace ..

instance instMulAction : MulAction G (Point k E) where
  one_smul P := ext_valuation fun f => by simp
  mul_smul γ δ P := ext_valuation fun f => by simp [mul_smul]

@[simp] theorem smul_component (γ : G) : (γ • P).component = γ • P.component := rfl

@[simp] theorem mem_smul_stalk (γ : G) : f ∈ (γ • P).stalk m ↔ γ⁻¹ • f ∈ P.stalk m := by simp [mem_stalk]

theorem smul_mk {c : Component k E} (γ : MulAction.stabilizer G c) (v : Place k c.F) :
    γ.1 • (⟨c, v⟩ : Point k E) = ⟨c, γ • v⟩ := ext_valuation fun f => by
  rw [smul_valuation]
  exact ((valuation_comap_equiv (MulSemiringAction.toAlgEquiv k c.F γ⁻¹) v _).trans
    (congrArg _ (c.smul_restrict γ⁻¹ f))).symm

end action

theorem exists_parameter : ∃ t : Eˣ, P.place.ord (P.component.restrict t) = 1 := by
  classical
  obtain ⟨t, ht⟩ := P.place.exists_ord_eq_one
  obtain ⟨f, hf⟩ := exists_restrict_eq (Function.update (fun c : Component k E => (1 : c.F)) P.component t)
  have : IsUnit f := (Component.isUnit_iff k).2 fun c => by
    rcases eq_or_ne c P.component with rfl | h
    · simpa [hf] using P.place.ne_zero_of_ord_ne_zero (f := t) (by omega)
    · simp [hf, h]
  exact ⟨this.unit, by simpa [hf]⟩

def parameter : Eˣ := P.exists_parameter.choose

theorem ord_parameter : P.place.ord (P.component.restrict P.parameter) = 1 := P.exists_parameter.choose_spec

variable [IsAlgClosed k]

def expand : E →+* LaurentSeries k :=
  (P.place.exists_expansion P.ord_parameter).choose.comp (P.component.restrict : E →+* _)

@[simp] theorem expand_algebraMap (a : k) : P.expand (algebraMap k E a) = HahnSeries.C a := by
  simpa [expand] using (P.place.exists_expansion P.ord_parameter).choose_spec.1 a

def coeff (m : ℤ) : E →ₗ[k] k where
  toFun f := (P.expand f).coeff (-m)
  map_add' := by simp
  map_smul' a f := by rw [Algebra.smul_def, map_mul, expand_algebraMap]; simp

abbrev eval : E →ₗ[k] k := P.coeff 0

def residue (x : E) : E →ₗ[k] k := P.place.residue (P.component.restrict x) ∘ₗ P.component.restrict.toLinearMap

variable [CharZero k]

def ordDiff (x : E) : ℤ := canonicalDivisor k (P.component.restrict x) P.place

def iteratedResidue (x : E) (m : ℕ) : E →ₗ[k] k :=
  P.coeff (-P.ordDiff x) (derivation k (P.parameter : E) x) ^ m • P.coeff (m * (P.ordDiff x + 1))

end Point
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
