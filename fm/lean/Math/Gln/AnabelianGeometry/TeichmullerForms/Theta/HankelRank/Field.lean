import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.ZeroOneLaw

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter Nil MvPolynomial
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {U V ι J : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [FiniteDimensional ℚ_[p] U] [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]

variable (p U)

def fractions [FiniteDimensional ℚ_[p] U] : Subalgebra Qbar (U → Qbar) where
  carrier := {f | IsFraction p f}
  add_mem' := IsFraction.add
  mul_mem' := IsFraction.mul
  algebraMap_mem' := isFraction_const p

def nullIdeal : Ideal (fractions p U) where
  carrier := {f | ∀ᶠ y in conull U, f.1 y = 0}
  add_mem' h h' := (h.out.and h'.out).mono fun y h => by simp [h]
  zero_mem' := by simp
  smul_mem' _ _ h := h.out.mono fun y h => by simp [h]

variable {p U} in
theorem mem_nullIdeal {f : fractions p U} : f ∈ nullIdeal p U ↔ ∀ᶠ y in conull U, f.1 y = 0 := .rfl

instance instIsMaximalSubtypeForallQbarMemSubalgebraFractionsNullIdeal : (nullIdeal p U).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => one_ne_zero (mem_nullIdeal.1 h).exists.choose_spec,
    fun J f hJ hf hfJ => ?_⟩
  refine (J.sub_mem_iff_left (J.mul_mem_left ⟨_, IsFraction.inv f.2⟩ hfJ)).1 (hJ ?_)
  exact ((IsFraction.eq_zero_or_ne_zero f.2).resolve_left hf).mono fun y h =>
    sub_eq_zero.2 (inv_mul_cancel₀ h).symm

def MomentField : Type := fractions p U ⧸ nullIdeal p U

instance instCommRingMomentField : CommRing (MomentField p U) := inferInstanceAs (CommRing (fractions p U ⧸ nullIdeal p U))

instance instAlgebraQbarMomentField : Algebra Qbar (MomentField p U) := inferInstanceAs (Algebra Qbar (fractions p U ⧸ nullIdeal p U))

instance instFieldMomentField : Field (MomentField p U) :=
  IsField.toField (R := MomentField p U) <|
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient (nullIdeal p U)).1 inferInstance

variable {p U}

namespace MomentField

def mk : fractions p U →ₐ[Qbar] MomentField p U := Ideal.Quotient.mkₐ Qbar (nullIdeal p U)

theorem mk_surjective : Function.Surjective (mk (p := p) (U := U)) := Ideal.Quotient.mk_surjective

theorem mk_eq_mk {f g : fractions p U} : mk f = mk g ↔ ∀ᶠ y in conull U, f.1 y = g.1 y :=
  Ideal.Quotient.eq.trans <| by simp [mem_nullIdeal, sub_eq_zero]

def out (F : MomentField p U) : fractions p U := (mk_surjective F).choose

@[simp] theorem mk_out (F : MomentField p U) : mk F.out = F := (mk_surjective F).choose_spec

@[coe] def toFun (F : MomentField p U) : U → Qbar := F.out.1

instance instCoeFunForallQbar : CoeFun (MomentField p U) fun _ => U → Qbar := ⟨toFun⟩

variable {F G : MomentField p U}

theorem isFraction (F : MomentField p U) : IsFraction p F := F.out.2

theorem coe_of_eq (f : fractions p U) (h : F = mk f) : ∀ᶠ y in conull U, F y = f.1 y :=
  mk_eq_mk.1 (F.mk_out.trans h)

theorem coe_mk (f : fractions p U) : ∀ᶠ y in conull U, mk f y = f.1 y := coe_of_eq f rfl

theorem ext (h : ∀ᶠ y in conull U, F y = G y) : F = G :=
  F.mk_out.symm.trans ((mk_eq_mk.2 h).trans G.mk_out)

theorem ext_of_frequently (h : ∃ᶠ y in conull U, F y = G y) : F = G :=
  ext (F.isFraction.eventually_eq G.isFraction h)

variable (p U) in
theorem coe_algebraMap (c : Qbar) : ∀ᶠ y in conull U, algebraMap Qbar (MomentField p U) c y = c :=
  coe_of_eq (algebraMap _ _ c) (mk.commutes c).symm

variable (p U) in
theorem coe_zero : ∀ᶠ y in conull U, (0 : MomentField p U) y = 0 := coe_of_eq 0 (map_zero _).symm

variable (p U) in
theorem coe_one : ∀ᶠ y in conull U, (1 : MomentField p U) y = 1 := coe_of_eq 1 (map_one _).symm

theorem eq_zero_iff : F = 0 ↔ ∀ᶠ y in conull U, F y = 0 :=
  ⟨fun h => h ▸ coe_zero p U, fun h => ext (EventuallyEq.trans h (.symm (coe_zero p U)))⟩

theorem ne_zero_iff : F ≠ 0 ↔ ∀ᶠ y in conull U, F y ≠ 0 := by
  rw [Ne, eq_zero_iff, not_eventually]
  exact ⟨F.isFraction.eventually_ne_zero, Eventually.frequently⟩

variable (F G)

theorem coe_add : ∀ᶠ y in conull U, (F + G) y = F y + G y := coe_of_eq (F.out + G.out) (by simp)

theorem coe_sub : ∀ᶠ y in conull U, (F - G) y = F y - G y := coe_of_eq (F.out - G.out) (by simp)

theorem coe_mul : ∀ᶠ y in conull U, (F * G) y = F y * G y := coe_of_eq (F.out * G.out) (by simp)

theorem coe_smul (c : Qbar) : ∀ᶠ y in conull U, (c • F) y = c * F y := coe_of_eq (c • F.out) (by simp)

theorem coe_div : ∀ᶠ y in conull U, (F / G) y = F y / G y := by
  obtain rfl | h := eq_or_ne G 0
  · exact (coe_zero p U).mono fun y h => by simp [h]
  filter_upwards [coe_mul (F / G) G, ne_zero_iff.1 h] with y e h0
  rw [eq_div_iff h0, ← e, div_mul_cancel₀ _ h]

theorem coe_inv : ∀ᶠ y in conull U, F⁻¹ y = (F y)⁻¹ := by
  filter_upwards [coe_div 1 F, coe_one p U] with y h h1
  simpa [h1] using h

theorem coe_sum (s : Finset ι) (F : ι → MomentField p U) :
    ∀ᶠ y in conull U, (∑ i ∈ s, F i) y = ∑ i ∈ s, F i y := by
  simpa [toFun] using coe_of_eq (F := ∑ i ∈ s, F i) (∑ i ∈ s, (F i).out) (by simp)

theorem coe_aeval {F : ι → MomentField p U} {f : ι → U → Qbar} (h : ∀ i, ∀ᶠ y in conull U, F i y = f i y)
    (P : MvPolynomial ι Qbar) : ∀ᶠ y in conull U, aeval F P y = P.eval (f · y) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using coe_algebraMap p U a
  | add P Q hP hQ => filter_upwards [hP, hQ, coe_add (aeval F P) (aeval F Q)] using by simp +contextual
  | mul_X P i hP => filter_upwards [hP, h i, coe_mul (aeval F P) (F i)] using by simp +contextual

section pullback
variable (φ : V →ₗ[ℚ_[p]] U) (hφ : Function.Surjective φ) (a : U)

omit [FiniteDimensional ℚ_[p] U] [FiniteDimensional ℚ_[p] V] in
include hφ in
theorem tendsto_affine : Tendsto (φ · + a) (conull V) (conull U) :=
  (tendsto_add_conull a).comp (map_conull φ.toAddMonoidHom hφ).le

def pullback : MomentField p U →ₐ[Qbar] MomentField p V :=
  Ideal.quotientMapₐ (nullIdeal p V) (I := nullIdeal p U) (R₁ := Qbar)
    { toFun f := ⟨fun y => f.1 (φ y + a), (IsFraction.translate f.2 a).comp φ⟩
      map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl, commutes' _ := rfl }
    fun _ h => (tendsto_affine φ hφ a).eventually h

theorem coe_pullback (F : MomentField p U) : ∀ᶠ y in conull V, pullback φ hφ a F y = F (φ y + a) :=
  coe_of_eq ⟨_, (F.isFraction.translate a).comp φ⟩ (congrArg (pullback φ hφ a) F.mk_out.symm)

end pullback

def translate (a : U) : MomentField p U →ₐ[Qbar] MomentField p U := pullback .id Function.surjective_id a

theorem coe_translate (a : U) : ∀ᶠ y in conull U, translate a F y = F (y + a) := coe_pullback ..

@[simp] theorem translate_zero : translate 0 F = F := ext (by simpa using F.coe_translate 0)

@[simp] theorem translate_translate (a b : U) : translate a (translate b F) = translate (a + b) F := ext <| by
  filter_upwards [(translate b F).coe_translate a, F.coe_translate (a + b),
    (tendsto_add_conull a).eventually (F.coe_translate b)] using by simp +contextual [add_assoc]

theorem exists_eq_algebraMap (h : ∀ a, translate a F = F) : ∃ c, F = algebraMap Qbar _ c :=
  (F.isFraction.exists_eq_const fun a => (F.coe_translate a).mono fun y e => by rw [← e, h]).imp
    fun c hc => ext (EventuallyEq.trans hc (.symm (coe_algebraMap p U c)))

variable (V) in
def inl : MomentField p U →ₐ[Qbar] MomentField p (U × V) := pullback (.fst _ U V) Prod.fst_surjective 0

variable (V) in
def inr : MomentField p U →ₐ[Qbar] MomentField p (V × U) := pullback (.snd _ V U) Prod.snd_surjective 0

def comul : MomentField p U →ₐ[Qbar] MomentField p (U × U) :=
  pullback (.fst _ U U + .snd _ U U) (fun x => ⟨(x, 0), add_zero x⟩) 0

variable (V) in
theorem coe_inl : ∀ᶠ z in conull (U × V), inl V F z = F z.1 :=
  (coe_pullback ..).mono fun _ h => h.trans (congrArg F (add_zero _))

variable (V) in
theorem coe_inr : ∀ᶠ z in conull (V × U), inr V F z = F z.2 :=
  (coe_pullback ..).mono fun _ h => h.trans (congrArg F (add_zero _))

theorem coe_comul : ∀ᶠ z in conull (U × U), comul F z = F (z.1 + z.2) :=
  (coe_pullback ..).mono fun _ h => h.trans (congrArg F (add_zero _))

variable (p U V) in
theorem productMap_injective :
    Function.Injective (Algebra.TensorProduct.productMap (inl (p := p) (U := U) V) (inr U)) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let b := Module.Basis.ofVectorSpace Qbar (MomentField p U)
  obtain ⟨G, rfl⟩ := TensorProduct.eq_repr_basis_left b t
  simp only [Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul] at ht
  have : ∀ᶠ z in conull (U × V), ∑ i ∈ G.support, G i z.2 * b i z.1 = 0 := by
    filter_upwards [eq_zero_iff.1 ht, coe_sum G.support fun i => inl V (b i) * inr U (G i),
      G.support.eventually_all.2 fun i _ => (coe_mul (inl V (b i)) (inr U (G i))).and
        ((coe_inl V (b i)).and (coe_inr U (G i)))] with z h0 hs h
    rw [← h0, hs]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2.1, (h i hi).2.2, mul_comm]
  refine Finset.sum_eq_zero fun i hi => absurd (eq_zero_iff.2 ?_) (Finsupp.mem_support_iff.1 hi)
  filter_upwards [eventually_frequently_of_prod this] with y hy
  refine linearIndependent_iff'.1 b.linearIndependent G.support (G · y) (ext_of_frequently (hy.mp ?_)) i hi
  filter_upwards [coe_zero p U, coe_sum G.support fun i => G i y • b i,
    G.support.eventually_all.2 fun i _ => coe_smul (b i) (G i y)] with x h0 hs h hx
  rw [h0, hs, Finset.sum_congr rfl h, hx]

def translateField : IntermediateField Qbar (MomentField p U) := .adjoin Qbar (Set.range (translate · F))

theorem translate_mem (a : U) : translate a F ∈ F.translateField :=
  IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩

variable {F}

theorem mem_of_frequently {K : IntermediateField Qbar (MomentField p U)} {G : ι → MomentField p U}
    {g : ι → U → Qbar} (hg : ∀ i, ∀ᶠ y in conull U, G i y = g i y) {A B : MvPolynomial ι Qbar}
    (hK : ∀ i, i ∈ A.vars ∨ i ∈ B.vars → G i ∈ K)
    (h : ∃ᶠ y in conull U, F y = A.eval (g · y) / B.eval (g · y)) : F ∈ K := by
  have hmem (P : MvPolynomial ι Qbar) (hP : ∀ i ∈ P.vars, G i ∈ K) : aeval G P ∈ K :=
    Algebra.adjoin_le (S := K.toSubalgebra.comap (aeval G)) (by simpa [Set.subset_def] using hP)
      (mem_supported_vars P)
  convert K.div_mem (hmem A fun i h => hK i (.inl h)) (hmem B fun i h => hK i (.inr h))
  refine ext_of_frequently (h.mp ?_)
  filter_upwards [coe_div (aeval G A) (aeval G B), coe_aeval hg A, coe_aeval hg B]
    using by simp +contextual

theorem comul_mem (h : HasAdditionTheorem F) :
    comul F ∈ F.translateField.map (inl U) ⊔ F.translateField.map (inr U) := by
  obtain ⟨A, B, h⟩ := h
  refine mem_of_frequently (G := Sum.elim (fun a => inl U (translate a F)) fun a => inr U (translate a F))
    (g := fun i z => Sum.elim (fun a => F (z.1 + a)) (fun b => F (z.2 + b)) i) ?_ ?_
    ((F.coe_comul.and h).mono fun _ h => h.1.trans h.2.2).frequently
  · rintro (a | a)
    · exact EventuallyEq.trans (coe_inl U _)
        (eventually_comp_conull (F.coe_translate a) (.fst U U) Prod.fst_surjective)
    · exact EventuallyEq.trans (coe_inr U _)
        (eventually_comp_conull (F.coe_translate a) (.snd U U) Prod.snd_surjective)
  · rintro (a | a) -
    · exact le_sup_left (α := IntermediateField _ _) ⟨_, F.translate_mem a, rfl⟩
    · exact le_sup_right (α := IntermediateField _ _) ⟨_, F.translate_mem a, rfl⟩

theorem translateField_fg (h : HasAdditionTheorem F) : F.translateField.FG := by
  classical
  obtain ⟨A, B, h⟩ := h
  let s := (A.vars ∪ B.vars).toLeft
  let K := IntermediateField.adjoin Qbar ((translate · F) '' s)
  have hK : ∀ᶠ y in conull U, translate y F ∈ K := by
    filter_upwards [eventually_frequently_of_prod h] with y hy
    refine mem_of_frequently (G := Sum.elim (translate · F) fun b => algebraMap Qbar _ (F (y + b)))
      (g := fun i x => Sum.elim (fun a => F (x + a)) (fun b => F (y + b)) i)
      (Sum.forall.2 ⟨F.coe_translate, fun _ => coe_algebraMap p U _⟩) ?_
      (((F.coe_translate y).and_frequently hy).mono fun _ h => h.1.trans h.2.2)
    rintro (a | b) h
    exacts [IntermediateField.subset_adjoin _ _ ⟨a, by simpa [s] using h, rfl⟩, K.algebraMap_mem _]
  refine IntermediateField.fg_def.2 ⟨_, s.finite_toSet.image (translate · F), le_antisymm
    (IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _))
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun b => ?_))⟩
  obtain ⟨y, hy, hb⟩ := ((s.eventually_all.2 fun a _ => (tendsto_add_conull a).eventually hK).and
    ((tendsto_affine (p := p) (-.id) neg_surjective b).eventually hK)).exists
  have : K ≤ K.comap (translate y) := IntermediateField.adjoin_le_iff.2 <| Set.image_subset_iff.2
    fun a ha => show translate y (translate a F) ∈ K by simpa using hy a ha
  have : translate y (translate (-y + b) F) ∈ K := this hb
  simpa using this

end MomentField

end MainClauses.AnabelianReciprocity.Forms.Theta
