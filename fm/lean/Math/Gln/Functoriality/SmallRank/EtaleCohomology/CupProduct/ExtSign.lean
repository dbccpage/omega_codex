import Mathlib
section
open CategoryTheory Limits Abelian Preadditive
noncomputable section
namespace EtaleCohomologyTheory.Cup
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

section chase
variable (Q : ShortComplex (ShortComplex C))

theorem zτ₁ : Q.f.τ₁ ≫ Q.g.τ₁ = 0 := by rw [← ShortComplex.comp_τ₁, Q.zero]; rfl
theorem zτ₂ : Q.f.τ₂ ≫ Q.g.τ₂ = 0 := by rw [← ShortComplex.comp_τ₂, Q.zero]; rfl
theorem zτ₃ : Q.f.τ₃ ≫ Q.g.τ₃ = 0 := by rw [← ShortComplex.comp_τ₃, Q.zero]; rfl

abbrev qq : Q.X₂.X₂ ⟶ Q.X₃.X₃ := Q.X₂.g ≫ Q.g.τ₃

theorem biprod_desc_comp_qq : biprod.desc Q.f.τ₂ Q.X₂.f ≫ qq Q = 0 := by
  apply biprod.hom_ext'
  · simp only [biprod.inl_desc_assoc, qq]
    rw [← Category.assoc, Q.f.comm₂₃, Category.assoc, zτ₃]; simp
  · simp [qq]

abbrev T1 : ShortComplex C :=
  ShortComplex.mk (biprod.lift Q.X₁.f (-Q.f.τ₁)) (kernel.lift (qq Q) _ (biprod_desc_comp_qq Q)) (by
    apply (cancel_mono (kernel.ι (qq Q))).1
    simp [biprod.lift_desc, Q.f.comm₁₂])

variable {Q}
variable (h1 : Q.X₁.ShortExact) (h2 : Q.X₂.ShortExact) (c3 : (Q.map ShortComplex.π₃).ShortExact)
include h1 h2 c3

theorem T1_exact : (T1 Q).ShortExact := by
  have := h1.mono_f; have := h2.mono_f; have := h1.epi_g
  have hf3 : Mono Q.f.τ₃ := c3.mono_f
  refine ShortComplex.ShortExact.mk' ?_ (mono_of_mono_fac (biprod.lift_fst _ _)) ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    have hx' : x ≫ biprod.fst ≫ Q.f.τ₂ + x ≫ biprod.snd ≫ Q.X₂.f = 0 := by
      have := hx =≫ kernel.ι (qq Q)
      simpa [biprod.desc_eq] using this
    have ha : (x ≫ biprod.fst) ≫ Q.X₁.g = 0 := by
      apply (cancel_mono Q.f.τ₃).1
      simp only [Category.assoc, zero_comp]
      rw [← Q.f.comm₂₃]
      have := congrArg (· ≫ Q.X₂.g) hx'
      simpa using this
    obtain ⟨A', π, hπ, c, hc⟩ := h1.exact.exact_up_to_refinements _ ha
    refine ⟨A', π, hπ, c, ?_⟩
    apply biprod.hom_ext
    · simpa using hc
    · apply (cancel_mono Q.X₂.f).1
      have e2 : x ≫ biprod.snd ≫ Q.X₂.f = -(x ≫ biprod.fst ≫ Q.f.τ₂) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx'
      simp only [Category.assoc]
      rw [e2, comp_neg, show π ≫ x ≫ biprod.fst ≫ Q.f.τ₂ = (π ≫ x ≫ biprod.fst) ≫ Q.f.τ₂ by simp, hc]
      simp [← Q.f.comm₁₂]
  · rw [epi_iff_surjective_up_to_refinements]
    intro A y
    obtain ⟨A1, π1, _, z, hz⟩ := c3.exact.exact_up_to_refinements (y ≫ kernel.ι (qq Q) ≫ Q.X₂.g) (by
      have e : (kernel.ι (qq Q) ≫ Q.X₂.g) ≫ Q.g.τ₃ = 0 :=
        (Category.assoc _ _ _).trans (kernel.condition (qq Q))
      exact (Category.assoc _ _ _).trans ((y ≫= e).trans comp_zero))
    obtain ⟨A2, π2, _, w, hw⟩ := surjective_up_to_refinements_of_epi Q.X₁.g z
    have hz' : π1 ≫ y ≫ kernel.ι (qq Q) ≫ Q.X₂.g = z ≫ Q.f.τ₃ := hz
    obtain ⟨A3, π3, _, v, hv⟩ := h2.exact.exact_up_to_refinements
      (π2 ≫ π1 ≫ y ≫ kernel.ι (qq Q) - w ≫ Q.f.τ₂) (by
        rw [sub_comp, sub_eq_zero]
        simp only [Category.assoc]
        rw [hz', Q.f.comm₂₃]
        exact (Category.assoc _ _ _).symm.trans ((reassoc_of% hw) Q.f.τ₃))
    refine ⟨A3, π3 ≫ π2 ≫ π1, inferInstance, biprod.lift (π3 ≫ w) v, ?_⟩
    apply (cancel_mono (kernel.ι (qq Q))).1
    simp only [Category.assoc, kernel.lift_ι, biprod.lift_desc, ← hv, comp_sub]
    abel
end chase

variable {Q : ShortComplex (ShortComplex C)} [HasExt.{w} C]

theorem alg {P R S0 U W : C} (t2 : Ext.{w} P R 1) (t1 : Ext.{w} R W 1) (c3 : Ext.{w} P S0 1)
    (h1 : Ext.{w} S0 W 1) (k : R ⟶ S0) (h3 : Ext.{w} P U 1) (k' : R ⟶ U) (c1 : Ext.{w} U W 1)
    (e2 : t2.comp (Ext.mk₀ k) (add_zero 1) = (Ext.mk₀ (𝟙 P)).comp c3 (zero_add 1))
    (e1 : t1 = (Ext.mk₀ k).comp h1 (zero_add 1)) (f2 : t2.comp (Ext.mk₀ k') (add_zero 1) = h3)
    (f1 : t1.comp (Ext.mk₀ (-𝟙 W)) (add_zero 1) = (Ext.mk₀ k').comp c1 (zero_add 1)) :
    c3.comp h1 (show 1 + 1 = 2 from rfl) = -(h3.comp c1 (show 1 + 1 = 2 from rfl)) := by
  rw [Ext.mk₀_id_comp] at e2
  rw [Ext.mk₀_neg, Ext.comp_neg, Ext.comp_mk₀_id] at f1
  rw [← e2, ← f2, Ext.comp_assoc (a₂₃ := 1) _ _ _ (by omega) (by omega) (by omega),
    Ext.comp_assoc (a₂₃ := 1) _ _ _ (by omega) (by omega) (by omega), ← e1, ← f1, Ext.comp_neg, neg_neg]

theorem nine (h1 : Q.X₁.ShortExact) (h2 : Q.X₂.ShortExact) (h3 : Q.X₃.ShortExact)
    (c1 : (Q.map ShortComplex.π₁).ShortExact) (c3 : (Q.map ShortComplex.π₃).ShortExact) :
    c3.extClass.comp h1.extClass (show 1 + 1 = 2 from rfl) =
      -(h3.extClass.comp c1.extClass (show 1 + 1 = 2 from rfl)) := by
  have hf3 : Mono Q.f.τ₃ := c3.mono_f
  have hf3' : Mono (Q.map ShortComplex.π₃).f := c3.mono_f
  have := h3.mono_f; have := h2.epi_g
  have hg3 : Epi Q.g.τ₃ := c3.epi_g
  have hT1 := T1_exact h1 h2 c3
  let T2 := ShortComplex.mk (kernel.ι (qq Q)) (qq Q) (kernel.condition _)
  have : Epi (qq Q) := epi_comp _ _
  have hT2 : T2.ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) inferInstance inferInstance
  let k : kernel (qq Q) ⟶ Q.X₁.X₃ := c3.exact.lift (kernel.ι (qq Q) ≫ Q.X₂.g)
    (by exact (Category.assoc _ _ _).trans (kernel.condition (qq Q)))
  have hk : k ≫ Q.f.τ₃ = kernel.ι (qq Q) ≫ Q.X₂.g := c3.exact.lift_f _ _
  let k' : kernel (qq Q) ⟶ Q.X₃.X₁ := h3.exact.lift (kernel.ι (qq Q) ≫ Q.g.τ₂)
    (by rw [Category.assoc, Q.g.comm₂₃]; exact kernel.condition (qq Q))
  have hk' : k' ≫ Q.X₃.f = kernel.ι (qq Q) ≫ Q.g.τ₂ := h3.exact.lift_f _ _
  let φ2 : T2 ⟶ Q.map ShortComplex.π₃ := ⟨k, Q.X₂.g, 𝟙 _, hk, (Category.comp_id (qq Q)).symm⟩
  let φ1 : T1 Q ⟶ Q.X₁ := ⟨𝟙 _, biprod.fst, k, by simp, by
    apply (cancel_mono Q.f.τ₃).1
    rw [Category.assoc, Category.assoc, hk]
    apply biprod.hom_ext' <;> simp [Q.f.comm₂₃]⟩
  let ψ2 : T2 ⟶ Q.X₃ := ⟨k', Q.g.τ₂, 𝟙 _, hk', by rw [Category.comp_id]; exact Q.g.comm₂₃⟩
  let ψ1 : T1 Q ⟶ Q.map ShortComplex.π₁ := ⟨-𝟙 _, biprod.snd, k', by
    show (-𝟙 _) ≫ Q.f.τ₁ = biprod.lift Q.X₁.f (-Q.f.τ₁) ≫ biprod.snd
    rw [Preadditive.neg_comp, Category.id_comp]; exact (biprod.lift_snd _ _).symm, by
    show biprod.snd ≫ Q.g.τ₁ = (T1 Q).g ≫ k'
    apply (cancel_mono Q.X₃.f).1
    rw [Category.assoc, Category.assoc, hk']
    apply biprod.hom_ext'
    · simp [zτ₂]
    · simp [Q.g.comm₁₂]⟩
  have e2 := ShortComplex.ShortExact.extClass_naturality hT2 c3 φ2
  have e1 := ShortComplex.ShortExact.extClass_naturality hT1 h1 φ1
  have f2 := ShortComplex.ShortExact.extClass_naturality hT2 h3 ψ2
  have f1 := ShortComplex.ShortExact.extClass_naturality hT1 c1 ψ1
  simp only [φ1, φ2, ψ1, ψ2, Ext.mk₀_id_comp, Ext.comp_mk₀_id] at e1 e2 f1 f2
  exact alg _ _ _ _ _ _ _ _ e2 e1 f2 f1

end EtaleCohomologyTheory.Cup
end
end
section
open CategoryTheory Limits Abelian
noncomputable section
namespace EtaleCohomologyTheory.Cup
universe w w' v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem exists_inj_decomp [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext.{w} X Y (n + 1)) :
    ∃ (S : ShortComplex C) (hS : S.ShortExact) (e : S.X₁ = Y) (x' : Ext.{w} X S.X₃ n),
      x = (x'.comp hS.extClass rfl).comp (Ext.mk₀ (eqToHom e)) (add_zero _) := by
  let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (by simp)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  have h0 : x.comp (Ext.mk₀ S.f) (add_zero _) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨x', hx'⟩ := Ext.covariant_sequence_exact₁ X hS x h0 rfl
  exact ⟨S, hS, rfl, x', by rw [hx']; simp⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]

theorem sq {P Q R T U V : D} {n : ℕ} (x : Ext.{w'} P Q n) (a : Ext.{w'} Q R 1) (b : Ext.{w'} R T 0)
    (c : Ext.{w'} Q U 0) (d : Ext.{w'} U T 1) (e : Ext.{w'} P V 0) (y : Ext.{w'} V U n)
    (h : a.comp b (add_zero 1) = c.comp d (zero_add 1)) (h' : x.comp c (add_zero n) = e.comp y (zero_add n)) :
    (x.comp a rfl).comp b (add_zero _) = e.comp (y.comp d rfl) (zero_add _) := by
  rw [Ext.comp_assoc (a₂₃ := 1) x a b (by omega) (by omega) (by omega), h,
    ← Ext.comp_assoc (a₁₂ := n) x c d (by omega) (by omega) (by omega), h',
    Ext.comp_assoc (a₂₃ := n + 1) e y d (by omega) (by omega) (by omega)]

theorem map_nat [EnoughInjectives C] {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G) :
    ∀ (n : ℕ) {X Y : C} (x : Ext.{w} X Y n),
    (x.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (add_zero n) =
      (Ext.mk₀ (τ.app X)).comp (x.mapExactFunctor G) (zero_add n)
  | 0, X, Y, x => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    simp [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  | n + 1, X, Y, x => by
    obtain ⟨S, hS, rfl, x', rfl⟩ := exists_inj_decomp x
    have h1 := map_nat τ n x'
    let φ : S.map F ⟶ S.map G := ⟨τ.app _, τ.app _, τ.app _, (τ.naturality S.f).symm, (τ.naturality S.g).symm⟩
    have h2 := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F) (hS.map_of_exact G) φ
    simp only [eqToHom_refl, Ext.comp_mk₀_id, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass] at h1 h2 ⊢
    exact sq _ _ _ _ _ _ _ h2 h1

end EtaleCohomologyTheory.Cup
end
end
section
open CategoryTheory Limits Abelian Preadditive
noncomputable section
namespace EtaleCohomologyTheory.Cup
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

structure FlatTensorData (C : Type u) [Category.{v} C] [Abelian C] where
  T : C ⥤ C ⥤ C
  fl : C → Prop
  addL : ∀ A, (T.obj A).Additive
  addR : ∀ B, (T.flip.obj B).Additive
  lexL : ∀ A, fl A → PreservesFiniteLimits (T.obj A)
  rightExactLeft : ∀ A, fl A → PreservesFiniteColimits (T.obj A)
  lexR : ∀ B, fl B → PreservesFiniteLimits (T.flip.obj B)
  rightExactRight : ∀ B, fl B → PreservesFiniteColimits (T.flip.obj B)
  ker : ∀ {P A : C} (π : P ⟶ A), Epi π → fl P → fl A → fl (kernel π)
  cover : ∀ A : C, ∃ (P : C) (π : P ⟶ A), Epi π ∧ fl P

theorem zsmul_comp' [HasExt.{w} C] {X Y Z : C} {a b c : ℕ} (n : ℤ) (α : Ext.{w} X Y a)
    (β : Ext.{w} Y Z b) (h : a + b = c) : (n • α).comp β h = n • α.comp β h :=
  map_zsmul (Ext.postcomp β X h) n α
theorem comp_zsmul' [HasExt.{w} C] {X Y Z : C} {a b c : ℕ} (n : ℤ) (α : Ext.{w} X Y a)
    (β : Ext.{w} Y Z b) (h : a + b = c) : α.comp (n • β) h = n • α.comp β h :=
  map_zsmul (Ext.precomp α Z h) n β

abbrev kS {P A : C} (π : P ⟶ A) : ShortComplex C := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
theorem kernelSequence_shortExact {P A : C} (π : P ⟶ A) (hπ : Epi π) : (kS π).ShortExact :=
  .mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)) inferInstance hπ

namespace FlatTensorData
variable (S : FlatTensorData C) [HasExt.{w} C]

theorem map_zero_app {X Y : C} (Z : C) : (S.T.map (0 : X ⟶ Y)).app Z = 0 := by
  have := S.addR Z; exact (S.T.flip.obj Z).map_zero X Y

def tR {B : C} (hB : S.fl B) {X Y : C} {n : ℕ} (x : Ext.{w} X Y n) :
    Ext.{w} ((S.T.obj X).obj B) ((S.T.obj Y).obj B) n :=
  haveI := S.addR B; haveI := S.lexR B hB; haveI := S.rightExactRight B hB; x.mapExactFunctor (S.T.flip.obj B)
def extTensorLeft {A : C} (hA : S.fl A) {X Y : C} {n : ℕ} (y : Ext.{w} X Y n) :
    Ext.{w} ((S.T.obj A).obj X) ((S.T.obj A).obj Y) n :=
  haveI := S.addL A; haveI := S.lexL A hA; haveI := S.rightExactLeft A hA; y.mapExactFunctor (S.T.obj A)

variable {S}
theorem tR_comp {B : C} (hB : S.fl B) {X Y Z : C} {a b c : ℕ} (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b)
    (h : a + b = c) : S.tR hB (x.comp y h) = (S.tR hB x).comp (S.tR hB y) h := by
  have := S.addR B; have := S.lexR B hB; have := S.rightExactRight B hB; exact Ext.mapExactFunctor_comp _ _ _ _
theorem tL_ext_comp {A : C} (hA : S.fl A) {X Y Z : C} {a b c : ℕ} (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b)
    (h : a + b = c) : S.extTensorLeft hA (x.comp y h) = (S.extTensorLeft hA x).comp (S.extTensorLeft hA y) h := by
  have := S.addL A; have := S.lexL A hA; have := S.rightExactLeft A hA; exact Ext.mapExactFunctor_comp _ _ _ _
theorem tR_mk₀ {B : C} (hB : S.fl B) {X Y : C} (f : X ⟶ Y) :
    S.tR hB (Ext.mk₀ f) = Ext.mk₀ ((S.T.map f).app B) := by
  have := S.addR B; have := S.lexR B hB; have := S.rightExactRight B hB; exact Ext.mapExactFunctor_mk₀ _ _
theorem tL_ext_mk0 {A : C} (hA : S.fl A) {X Y : C} (f : X ⟶ Y) :
    S.extTensorLeft hA (Ext.mk₀ f) = Ext.mk₀ ((S.T.obj A).map f) := by
  have := S.addL A; have := S.lexL A hA; have := S.rightExactLeft A hA; exact Ext.mapExactFunctor_mk₀ _ _

variable [EnoughInjectives C]
theorem tR_naturality {B B' : C} (hB : S.fl B) (hB' : S.fl B') (f : B ⟶ B') {X Y : C} {n : ℕ} (x : Ext.{w} X Y n) :
    (S.tR hB x).comp (Ext.mk₀ ((S.T.obj Y).map f)) (add_zero n) =
      (Ext.mk₀ ((S.T.obj X).map f)).comp (S.tR hB' x) (zero_add n) := by
  have := S.addR B; have := S.lexR B hB; have := S.rightExactRight B hB
  have := S.addR B'; have := S.lexR B' hB'; have := S.rightExactRight B' hB'
  exact map_nat (S.T.flip.map f) n x
theorem tL_naturality {A A' : C} (hA : S.fl A) (hA' : S.fl A') (g : A ⟶ A') {X Y : C} {n : ℕ} (y : Ext.{w} X Y n) :
    (S.extTensorLeft hA y).comp (Ext.mk₀ ((S.T.map g).app Y)) (add_zero n) =
      (Ext.mk₀ ((S.T.map g).app X)).comp (S.extTensorLeft hA' y) (zero_add n) := by
  have := S.addL A; have := S.lexL A hA; have := S.rightExactLeft A hA
  have := S.addL A'; have := S.lexL A' hA'; have := S.rightExactLeft A' hA'
  exact map_nat (S.T.map g) n y

variable (S)
theorem kill : ∀ (n : ℕ) {A Y : C} (x : Ext.{w} A Y (n + 1)),
    ∃ (P : C) (π : P ⟶ A), Epi π ∧ S.fl P ∧ (Ext.mk₀ π).comp x (zero_add _) = 0
  | 0, A, Y, x => by
    obtain ⟨SI, hSI, rfl, x', rfl⟩ := exists_inj_decomp x
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x'
    have := hSI.epi_g
    obtain ⟨P, p, hp, hP⟩ := S.cover (pullback SI.g g)
    refine ⟨P, p ≫ pullback.snd SI.g g, epi_comp _ _, hP, ?_⟩
    have e : (p ≫ pullback.snd SI.g g) ≫ g = (p ≫ pullback.fst SI.g g) ≫ SI.g := by
      simp [pullback.condition]
    rw [eqToHom_refl, Ext.comp_mk₀_id, ← Ext.comp_assoc (a₁₂ := 0) (a₂₃ := 1) _ _ _ (by omega) (by omega) (by omega),
      Ext.mk₀_comp_mk₀, e, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc (a₂₃ := 1) _ _ _ (by omega) (by omega)
      (by omega), hSI.comp_extClass, Ext.comp_zero]
  | n + 1, A, Y, x => by
    obtain ⟨SI, hSI, rfl, x', rfl⟩ := exists_inj_decomp x
    obtain ⟨P, π, hπ, hP, h0⟩ := kill n x'
    refine ⟨P, π, hπ, hP, ?_⟩
    rw [eqToHom_refl, Ext.comp_mk₀_id, ← Ext.comp_assoc (a₁₂ := n + 1) (a₂₃ := n + 2) _ _ _ (by omega) (by omega)
      (by omega), h0, Ext.zero_comp]

theorem decomp {A Y : C} (hA : S.fl A) {n : ℕ} (x : Ext.{w} A Y (n + 1)) :
    ∃ (P : C) (π : P ⟶ A) (hπ : Epi π), S.fl P ∧ S.fl (kernel π) ∧
      ∃ x' : Ext.{w} (kernel π) Y n, x = (kernelSequence_shortExact π hπ).extClass.comp x' (by omega) := by
  obtain ⟨P, π, hπ, hP, h0⟩ := S.kill n x
  obtain ⟨x', hx'⟩ := Ext.contravariant_sequence_exact₃ (kernelSequence_shortExact π hπ) Y x h0 (n₀ := n) (by omega)
  exact ⟨P, π, hπ, hP, S.ker π hπ hP hA, x', hx'.symm⟩

end FlatTensorData
end EtaleCohomologyTheory.Cup
end
end
section
open CategoryTheory Limits Abelian Preadditive
noncomputable section
namespace EtaleCohomologyTheory.Cup
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
namespace FlatTensorData
variable (S : FlatTensorData C)

def G (S2 : ShortComplex C) : C ⥤ ShortComplex C where
  obj X := haveI := S.addL X; S2.map (S.T.obj X)
  map f := ⟨(S.T.map f).app S2.X₁, (S.T.map f).app S2.X₂, (S.T.map f).app S2.X₃,
    ((S.T.map f).naturality S2.f).symm, ((S.T.map f).naturality S2.g).symm⟩
  map_id X := by ext <;> simp <;> rfl
  map_comp f g := by ext <;> simp <;> rfl

instance (S2 : ShortComplex C) : (S.G S2).PreservesZeroMorphisms where
  map_zero X Y := by
    ext
    · have := S.addR S2.X₁; exact (S.T.flip.obj S2.X₁).map_zero X Y
    · have := S.addR S2.X₂; exact (S.T.flip.obj S2.X₂).map_zero X Y
    · have := S.addR S2.X₃; exact (S.T.flip.obj S2.X₃).map_zero X Y

variable [HasExt.{w} C] {S}

theorem three {S1 S2 : ShortComplex C} (h1 : S1.ShortExact) (h2 : S2.ShortExact) (f11 : S.fl S1.X₁)
    (f12 : S.fl S1.X₂) (f13 : S.fl S1.X₃) (f21 : S.fl S2.X₁) (f23 : S.fl S2.X₃) :
    (S.tR f23 h1.extClass).comp (S.extTensorLeft f11 h2.extClass) (show 1 + 1 = 2 from rfl) =
      -((S.extTensorLeft f13 h2.extClass).comp (S.tR f21 h1.extClass) (show 1 + 1 = 2 from rfl)) := by
  have r1 : (S1.map (S.G S2)).X₁.ShortExact := by
    have := S.addL S1.X₁; have := S.lexL _ f11; have := S.rightExactLeft _ f11; exact h2.map_of_exact (S.T.obj S1.X₁)
  have r2 : (S1.map (S.G S2)).X₂.ShortExact := by
    have := S.addL S1.X₂; have := S.lexL _ f12; have := S.rightExactLeft _ f12; exact h2.map_of_exact (S.T.obj S1.X₂)
  have r3 : (S1.map (S.G S2)).X₃.ShortExact := by
    have := S.addL S1.X₃; have := S.lexL _ f13; have := S.rightExactLeft _ f13; exact h2.map_of_exact (S.T.obj S1.X₃)
  have c1 : ((S1.map (S.G S2)).map ShortComplex.π₁).ShortExact := by
    have := S.addR S2.X₁; have := S.lexR _ f21; have := S.rightExactRight _ f21
    exact h1.map_of_exact (S.T.flip.obj S2.X₁)
  have c3 : ((S1.map (S.G S2)).map ShortComplex.π₃).ShortExact := by
    have := S.addR S2.X₃; have := S.lexR _ f23; have := S.rightExactRight _ f23
    exact h1.map_of_exact (S.T.flip.obj S2.X₃)
  have := nine r1 r2 r3 c1 c3
  simp only [tR, extTensorLeft, Ext.mapExactFunctor_extClass]
  exact this

end FlatTensorData
end EtaleCohomologyTheory.Cup
end
end
section
open CategoryTheory Limits Abelian Preadditive
noncomputable section
namespace EtaleCohomologyTheory.Cup
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem ext_comp_eq_neg_one_pow_succ_smul {O1 O2 O3 O4 O5 O6 : C} {q : ℕ} (a : Ext.{w} O1 O2 1) (b : Ext.{w} O2 O3 1)
    (e : Ext.{w} O3 O4 q) (c : Ext.{w} O1 O5 1) (m : Ext.{w} O5 O3 1) (d : Ext.{w} O5 O6 q)
    (g : Ext.{w} O6 O4 1) (K3 : a.comp b (show 1 + 1 = 2 from rfl) = -(c.comp m (show 1 + 1 = 2 from rfl)))
    (IH : m.comp e (rfl : 1 + q = 1 + q) = ((-1 : ℤ) ^ q) • d.comp g (add_comm q 1))
    {k k' n : ℕ} (hbe : 1 + q = k) (h : 1 + k = n) (hcd : 1 + q = k') (h' : k' + 1 = n) :
    a.comp (b.comp e hbe) h = ((-1 : ℤ) ^ (q + 1)) • (c.comp d hcd).comp g h' := by
  subst hbe hcd h
  rw [← Ext.comp_assoc (a₁₂ := 2) a b e (by omega) (by omega) (by omega), K3, Ext.neg_comp,
    Ext.comp_assoc (a₂₃ := 1 + q) c m e (by omega) (by omega) (by omega), IH, comp_zsmul',
    ← Ext.comp_assoc (a₁₂ := 1 + q) c d g (by omega) (by omega) (by omega), pow_succ, mul_neg_one,
    neg_smul]

theorem ext_comp_eq_neg_one_pow_mul_smul {O1 O2 O3 O4 O5 O6 : C} {p q : ℕ} (a : Ext.{w} O1 O2 1) (x : Ext.{w} O2 O3 p)
    (yy : Ext.{w} O3 O4 q) (e : Ext.{w} O2 O5 q) (g : Ext.{w} O5 O4 p) (u : Ext.{w} O1 O6 q)
    (v : Ext.{w} O6 O5 1) (IH : x.comp yy (rfl : p + q = p + q) = ((-1 : ℤ) ^ (p * q)) • e.comp g (add_comm q p))
    (D : a.comp e (rfl : 1 + q = 1 + q) = ((-1 : ℤ) ^ q) • u.comp v (add_comm q 1))
    {k n : ℕ} (hx : 1 + p = k) (h : k + q = n) (h' : q + k = n) :
    (a.comp x hx).comp yy h = ((-1 : ℤ) ^ ((p + 1) * q)) • u.comp (v.comp g hx) h' := by
  subst hx h
  rw [Ext.comp_assoc (a₂₃ := p + q) a x yy (by omega) (by omega) (by omega), IH, comp_zsmul',
    ← Ext.comp_assoc (a₁₂ := 1 + q) a e g (by omega) (by omega) (by omega), D, zsmul_comp',
    Ext.comp_assoc (a₂₃ := 1 + p) u v g (by omega) (by omega) (by omega), smul_smul, ← pow_add]
  congr 2; ring

namespace FlatTensorData
variable {S : FlatTensorData C} [EnoughInjectives C]

theorem dq {S1 : ShortComplex C} (h1 : S1.ShortExact) (f1 : S.fl S1.X₁) (f2 : S.fl S1.X₂)
    (f3 : S.fl S1.X₃) : ∀ (q : ℕ) {B B' : C} (hB : S.fl B) (hB' : S.fl B') (y : Ext.{w} B B' q)
    {n : ℕ} (h : 1 + q = n) (h' : q + 1 = n),
    (S.tR hB h1.extClass).comp (S.extTensorLeft f1 y) h =
      ((-1 : ℤ) ^ q) • (S.extTensorLeft f3 y).comp (S.tR hB' h1.extClass) h'
  | 0, B, B', hB, hB', y, n, h, h' => by
    obtain rfl : n = 1 := by omega
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [tL_ext_mk0, tL_ext_mk0, pow_zero, one_smul]
    exact tR_naturality hB hB' g h1.extClass
  | q + 1, B, B', hB, hB', y, n, h, h' => by
    obtain ⟨P2, π2, hπ2, fP2, fK2, y', rfl⟩ := S.decomp hB y
    rw [tL_ext_comp, tL_ext_comp]
    exact ext_comp_eq_neg_one_pow_succ_smul _ _ _ _ _ _ _ (three h1 (kernelSequence_shortExact π2 hπ2) f1 f2 f3 fK2 hB)
      (dq h1 f1 f2 f3 q fK2 hB' y' rfl (add_comm q 1)) _ _ _ _

theorem cpq : ∀ (p : ℕ) {A A' : C} (hA : S.fl A) (hA' : S.fl A') (q : ℕ) {B B' : C} (hB : S.fl B)
    (hB' : S.fl B') (x : Ext.{w} A A' p) (y : Ext.{w} B B' q) {n : ℕ} (h : p + q = n) (h' : q + p = n),
    (S.tR hB x).comp (S.extTensorLeft hA' y) h = ((-1 : ℤ) ^ (p * q)) • (S.extTensorLeft hA y).comp (S.tR hB' x) h'
  | 0, A, A', hA, hA', q, B, B', hB, hB', x, y, n, h, h' => by
    obtain rfl : n = q := by omega
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [tR_mk₀, tR_mk₀, zero_mul, pow_zero, one_smul]
    exact (tL_naturality hA hA' g y).symm
  | p + 1, A, A', hA, hA', q, B, B', hB, hB', x, y, n, h, h' => by
    obtain ⟨P, π, hπ, fP, fK, x', rfl⟩ := S.decomp hA x
    rw [tR_comp, tR_comp]
    exact ext_comp_eq_neg_one_pow_mul_smul _ _ _ _ _ _ _ (cpq p fK hA' q hB hB' x' y rfl (add_comm q p))
      (dq (kernelSequence_shortExact π hπ) fK fP hA q hB hB' y rfl (add_comm q 1)) _ _ _

end FlatTensorData
end EtaleCohomologyTheory.Cup
end
end
section
open CategoryTheory Limits Abelian Preadditive
noncomputable section
namespace EtaleCohomologyTheory.Cup
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

@[simp]
theorem comp_assoc_of_first_deg_zero {X Y Z T : C} {a b c : ℕ} (α : Ext.{w} X Y 0) (β : Ext.{w} Y Z a)
    (γ : Ext.{w} Z T b) (h : a + b = c) :
    (α.comp β (zero_add a)).comp γ h = α.comp (β.comp γ h) (zero_add c) :=
  Ext.comp_assoc _ _ _ _ _ (by omega)

def cj {X Y : C} (φ : X ≅ Y) {n : ℕ} (z : Ext.{w} X X n) : Ext.{w} Y Y n :=
  (Ext.mk₀ φ.inv).comp (z.comp (Ext.mk₀ φ.hom) (add_zero n)) (zero_add n)

theorem extConj_comp {X Y : C} (φ : X ≅ Y) {a b c : ℕ} (z : Ext.{w} X X a) (z' : Ext.{w} X X b) (h : a + b = c) :
    cj φ (z.comp z' h) = (cj φ z).comp (cj φ z') h := by
  simp [cj]

theorem extConj_trans {X Y Z : C} (φ : X ≅ Y) (ψ : Y ≅ Z) {n : ℕ} (z : Ext.{w} X X n) :
    cj (φ ≪≫ ψ) z = cj ψ (cj φ z) := by simp [cj]
theorem extConj_symm {X Y : C} (φ : X ≅ Y) {n : ℕ} (z : Ext.{w} X X n) : cj φ.symm (cj φ z) = z := by
  simp [cj]
theorem injective_cj_ext {X Y : C} (φ : X ≅ Y) {n : ℕ} : Function.Injective (fun z : Ext.{w} X X n => cj φ z) :=
  fun z z' e => by simpa [extConj_symm] using congrArg (cj φ.symm) e
theorem extConj_zsmul {X Y : C} (φ : X ≅ Y) {n : ℕ} (k : ℤ) (z : Ext.{w} X X n) :
    cj φ (k • z) = k • cj φ z := by simp [cj, zsmul_comp', comp_zsmul']

variable [EnoughInjectives C]
theorem map_id : ∀ (n : ℕ) {X Y : C} (x : Ext.{w} X Y n), x.mapExactFunctor (𝟭 C) = x
  | 0, X, Y, x => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]; rfl
  | n + 1, X, Y, x => by
    obtain ⟨S, hS, rfl, x', rfl⟩ := exists_inj_decomp x
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, map_id n x',
      Ext.mapExactFunctor_mk₀]
    rfl

theorem comm_of (S : FlatTensorData C) {O : C} (hO : S.fl O) (lu : S.T.obj O ≅ 𝟭 C) (ru : S.T.flip.obj O ≅ 𝟭 C)
    {p q n : ℕ} (x : Ext.{w} O O p) (y : Ext.{w} O O q) (h : p + q = n) (h' : q + p = n) :
    x.comp y h = ((-1 : ℤ) ^ (p * q)) • y.comp x h' := by
  let a : (S.T.obj O).obj O ≅ O := ru.app O
  let b : (S.T.obj O).obj O ≅ O := lu.app O
  have hR : ∀ {p : ℕ} (x : Ext.{w} O O p), S.tR hO x = cj a.symm x := by
    intro p x
    have := S.addR O; have := S.lexR O hO; have := S.rightExactRight O hO
    have e := map_nat ru.hom p x
    rw [map_id] at e
    have e' := congrArg (fun t => t.comp (Ext.mk₀ a.inv) (add_zero p)) e
    simp only [Ext.comp_assoc_of_third_deg_zero] at e'
    unfold FlatTensorData.tR; simpa [cj, a] using e'
  have hL : ∀ {q : ℕ} (y : Ext.{w} O O q), S.extTensorLeft hO y = cj b.symm y := by
    intro q y
    have := S.addL O; have := S.lexL O hO; have := S.rightExactLeft O hO
    have e := map_nat lu.hom q y
    rw [map_id] at e
    have e' := congrArg (fun t => t.comp (Ext.mk₀ b.inv) (add_zero q)) e
    simp only [Ext.comp_assoc_of_third_deg_zero] at e'
    unfold FlatTensorData.extTensorLeft; simpa [cj, b] using e'
  let ν : O ≅ O := b.symm ≪≫ a
  have hν : ν ≪≫ a.symm = b.symm := by ext; simp [ν]
  have mid : ∀ {p q n : ℕ} (x : Ext.{w} O O p) (y : Ext.{w} O O q) (h : p + q = n) (h' : q + p = n),
      x.comp (cj ν y) h = ((-1 : ℤ) ^ (p * q)) • (cj ν y).comp x h' := by
    intro p q n x y h h'
    apply injective_cj_ext a.symm
    dsimp only
    rw [extConj_comp, extConj_zsmul, extConj_comp, ← extConj_trans, hν, ← hR, ← hL]
    exact S.cpq p hO hO q hO hO x y h h'
  have cen : ∀ {q : ℕ} (y : Ext.{w} O O q), cj ν y = y := by
    intro q y
    have e := congrArg (fun t => t.comp (Ext.mk₀ ν.inv) (add_zero q))
      (mid (Ext.mk₀ ν.hom) y (zero_add q) (add_zero q))
    simp only [zero_mul, pow_zero, one_smul] at e
    simpa [cj] using e.symm
  have := mid x y h h'
  rwa [cen] at this

end EtaleCohomologyTheory.Cup
end
end
