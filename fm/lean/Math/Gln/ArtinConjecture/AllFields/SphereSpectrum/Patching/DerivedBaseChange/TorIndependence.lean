import Mathlib
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum.Pat.Der
variable {Λ A A' K L X K' L' X' W : Type} [CommRing Λ] [CommRing A] [CommRing A'] {φ : Λ →+* A} {n : ℕ}
  [AddCommGroup K] [Module Λ K] [AddCommGroup L] [Module Λ L] [AddCommGroup X] [Module Λ X]
  [AddCommGroup K'] [Module A K'] [AddCommGroup L'] [Module A L'] [AddCommGroup X'] [Module A X'] [AddCommGroup W]
  {i : K →ₗ[Λ] L} {π : L →ₗ[Λ] X} {i' : K' →ₗ[A] L'} {π' : L' →ₗ[A] X'} {f : X →ₛₗ[φ] X'} {k : K →ₛₗ[φ] K'} {l : L →ₛₗ[φ] L'}

variable (i π) in
structure IsShortExactModules : Prop where
  inj : Injective i
  surj : Surjective π
  ex : ∀ y, π y = 0 ↔ ∃ x, i x = y

theorem IsShortExactModules.zero (s : IsShortExactModules i π) (x) : π (i x) = 0 := (s.ex _).2 ⟨x, rfl⟩
theorem IsShortExactModules.ker (h : Surjective π) : IsShortExactModules π.ker.subtype π := ⟨Subtype.val_injective, h, by simp⟩

theorem exists_desc [Module A' W] {ψ : A →+* A'} {χ : Λ →+* A'} (c : ∀ a, ψ (φ a) = χ a) (s : Surjective φ) (h : Surjective f) (g : X →ₛₗ[χ] W)
    (z : ∀ x, f x = 0 → g x = 0) : ∃ g' : X' →ₛₗ[ψ] W, ∀ x, g' (f x) = g x := by
  obtain ⟨G, e⟩ : ∃ G : X' → W, ∀ x, G (f x) = g x :=
    ⟨fun y => g (surjInv h y), fun x => by rw [← sub_eq_zero, ← map_sub]; exact z _ (by simp [surjInv_eq])⟩
  exact ⟨⟨⟨G, h.forall₂.2 fun x y => by rw [← map_add, e, e, e, map_add]⟩,
    s.forall.2 fun a => h.forall.2 fun x => by simp only [← f.map_smulₛₗ, e, c, g.map_smulₛₗ]⟩, e⟩

theorem IsShortExactModules.desc (s : IsShortExactModules i π) (g : L →ₛₗ[φ] X') (z : ∀ x, g (i x) = 0) : ∃ g' : X →ₛₗ[φ] X', ∀ x, g' (π x) = g x :=
  exists_desc (φ := .id Λ) (fun _ => rfl) surjective_id s.surj g fun y h => by obtain ⟨x, rfl⟩ := (s.ex y).1 h; exact z x

theorem IsShortExactModules.lift (s : IsShortExactModules i' π') (g : X →ₛₗ[φ] L') (z : ∀ x, π' (g x) = 0) : ∃ g' : X →ₛₗ[φ] K', ∀ x, i' (g' x) = g x := by
  choose G e using fun x => (s.ex _).1 (z x)
  exact ⟨⟨⟨G, fun _ _ => s.inj (by simp [e])⟩, fun _ _ => s.inj (by simp [e])⟩, e⟩

theorem proj_lift [Module.Projective Λ X] (h : Surjective π') (g : X →ₛₗ[φ] X') : ∃ g' : X →ₛₗ[φ] L', ∀ x, π' (g' x) = g x := by
  let _ := Module.compHom L' φ
  let _ := Module.compHom X' φ
  obtain ⟨G, e⟩ := Module.projective_lifting_property (⟨π'.toAddHom, fun a => π'.map_smul (φ a)⟩ : L' →ₗ[Λ] X') ⟨g.toAddHom, g.map_smulₛₗ⟩ h
  exact ⟨⟨G.toAddHom, G.map_smul⟩, LinearMap.congr_fun e⟩

variable (f) in
structure IsBase : Prop where
  lift : ∀ {W : Type} [AddCommGroup W] [Module A W] (g : X →ₛₗ[φ] W), ∃ g' : X' →ₗ[A] W, ∀ x, g' (f x) = g x
  span : ∀ S : Submodule A X', (∀ x, f x ∈ S) → ∀ y, y ∈ S

theorem IsBase.ext (b : IsBase f) [Module A' W] {ψ : A →+* A'} (g g' : X' →ₛₗ[ψ] W) (h : ∀ x, g (f x) = g' (f x)) (y) : g y = g' y :=
  b.span (g.eqLocus g') h y

theorem IsBase.semi (b : IsBase f) [Module A' W] {ψ : A →+* A'} (g : X →ₛₗ[ψ.comp φ] W) : ∃ g' : X' →ₛₗ[ψ] W, ∀ x, g' (f x) = g x := by
  let _ := Module.compHom W ψ
  obtain ⟨G, e⟩ := b.lift (W := W) ⟨g.toAddHom, g.map_smulₛₗ⟩
  exact ⟨⟨G.toAddHom, G.map_smul⟩, e⟩

variable (Λ A X) in
def one [Algebra Λ A] : X →ₛₗ[algebraMap Λ A] A ⊗[Λ] X := ⟨⟨(1 ⊗ₜ ·), TensorProduct.tmul_add _⟩, by simp⟩

variable (Λ A X) in
theorem isBase_one [Algebra Λ A] : IsBase (one Λ A X) := ⟨fun {W} _ _ g => by
  let _ := Module.compHom W (algebraMap Λ A)
  have : IsScalarTower Λ A W := .of_algebraMap_smul fun _ _ => rfl
  exact ⟨LinearMap.liftBaseChange A (⟨g.toAddHom, g.map_smulₛₗ⟩ : X →ₗ[Λ] W), fun v => one_smul A (g v)⟩,
  fun S h y => (TensorProduct.isBaseChange Λ X A).inductionOn y h (fun a _ => S.smul_mem a) fun _ _ => S.add_mem⟩

variable (X φ) in
theorem exists_base : ∃ (Y : ModuleCat.{0} A) (f : X →ₛₗ[φ] Y), IsBase f := letI := φ.toAlgebra; ⟨.of A (A ⊗[Λ] X), _, isBase_one Λ A X⟩

theorem IsBase.projective (b : IsBase f) [Module.Projective Λ X] : Module.Projective A X' := by
  obtain ⟨g, e⟩ := proj_lift (Finsupp.linearCombination_id_surjective A X') f
  obtain ⟨G, h⟩ := b.lift g
  exact .of_split G (Finsupp.linearCombination A id) (LinearMap.ext (b.ext _ _ (by simp [h, e])))

variable (Λ X) in
theorem exists_injective : ∃ (N : ModuleCat.{0} Λ) (j : X →ₗ[Λ] N), Module.Injective Λ N ∧ Injective j :=
  ⟨_, (CategoryTheory.Injective.ι (ModuleCat.of Λ X)).hom,
    Module.injective_module_of_injective_object (inj := CategoryTheory.Injective.injective_under _) _ _, (ModuleCat.mono_iff_injective _).1 inferInstance⟩

variable (φ i) in
def Pure : Prop := ∀ N : ModuleCat.{0} A, Module.Injective A N → ∀ g : K →ₛₗ[φ] N, ∃ g' : L →ₛₗ[φ] N, ∀ x, g' (i x) = g x

theorem Pure.of_inj [Algebra Λ A] (inj : Injective (i.baseChange A)) : Pure (algebraMap Λ A) i := fun N hN g => by
  obtain ⟨G, e⟩ := (isBase_one Λ A K).lift g
  obtain ⟨H, k⟩ := hN.out _ inj G
  exact ⟨H.comp (one Λ A L), fun x => (k (one Λ A K x)).trans (e x)⟩

theorem Pure.of_flat (h : φ.Flat) (inj : Injective i) : Pure φ i := by
  algebraize [φ]
  exact .of_inj (Module.Flat.lTensor_preserves_injective_linearMap i inj)

theorem IsShortExactModules.base (s : IsShortExactModules i π) (h : Pure φ i) (bk : IsBase k) (bl : IsBase l) (bf : IsBase f) :
    ∃ (i' : K' →ₗ[A] L') (π' : L' →ₗ[A] X'), IsShortExactModules i' π' ∧ (∀ x, i' (k x) = l (i x)) ∧ ∀ x, π' (l x) = f (π x) := by
  obtain ⟨i', a⟩ := bk.lift (l.comp i)
  obtain ⟨π', b⟩ := bl.lift (f.comp π)
  refine ⟨i', π', ⟨fun x y e => ?_, bf.span π'.range (s.surj.forall.2 fun x => ⟨_, b x⟩), fun y => ⟨fun z => ?_, ?_⟩⟩, a, b⟩
  · obtain ⟨N, j, hN, inj⟩ := exists_injective A K'
    obtain ⟨g, c⟩ := h N hN (j.comp k)
    obtain ⟨G, d⟩ := bl.lift g
    exact inj (by simp [bk.ext j (G ∘ₗ i') (by simp [a, c, d]), e])
  · obtain ⟨g, c⟩ := s.desc (φ := φ) (i'.range.mkQ.comp l) fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨_, a x⟩
    obtain ⟨G, d⟩ := bf.lift g
    simpa [z] using bl.ext i'.range.mkQ (G ∘ₗ π') (by simp [b, c, d]) y
  · rintro ⟨x, rfl⟩; exact bk.ext (π' ∘ₗ i') 0 (by simp [a, b, s.zero]) x

open CategoryTheory.Abelian

def Van (φ : Λ →+* A) (X : Type) [AddCommGroup X] [Module Λ X] (n : ℕ) : Prop :=
  ∀ N : ModuleCat.{0} A, Module.Injective A N → ∀ e : Ext.{0} (ModuleCat.of Λ X) ((ModuleCat.restrictScalars φ).obj N) (n + 1), e = 0

def Indep (φ : Λ →+* A) (X : Type) [AddCommGroup X] [Module Λ X] : Prop := ∀ n, Van φ X n

theorem Indep.projective [Module.Projective Λ X] : Indep φ X := fun _ _ _ e => e.eq_zero_of_projective

theorem Indep.retract (h : Indep φ L) (a : X →ₗ[Λ] L) (b : L →ₗ[Λ] X) (r : ∀ x, b (a x) = x) : Indep φ X := fun n N hN e => by
  have : CategoryTheory.CategoryStruct.comp (ModuleCat.ofHom a) (ModuleCat.ofHom b) = CategoryTheory.CategoryStruct.id _ := by ext x; exact r x
  rw [← e.mk₀_id_comp, ← this, ← Ext.mk₀_comp_mk₀_assoc, h n N hN (Ext.comp _ e _), Ext.comp_zero]

namespace IsShortExactModules
variable (s : IsShortExactModules i π)
include s

theorem cat : (CategoryTheory.ShortComplex.moduleCatMk i π (LinearMap.ext s.zero)).ShortExact :=
  .mk' ((CategoryTheory.ShortComplex.moduleCat_exact_iff _).2 fun y => (s.ex y).1) ((ModuleCat.mono_iff_injective _).2 s.inj)
    ((ModuleCat.epi_iff_surjective _).2 s.surj)

theorem van_succ (h : Indep φ L) : Van φ X (n + 1) ↔ Van φ K n := by
  constructor <;> intro v N hN e
  · obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₁ s.cat _ e (add_comm _ _) (v N hN _)
    rw [h n N hN x]; exact Ext.comp_zero ..
  · obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃ s.cat _ e (h _ N hN _) (add_comm _ _)
    rw [v N hN x]; exact Ext.comp_zero ..

theorem van_zero (h : Indep φ L) : Van φ X 0 ↔ Pure φ i := by
  constructor <;> intro v N hN e
  · obtain ⟨x, k⟩ := Ext.contravariant_sequence_exact₁.{0} s.cat ((ModuleCat.restrictScalars φ).obj N)
      (.mk₀ (ModuleCat.semilinearMapAddEquiv φ (.of Λ K) N e)) (add_comm _ _) (v N hN _)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀] at k
    exact ⟨(ModuleCat.semilinearMapAddEquiv φ (.of Λ L) N).symm g, fun x => congrArg (·.hom x) ((Ext.mk₀_bijective _ _).1 k)⟩
  · obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃ s.cat _ e (h _ N hN _) (add_comm _ _)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    obtain ⟨G, k⟩ := v N hN ((ModuleCat.semilinearMapAddEquiv φ (.of Λ K) N).symm g)
    obtain rfl : CategoryTheory.CategoryStruct.comp (ModuleCat.ofHom i) (ModuleCat.semilinearMapAddEquiv φ (.of Λ L) N G) = g := by ext x; exact k x
    rw [← Ext.mk₀_comp_mk₀]; exact s.cat.extClass_comp_assoc _

theorem left (h : Indep φ L) (k : Indep φ X) : Indep φ K := fun _ => (s.van_succ h).1 (k _)

theorem middle (h : Indep φ K) (k : Indep φ X) : Indep φ L := fun n N hN e => by
  obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₂ s.cat _ e (h n N hN _)
  rw [k n N hN x]; exact Ext.comp_zero ..

end IsShortExactModules

theorem Indep.prod (h : Indep φ K) (k : Indep φ X) : Indep φ (K × X) :=
  IsShortExactModules.middle ⟨LinearMap.inl_injective, LinearMap.snd_surjective, by simp [eq_comm]⟩ h k

variable (Λ X) in
abbrev syz : Submodule Λ (X →₀ Λ) := (Finsupp.linearCombination Λ (id : X → X)).ker

variable (Λ X) in
theorem isShortExactModules_syzygy : IsShortExactModules (syz Λ X).subtype (Finsupp.linearCombination Λ id) := .ker (Finsupp.linearCombination_id_surjective Λ X)

theorem Indep.coind (Q : ∀ (X : Type) [AddCommGroup X] [Module Λ X], Prop)
    (step : ∀ (X K : Type) [AddCommGroup X] [Module Λ X] [AddCommGroup K] [Module Λ K] (i : K →ₗ[Λ] X →₀ Λ),
      IsShortExactModules i (Finsupp.linearCombination Λ id) → Q X → Pure φ i ∧ Q K) (h : Q X) : Indep φ X := fun n => by
  induction n generalizing X with
  | zero => exact ((isShortExactModules_syzygy Λ X).van_zero .projective).2 (step _ _ _ (isShortExactModules_syzygy Λ X) h).1
  | succ n ih => exact ((isShortExactModules_syzygy Λ X).van_succ .projective).2 (ih (step _ _ _ (isShortExactModules_syzygy Λ X) h).2)

theorem Indep.of_flat (h : φ.Flat) : Indep φ X := .coind (fun _ _ _ => True) (fun _ _ _ _ _ _ _ s t => ⟨.of_flat h s.inj, t⟩) trivial

theorem pure_iff (bk : IsBase k) (bl : IsBase l) (e : ∀ x, i' (k x) = l (i x)) (ψ : A →+* A') : Pure (ψ.comp φ) i ↔ Pure ψ i' := by
  have : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩
  refine forall₂_congr fun N _ => ⟨fun h g => ?_, fun h g => ?_⟩
  · obtain ⟨G, a⟩ := h (g.comp k)
    obtain ⟨H, b⟩ := bl.semi G
    exact ⟨H, bk.ext (H.comp i') g (by simp [e, a, b])⟩
  · obtain ⟨G, a⟩ := bk.semi g
    obtain ⟨H, b⟩ := h G
    exact ⟨H.comp l, by simp [← e, a, b]⟩

theorem Indep.comp (h : Indep φ X) (b : IsBase f) (ψ : A →+* A') : Indep (ψ.comp φ) X ↔ Indep ψ X' := forall_congr' fun n => by
  induction n using Nat.strong_induction_on generalizing X X' with | _ n ih =>
  have s := isShortExactModules_syzygy Λ X
  obtain ⟨K', k, bk⟩ := exists_base (syz Λ X) φ
  obtain ⟨L', l, bl⟩ := exists_base (X →₀ Λ) φ
  obtain ⟨i', π', s', e, -⟩ := s.base ((s.van_zero .projective).1 (h 0)) bk bl b
  have := bl.projective
  cases n with
  | zero => rw [s.van_zero .projective, s'.van_zero .projective, pure_iff bk bl e]
  | succ n => rw [s.van_succ .projective, s'.van_succ .projective]; exact ih n n.lt_succ_self (s.left .projective h) bk

theorem isLocalization_of [Algebra Λ A] (s : Surjective (algebraMap Λ A)) (h : ∀ a, algebraMap Λ A a = 0 → ∃ e, algebraMap Λ A e = 1 ∧ e * a = 0) :
    IsLocalization (MonoidHom.mker (algebraMap Λ A)) A :=
  (isLocalization_iff _ _).2 ⟨fun y => by simp [MonoidHom.mem_mker.1 y.2], s.forall.2 fun a => ⟨(a, 1), by simp⟩, fun {x y} e => by
    obtain ⟨c, a, b⟩ := h (x - y) (by simp [e])
    exact ⟨⟨c, a⟩, by linear_combination b⟩⟩

theorem flat_of_idem (s : Surjective φ) (h : ∀ a, φ a = 0 → ∃ e, φ e = 1 ∧ e * a = 0) : φ.Flat :=
  letI := φ.toAlgebra
  have := isLocalization_of s h
  IsLocalization.flat A (MonoidHom.mker (algebraMap Λ A))

section
variable (p : ℕ) {B : Type} [CommMonoid B] [Algebra (ZMod p) A]

abbrev ZModMonoidAlgebra (B : Type) : Type := MonoidAlgebra (ZMod p) B

def el : B →* ZModMonoidAlgebra p B := MonoidAlgebra.of _ _

def al (γ : B →* A) : ZModMonoidAlgebra p B →+* A := (MonoidAlgebra.lift (ZMod p) A B γ).toRingHom

@[simp] theorem al_el_eq_apply (γ : B →* A) (b) : al p γ (el p b) = γ b := by simp [al, el]

variable {p} [NeZero p]

@[elab_as_elim] theorem el_additive_induction {Q : ZModMonoidAlgebra p B → Prop} (zero : Q 0) (add : ∀ x y, Q x → Q y → Q (x + y)) (of : ∀ b, Q (el p b)) (a) : Q a := by
  refine MonoidAlgebra.induction_on a of add fun r x h => ?_
  rw [← r.natCast_zmod_val, Nat.cast_smul_eq_nsmul]
  induction r.val with
  | zero => simpa
  | succ n ih => rw [succ_nsmul]; exact add _ _ ih h

theorem ringHom_ext_basisElement {φ ψ : ZModMonoidAlgebra p B →+* A'} (h : ∀ b, φ (el p b) = ψ (el p b)) : φ = ψ := RingHom.ext (el_additive_induction (by simp) (by simp +contextual) h)

def semi [Module (ZModMonoidAlgebra p B) X] [Module A' W] (φ : ZModMonoidAlgebra p B →+* A') (g : X →+ W) (h : ∀ (b : B) x, g (el p b • x) = φ (el p b) • g x) : X →ₛₗ[φ] W :=
  ⟨g.toAddHom, el_additive_induction (by simp) (by simp +contextual [add_smul]) h⟩

@[simp] theorem semi_apply [Module (ZModMonoidAlgebra p B) X] [Module A' W] (φ : ZModMonoidAlgebra p B →+* A') (g : X →+ W) (h x) : semi φ g h x = g x := rfl
end

end ArtinAllFields.SphereSpectrum.Pat.Der
