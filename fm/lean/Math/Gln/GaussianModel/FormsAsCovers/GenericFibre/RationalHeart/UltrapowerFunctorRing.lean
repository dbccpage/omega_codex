import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.TowerDiagonal
import Mathlib.Algebra.DirectSum.Module

noncomputable section
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Filter DirectSum
open RamanujanBound.Enlarge (Maps 𝒰)
open scoped Classical

variable (K : Type) [Field K] {B : Type*} [Category.{0} B] [Abelian B] [Linear K B] {ι : Type} (P : ι → B) {X Y Z : ℕ → B} {a b c d : ℕ → ι}

abbrev Seq (a : ℕ → ι) (Z : ℕ → B) := ∀ i, P (a i) ⟶ Z i

def vanishing (a : ℕ → ι) (Z : ℕ → B) : Submodule K (Seq P a Z) where
  carrier := {v | ∀ᶠ i in 𝒰, v i = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' p q := (p.and q).mono fun _ h => by simp [h]
  smul_mem' _ _ p := p.mono fun _ h => by simp [h]

def V (Z : ℕ → B) := ⨁ a, Seq P a Z ⧸ vanishing K P a Z
instance : AddCommGroup (V K P Z) := inferInstanceAs (AddCommGroup (⨁ a, Seq P a Z ⧸ vanishing K P a Z))
instance : Module K (V K P Z) := inferInstanceAs (Module K (⨁ a, Seq P a Z ⧸ vanishing K P a Z))

variable {P} {M : Type} [AddCommGroup M]

def el (a : ℕ → ι) : Seq P a Z →ₗ[K] V K P Z := lof K _ (fun a => Seq P a Z ⧸ vanishing K P a Z) a ∘ₗ Submodule.mkQ _

theorem element_eq_zero_iff {v : Seq P a Z} : el K a v = 0 ↔ ∀ᶠ i in 𝒰, v i = 0 :=
  (DFinsupp.single_eq_zero (β := fun a => Seq P a Z ⧸ vanishing K P a Z)).trans (Submodule.Quotient.mk_eq_zero _)

@[elab_as_elim] theorem V.induction {p : V K P Z → Prop} (el : ∀ a v, p (el K a v)) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (x) : p x :=
  DirectSum.induction_on (β := fun a => Seq P a Z ⧸ vanishing K P a Z) x zero (fun a => Quotient.ind (el a)) add

variable {K} in
@[ext] theorem V.ext [Module K M] {f g : V K P Z →ₗ[K] M} (h : ∀ a v, f (el K a v) = g (el K a v)) : f = g :=
  LinearMap.ext (V.induction K h (by simp) (by simp +contextual))

def desc [Module K M] (φ : ∀ a, Seq P a Z →ₗ[K] M) (h : ∀ a v, (∀ᶠ i in 𝒰, v i = 0) → φ a v = 0) : V K P Z →ₗ[K] M :=
  toModule K _ M fun a => (vanishing K P a Z).liftQ (φ a) (h a)

@[simp] theorem desc_element [Module K M] (φ : ∀ a, Seq P a Z →ₗ[K] M) (h v) : desc K φ h (el K a v) = φ a v :=
  toModule_lof K (M := fun a => Seq P a Z ⧸ vanishing K P a Z) ..

def pre (f : Maps P a b) (c : ℕ → ι) : Seq P c Z →ₗ[K] V K P Z :=
  Pi.single (M := fun c => Seq P c Z →ₗ[K] V K P Z) b (el K a ∘ₗ .piMap fun i => Linear.leftComp K (Z i) (f i)) c

variable (P)

def freeAct (Z : ℕ → B) : FreeAlgebra K (Σ a b, Maps P a b) →ₐ[K] Module.End K (V K P Z) := FreeAlgebra.lift K fun f =>
  desc K (pre K f.2.2) fun c v h => by
    rcases eq_or_ne c f.2.1 with rfl | n
    · rw [pre, Pi.single_eq_same]; exact (element_eq_zero_iff K).2 (h.mono fun _ e => by simp [e])
    · simp [pre, n]

def Alg := RingQuot fun x y => ∀ Z, freeAct K P Z x = freeAct K P Z y
instance : Ring (Alg K P) := inferInstanceAs (Ring (RingQuot _))
instance : Algebra K (Alg K P) := inferInstanceAs (Algebra K (RingQuot _))

def Alg.mk : FreeAlgebra K (Σ a b, Maps P a b) →ₐ[K] Alg K P := RingQuot.mkAlgHom K _
def act (Z : ℕ → B) : Alg K P →ₐ[K] Module.End K (V K P Z) := RingQuot.liftAlgHom K ⟨freeAct K P Z, fun _ _ h => h Z⟩
instance : Module (Alg K P) (V K P Z) := .compHom _ (act K P Z).toRingHom
instance : IsScalarTower K (Alg K P) (V K P Z) := .of_algebraMap_smul fun k v => congr($((act K P Z).commutes k) v)

variable {P}

theorem mk_smul (r) (v : V K P Z) : Alg.mk K P r • v = freeAct K P Z r v := congr($(RingQuot.liftAlgHom_mkAlgHom_apply K (freeAct K P Z) _ r) v)

theorem Alg.ext {r s : Alg K P} (h : ∀ Z a (v : Seq P a Z), r • el K a v = s • el K a v) : r = s := by
  obtain ⟨r, rfl⟩ : ∃ x, Alg.mk K P x = r := RingQuot.mkAlgHom_surjective K _ r
  obtain ⟨s, rfl⟩ : ∃ x, Alg.mk K P x = s := RingQuot.mkAlgHom_surjective K _ s
  exact RingQuot.mkAlgHom_rel K fun Z => V.ext fun a v => by simpa only [mk_smul] using h Z a v

def ρ (f : Maps P a b) : Alg K P := Alg.mk K P (FreeAlgebra.ι K ⟨a, b, f⟩)

@[simp] theorem ρ_smul (f : Maps P a b) (v : Seq P b Z) : ρ K f • el K b v = el K a fun i => f i ≫ v i := by
  rw [ρ, mk_smul, freeAct, FreeAlgebra.lift_ι_apply, desc_element, pre, Pi.single_eq_same]; rfl

@[simp] theorem ρ_smul_of_ne (f : Maps P a b) (n : c ≠ b) (v : Seq P c Z) : ρ K f • el K c v = 0 := by
  rw [ρ, mk_smul, freeAct, FreeAlgebra.lift_ι_apply, desc_element, pre, Pi.single_eq_of_ne n]; rfl

theorem ρ_mul (f : Maps P a b) (g : Maps P b c) : ρ K f * ρ K g = ρ K fun i => f i ≫ g i :=
  Alg.ext K fun _ d _ => by rcases eq_or_ne d c with rfl | n <;> simp [mul_smul, *]

theorem ρ_mul_of_ne (f : Maps P a b) (n : c ≠ b) (g : Maps P c d) : ρ K f * ρ K g = 0 :=
  Alg.ext K fun _ e _ => by rcases eq_or_ne e d with rfl | n <;> simp [mul_smul, *]

variable (P a b) in
def ρₗ : Maps P a b →ₗ[K] Alg K P where
  toFun := ρ K
  map_add' f g := Alg.ext K fun _ c _ => by rcases eq_or_ne c b with rfl | n <;> simp [add_smul, ← map_add, Pi.add_def, *]
  map_smul' k f := Alg.ext K fun _ c v => by
    rw [smul_assoc]
    rcases eq_or_ne c b with rfl | n
    · rw [ρ_smul, ρ_smul, ← map_smul]; simp [Pi.smul_def]
    · simp [n]

theorem ρ_zero : ρ K (fun _ => 0 : Maps P a b) = 0 := (ρₗ K P a b).map_zero
theorem ρ_add (f g : Maps P a b) : ρ K (fun i => f i + g i) = ρ K f + ρ K g := (ρₗ K P a b).map_add f g

theorem ρ_congr {f g : Maps P a b} (h : ∀ᶠ i in 𝒰, f i = g i) : ρ K f = ρ K g := Alg.ext K fun _ c _ => by
  rcases eq_or_ne c b with rfl | n
  · rw [ρ_smul, ρ_smul, ← sub_eq_zero, ← map_sub]; exact (element_eq_zero_iff K).2 (h.mono fun _ e => by simp [e])
  · simp [n]

theorem exists_element_eq_smul (b : ℕ → ι) (x : V K P Z) : ∃ v, el K b v = (ρ K fun i => 𝟙 (P (b i))) • x := by
  induction x using V.induction with
  | el a v => rcases eq_or_ne a b with rfl | n; exacts [⟨v, by simp⟩, ⟨0, by simp [n]⟩]
  | zero => exact ⟨0, by simp⟩
  | add _ _ p q => obtain ⟨u, p⟩ := p; obtain ⟨v, q⟩ := q; exact ⟨u + v, by simp [p, q]⟩

variable {K} in
@[simps] def toLinear [Module K M] [Module (Alg K P) M] [IsScalarTower K (Alg K P) M] (φ : V K P Z →ₗ[K] M)
    (h : ∀ a b c (f : Maps P a b) v, φ (ρ K f • el K c v) = ρ K f • φ (el K c v)) : V K P Z →ₗ[Alg K P] M where
  toFun := φ
  map_add' := φ.map_add
  map_smul' r v := by
    obtain ⟨r, rfl⟩ : ∃ x, Alg.mk K P x = r := RingQuot.mkAlgHom_surjective K _ r
    induction r using FreeAlgebra.induction generalizing v with
    | grade0 => simp
    | grade1 f => exact V.induction K (fun c => h _ _ c f.2.2) (by simp) (by simp +contextual) v
    | mul _ _ a b => simp_all [mul_smul]
    | add _ _ a b => simp_all [add_smul]

def post (g : ∀ i, X i ⟶ Y i) : V K P X →ₗ[Alg K P] V K P Y :=
  toLinear (desc K (fun a => el K a ∘ₗ .piMap fun i => Linear.rightComp K _ (g i)) fun _ _ h => (element_eq_zero_iff K).2 (h.mono fun _ e => by simp [e]))
    fun _ b c _ _ => by rcases eq_or_ne c b with rfl | n <;> simp [*]; exact congrArg _ (funext fun _ => Category.assoc ..)

@[simp] theorem post_element (g : ∀ i, X i ⟶ Y i) (v : Seq P a X) : post K g (el K a v) = el K a fun i => v i ≫ g i := by
  rw [post, toLinear_apply, desc_element]; rfl

variable {K} in
theorem V.hom_ext {N : ModuleCat.{0} (Alg K P)} {f g : .of _ (V K P Z) ⟶ N} (h : ∀ a v, f.hom (el K a v) = g.hom (el K a v)) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext (V.induction K h (by simp) (by simp +contextual)))

end FormsAsCovers.GenericFibreTheory.Rational
