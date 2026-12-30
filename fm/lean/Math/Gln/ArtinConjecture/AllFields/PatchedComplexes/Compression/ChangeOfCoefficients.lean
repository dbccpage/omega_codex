import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory
variable {A R : Type} [CommRing A] [CommRing R] {φ : A →+* R} (C : ArtinAllFields.OperatorCalculus.Coeff φ) {E X Y T : Cx A} {𝔟 : Ideal A} {𝔠 : Ideal R}
  {n i j l : ℤ} {r : ℕ}

def coefficientEntry : (X.X i →ₗ[A] Y.X j) →ₛₗ[φ] (C.cx.obj X).X i →ₗ[R] (C.cx.obj Y).X j where
  toFun f := (C.F.map (ModuleCat.ofHom f)).hom
  map_add' f g := congrArg ModuleCat.Hom.hom (C.F.map_add (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g))
  map_smul' a f := congrArg ModuleCat.Hom.hom (C.smul a (ModuleCat.ofHom f))

theorem cent_map_comp (g : Y.X j →ₗ[A] T.X l) (f : X.X i →ₗ[A] Y.X j) : coefficientEntry C (g ∘ₗ f) = coefficientEntry C g ∘ₗ coefficientEntry C f :=
  congrArg ModuleCat.Hom.hom (C.F.map_comp (ModuleCat.ofHom f) (ModuleCat.ofHom g))

theorem cent_dif_eq_dif : coefficientEntry C (dif X i j) = dif _ i j := rfl

theorem cent_mem_smul_top (le : 𝔟.map φ ≤ 𝔠) {f : X.X i →ₗ[A] Y.X j} (h : f ∈ 𝔟 • (⊤ : Submodule A (X.X i →ₗ[A] Y.X j))) :
    coefficientEntry C f ∈ 𝔠 • (⊤ : Submodule R ((C.cx.obj X).X i →ₗ[R] (C.cx.obj Y).X j)) := by
  refine Submodule.smul_induction_on h (fun a ha f _ => ?_) fun f g a b => ?_
  · rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem_smul (le (Ideal.mem_map_of_mem _ ha)) trivial
  · rw [map_add]; exact add_mem a b

def coefficientGradedMap : Mat X Y →+ Mat (C.cx.obj X) (C.cx.obj Y) := .mk' (fun f i j => coefficientEntry C (f i j)) fun _ _ => funext₂ fun _ _ => map_add _ _ _

theorem cmat_apply₂ (f : Mat X Y) : coefficientGradedMap C f i j = coefficientEntry C (f i j) := rfl
theorem cmat_map_smul (a : A) (f : Mat X Y) : coefficientGradedMap C (a • f) = φ a • coefficientGradedMap C f := funext₂ fun i j => (coefficientEntry C).map_smulₛₗ a (f i j)
theorem cmat_map_comp (g : Mat Y T) (f : Mat X Y) : coefficientGradedMap C (g ∘[n] f) = coefficientGradedMap C g ∘[n] coefficientGradedMap C f := funext₂ fun _ _ => cent_map_comp _ _ _

theorem cmat_mat_eq_mat_map (f : X ⟶ Y) : coefficientGradedMap C (mat f) = mat (C.cx.map f) := funext₂ fun i j => by
  obtain rfl | h := eq_or_ne i j
  · rw [cmat_apply₂, mat_same, mat_same]; rfl
  · rw [cmat_apply₂, mat_ne _ h, mat_ne _ h, map_zero]

theorem cmat_word_eq_word_cmat (κ : Cap r → Mat X X) (η) : coefficientGradedMap C (word κ η) = word (fun c => coefficientGradedMap C (κ c)) η := by
  induction η <;> simp only [word, cmat_map_comp, cmat_mat_eq_mat_map, CategoryTheory.Functor.map_id, *]

theorem cmat_degreewise_sum {α : Type} (s : ℤ → Finset α) (f : α → Mat X Y) :
    coefficientGradedMap C (fun i => ∑ a ∈ s i, f a i) = fun i => ∑ a ∈ s i, coefficientGradedMap C (f a) i :=
  funext₂ fun i j => by simp only [cmat_apply₂, Finset.sum_apply, map_sum]

theorem cx_smul (a : A) (f : X ⟶ Y) : C.cx.map (a • f) = φ a • C.cx.map f := HomologicalComplex.hom_ext _ _ fun i => C.smul a (f.f i)

theorem IsChainMapMod.coeff {f : Mat X Y} (h : IsChainMapMod 𝔟 n f) (le : 𝔟.map φ ≤ 𝔠) : IsChainMapMod 𝔠 n (coefficientGradedMap C f) := fun i j e => by
  have : coefficientGradedMap C (comm n f) = comm n (coefficientGradedMap C f) := by simp only [comm, Units.smul_def, map_sub, map_zsmul, cmat_map_comp]; rfl
  rw [← this]
  exact cent_mem_smul_top C le (h i j e)

theorem Null.coeff {f : Mat X Y} (h : Null 𝔟 n f) (le : 𝔟.map φ ≤ 𝔠) : Null 𝔠 n (coefficientGradedMap C f) := fun i j e => by
  obtain ⟨a, b, h⟩ := h i j e
  exact ⟨coefficientEntry C a, coefficientEntry C b, by simpa only [map_sub, cent_map_comp, cent_dif_eq_dif, cmat_apply₂] using cent_mem_smul_top C le h⟩

scoped macro "by_cmat " t:term : tactic => `(tactic| (
  have k := $t
  simp only [map_sub, map_sum, map_zsmul, cmat_map_smul, cmat_degreewise_sum, cmat_map_comp, cmat_mat_eq_mat_map, cmat_word_eq_word_cmat, CategoryTheory.Functor.map_id,
    Functor.map_comp, cx_smul] at k
  exact k))

theorem Inter.coeff {f : Mat X Y} {a b} (h : Inter 𝔟 n f a b) (le : 𝔟.map φ ≤ 𝔠) : Inter 𝔠 n (coefficientGradedMap C f) (C.cx.map a) (C.cx.map b) := by
  by_cmat Null.coeff C h le

theorem IsSplit.coeff {f : X ⟶ Y} {g : Y ⟶ T} (h : IsSplit f g) : IsSplit (C.cx.map f) (C.cx.map g) := by
  refine ⟨by rw [← Functor.map_comp, h.1, Functor.map_zero], fun i => ?_⟩
  obtain ⟨r, s, a, b, c⟩ := h.2 i
  apply_fun C.F.map at a b c
  simp only [Functor.map_comp, Functor.map_add, CategoryTheory.Functor.map_id] at a b c
  exact ⟨C.F.map r, C.F.map s, a, b, c⟩

variable (φ) in
theorem map_parameterIdeal_eq_comp (u : Fin (r + 1) → A) : (ParameterIdeal u).map φ = ParameterIdeal (φ ∘ u) := by rw [Ideal.map_span, ← Set.range_comp]

variable (φ) in
theorem map_span_prime_sup_parameterIdeal (p : ℕ) (u : Fin (r + 1) → A) : (spanPSupIU p u).map φ = spanPSupIU p (φ ∘ u) := by
  rw [Ideal.map_sup, map_parameterIdeal_eq_comp, Ideal.map_span, Set.image_singleton, map_natCast]

namespace Frame
variable (Φ : Frame r E X) (p : ℕ) (u : Fin (r + 1) → A) (g : ℤ)

structure PreLaws (Z : Bool → (E ⟶ E)) (dZ : Fin (r + 1) → (E ⟶ E)) : Prop where
  augmentation_compatibility : ∀ s, IsChainMapMod (ParameterIdeal u) g (Φ.aug s)
  Theta_isChainMap : IsChainMapMod (ParameterIdeal u) g Φ.Θ
  iZero_isChainMap : IsChainMapMod (spanPSupIU p u) (-g - r) Φ.i₀
  capB_isChainMap : ∀ s c, IsChainMapMod (spanPSupIU p u) (capDeg c) (Φ.capB s c)
  capW_isChainMap : ∀ c, IsChainMapMod (spanPSupIU p u) (capDeg c) (Φ.capW c)
  capX_isChainMap : ∀ c, IsChainMapMod (spanPSupIU p u) (capDeg c) (Φ.capX c)
  cap_incl : ∀ c, Null (spanPSupIU p u) (capDeg c) (Φ.capW c ∘[0] mat (Φ.incl false) - mat (Φ.incl false) ∘[capDeg c] Φ.capB false c)
  cap_proj : ∀ c, Null (spanPSupIU p u) (capDeg c) (Φ.capX c ∘[0] mat Φ.proj - mat Φ.proj ∘[capDeg c] Φ.capW c)
  units : ∀ a, Null ⊥ 0 (u a • mat (𝟙 (Φ.B true)))
  point : ∃ pt : Mat E (Φ.B true), IsChainMapMod (ParameterIdeal u) (-g) pt ∧ Null (ParameterIdeal u) 0 (Φ.aug true ∘[-g] pt - mat (𝟙 E))
  Θ_incl : ∀ s, Null (ParameterIdeal u) g (Φ.Θ ∘[0] mat (Φ.incl s) - mat (Z s) ∘[g] Φ.aug s)
  i₀_Z : Null (spanPSupIU p u) (-g - r) (Φ.i₀ ∘[0] mat (Z false))
  mirror : ∀ η, deg η = r → ∃ m : Mat E Φ.W, IsChainMapMod (spanPSupIU p u) (-g) m ∧
    Null (spanPSupIU p u) (-g) (mat Φ.proj ∘[-g] m - word Φ.capX η ∘[-g - r] Φ.i₀) ∧
    Null (spanPSupIU p u) (-g - r) (Φ.i₀ ∘[0] (Φ.Θ ∘[-g] m - ∑ a, alt (some a :: η) • mat (dZ a)))

def coeff : Frame r (C.cx.obj E) (C.cx.obj X) where
  W := C.cx.obj Φ.W
  B s := C.cx.obj (Φ.B s)
  incl s := C.cx.map (Φ.incl s)
  proj := C.cx.map Φ.proj
  aug s := coefficientGradedMap C (Φ.aug s)
  Θ := coefficientGradedMap C Φ.Θ
  i₀ := coefficientGradedMap C Φ.i₀
  capB s c := coefficientGradedMap C (Φ.capB s c)
  capW c := coefficientGradedMap C (Φ.capW c)
  capX c := coefficientGradedMap C (Φ.capX c)

variable {Φ p u g} {Z : Bool → (E ⟶ E)} {dZ : Fin (r + 1) → (E ⟶ E)} {f : Φ.FrameOperator}

theorem Laws.pre (h : Φ.Laws p u g Z dZ) : Φ.PreLaws p u g Z dZ := { h with }

theorem PreLaws.laws (h : Φ.PreLaws p u g Z dZ)
    (d : ∀ a, ∃ D : Derivation ℤ A (A ⧸ spanPSupIU p u), (∀ b, D (u b) = if a = b then 1 else 0) ∧ IsDeriv D (Φ.capX (some a))) :
    Φ.Laws p u g Z dZ := { h with deriv := d }

theorem PreLaws.coeff (h : Φ.PreLaws p u g Z dZ) : (Φ.coeff C).PreLaws p (φ ∘ u) g (fun s => C.cx.map (Z s)) fun a => C.cx.map (dZ a) :=
  have I := (map_parameterIdeal_eq_comp φ u).le
  have P := (map_span_prime_sup_parameterIdeal φ p u).le
  { augmentation_compatibility s := (h.augmentation_compatibility s).coeff C I
    Theta_isChainMap := h.Theta_isChainMap.coeff C I
    iZero_isChainMap := h.iZero_isChainMap.coeff C P
    capB_isChainMap s c := (h.capB_isChainMap s c).coeff C P
    capW_isChainMap c := (h.capW_isChainMap c).coeff C P
    capX_isChainMap c := (h.capX_isChainMap c).coeff C P
    cap_incl c := by by_cmat (h.cap_incl c).coeff C P
    cap_proj c := by by_cmat (h.cap_proj c).coeff C P
    units a := by by_cmat (h.units a).coeff C Ideal.map_bot.le
    point := let ⟨pt, a, b⟩ := h.point; ⟨coefficientGradedMap C pt, a.coeff C I, by by_cmat b.coeff C I⟩
    Θ_incl s := by by_cmat (h.Θ_incl s).coeff C I
    i₀_Z := by by_cmat h.i₀_Z.coeff C P
    mirror η e := let ⟨m, a, b, c⟩ := h.mirror η e; ⟨coefficientGradedMap C m, a.coeff C P, by by_cmat b.coeff C P, by by_cmat c.coeff C P⟩ }

def FrameOperator.coeff (f : Φ.FrameOperator) : (Φ.coeff C).FrameOperator := ⟨C.cx.map f.onE, C.cx.map f.onX, C.cx.map f.onW, fun s => C.cx.map (f.onB s)⟩

def FrameOperator.coeffHom : Φ.FrameOperator →* (Φ.coeff C).FrameOperator where
  toFun f := f.coeff C
  map_one' := FrameOperator.ext (C.cx.map_id _) (C.cx.map_id _) (C.cx.map_id _) (funext fun _ => C.cx.map_id _)
  map_mul' _ _ := FrameOperator.ext (C.cx.map_comp _ _) (C.cx.map_comp _ _) (C.cx.map_comp _ _) (funext fun _ => C.cx.map_comp _ _)

theorem FrameOperator.IsBdry.coeff (h : f.IsBdry u g) : (f.coeff C).IsBdry (φ ∘ u) g :=
  have I := (map_parameterIdeal_eq_comp φ u).le
  ⟨by by_cmat h.incl.coeff C I, by by_cmat h.proj.coeff C I, h.aug.coeff C I⟩

theorem FrameOperator.IsZeta.coeff (h : f.IsZeta p u g) : (f.coeff C).IsZeta p (φ ∘ u) g :=
  have P := (map_span_prime_sup_parameterIdeal φ p u).le
  { incl s := by by_cmat congrArg C.cx.map (h.incl s)
    proj := by by_cmat congrArg C.cx.map h.proj
    aug s := let ⟨c, a, b⟩ := h.aug s; ⟨φ c, a.map φ, by by_cmat b.coeff C (map_parameterIdeal_eq_comp φ u).le⟩
    i₀ := let ⟨c, a, b⟩ := h.i₀; ⟨φ c, a.map φ, by by_cmat b.coeff C P⟩
    capB s c := (h.capB s c).coeff C P
    capW c := (h.capW c).coeff C P
    capX c := (h.capX c).coeff C P }

theorem FrameOperator.IsPolar.coeff {b} (h : f.IsPolar p u g b) : (f.coeff C).IsPolar p (φ ∘ u) g b :=
  have P := (map_span_prime_sup_parameterIdeal φ p u).le
  ⟨fun s => let ⟨k, a, c⟩ := h.ends s; ⟨fun η => coefficientGradedMap C (k η), fun η => (a η).coeff C P, by by_cmat c.coeff C P⟩,
    let ⟨k, a, c⟩ := h.pole; ⟨fun η => coefficientGradedMap C (k η), fun η => (a η).coeff C P, by by_cmat c.coeff C P⟩⟩

end Frame
end ArtinAllFields.CyclicPatchedModules
