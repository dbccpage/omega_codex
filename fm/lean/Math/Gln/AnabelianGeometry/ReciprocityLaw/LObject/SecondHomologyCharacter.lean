import Gln.AnabelianGeometry.ReciprocityLaw.LObject.SecondHomologyLifts
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Resolution

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Function CompletedGroupRing

namespace SecondHomology

section groups
variable {ℓ : ℕ} [Fact ℓ.Prime] {G H : Type} [Group G] [Group H]

theorem map_foxDerivative {A B : Type} [Ring A] [Ring B] (f : A →+* B) {r : G →* A} (r' : G →* B)
    (h : ∀ x, f (r x) = r' x) {g n : ℕ} (a b : Fin g → G) (c : Fin n → G) (i) :
    f (foxDerivative r a b c i) = foxDerivative r' a b c i := by
  obtain (i | i) | i := i <;>
    simp only [foxDerivative, Sum.elim_inl, Sum.elim_inr, f.map_mul, f.map_sub, f.map_one, h]

theorem foxDerivative_one {A : Type} [Ring A] {g n : ℕ} (a b : Fin g → G) (c : Fin n → G) (i) :
    foxDerivative (1 : G →* A) a b c i = if i.isLeft then 0 else 1 := by
  obtain (i | i) | i := i <;> simp [foxDerivative]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H]

@[simp] theorem augmentation_map (f : G →* H) (hf : Continuous f) (a : CompletedGroupRing ℓ G) :
    augmentation ℓ H (map ℓ f hf a) = augmentation ℓ G a := by
  induction a using induction_closed with
  | closed =>
    exact isClosed_eq (continuous_augmentation.comp (continuous_map f hf)) continuous_augmentation
  | _ => simp_all

end groups

variable {K : Type} [Field K] [NumberField K] {X : Extension K} (p : Presentation X) {ℓ : ℕ}
  [Fact ℓ.Prime]

omit [NumberField K] in
theorem map_column (hn : p.n = 0) {B : Type} [Ring B] (f : CompletedGroupRing ℓ X.E →+* B)
    (hf : ∀ d : X.Δ, f (of ℓ d.1) = 1) (i) : f (p.column ℓ i) = 0 := by
  rw [Presentation.column, map_foxDerivative f 1 (by exact hf), foxDerivative_one]
  obtain i | i := i
  exacts [rfl, (i.cast hn).elim0]

variable (ℓ) in
theorem exists_scalar_lift (e : X.E) : ∃ (t : CompletedGroupRing ℓ X.E) (z : ℤ_[ℓ]),
    Lifts (p.row ℓ) (p.column ℓ) (p.row ℓ) (p.column ℓ) (of ℓ e) t ∧
      map ℓ X.proj X.continuous t = z • of ℓ (X.proj e) := by
  have inclusion : Continuous X.Δ.subtype := continuous_subtype_val
  let j := map ℓ X.Δ.subtype inclusion
  obtain ⟨τ, hτ, conj⟩ : ∃ τ : X.Δ →* X.Δ, Continuous τ ∧ ∀ d, (τ d).1 * e = e * d :=
    ⟨(MulAut.conjNormal e).toMonoidHom,
      .subtype_mk (f := fun d : X.Δ => e * d * e⁻¹) (by fun_prop) _, by simp⟩
  let T := map ℓ τ hτ
  have hj : Continuous j := continuous_map _ _
  have hT : Continuous T := continuous_map _ _
  have commute (a) : of ℓ e * j a = j (T a) * of ℓ e := by
    induction a using induction_closed with
    | closed => exact isClosed_eq (continuous_const.mul hj) ((hj.comp hT).mul continuous_const)
    | group d => simpa [j, T] using congrArg (of ℓ) (conj d).symm
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
    | smul z a ha => simpa [j, T] using congrArg (z • ·) ha
  have scalar (a) : map ℓ X.proj X.continuous (j a) = augmentation ℓ X.Δ a • 1 := by
    induction a using induction_closed with
    | closed =>
      exact isClosed_eq ((continuous_map _ _).comp hj) (continuous_augmentation.smul continuous_const)
    | group d => simp [j, MonoidHom.mem_ker.1 d.2]
    | add a b ha hb => simp only [map_add, add_smul, ha, hb]
    | smul z a ha => simpa [j, mul_smul] using congrArg (z • ·) ha
  have h := LyndonResolution.isExact_augmentation (ℓ := ℓ) p.isPresentation (by have := p.hyperbolic; omega)
  obtain ⟨t, ht⟩ := exists_lifts (x' := T ∘ _) h (fun i => (augmentation_map _ _ _).trans (map_row h i))
    ((T.map_dotProduct _ _).symm.trans ((congrArg T (row_column h)).trans T.map_zero)) 1
  have hx : j ∘ (fun i => of ℓ (Sum.elim (Sum.elim p.a p.b) p.c i) - 1) = p.row ℓ :=
    funext fun i => by simp [j, Presentation.row]
  have hD : j ∘ foxDerivative (of ℓ) p.a p.b p.c = p.column ℓ :=
    funext (map_foxDerivative j _ (map_of _ _) _ _ _)
  refine ⟨j t * of ℓ e, augmentation ℓ X.Δ t, ?_, by simp [scalar]⟩
  have := (ht.map j).mul (.of_commute (x' := j ∘ _) (D' := j ∘ _) (fun _ => commute _) fun _ => commute _)
  simpa only [hx, hD, map_one, one_mul] using this

end SecondHomology

open SecondHomology in
theorem topCharacter : TopCharacter := by
  intro K _ _ X p ℓ _ hn
  let L (e : X.E) := Lifts (p.row ℓ) (p.column ℓ) (p.row ℓ) (p.column ℓ) (of ℓ e)
  choose lift hlift using X.surjective
  choose top ε htop hε using fun σ => exists_scalar_lift p ℓ (lift σ)
  have acts {e t} (ht : L e t) : map ℓ X.proj X.continuous t = ε (X.proj e) • of ℓ (X.proj e) := by
    rw [Lifts.unique (foxResolution K X p ℓ) _ (map_column p hn (map ℓ X.proj X.continuous)
      fun d => by simp [MonoidHom.mem_ker.1 d.2]) ht (htop (X.proj e)) (by simp [hlift]), hε, hlift]
  have value {e t} (ht : L e t) : augmentation ℓ X.E t = ε (X.proj e) := by
    simpa using congrArg (augmentation ℓ _) (acts ht)
  let χ : GaloisGroup K →* ℤ_[ℓ] :=
    { toFun := ε
      map_one' := by simpa using (value (e := 1) (t := 1) (by simpa [L] using Lifts.one)).symm
      map_mul' σ τ := by
        simpa [value (htop _), hlift] using (value (e := lift σ * lift τ) (t := top σ * top τ)
          (by simpa [L] using (htop σ).mul (htop τ))).symm }
  let S := {y : X.E × CompletedGroupRing ℓ X.E | L y.1 y.2}
  have : CompactSpace S := isCompact_iff_compactSpace.1
    (isClosed_lifts.preimage (continuous_of.prodMap continuous_id)).isCompact
  have hS : Continuous fun y : S => X.proj y.1.1 := X.continuous.comp (by fun_prop)
  have hχ : Continuous χ :=
    (hS.isClosedMap.isQuotientMap hS fun σ => ⟨⟨(lift σ, top σ), htop σ⟩, hlift σ⟩).continuous_iff.2
      ((continuous_augmentation.comp continuous_subtype_val.snd).congr fun y => value y.2)
  exact ⟨⟨χ.toHomUnits, Units.continuous_iff.2 ⟨hχ, hχ.comp continuous_inv⟩⟩,
    fun e F => acts ⟨F.F₁, F.comm₁, F.comm₂⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
