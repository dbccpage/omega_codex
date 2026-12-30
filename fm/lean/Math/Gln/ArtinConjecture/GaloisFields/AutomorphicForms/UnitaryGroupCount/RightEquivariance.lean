import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.CoefficientAction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.IntegralEigenvalues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.CongruenceSubgroupIndex
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.PadicComplexCount
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section conc
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}

theorem act_t1 {κ : Type} [Fintype κ] [DecidableEq κ] (u : FiniteAdelicUnitaryGroup₄ B C) (F₀ : FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) :
    act t1 u F₀ = fun x => F₀ (x * u) := by
  funext x; change (t1 u : Matrix κ κ ℂ) *ᵥ F₀ (x * u) = F₀ (x * u); simp [t1]

theorem left_equivariant_of_mem_formSpace {A : UnitaryTraceComparison.Arch N (E := k) B} (l : HighestWeightDatum A) {F₀ : FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ} (h : F₀ ∈ AlgebraicAutomorphicForms C l) (γ : unitary B)
    (x : FiniteAdelicUnitaryGroup₄ B C) : F₀ (DefiniteUnitaryGroup.jG B C γ * x) = l.ρ γ *ᵥ F₀ x := by
  induction h using Submodule.span_induction with
  | mem F₁ hF₁ => exact hF₁.1 γ x
  | zero => simp
  | add F₁ F₂ _ _ h₁ h₂ => simp [h₁, h₂, Matrix.mulVec_add]
  | smul c F₁ _ h₁ => simp [h₁, Matrix.mulVec_smul]

theorem lvl_dec (F : Frame N B C S) {w : Pl k} {hw : w ∉ S}
    (hd : ∀ g, ∃ h ∈ ArtinGalois.DC.TrivialAtConjugatePair₂ C w, g = jw F w hw (splitPlaceProjection C (F.ψ w hw) g) * h)
    (hK : ∀ g ∈ F.K, ∀ h ∈ ArtinGalois.DC.TrivialAtConjugatePair₂ C w, g = jw F w hw (splitPlaceProjection C (F.ψ w hw) g) * h → h ∈ F.K)
    {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ F.K) : ∃ h ∈ F.K ⊓ ArtinGalois.DC.TrivialAtConjugatePair₂ C w, g = jw F w hw (splitPlaceProjection C (F.ψ w hw) g) * h := by
  obtain ⟨h, hh, e⟩ := hd g
  exact ⟨h, ⟨hK g hg h hh e, hh⟩, e⟩

section tr
variable {A : UnitaryTraceComparison.Arch N (E := k) B} (F : Frame N B C S) (l : HighestWeightDatum A) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  {w₁ : Pl k} (h₁ : w₁ ∉ S) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) (Y : GL l.κ ℂ)
  (ξκ : FiniteAdelicUnitaryGroup₄ B C →* Matrix l.κ l.κ (Ql p)) (X : GL (Fin d) (Ql p))
  (hpass : ∀ γ, complexCoefficientAction ι Y ξκ (DefiniteUnitaryGroup.jG B C γ) = l.ρ γ)
  (hd1 : ∀ x, splitPlaceProjection C (F.ψ w₁ h₁) (jw F w₁ h₁ x) = x)
  (hd3 : ∀ x, jw F w₁ h₁ x ∈ F.K ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup w₁ (Fin N))
  (hd4 : ∀ g, ∃ h ∈ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁, g = jw F w₁ h₁ (splitPlaceProjection C (F.ψ w₁ h₁) g) * h)
  (hd6 : ∀ g ∈ F.K, ∀ h ∈ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁, g = jw F w₁ h₁ (splitPlaceProjection C (F.ψ w₁ h₁) g) * h → h ∈ F.K)
  (hd7 : ∀ g ∈ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁, splitPlaceProjection C (F.ψ w₁ h₁) g = 1)
include hpass hd1 hd3 hd7 in
theorem tr_fwd (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ) (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ))
    (hφ : φ ∈ LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l)) :
    Tr ι (complexCoefficientAction ι Y ξκ) (KroneckerChangeOfBasis ι X Y) φ ∈ PadicFormsOfLevel (jw F w₁ h₁) (DefiniteUnitaryGroup.RationalPoints B C) (F.K ⊓ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁) (padicTensorAction ι X Λ ξκ)
      (PrincipalCongruenceSubgroup₆ w₁ N m) (fun u => ι.symm (θ u)) := by
  obtain ⟨hv, hr⟩ := hφ
  constructor
  · intro δ hδ x
    rw [← DefiniteUnitaryGroup.range_jG_eq_rationalPoints] at hδ
    obtain ⟨γ, rfl⟩ := hδ
    exact Tr_left ι (complexCoefficientAction ι Y ξκ) (KroneckerChangeOfBasis ι X Y) (DefiniteUnitaryGroup.jG B C) l.ρ hpass φ (fun v γ x => left_equivariant_of_mem_formSpace l (hv v) γ x) γ x
  · intro u hu u' hu' x
    have hg : jw F w₁ h₁ u * u' ∈ F.K := F.K.mul_mem ((hd3 u).2 (Km_le_Kw w₁ N m hu)) hu'.1
    have hi : splitPlaceProjection C (F.ψ w₁ h₁) (jw F w₁ h₁ u * u') = u := by rw [map_mul, hd1, hd7 u' hu'.2, mul_one]
    have h2 := hr (jw F w₁ h₁ u * u') hg (by rw [hi]; exact hu)
    refine Tr_right ι (complexCoefficientAction ι Y ξκ) (KroneckerChangeOfBasis ι X Y) (InverseKroneckerMatrix ι X Y) (Wi_mul_Wm_eq_one ι X Y) Λ (padicTensorAction ι X Λ ξκ)
      (padicTensorAction_map ι X Y Λ ξκ) φ (jw F w₁ h₁ u * u') (θ u) (fun v x => ?_) x
    have := congrFun (h2 v) x
    rw [act_t1, hi] at this
    exact this

include hpass hd1 hd3 hd4 hd6 hd7 in
theorem inv_right' (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ) (f : FiniteAdelicUnitaryGroup₄ B C → Fin d × l.κ → Ql p)
    (hf : f ∈ PadicFormsOfLevel (jw F w₁ h₁) (DefiniteUnitaryGroup.RationalPoints B C) (F.K ⊓ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁) (padicTensorAction ι X Λ ξκ) (PrincipalCongruenceSubgroup₆ w₁ N m) (fun u => ι.symm (θ u)))
    (g : FiniteAdelicUnitaryGroup₄ B C) (hg : g ∈ F.K) (hgi : splitPlaceProjection C (F.ψ w₁ h₁) g ∈ PrincipalCongruenceSubgroup₆ w₁ N m) (v : Fin d → ℂ) (x : FiniteAdelicUnitaryGroup₄ B C) :
    Inv ι (complexCoefficientAction ι Y ξκ) (InverseKroneckerMatrix ι X Y) f v (x * g) = θ (splitPlaceProjection C (F.ψ w₁ h₁) g) • Inv ι (complexCoefficientAction ι Y ξκ) (InverseKroneckerMatrix ι X Y) f (Λ g *ᵥ v) x := by
  obtain ⟨h, hh, e⟩ := lvl_dec F hd4 hd6 hg
  refine Inv_right ι (complexCoefficientAction ι Y ξκ) (KroneckerChangeOfBasis ι X Y) (InverseKroneckerMatrix ι X Y) (Wm_mul_Wi_eq_one ι X Y) (Wi_mul_Wm_eq_one ι X Y) Λ (padicTensorAction ι X Λ ξκ)
    (padicTensorAction_map ι X Y Λ ξκ) f g (θ (splitPlaceProjection C (F.ψ w₁ h₁) g)) (fun y => ?_) v x
  have := hf.2 _ hgi h hh y
  rw [← e] at this
  exact this

include hpass hd1 hd3 hd4 hd6 hd7 in
theorem inv_transport_mem_homU (FF : DefiniteUnitaryGroup.FrameFacts F) (hΛo : IsOpen {u : F.K | Λ u = 1}) (m m' : ℕ) (hmm : m ≤ m')
    (θ : GLv (Fin N) w₁ → ℂ) (hθ' : ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m', θ g = 1) (f : FiniteAdelicUnitaryGroup₄ B C → Fin d × l.κ → Ql p)
    (hf : f ∈ PadicFormsOfLevel (jw F w₁ h₁) (DefiniteUnitaryGroup.RationalPoints B C) (F.K ⊓ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁) (padicTensorAction ι X Λ ξκ) (PrincipalCongruenceSubgroup₆ w₁ N m) (fun u => ι.symm (θ u))) :
    Inv ι (complexCoefficientAction ι Y ξκ) (InverseKroneckerMatrix ι X Y) f ∈ LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l) := by
  set Φ := Inv ι (complexCoefficientAction ι Y ξκ) (InverseKroneckerMatrix ι X Y) f
  have hR := inv_right' F l ι h₁ Λ Y ξκ X hpass hd1 hd3 hd4 hd6 hd7 m θ f hf
  refine ⟨fun v => Submodule.subset_span ⟨fun γ x => ?_, ?_⟩, fun u hu hiu v => ?_⟩
  · exact Inv_left ι (complexCoefficientAction ι Y ξκ) (InverseKroneckerMatrix ι X Y) (DefiniteUnitaryGroup.jG B C) l.ρ hpass f
      (fun γ x => hf.1 _ (by rw [← DefiniteUnitaryGroup.range_jG_eq_rationalPoints]; exact ⟨γ, rfl⟩) x) v γ x
  · let L : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
      { carrier := {g | Λ g = 1}
        mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_mul] at *; rw [ha, hb, one_mul]
        one_mem' := map_one Λ
        inv_mem' := fun {a} ha => one_of_one Λ ha }
    let U₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := F.K ⊓ (PrincipalCongruenceSubgroup₆ w₁ N m').comap (splitPlaceProjection C (F.ψ w₁ h₁)) ⊓ L
    refine ⟨U₀, ?_, fun u hu => ?_⟩
    · have e : (U₀ : Set (FiniteAdelicUnitaryGroup₄ B C)) = Subtype.val '' {u : F.K | Λ u = 1} ∩
          splitPlaceProjection C (F.ψ w₁ h₁) ⁻¹' (PrincipalCongruenceSubgroup₆ w₁ N m' : Set (GLv (Fin N) w₁)) := by
        ext g; constructor
        · rintro ⟨⟨hg1, hg2⟩, hg3⟩; exact ⟨⟨⟨g, hg1⟩, hg3, rfl⟩, hg2⟩
        · rintro ⟨⟨u, hu, rfl⟩, hg2⟩; exact ⟨⟨u.2, hg2⟩, hu⟩
      rw [e]
      exact ((FF.K_open).isOpenMap_subtype_val _ hΛo).inter
        ((isOpen_congruenceSubgroup₇ w₁ N m').preimage (FF.continuous_splitMatrixComponent (F.ψ w₁ h₁)))
    · obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
      rw [act_t1]; funext x
      rw [hR u hu1 (congruenceSubgroup_antitone₅ w₁ N hmm hu2) v x, hθ' _ hu2, one_smul, show Λ u = 1 from hu3, Matrix.one_mulVec]
  · rw [act_t1]; funext x
    exact hR u hu hiu v x
end tr
end conc

end ArtinGaloisProofs.UnitaryCountDimensionReduction
