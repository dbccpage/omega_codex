import Gln.Functoriality.Icosahedral.CharacterRing.Differences
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.A.AutomorphicCharacterProducts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂)
open IcosahedralArtin.A.AutomorphicCharacterRing (Gd Z0 good_zero_zero good_add_add rep_bind)

variable {F : Fld} [NumberField F]

theorem exists_good_mul₂ (hA : SolubleTowers.MtA) (hV : SolubleTowers.VAg) (hT : SolubleTowers.TPu) (hI : SolubleTowers.InfCharTensorAdmissible) (adm : SolubleTowers.Adm F) (tw : SolubleTowers.Tow F ∨ SolubleTowers.IsTowerOverCMField F)
    {θ θ' : G → ℂ} {X Y : Isob F} (h : Gd θ X) (h' : Gd θ' Y) : ∃ Z : Isob F, Gd (θ * θ') Z := by
  obtain ⟨c, m, z⟩ := h
  obtain ⟨c', m', z'⟩ := h'
  obtain ⟨-, r1, -, -, -, -, c7, c8, -⟩ := hA F X Y θ θ' m
  obtain ⟨B, uB, wB⟩ := hT F tw X Y m.1 m'.1 (c7 c)
  have mB : MatchesAlmostEverywhere₂ B (θ * θ') := (c8 B m' uB).1 wB
  have rB : AutomorphicTensorProduct.rank B = AutomorphicTensorProduct.rank X * AutomorphicTensorProduct.rank Y := by
    have e1 := (hA F B B (θ * θ') (θ * θ') mB).2.1
    have e2 := (hA F Y Y θ' θ' m').2.1
    have e3 : ((AutomorphicTensorProduct.rank B : ℕ) : ℂ) = ((AutomorphicTensorProduct.rank X * AutomorphicTensorProduct.rank Y : ℕ) : ℂ) := by
      rw [e1, Nat.cast_mul, r1, e2]; rfl
    exact_mod_cast e3
  refine ⟨B, ((hV F).1 θ θ' c c').2.1, mB, fun φ => ?_⟩
  rw [hI F X Y B adm m.1 m'.1 uB wB φ, z φ, z' φ, rB, rep_bind]

def VirtualCharacters (F : Fld) [NumberField F] : Set (Gal F → ℂ) :=
  {f | ∃ (θ₁ θ₂ : G → ℂ) (X₁ X₂ : Isob F), Gd θ₁ X₁ ∧ Gd θ₂ X₂ ∧ ∀ g : Gal F, f g = θ₁ g - θ₂ g}

theorem mem_virtualCharacters_of_good (θ : G → ℂ) (X : Isob F) (h : Gd θ X) (f : Gal F → ℂ) (hf : ∀ g : Gal F, f g = θ g) : f ∈ VirtualCharacters F :=
  ⟨θ, 0, X, 0, h, good_zero_zero, fun g => by rw [hf g]; simp⟩

def SR (hA : SolubleTowers.MtA) (hV : SolubleTowers.VAg) (hT : SolubleTowers.TPu) (hI : SolubleTowers.InfCharTensorAdmissible) (adm : SolubleTowers.Adm F) (tw : SolubleTowers.Tow F ∨ SolubleTowers.IsTowerOverCMField F)
    (one : ∃ (θ : G → ℂ) (X : Isob F), Gd θ X ∧ ∀ g : Gal F, θ g = 1) : Subring (Gal F → ℂ) where
  carrier := VirtualCharacters F
  zero_mem' := ⟨0, 0, 0, 0, good_zero_zero, good_zero_zero, fun g => by simp⟩
  one_mem' := by
    obtain ⟨θ, X, h, e⟩ := one
    exact mem_virtualCharacters_of_good θ X h 1 fun g => (e g).symm
  add_mem' := by
    rintro f f' ⟨a, b, A, B, ha, hb, e⟩ ⟨a', b', A', B', ha', hb', e'⟩
    refine ⟨a + a', b + b', A + A', B + B', good_add_add hA hV ha ha', good_add_add hA hV hb hb', fun g => ?_⟩
    simp only [Pi.add_apply, e g, e' g]; ring
  neg_mem' := by
    rintro f ⟨a, b, A, B, ha, hb, e⟩
    exact ⟨b, a, B, A, hb, ha, fun g => by simp only [Pi.neg_apply, e g]; ring⟩
  mul_mem' := by
    rintro f f' ⟨a, b, A, B, ha, hb, e⟩ ⟨a', b', A', B', ha', hb', e'⟩
    obtain ⟨P1, h1⟩ := exists_good_mul₂ hA hV hT hI adm tw ha ha'
    obtain ⟨P2, h2⟩ := exists_good_mul₂ hA hV hT hI adm tw hb hb'
    obtain ⟨P3, h3⟩ := exists_good_mul₂ hA hV hT hI adm tw ha hb'
    obtain ⟨P4, h4⟩ := exists_good_mul₂ hA hV hT hI adm tw hb ha'
    refine ⟨a * a' + b * b', a * b' + b * a', P1 + P2, P3 + P4, good_add_add hA hV h1 h2, good_add_add hA hV h3 h4, fun g => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply, e g, e' g]; ring

end IcosahedralArtin.A.AutomorphicCharacterProducts
