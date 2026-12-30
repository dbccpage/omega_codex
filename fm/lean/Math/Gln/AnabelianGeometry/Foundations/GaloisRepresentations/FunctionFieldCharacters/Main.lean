import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) (D : Datum K)

structure KummerCharacterHypotheses : Prop where
  k0 : ∃ io : D.Om → Cl K, IsEquivariantConstantEmbedding p D io
  k2 : ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 →
    ∃ f : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f
  k2u : ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 →
    ∀ f f' : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f → IsFiniteOrderGaloisCharacter p l D io m b be f' →
      ∀ g ∈ GLa l D m b, f g = f' g
  mul : ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, ∀ ga ∈ LevelCompositumField l D m b,
    be ≠ 0 → ga ≠ 0 → ∀ f f' : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f → IsFiniteOrderGaloisCharacter p l D io m b ga f' →
      IsFiniteOrderGaloisCharacter p l D io m b (be * ga) (fun g => f g * f' g)
  eqv : ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 → ∀ s : GK K,
    ∀ f : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f →
      s • be ∈ LevelCompositumField l D m b ∧ s • be ≠ 0 ∧ IsFiniteOrderGaloisCharacter p l D io m b (s • be) (fun g => s (f (s⁻¹ * g * s)))
  nrm : ∀ m b, ∀ s : GK K, ∀ g ∈ GLa l D m b, s * g * s⁻¹ ∈ GLa l D m b
  lev : ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b m' b', 1 ≤ b → m ≤ m' → b ≤ b' → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 →
    ∀ f f' : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f → IsFiniteOrderGaloisCharacter p l D io m' b' be f' →
      ∀ g ∈ GLa l D m' b', f' g ^ ((Qb l D b' - 1) / (Qb l D b - 1)) = f g
  cst : ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ c ∈ LevelCompositumField l D m b, c ∈ algebraicConstants p D → c ≠ 0 →
    ∀ f : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b c f →
      ∀ g ∈ GLa l D m b, ∀ w : Cl K, w ^ (Qb l D b - 1) = io c → f g = g w / w

variable {p l D}

open Classical in
def ChosenKummerCharacter (io : D.Om → Cl K) (L : KummerCharacterHypotheses p l D) (hio : IsEquivariantConstantEmbedding p D io) :
    ℕ → ℕ → D.Om → GK K → Cl K := fun m b be =>
  if h : 1 ≤ b ∧ be ∈ LevelCompositumField l D m b ∧ be ≠ 0 then (L.k2 io hio m b h.1 be h.2.1 h.2.2).choose
  else fun _ => 1

theorem chosenKummerCharacter_spec (io : D.Om → Cl K) (L : KummerCharacterHypotheses p l D) (hio : IsEquivariantConstantEmbedding p D io)
    {m b : ℕ} (hb : 1 ≤ b) {be : D.Om} (hbe : be ∈ LevelCompositumField l D m b) (h0 : be ≠ 0) :
    IsFiniteOrderGaloisCharacter p l D io m b be (ChosenKummerCharacter io L hio m b be) := by
  unfold ChosenKummerCharacter
  rw [dif_pos ⟨hb, hbe, h0⟩]
  exact (L.k2 io hio m b hb be hbe h0).choose_spec

theorem exists_kummerCharacters_of_hypotheses (hR : DensityEvaluationRootConditions p l D) (L : KummerCharacterHypotheses p l D) : ∃ io ch, EmbeddingWithCharacters p l D io ch := by
  obtain ⟨io, hio⟩ := L.k0
  refine ⟨io, ChosenKummerCharacter io L hio, hio, ?_, ?_, ?_, ?_, ?_⟩
  · intro m b hb be hbe h0
    exact chosenKummerCharacter_spec io L hio hb hbe h0
  · intro m b hb be hbe ga hga h0 h0' g hg
    have hm : be * ga ∈ LevelCompositumField l D m b := (LevelCompositumField l D m b).mul_mem hbe hga
    have hne : be * ga ≠ 0 := mul_ne_zero h0 h0'
    exact L.k2u io hio m b hb (be * ga) hm hne _ _ (chosenKummerCharacter_spec io L hio hb hm hne)
      (L.mul io hio m b hb be hbe ga hga h0 h0' _ _ (chosenKummerCharacter_spec io L hio hb hbe h0)
        (chosenKummerCharacter_spec io L hio hb hga h0')) g hg
  · intro m b hb be hbe h0 s g hg
    obtain ⟨hs, hs0, hf⟩ := L.eqv io hio m b hb be hbe h0 s _ (chosenKummerCharacter_spec io L hio hb hbe h0)
    have e := L.k2u io hio m b hb (s • be) hs hs0 _ _ (chosenKummerCharacter_spec io L hio hb hs hs0) hf
      (s * g * s⁻¹) (L.nrm m b s g hg)
    rw [e]
    have hc : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    rw [hc]
  · intro m b m' b' hb hm hbb be hbe h0 g hg
    have hb' : 1 ≤ b' := le_trans hb hbb
    have hbe' : be ∈ LevelCompositumField l D m' b' := by
      have h1 : LevelCompositumField l D m b ≤ LevelCompositumField l D m' b' := by
        apply sup_le_sup (hR.2.1.2.1 hm)
        apply Subfield.closure_mono
        intro x hx
        simp only [Set.mem_setOf_eq] at hx ⊢
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbb
        rw [pow_add, pow_mul, hx, one_pow]
      exact h1 hbe
    exact L.lev io hio m b m' b' hb hm hbb be hbe h0 _ _ (chosenKummerCharacter_spec io L hio hb hbe h0)
      (chosenKummerCharacter_spec io L hio hb' hbe' h0) g hg
  · intro m b hb c hc hck h0 g hg w hw
    exact L.cst io hio m b hb c hc hck h0 _ (chosenKummerCharacter_spec io L hio hb hc h0) g hg w hw

end G
end PadicSections
