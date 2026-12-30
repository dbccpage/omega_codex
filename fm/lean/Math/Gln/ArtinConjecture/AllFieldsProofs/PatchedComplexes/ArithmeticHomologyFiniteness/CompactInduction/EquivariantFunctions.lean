import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem chains_compactInduction_iso_functionChainComplex {R : Type} [CommRing R] {S : Set (Pl K)} {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ) {J : Subgroup (GA K N)}
    (h : IsCompactOpenSubgroupAt S J) (W : Rep.{0} R J) :
    Nonempty ((chains X S (idRel N R S) A).obj ((compactInductionFunctor R S J).obj W) ≅ functionChainComplex X S (typedJ S J W) A) := by
  set 𝔅 : Set (GA K N × J × R) := {b | part S b.1 = ↑b.2.1 ∧ b.2.2 = 1} with h𝔅
  have off : ∀ b : GA K N, (part Sᶜ b, (1 : J), (1 : R)) ∈ 𝔅 := fun b =>
    ⟨by simp [part_part, Lc.part_empty], rfl⟩
  obtain ⟨e, -⟩ := ExactFreeChains.chains_ind X (R := R) (𝔅 := 𝔅) off hA
  have ceq : coef S (cong p K N) (indSub 𝔅 W) = coef S (cong p K N) (typedJ S J W) := by
    ext f
    refine and_congr_left fun r => forall_congr' fun x => ?_
    have sm : ∀ᶠ z in nhds (1 : GA K N), ∀ g, f (x * part S (z * g)) = f (x * part S g) := by
      have := (BorelIwasawa.coef_left (R := R) (π := ⊤) (f := f) ⟨fun _ => trivial, r⟩ x).2.2.1
      filter_upwards [((Lc.continuous_part S).tendsto' 1 1 (map_one _)).eventually this] with z e g
      rw [map_mul]; exact e _
    constructor
    · rintro ⟨h1, -, C, hC, h3⟩
      open scoped Pointwise in
      refine ⟨fun a j => ?_, (part S '' C : Set (GA K N)) * (J : Set (GA K N)), (hC.image (Lc.continuous_part S)).mul h.compact, fun a ha => ?_⟩
      · have k := h1 (↑j, j, 1) ⟨h.at_ _ j.2, rfl⟩ a
        rw [one_smul] at k
        rw [← k]; simp
      · refine h3 a fun b hb hin => ha ?_
        obtain ⟨y, j, t⟩ := b
        obtain ⟨hy, -⟩ := hb
        have : part S a = part S (a * y) * (↑j)⁻¹ := by rw [map_mul, hy]; simp
        rw [this]
        exact Set.mul_mem_mul ⟨a * y, hin, rfl⟩ (inv_mem j.2)
    · rintro ⟨h1, C, hC, h3⟩
      refine ⟨fun b hb g => ?_, sm, C, hC, fun g hg => h3 g fun hin =>
        hg ((part Sᶜ g)⁻¹, 1, 1) ⟨by simp [part_part, Lc.part_empty], rfl⟩ ?_⟩
      · obtain ⟨y, j, t⟩ := b
        obtain ⟨hy, rfl⟩ := hb
        have k := h1 g j
        simp only [map_mul, hy, h.at_ _ j.2] at k ⊢
        rw [one_smul, k]; simp
      · rwa [mul_inv_eq_of_eq_mul (part_mul_compl S g).symm]
  have hs : ExactFreeChains.Same X S S A (indSub 𝔅 W) (typedJ S J W) LinearMap.id :=
    ⟨fun f m => by rw [← ceq]; exact m, fun _ _ _ z => z, fun g m => ⟨g, ceq ▸ m, rfl⟩⟩
  exact ⟨e.app W ≪≫ hs.iso⟩

end ArtinAllFieldsProofs.NeatLevelResolution
