import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem genus_nonneg_of_isFunField {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F]
    (hF : IsFunField κ F) {g : ℤ} (hg : IsGenus κ F g) : 0 ≤ g := by
  have h1 := (hg.1 0).2
  have h2 := (PadicSections.V.CBaseT_base κ F hF).2.2.2.1
  have h3 : HDiv.deg (0 : HDiv κ F) = 0 := by simp [HDiv.deg]
  rw [h2, h3] at h1
  push_cast at h1
  linarith

theorem genus_le_of_galois_prime_degree {κ F E : Type} [Field κ] [IsAlgClosed κ] [Field F] [Field E] [Algebra κ F]
    [Algebra F E] [Algebra κ E] [IsScalarTower κ F E] (l : ℕ) (hl : l.Prime) (hl0 : (l : κ) ≠ 0)
    [FiniteDimensional F E] [IsGalois F E] (hdeg : Module.finrank F E = l) (hF : IsFunField κ F)
    (g : ℤ) (hg : IsGenus κ F g) : IsFunField κ E ∧ ∀ gE : ℤ, IsGenus κ E gE → g ≤ gE := by
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : NeZero (l : κ) := ⟨hl0⟩
  have hg0 := genus_nonneg_of_isFunField hF hg
  obtain ⟨-, -, hdiv, -⟩ := PadicSections.V.CBaseT_base κ F hF
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ l
  have hlpos : 0 < l := hl.pos
  have hζF : IsPrimitiveRoot (algebraMap κ F ζ) l := hζ.map_of_injective (algebraMap κ F).injective
  have hζE : IsPrimitiveRoot (algebraMap κ E ζ) l := hζ.map_of_injective (algebraMap κ E).injective
  have hK : (primitiveRoots (Module.finrank F E) F).Nonempty := by
    rw [hdeg]; exact ⟨_, (mem_primitiveRoots hlpos).2 hζF⟩
  haveI : IsCyclic Gal(E/F) := isCyclic_of_prime_card (p := l) (by
    rw [IsGalois.card_aut_eq_finrank, hdeg])
  obtain ⟨α, ⟨f0, hf0⟩, htop⟩ := exists_root_adjoin_eq_top_of_isCyclic F E hK
  rw [hdeg] at hf0
  have hbt : (⊥ : IntermediateField F E) ≠ ⊤ := by
    intro h
    have := IntermediateField.finrank_top' (F := F) (E := E)
    rw [← h, IntermediateField.finrank_bot] at this
    rw [← this] at hdeg
    exact hl.one_lt.ne hdeg
  have hαF : α ∉ Set.range (algebraMap F E) := by
    rintro ⟨a, rfl⟩
    apply hbt
    rw [← htop, eq_comm, IntermediateField.adjoin_simple_eq_bot_iff]
    exact IntermediateField.algebraMap_mem _ a
  have hf00 : f0 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf0
    exact hαF ⟨0, by rw [map_zero, (pow_eq_zero_iff hl.ne_zero).1 hf0.symm]⟩
  let fu : Fˣ := Units.mk0 f0 hf00
  obtain ⟨D, hD⟩ := hdiv f0 hf00
  have hfu : fu ∈ twU κ F D.support l := ⟨D, hD, fun V hV => by
    rw [Finsupp.notMem_support_iff.1 hV]; exact dvd_zero _⟩
  have hnot : fu ∉ twPow F l := by
    rintro ⟨u, hu⟩
    have hu' : (u : F) ^ l = f0 := by
      have := congrArg Units.val hu; simpa [fu] using this
    have hu0 : algebraMap F E (u : F) ≠ 0 := by simp
    have hxi : (α / algebraMap F E (u : F)) ^ l = 1 := by
      rw [div_pow, ← map_pow, hu', ← hf0, div_self ((_root_.map_ne_zero _).2 hf00)]
    obtain ⟨i, -, hi⟩ := hζE.eq_pow_of_pow_eq_one hxi
    apply hαF
    refine ⟨algebraMap κ F ζ ^ i * (u : F), ?_⟩
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hi, div_mul_cancel₀ _ hu0]
  have hgN : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg hg0
  have hH := kummerCoverHurwitzFormula_holds κ F D.support g.toNat l
    ⟨inferInstance, hF, by rw [hgN]; exact hg, hl.one_le, hl0⟩ hl fu hfu hnot D hD E α hf0.symm htop
  refine ⟨hH.1, fun gE hgE => ?_⟩
  have h1 := hH.2.1 gE hgE
  have hE0 := genus_nonneg_of_isFunField hH.1 hgE
  rw [hgN] at h1
  have hl2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
  have hc : (0 : ℤ) ≤ ((l : ℤ) - 1) * (((D.support.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℕ) : ℤ) :=
    mul_nonneg (by linarith) (by positivity)
  rcases le_or_gt g 0 with h | h
  · linarith
  · nlinarith
