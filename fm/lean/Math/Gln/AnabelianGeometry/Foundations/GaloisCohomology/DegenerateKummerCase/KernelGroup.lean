import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.Reduction

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K)

def kummerKerFieldSubgroupHyp : Prop :=
  ∀ m, ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
      (∀ x ∈ D.Omm m, ∀ y ∈ D.Omm m, x ≠ 0 → y ≠ 0 → HE.InKummerKernel p l D m x g →
        HE.InKummerKernel p l D m y g → HE.InKummerKernel p l D m (x * y) g) ∧
      (∀ x ∈ D.Omm m, x ≠ 0 → HE.InKummerKernel p l D m x g → HE.InKummerKernel p l D m x⁻¹ g) ∧
      (∀ x ∈ D.Omm m, x ≠ 0 → ∀ N, 1 ≤ N → HE.InKummerKernel p l D m (x ^ N) g → HE.InKummerKernel p l D m x g) ∧
      (∀ c ∈ D.Omm m, c ∈ HE.algebraicConstants p D → c ≠ 0 → HE.InKummerKernel p l D m c g)

def kummerKerGaloisSubgroupHyp : Prop :=
  ∀ m, ∀ x ∈ D.Omm m, x ≠ 0 →
      (∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        ∀ h ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        HE.InKummerKernel p l D m x g → HE.InKummerKernel p l D m x h → HE.InKummerKernel p l D m x (g * h)) ∧
      (∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        HE.InKummerKernel p l D m x g → HE.InKummerKernel p l D m x g⁻¹) ∧
      (∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup, ∀ N, 1 ≤ N →
        HE.InKummerKernel p l D m x (g ^ N) → HE.InKummerKernel p l D m x g) ∧
      (∀ s ∈ (D.Km m).fixingSubgroup, ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        HE.InKummerKernel p l D m x g → HE.InKummerKernel p l D m x (s * g * s⁻¹))

def kummerKerLevelIndepHyp : Prop :=
  ∀ m m', m ≤ m' → ∀ x ∈ D.Omm m, x ≠ 0 →
      ∀ g ∈ HE.barPart (K := K) p (D.Km m').fixingSubgroup,
        (HE.InKummerKernel p l D m x g ↔ HE.InKummerKernel p l D m' x g)

theorem exists_pow_mem_fixingSubgroup_level (hOm : HE.OmAx l D) (m : ℕ) (g : HE.GK K) :
    ∃ N, 1 ≤ N ∧ g ^ N ∈ (D.Km m).fixingSubgroup := by
  have : FiniteDimensional K (D.Km m) := (hOm.2.2.2.2.2.2.2.1 m).1
  have : Normal K (D.Km m) := (hOm.2.2.2.2.2.2.2.1 m).2.to_normal
  have : Finite ((D.Km m) ≃ₐ[K] (D.Km m)) := inferInstance
  refine ⟨orderOf (AlgEquiv.restrictNormalHom (D.Km m) g), orderOf_pos _, ?_⟩
  rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]

theorem pow_of_mem_barPart (m : ℕ) (g : HE.GK K)
    (hg : g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup) (N : ℕ) :
    g ^ N ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
  ⟨Subgroup.pow_mem _ hg.1 N, pow_fixes_kSet p g hg.2 N⟩

theorem kummerClassVanishes_of_level (hOm : HE.OmAx l D) (h2 : kummerKerGaloisSubgroupHyp p l D)
    (h3 : kummerKerLevelIndepHyp p l D) (x : D.Om) (hx0 : x ≠ 0) (m m₀ : ℕ) (hxm : x ∈ D.Omm m)
    (hxm₀ : x ∈ D.Omm m₀) (hz : HE.KummerClassVanishes p l D m₀ x) : HE.KummerClassVanishes p l D m x := by
  have hmono : Monotone D.Omm := hOm.2.1
  have hKmono : Monotone D.Km := hOm.2.2.2.2.2.2.1
  have hxM : x ∈ D.Omm (max m m₀) := hmono (le_max_left _ _) hxm
  have hup : HE.KummerClassVanishes p l D (max m m₀) x := by
    intro g hg
    have hg' : g ∈ HE.barPart (K := K) p (D.Km m₀).fixingSubgroup :=
      ⟨IntermediateField.fixingSubgroup_antitone (hKmono (le_max_right _ _)) hg.1, hg.2⟩
    exact (h3 m₀ _ (le_max_right _ _) x hxm₀ hx0 g hg).1 (hz g hg')
  intro g hg
  obtain ⟨N, hN, hgN⟩ := exists_pow_mem_fixingSubgroup_level l D hOm (max m m₀) g
  have hgNb : g ^ N ∈ HE.barPart (K := K) p (D.Km (max m m₀)).fixingSubgroup :=
    ⟨hgN, pow_fixes_kSet p g hg.2 N⟩
  have h1' := (h3 m _ (le_max_left _ _) x hxm hx0 _ hgNb).2 (hup _ hgNb)
  exact (h2 m x hxm hx0).2.2.1 g hg N hN h1'

theorem kummerClassVanishes_of_le (hOm : HE.OmAx l D) (h3 : kummerKerLevelIndepHyp p l D) (x : D.Om) (hx0 : x ≠ 0) (m₀ M : ℕ)
    (hle : m₀ ≤ M) (hxm₀ : x ∈ D.Omm m₀) (hz : HE.KummerClassVanishes p l D m₀ x) : HE.KummerClassVanishes p l D M x := by
  intro g hg
  have hg' : g ∈ HE.barPart (K := K) p (D.Km m₀).fixingSubgroup :=
    ⟨IntermediateField.fixingSubgroup_antitone ((hOm.2.2.2.2.2.2.1 : Monotone D.Km) hle) hg.1,
      hg.2⟩
  exact (h3 m₀ M hle x hxm₀ hx0 g hg).1 (hz g hg')

def kummerTrivialUnits (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D) : Subgroup D.Omˣ where
  carrier := {x | ∃ m, (x : D.Om) ∈ D.Omm m ∧ HE.KummerClassVanishes p l D m x}
  one_mem' := ⟨0, (D.Omm 0).one_mem, fun g hg =>
    (h1 0 g hg).2.2.2 1 (D.Omm 0).one_mem ⟨1, le_rfl, one_pow _⟩ one_ne_zero⟩
  mul_mem' := by
    rintro x y ⟨m₁, hx, hzx⟩ ⟨m₂, hy, hzy⟩
    have hmono : Monotone D.Omm := hOm.2.1
    refine ⟨max m₁ m₂, ?_, fun g hg => ?_⟩
    · rw [Units.val_mul]
      exact (D.Omm _).mul_mem (hmono (le_max_left _ _) hx) (hmono (le_max_right _ _) hy)
    · rw [Units.val_mul]
      exact (h1 _ g hg).1 _ (hmono (le_max_left _ _) hx) _ (hmono (le_max_right _ _) hy)
        x.ne_zero y.ne_zero
        (kummerClassVanishes_of_le p l D hOm h3 _ x.ne_zero m₁ _ (le_max_left _ _) hx hzx g hg)
        (kummerClassVanishes_of_le p l D hOm h3 _ y.ne_zero m₂ _ (le_max_right _ _) hy hzy g hg)
  inv_mem' := by
    rintro x ⟨m, hx, hzx⟩
    refine ⟨m, ?_, fun g hg => ?_⟩
    · rw [Units.val_inv_eq_inv_val]; exact (D.Omm m).inv_mem hx
    · rw [Units.val_inv_eq_inv_val]; exact (h1 m g hg).2.1 _ hx x.ne_zero (hzx g hg)

theorem mem_kummerTrivialUnits_iff (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h2 : kummerKerGaloisSubgroupHyp p l D)
    (h3 : kummerKerLevelIndepHyp p l D) (x : D.Omˣ) (m : ℕ) (hxm : (x : D.Om) ∈ D.Omm m) :
    x ∈ kummerTrivialUnits p l D hOm h1 h3 ↔ HE.KummerClassVanishes p l D m x := by
  constructor
  · rintro ⟨m₀, hxm₀, hz⟩
    exact kummerClassVanishes_of_level p l D hOm h2 h3 _ x.ne_zero m m₀ hxm hxm₀ hz
  · intro hz; exact ⟨m, hxm, hz⟩

theorem mem_kummerTrivialUnits_of_pow_mem (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h2 : kummerKerGaloisSubgroupHyp p l D)
    (h3 : kummerKerLevelIndepHyp p l D) (x : D.Omˣ) (N : ℕ) (hN : 1 ≤ N)
    (hx : x ^ N ∈ kummerTrivialUnits p l D hOm h1 h3) : x ∈ kummerTrivialUnits p l D hOm h1 h3 := by
  obtain ⟨m, hxm⟩ := hOm.2.2.1 (x : D.Om)
  have hxNm : ((x ^ N : D.Omˣ) : D.Om) ∈ D.Omm m := by
    rw [Units.val_pow_eq_pow_val]; exact (D.Omm m).pow_mem hxm N
  rw [mem_kummerTrivialUnits_iff p l D hOm h1 h2 h3 _ m hxNm] at hx
  rw [mem_kummerTrivialUnits_iff p l D hOm h1 h2 h3 _ m hxm]
  intro g hg
  have := hx g hg
  rw [Units.val_pow_eq_pow_val] at this
  exact (h1 m g hg).2.2.1 _ hxm x.ne_zero N hN this

end G
end PadicSections
