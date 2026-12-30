import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.ParameterOfClass
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O}

theorem mem_compatibleSystems_iff {l : ℕ} {M : Type} [AddCommGroup M] (y : ℕ → M) : y ∈ CompatibleDivisionSequences l M ↔ ∀ n, l • y (n + 1) = y n := by
  simp only [CompatibleDivisionSequences, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
    sub_eq_zero, funext_iff, Pi.smul_apply]
  rfl

theorem point_map_zero₂ (C : PolarGapLaurentChart D S K) {t : S} {γ : C.toCe.Q → Pt t} (hGa : ReadsClassesAsPointsNearZero C t γ) : γ 0 = 0 := by
  have := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at this
  simpa using this

theorem point_map_nsmul (C : PolarGapLaurentChart D S K) {t : S} {γ : C.toCe.Q → Pt t} (hGa : ReadsClassesAsPointsNearZero C t γ) {g : C.toCe.Q}
    (hg : g ∈ C.toCe.G 1) (m : ℕ) : γ (m • g) = m • γ g := by
  induction m with
  | zero => simp [point_map_zero₂ C hGa]
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, hGa.2.1 _ (nsmul_mem hg m) _ hg, ih]

def SystemPointsHom {l : ℕ} (C : PolarGapLaurentChart D S K) {t : S} (γ : C.toCe.Q → Pt t) (hGa : ReadsClassesAsPointsNearZero C t γ) :
    C.toCe.Z l →+ ℕ → Pt t where
  toFun g n := γ (C.toCe.at g n)
  map_zero' := by
    funext n; simp only [Ce.at]; exact point_map_zero₂ C hGa
  map_add' x y := by
    funext n
    exact hGa.2.1 _ (x.1 n).2 _ (y.1 n).2

theorem systemPointsHom_injective {l : ℕ} (C : PolarGapLaurentChart D S K) {t : S} (γ : C.toCe.Q → Pt t) (hGa : ReadsClassesAsPointsNearZero C t γ) :
    Function.Injective (SystemPointsHom (l := l) C γ hGa) := by
  intro x y h
  apply Subtype.ext; funext n; apply Subtype.ext
  exact hGa.1 (x.1 n).2 (y.1 n).2 (congrFun h n)

theorem mem_range_systemPointsHom {l : ℕ} (C : PolarGapLaurentChart D S K) {t : S} (γ : C.toCe.Q → Pt t) (hGa : ReadsClassesAsPointsNearZero C t γ) (y : ℕ → Pt t) :
    y ∈ Set.range (SystemPointsHom (l := l) C γ hGa) ↔ y ∈ CompatibleDivisionSequences l (Pt t) ∧ ∀ n, y n ∈ NearOriginSubgroup t 1 := by
  have himg := hGa.2.2.1 1 zero_le_one
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(mem_compatibleSystems_iff _).2 fun n => ?_, fun n => ?_⟩
    · have hx := (mem_compatibleSystems_iff (x.1)).1 x.2 n
      show l • γ (x.1 (n + 1)).1 = γ (x.1 n).1
      rw [← point_map_nsmul C hGa (x.1 (n + 1)).2, ← hx]; rfl
    · show _ ∈ (NearOriginSubgroup t 1 : Set (Pt t)); rw [← himg]; exact ⟨_, (x.1 n).2, rfl⟩
  · rintro ⟨hy, hE⟩
    have hg : ∀ n, ∃ g ∈ C.toCe.G 1, γ g = y n := fun n => by
      have : y n ∈ (NearOriginSubgroup t 1 : Set (Pt t)) := hE n; rw [← himg] at this; obtain ⟨g, hg, e⟩ := this; exact ⟨g, hg, e⟩
    choose g hg1 hgy using hg
    let z : ℕ → C.toCe.G 1 := fun n => ⟨g n, hg1 n⟩
    have hz : z ∈ CompatibleDivisionSequences l (C.toCe.G 1) := by
      rw [mem_compatibleSystems_iff]; intro n; apply Subtype.ext
      show l • g (n + 1) = g n
      apply hGa.1 (nsmul_mem (hg1 (n + 1)) l) (hg1 n)
      rw [point_map_nsmul C hGa (hg1 (n + 1)), hgy, hgy]
      exact (mem_compatibleSystems_iff y).1 hy n
    exact ⟨⟨z, hz⟩, funext fun n => hgy n⟩

end D
end PadicSections.G.LocalCurveModels
