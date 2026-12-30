import Gln.ForMathlib.WittJet.Order
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial

attribute [local instance] gradedMonoid_weightLE

noncomputable section

namespace WittJet

open WittVector

variable {ι κ : Type*}

def levelWeight (p : ℕ) (dep : ι → ℕ) : WittIndex dep → ℕ := fun v :
    WittIndex dep => v.2 * p ^ (v.2 : ℕ)

variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K]

section Family

variable {S : Type*} [CommRing S] [Algebra K S] [CharP S p] {𝒜 : ℕ → Submodule K S}
  [SetLike.GradedMonoid 𝒜] {i j c : ℕ} {y : WittVector p S}

variable (p 𝒜 j i) in
def shiftedIsobaric : Submodule ℤ (WittVector p S) :=
  isobaricBelow p (j + 1) 𝒜 i ⊓ (RingHom.ker (truncate i)).restrictScalars ℤ

instance : SetLike.GradedMonoid (shiftedIsobaric p 𝒜 · j) where
  one_mem := ⟨.one, funext nofun⟩
  mul_mem _ _ _ _ hx hy :=
    ⟨hx.1.mul hy.1, SetLike.mul_mem_graded (A := fun i ↦ RingHom.ker (truncate i)) hx.2 hy.2⟩

local notation "L" =>
  Algebra.adjoin ℤ (SetLike.coe (SetLike.homogeneousSubmonoid (shiftedIsobaric p 𝒜 · j)))

theorem coeff_mem_of_mem_adjoin (mono : Monotone 𝒜) (hy : y ∈ L) :
    y.coeff j ∈ 𝒜 (p ^ j • j) := by
  have le : Subalgebra.toSubmodule L ≤ isobaricBelow p (j + 1) 𝒜 j := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    rintro y ⟨i, isobaric, shifted⟩
    obtain le | lt := le_or_gt i j
    · exact isobaricBelow_mono mono le isobaric
    · exact fun a ha ↦ (mem_ker_truncate ..).1 shifted a (by omega) ▸ zero_mem _
  exact le hy j j.lt_succ_self

theorem mem_adjoin_of_coeff_mem (hy : ∀ a : ℕ, y.coeff a ∈ 𝒜 (p ^ a • a))
    (zero : ∀ a ≥ i, y.coeff a = 0) : y ∈ L := by
  have sum_eq : ∑ a ∈ .range i, select (· = a) y = y := by
    ext b
    rw [sum_coeff_eq_coeff_sum _ fun _ ↦ ⟨by simp +contextual [select]⟩]
    simpa [select, eq_comm] using zero b
  refine sum_eq ▸ sum_mem fun a _ ↦ Algebra.subset_adjoin ⟨a, fun b _ ↦ ?isobaric, ?shifted⟩
  case isobaric => simpa [select, ite_mem] using fun eq : b = a ↦ eq ▸ hy b
  case shifted => exact (mem_ker_truncate ..).2 fun b lt ↦ by simp [select, lt.ne]

end Family

variable [CharP K p]

theorem pullback_mem_weightLE_levelWeight {dep : ι → ℕ} {dep' : κ → ℕ}
    (Ξ : κ → MvPolynomial ι (WittVector p K)) {F : JetRing K dep'} {s : ℕ}
    (hF : F ∈ weightLE K (levelWeight p dep') s) :
    pullback dep dep' Ξ F ∈ weightLE K (levelWeight p dep) s := by
  let 𝒜 := weightLE K (levelWeight p dep)
  have mono : Monotone 𝒜 := fun _ _ ↦ weightLE_mono
  let x := genericWittPoint p K dep
  have coeff_mem (l) (a : ℕ) : (x l).coeff a ∈ 𝒜 (p ^ a • a) := by
    by_cases lt : a < dep l
    · rw [show (x l).coeff a = X ⟨l, a, lt⟩ from dif_pos lt]
      exact mono (mul_comm a (p ^ a)).le (X_mem_weightLE (⟨l, a, lt⟩ : Σ l, Fin (dep l)))
    · rw [show (x l).coeff a = 0 from dif_neg lt]
      exact Submodule.zero_mem _
  have value_mem (f) (j : ℕ) : (eval₂ (WittVector.map C) x f).coeff j ∈ 𝒜 (p ^ j • j) := by
    refine coeff_mem_of_mem_adjoin mono (eval₂_mem (fun _ _ ↦ ?const) fun l ↦ ?generic)
    case const => exact Algebra.subset_adjoin ⟨0, .const _, funext nofun⟩
    case generic =>
      exact mem_adjoin_of_coeff_mem (coeff_mem l) fun a le ↦ dif_neg (le.not_gt : ¬ a < dep l)
  exact aeval_mem_of_mem_weightLE 𝒜 mono (fun v ↦ mono (mul_comm ..).le (value_mem (Ξ v.1) v.2)) hF

end WittJet
