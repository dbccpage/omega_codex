import Gln.ForMathlib.WittJet.Basic
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittVector

attribute [local instance] gradedMonoid_weightLE gradedMonoid_weightGE

noncomputable section

namespace WittJet

variable {ι κ μ : Type*} {p : ℕ} [Fact p.Prime] {K S T : Type*} [CommRing K] [CommRing S]
  [CommRing T] [Algebra K S]

abbrev valueAt (z : ι → WittVector p S) : MvPolynomial ι (WittVector p K) → WittVector p S :=
  eval₂ (WittVector.map (algebraMap K S)) z

def pullback (dep : ι → ℕ) (dep' : κ → ℕ) (Ξ : κ → MvPolynomial ι (WittVector p S)) :
    JetRing K dep' →ₐ[K] JetRing S dep :=
  eval K dep' fun c => valueAt (genericWittPoint p S dep) (Ξ c)

variable {dep : ι → ℕ} {dep' : κ → ℕ} {n : ℕ} {f : MvPolynomial ι (WittVector p S)}
  {Ξ : κ → MvPolynomial ι (WittVector p S)}

section Eval

variable [Algebra S T]

theorem truncate_map_eval_valueAt (hn : ∀ l ∈ f.vars, n ≤ dep l) (z : ι → WittVector p T) :
    truncate n (WittVector.map (eval S dep z).toRingHom (valueAt (genericWittPoint p S dep) f)) =
      truncate n (valueAt z f) := by
  simp only [eval₂_comp_left]
  refine eval₂Hom_congr' ?_ (fun l hl _ => ?_) rfl
  · ext a j
    simp
  · ext j
    simp [genericWittPoint, j.2.trans_le (hn l hl)]

variable [Algebra K T] [IsScalarTower K S T]

theorem map_valueAt (w : ι → WittVector p S) (q) :
    (valueAt (K := K) w q).map (algebraMap S T) = valueAt (WittVector.map (algebraMap S T) ∘ w) q :=
  (eval₂_comp_left ..).trans <| congrArg (eval₂ · _ q) <| by
    ext a j
    simp [← IsScalarTower.algebraMap_apply]

theorem eval_pullback (depth_le : ∀ c l, dep' c ≤ dep l) (z : ι → WittVector p T)
    (P : JetRing K dep') :
    eval S dep z (pullback dep dep' Ξ P) = eval K dep' (fun c => valueAt z (Ξ c)) P :=
  apply_eval_of_truncate_eq ((eval S dep z).restrictScalars K)
    (fun c => truncate_map_eval_valueAt (fun l _ => depth_le c l) z) P

theorem pullback_pullback (χ : ι → MvPolynomial μ (WittVector p S)) (P : JetRing K fun _ : κ => n) :
    pullback (fun _ : μ => n) (fun _ : ι => n) χ (pullback _ _ Ξ P) =
      pullback _ _ (fun c => aeval χ (Ξ c)) P := by
  rw [pullback, eval_pullback fun _ _ => le_rfl]
  refine congrArg (fun z => eval K _ z P) (funext fun c => ?_)
  exact (eval₂Hom_bind₁ _ _ χ (Ξ c)).symm

theorem pullback_X_left (P : JetRing K dep) :
    pullback dep dep (X : ι → MvPolynomial ι (WittVector p K)) P = P := by
  simpa [pullback] using eval_genericWittPoint P

end Eval

section Weight

variable {M : Type*} [AddCommMonoid M] {ω : ι → M} {ω' : κ → M} {c : M} {P : JetRing K dep'}

theorem _root_.MvPolynomial.weightedHomogeneousComponent_mem_restrictSupport {σ R Γ : Type*}
    [CommSemiring R] [AddCommMonoid Γ] {S : Set (σ →₀ ℕ)} {P : MvPolynomial σ R}
    (hP : P ∈ restrictSupport R S) (w : σ → Γ) (γ : Γ) :
    weightedHomogeneousComponent w γ P ∈ restrictSupport R S := by
  classical
  rw [mem_restrictSupport_iff, support_weightedHomogeneousComponent]
  exact fun α hα ↦ hP (Finset.mem_of_mem_filter α hα)

variable [PartialOrder M] [IsOrderedCancelAddMonoid M]

theorem pullback_mem_weightLE (hΞ : ∀ c, Ξ c ∈ weightLE _ ω (ω' c))
    (hP : P ∈ weightLE K (coordWeight p dep' ω') c) :
    pullback dep dep' Ξ P ∈ weightLE S (coordWeight p dep ω) c := by
  let 𝒜 := weightLE S (coordWeight p dep ω)
  have mono : Monotone 𝒜 := fun _ _ ↦ weightLE_mono
  have value (i) : (valueAt (genericWittPoint p S dep) (Ξ i)).IsIsobaricBelow 𝒜 (dep' i) (ω' i) :=
    isIsobaricBelow_eval₂ mono (.id _) (fun l ↦ isIsobaricBelow_genericWittPoint fun j ↦
      X_mem_weightLE (w := coordWeight p dep ω) ⟨l, j⟩) (hΞ i)
  have const (a : K) : C (algebraMap K S a) ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 _
  exact eval₂_mem_of_mem_weightLE 𝒜 mono const (fun v ↦ value v.1 v.2 v.2.isLt) hP

theorem pullback_mem_totalWeightLE {k d : ℕ} (hΞ : ∀ c, (Ξ c).totalDegree ≤ k)
    (hP : P ∈ totalWeightLE p K dep' d) : pullback dep dep' Ξ P ∈ totalWeightLE p S dep (d * k) :=
  pullback_mem_weightLE (fun c ↦ mem_weightLE_one_iff_totalDegree_le.2 (hΞ c))
    (mem_weightLE_const_of_mem_totalWeightLE k.zero_le hP)

theorem pullback_mem_weightGE (hΞ : ∀ c, Ξ c ∈ weightGE _ ω (ω' c))
    (hP : P ∈ weightGE K (coordWeight p dep' ω') c) :
    pullback dep dep' Ξ P ∈ weightGE S (coordWeight p dep ω) c :=
  pullback_mem_weightLE (M := Mᵒᵈ) hΞ hP

end Weight

end WittJet
