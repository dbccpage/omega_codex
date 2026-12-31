import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.WordSubstitution
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

section dif
variable {F : Type} [Group F]

theorem dif_fun_sub {A : Type} [AddCommGroup A] : ∀ (l : List F) (h h' : F → A),
    dif l (fun z => h z - h' z) = dif l h - dif l h'
  | [], h, h' => rfl
  | v :: l, h, h' => by
    simp only [dif]
    rw [← dif_fun_sub l]
    congr 1; funext y; abel

theorem dif_fun_add {A : Type} [AddCommGroup A] : ∀ (l : List F) (h h' : F → A),
    dif l (fun z => h z + h' z) = dif l h + dif l h'
  | [], h, h' => rfl
  | v :: l, h, h' => by
    simp only [dif]
    rw [← dif_fun_add l]
    congr 1; funext y; abel

theorem dif_fun_map {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) :
    ∀ (l : List F) (h : F → A), dif l (fun z => φ (h z)) = φ (dif l h)
  | [], h => rfl
  | v :: l, h => by
    simp only [dif]
    rw [← dif_fun_map φ l]
    congr 1; funext y; rw [map_sub]

theorem dif_fun_zero {A : Type} [AddCommGroup A] : ∀ (l : List F), dif l (fun _ : F => (0 : A)) = 0
  | [] => rfl
  | v :: l => by simp only [dif, sub_self]; exact dif_fun_zero l

theorem dif_fun_sum {A ι : Type} [AddCommGroup A] (s : Finset ι) :
    ∀ (l : List F) (h : ι → F → A), dif l (fun z => ∑ i ∈ s, h i z) = ∑ i ∈ s, dif l (h i)
  | [], h => rfl
  | v :: l, h => by
    simp only [dif]
    rw [← dif_fun_sum s l]
    congr 1; funext y; rw [Finset.sum_sub_distrib]

theorem dif_const_mul {A : Type} [Ring A] (c : A) (l : List F) (h : F → A) :
    dif l (fun z => c * h z) = c * dif l h :=
  dif_fun_map (AddMonoidHom.mulLeft c) l h

theorem dif_cons {A : Type} [AddCommGroup A] (v : F) (l : List F) (h : F → A) :
    dif (v :: l) h = dif l (fun z => h (v * z)) - dif l h :=
  dif_fun_sub l _ _

end dif

variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {R : ℕ}
  {b : Fin R → (⊤ : Subgroup F)} {μ : F → List (Fin R) → ℤ_[p]}

theorem magnus_mul_sub_eq_sum (hμ : IsMagnusSeries₂ p b μ) (v z : F) (w : List (Fin R)) :
    μ (v * z) w - μ z w =
      ∑ k ∈ Finset.range w.length, μ v (w.take (k + 1)) * μ z (w.drop (k + 1)) := by
  rw [hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ']
  simp [hμ.2.1]

theorem denseSubmonoid_low (hμ : IsMagnusSeries₂ p b μ) : ∀ (l : List F) (w : List (Fin R)) (y : F), w.length < l.length →
    dif l (fun z => μ (z * y) w) = 0
  | [], w, y, h => by simp at h
  | v :: l, w, y, h => by
    simp only [dif]
    have e : (fun z => μ (v * z * y) w - μ (z * y) w) = fun z =>
        ∑ k ∈ Finset.range w.length, μ v (w.take (k + 1)) * μ (z * y) (w.drop (k + 1)) := by
      funext z; rw [mul_assoc]; exact magnus_mul_sub_eq_sum p hμ v (z * y) w
    rw [e, dif_fun_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [dif_const_mul, denseSubmonoid_low hμ l _ y, mul_zero]
    simp only [List.length_cons] at h
    simp only [Finset.mem_range] at hk
    simp only [List.length_drop]
    omega

theorem magnus_generator_mul_sub (hμ : IsMagnusSeries₂ p b μ) (i : Fin R) (z : F) (j : Fin R) (u : List (Fin R)) :
    μ ((b i : F) * z) (j :: u) - μ z (j :: u) = if j = i then μ z u else 0 := by
  rw [magnus_mul_sub_eq_sum p hμ, List.length_cons, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero]
  · by_cases hj : j = i <;> simp [hμ.2.2.2, wordSeriesOnePlusX, hj]
  · intro k hk
    simp only [Finset.mem_range] at hk
    have : u.take (k + 1) ≠ [] := by
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      exact ⟨by omega, fun h0 => by simp [h0] at hk⟩
    simp [hμ.2.2.2, wordSeriesOnePlusX, this]

theorem dif_bw_magnus_coordinate (hμ : IsMagnusSeries₂ p b μ) : ∀ (w' w : List (Fin R)),
    dif (bw b w') (fun y => μ y w) = if w = w' then 1 else 0
  | [], w => by
    show μ 1 w = _
    rw [AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_mu_one p hμ]; rfl
  | i :: w', [] => by
    show dif (bw b w') (fun z => μ ((b i : F) * z) [] - μ z []) = _
    simp only [hμ.2.1, sub_self, dif_fun_zero]; simp
  | i :: w', j :: u => by
    show dif (bw b w') (fun z => μ ((b i : F) * z) (j :: u) - μ z (j :: u)) = _
    simp only [magnus_generator_mul_sub p hμ]
    by_cases hj : j = i
    · simp only [hj, if_true, dif_bw_magnus_coordinate hμ w' u, List.cons.injEq, true_and]
    · simp only [hj, if_false, dif_fun_zero, List.cons.injEq, false_and]

theorem pol0_aux : MagnusCoordinateDifferences p := fun _ _ _ _ _ _ hμ => ⟨denseSubmonoid_low p hμ, fun w w' => dif_bw_magnus_coordinate p hμ w' w⟩

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
