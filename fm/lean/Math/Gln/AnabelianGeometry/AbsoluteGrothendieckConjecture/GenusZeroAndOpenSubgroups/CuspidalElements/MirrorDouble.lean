import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOrthogonality.BothSides
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.SectionRetraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspOrthogonality.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspidalElements
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem prod_commutator_rev_swap_eq_one {Q : Type} [Group Q] {g : ℕ} (a b : Fin g → Q)
    (h : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) :
    (List.ofFn fun i : Fin g => b i.rev * a i.rev * (b i.rev)⁻¹ * (a i.rev)⁻¹).prod = 1 := by
  have h1 : ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod)⁻¹ = 1 := by rw [h, inv_one]
  rw [List.prod_inv_reverse, List.map_ofFn, ← SurfaceGroupDouble.dbl_ofFn_rev] at h1
  rw [← h1]
  congr 2
  funext j
  simp only [Function.comp]
  group

theorem surfSys_rev_swap {D : Type} [Group D] [TopologicalSpace D] {V : Subgroup D} {g : ℕ}
    {a b : Fin g → V} (h : SurfSys p V g a b) :
    SurfSys p V g (fun j => b j.rev) (fun j => a j.rev) := by
  obtain ⟨h2, hrel, hU⟩ := h
  refine ⟨h2, prod_commutator_rev_swap_eq_one a b hrel, ?_⟩
  intro P _ _ hP α β hαβ
  obtain ⟨t, ⟨ht, hta, htb⟩, hu⟩ := hU P hP (fun j => β j.rev) (fun j => α j.rev)
    (prod_commutator_rev_swap_eq_one α β hαβ)
  refine ⟨t, ⟨ht, fun j => ?_, fun j => ?_⟩, ?_⟩
  · simpa using htb j.rev
  · simpa using hta j.rev
  · rintro t' ⟨ht', h1, h2'⟩
    exact hu t' ⟨ht', fun j => by simpa using h2' j.rev, fun j => by simpa using h1 j.rev⟩

theorem om_mirror_eq_neg {D : Type} [Group D] {V : Subgroup D} {g : ℕ} (a b : Fin g → V)
    (l l' : D → ℤ_[p]) :
    om p (fun j => b j.rev) (fun j => a j.rev) l l' = - om p a b l l' := by
  unfold om
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
  simp only [Fin.revPerm_apply]
  ring

theorem isHom_top_map_inv {D : Type} [Group D] [TopologicalSpace D] {l : D → ℤ_[p]}
    (hl : IsHom p ⊤ l) (a : D) : l a⁻¹ = - l a := by
  have h1 : l 1 = 0 := by
    have := hl.2 1 (Subgroup.mem_top _) 1 (Subgroup.mem_top _)
    rw [mul_one] at this
    linear_combination -this
  have h2 := hl.2 a⁻¹ (Subgroup.mem_top _) a (Subgroup.mem_top _)
  rw [inv_mul_cancel, h1] at h2
  linear_combination -h2

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {n G : ℕ}

theorem double_mirror {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F}
    {t : Fin n → D} {c0 : Fin n} (hD : Dbl p x A B i i' r t c0) :
    Dbl p x (fun j => B j.rev) (fun j => A j.rev) i' i r (fun c => (t c)⁻¹) c0 := by
  obtain ⟨hP, hS, hi, hi', hr, hri, hri', ht0, hrel, hU, hF⟩ := hD
  refine ⟨hP, surfSys_rev_swap p hS, hi', hi, hr, hri', hri, by simp [ht0], fun c => ?_, ?_, ?_⟩
  · rw [hrel c]; group
  · intro P _ _ _ _ _ _ hPP u u' τ hu hu' hτ0 hτ
    obtain ⟨h, ⟨hc, h1, h2, h3⟩, huq⟩ := hU P hPP u' u (fun c => (τ c)⁻¹) hu' hu (by simp [hτ0])
      (fun c => by rw [hτ c]; group)
    refine ⟨h, ⟨hc, h2, h1, fun c => by rw [map_inv, h3, inv_inv]⟩, ?_⟩
    rintro h' ⟨hc', h1', h2', h3'⟩
    refine huq h' ⟨hc', h2', h1', fun c => ?_⟩
    have := h3' c
    rw [map_inv] at this
    rw [← this, inv_inv]
  · intro l l' hl hl' hk' hk
    rw [om_mirror_eq_neg, hF l l' hl hl' hk hk', neg_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hrel c, ActionOnDouble.phi_conj p hl, isHom_top_map_inv p hl']
    ring

theorem isLift_of_isLift_conj {W : Subgroup D} {c y : D} (s : D) (h : IsLift W (s * c * s⁻¹) y) :
    IsLift W c y := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t * s, ?_⟩
  rw [ht, show t * (s * c * s⁻¹) * t⁻¹ = t * s * c * (t * s)⁻¹ by group]
end

theorem mirrorLiftsDescend_holds : OrthogonalWeightsDouble.mirrorLiftsDescend p := by
  intro F _ _ _ _ _ _ g n α β x hPF hM D _ _ _ _ _ _ G A B i i' r t c0 hD
  exact (CuspGroups₂.grp_main p F g n α β x hPF hM D G _ _ i' i r _ c0 (double_mirror p hD)).2.2

theorem mirrorSide_holds : MirrorSide p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD hn
  have hPF : ProP p F := hM.1.2.2.1
  have hD' := double_mirror p hD
  obtain ⟨g1, g2, -⟩ := CuspGroups₂.grp_main p F g n α β x hPF hM.2.1 D G _ _ i' i r _ c0 hD'
  have hO := ORC.cusp_lifts_orthogonal p F g n α β x hPF hM.2.1 D G _ _ i' i r _ c0 hD' hn
  refine ⟨g1, g2, fun b y => ?_, ?_⟩
  · obtain ⟨o1, o2⟩ := hO b y
    have hrel := hD.2.2.2.2.2.2.2.2.1 b
    constructor
    · intro W hWn hWo g' a' b' hS z z' hz hz'
      exact o1 W hWn hWo g' a' b' hS z z' hz (isLift_of_isLift_conj (t b) (by rwa [← hrel]))
    · intro W hWn hWo g' a' b' hS z z' hz hz'
      exact o2 W hWn hWo g' a' b' hS z z' (isLift_of_isLift_conj (t b) (by rwa [← hrel])) hz'
  · intro c c' w w' hw hw' hww
    exact OrthogonalWeightsDouble.weights_orthogonal_in_double_mirror p (CuspGroups₂.grp_main p) (mirrorLiftsDescend_holds p)
      (ActionOnDouble.actionExtendsWithConjugator_of_localVanishing p (CuspGroups₂.loc_main_of p (SurfaceGroupDouble.dbl_main p))) H0 F ρ g n α β x hM D G A B i i' r
      t c0 hD (fun h1 => by omega) c c' w w' hw hw' hww

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspidalElements
