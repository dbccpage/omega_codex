import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.NormaliserOpenGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.ClosedGroupPair

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Classical in
def inertiaCoboundary₂AtEveryPrime (X : CtxAtEveryPrime p) (v : X.F) : padicInertiaSubgroup p → X.F := fun τ => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1

theorem inertiaCoboundary_of_mem₂_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) {τ : padicInertiaSubgroup p} (h : τ ∈ X.H0) : inertiaCoboundary₂AtEveryPrime p X v τ = v⁻¹ * X.ρ ⟨τ, h⟩ v := by
  simp [inertiaCoboundary₂AtEveryPrime, h]

theorem rho_one_apply₄_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) (h : (1 : padicInertiaSubgroup p) ∈ X.H0) : X.ρ ⟨1, h⟩ v = v := by
  rw [show (⟨1, h⟩ : X.H0) = 1 from rfl, map_one]
  rfl

theorem continuousOn_inertiaCoboundary₂_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) : ContinuousOn (inertiaCoboundary₂AtEveryPrime p X v) X.H0 := by
  have hA : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
  rw [continuousOn_iff_continuous_domRestrict]
  have he : Set.domRestrict (X.H0 : Set (padicInertiaSubgroup p)) (inertiaCoboundary₂AtEveryPrime p X v) = fun τ : X.H0 => v⁻¹ * X.ρ τ v := by
    funext τ
    simp [Set.domRestrict, inertiaCoboundary₂AtEveryPrime]
  rw [he]
  exact continuous_const.mul (hA.comp (continuous_id.prodMk continuous_const))

def coboundaryMemSubgroupAtEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab) (v : X.F) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {τ | τ ∈ act.G ∧ ∃ h : τ ∈ X.H0, v⁻¹ * X.ρ ⟨τ, h⟩ v ∈ M.V}
  one_mem' := ⟨act.G.one_mem, X.H0.one_mem, by rw [rho_one_apply₄_atEveryPrime, inv_mul_cancel]; exact M.V.one_mem⟩
  mul_mem' := by
    rintro σ τ ⟨hσG, hσ, hσV⟩ ⟨hτG, hτ, hτV⟩
    refine ⟨act.G.mul_mem hσG hτG, X.H0.mul_mem hσ hτ, ?_⟩
    have e : X.ρ ⟨σ * τ, X.H0.mul_mem hσ hτ⟩ = X.ρ ⟨σ, hσ⟩ * X.ρ ⟨τ, hτ⟩ := by
      rw [← map_mul]; rfl
    rw [e, MulAut.mul_apply]
    have h2 : X.ρ ⟨σ, hσ⟩ (v⁻¹ * X.ρ ⟨τ, hτ⟩ v) ∈ M.V := (hP.2.1 ⟨σ, hσ⟩ hσG _).2 hτV
    have e2 : v⁻¹ * X.ρ ⟨σ, hσ⟩ (X.ρ ⟨τ, hτ⟩ v) =
        (v⁻¹ * X.ρ ⟨σ, hσ⟩ v) * X.ρ ⟨σ, hσ⟩ (v⁻¹ * X.ρ ⟨τ, hτ⟩ v) := by
      rw [map_mul, map_inv]; group
    rw [e2]
    exact M.V.mul_mem hσV h2
  inv_mem' := by
    rintro σ ⟨hσG, hσ, hσV⟩
    refine ⟨act.G.inv_mem hσG, X.H0.inv_mem hσ, ?_⟩
    have e : X.ρ ⟨σ⁻¹, X.H0.inv_mem hσ⟩ = (X.ρ ⟨σ, hσ⟩)⁻¹ := by rw [← map_inv]; rfl
    rw [e]
    refine (hP.2.1 ⟨σ, hσ⟩ hσG _).1 ?_
    have e2 : X.ρ ⟨σ, hσ⟩ (v⁻¹ * (X.ρ ⟨σ, hσ⟩)⁻¹ v) = (v⁻¹ * X.ρ ⟨σ, hσ⟩ v)⁻¹ := by
      rw [map_mul, map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]; group
    rw [e2]
    exact M.V.inv_mem hσV

theorem isOpen_coboundaryMemSubgroup_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (v : X.F) : IsOpen (coboundaryMemSubgroupAtEveryPrime p X M act hP v : Set (padicInertiaSubgroup p)) := by
  have hS : IsOpen ((act.G : Set (padicInertiaSubgroup p)) ∩ ((X.H0 : Set (padicInertiaSubgroup p)) ∩ inertiaCoboundary₂AtEveryPrime p X v ⁻¹' M.V)) :=
    act.G_open.inter ((continuousOn_inertiaCoboundary₂_atEveryPrime p X v).isOpen_inter_preimage X.hyp.1.2.1 M.ex.1)
  have h1 : inertiaCoboundary₂AtEveryPrime p X v 1 ∈ M.V := by
    rw [inertiaCoboundary_of_mem₂_atEveryPrime p X v X.H0.one_mem, rho_one_apply₄_atEveryPrime, inv_mul_cancel]; exact M.V.one_mem
  refine Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset (hS.mem_nhds ⟨act.G.one_mem, X.H0.one_mem, h1⟩) ?_)
  rintro τ ⟨hG, h0, hu⟩
  exact ⟨hG, h0, by rwa [Set.mem_preimage, inertiaCoboundary_of_mem₂_atEveryPrime p X v h0] at hu⟩

theorem coboundaryMemSubgroup_le_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (v : X.F) : coboundaryMemSubgroupAtEveryPrime p X M act hP v ≤ X.H0 := fun τ h => h.2.1

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem step_proj_comm_sym_q_atEveryPrime {X : CtxAtEveryPrime p} {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'}
    (s : StepAtEveryPrime z z') (s1 : StepAtEveryPrime z1 z1') (t : TrAtEveryPrime z z1) (y' : SymAtEveryPrime M' M1')
    (hφ : ∀ v ∈ M'.V, y'.φ v = t.y.φ v) (a : M'.B) : s1.π (y'.q a) = t.y.q (s.π a) := by
  obtain ⟨-, -, act', c', up', U', hP', -, -⟩ := M'.ex
  obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a
  have hvM : v ∈ M.V := ((s.hV v).1 hv).1
  rw [← y'.hq v hv, ← s1.hπ _ (y'.bij.mapsTo hv), ← s.hπ v hv, ← t.y.hq v hvM, hφ v hv]

theorem transport_matrix_block_eq_atEveryPrime {X : CtxAtEveryPrime p} {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1}
    {z1' : PtAtEveryPrime M1'} (s : StepAtEveryPrime z z') (s1 : StepAtEveryPrime z1 z1') (t : TrAtEveryPrime z z1) (y' : SymAtEveryPrime M' M1')
    (N' : Matrix (Fin (M1'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) (hσ : y'.σ = t.y.σ)
    (hφ : ∀ v ∈ M'.V, y'.φ v = t.y.φ v) (hL' : y'.Lat z' z1' N') (hB : s.Blk s1 N')
    (l : Fin (M1.d + 1)) (j : Fin (M.d + 1)) : N' (s1.ι l) (s.ι j) = t.N l j := by
  set d : Fin (M.d + 1) → ℂ_[p] := fun j => t.N l j - N' (s1.ι l) (s.ι j) with hd
  have key : ∀ a' : M'.B, ∑ j, d j * t.y.σ • form (z'.c (s.ι j)) a' = 0 := by
    intro a'
    have h1 := hL'.2.2 (s1.ι l) a'
    rw [s1.hc, step_proj_comm_sym_q_atEveryPrime s s1 t y' hφ, t.lat.2.2, hσ] at h1
    simp only [← s.hc] at h1
    rw [sum_eq_sum_embedding_of_eq_zero s.ι (fun j' => N' (s1.ι l) j' * t.y.σ • form (z'.c j') a') (fun j' hj' => by
      rw [hB (s1.ι l) j' ⟨fun _ => hj', fun _ => ⟨l, rfl⟩⟩, zero_mul])] at h1
    have h2 := mul_left_cancel₀ (chi_ne_zero₂ t.y.σ) h1
    simp only [hd, sub_mul, Finset.sum_sub_distrib]
    rw [h2, sub_self]
  let g : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] t.y.σ⁻¹
  have hg1 : ∀ x : ℂ_[p], g (t.y.σ • x) = x := fun x => inv_smul_smul t.y.σ x
  have hlin := Fintype.linearIndependent_iff.1 (z'.c_ind.comp s.ι s.ι.injective) (fun j => g (d j)) (by
    funext i
    have h3 := congrArg g (key (Pi.single i 1))
    simp only [form_pi_single_one, map_sum, map_mul, hg1, map_zero] at h3
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h3) j
  have h4 : d j = 0 := (map_eq_zero g).1 hlin
  simp only [hd] at h4
  exact (sub_eq_zero.1 h4).symm

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Classical in
theorem lat_scaled_point_of_block_atEveryPrime {X : CtxAtEveryPrime p} {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1}
    {z1' : PtAtEveryPrime M1'} (s : StepAtEveryPrime z z') (s1 : StepAtEveryPrime z1 z1') (y' : SymAtEveryPrime M' M1')
    (N' : Matrix (Fin (M1'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) (n : ℕ)
    (hL : y'.Lat z' z1' N') (hB : s.Blk s1 N') : y'.Lat (s.pt n) (s1.pt n) N' := by
  refine ⟨hL.1, hL.2.1, fun l a => ?_⟩
  have h3 := hL.2.2 l a
  simp only [StepAtEveryPrime.pt, PtAtEveryPrime.scale, form_smul_left₃]
  rw [h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : N' l j = 0
  · simp [h0]
  · have hb : (l ∈ Set.range s1.ι ↔ j ∈ Set.range s.ι) := by
      by_contra hc
      exact h0 (hB l j (by tauto))
    by_cases hj : j ∈ Set.range s.ι
    · rw [if_pos (hb.2 hj), if_pos hj, one_mul, one_mul]
    · have hl : l ∉ Set.range s1.ι := fun h => hj (hb.1 h)
      rw [if_neg hl, if_neg hj, galois_smul_prime_pow_mul]
      ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ab_conj_eq_of_mem_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    M.ab (v * w * v⁻¹) = M.ab w := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  funext i
  have hI := hP.2.2.1 i
  have h1 := hI.2 _ (M.V.mul_mem hv hw) _ (M.V.inv_mem hv)
  have h2 := hI.2 _ hv _ hw
  have h3 := isHom_map_inv₅ p hI hv
  simp only at h1 h2 h3
  rw [h1, h2, h3]
  ring

open Classical in
def innerConjSymmetryAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : X.F) (hv : v ∈ M.V) : SymAtEveryPrime M M where
  φ := fun w => v * w * v⁻¹
  bij := by
    refine ⟨fun w hw => M.V.mul_mem (M.V.mul_mem hv hw) (M.V.inv_mem hv), fun w _ w' _ h => ?_,
      fun w hw => ⟨v⁻¹ * w * v, M.V.mul_mem (M.V.mul_mem (M.V.inv_mem hv) hw) hv, by group⟩⟩
    simpa using h
  mul := fun w _ w' _ => by group
  cont := ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  σ := 1
  u := fun τ => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1
  tw := by
    obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
    have hA : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
    refine ⟨act.G, act.G_open, hP.1, ?_, fun τ hτ => ?_⟩
    · have hc : ContinuousOn (fun τ : padicInertiaSubgroup p => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1)
          X.H0 := by
        rw [continuousOn_iff_continuous_domRestrict]
        have he : Set.domRestrict (X.H0 : Set (padicInertiaSubgroup p))
            (fun τ : padicInertiaSubgroup p => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1) =
            fun τ : X.H0 => v⁻¹ * X.ρ τ v := by
          funext τ
          simp [Set.domRestrict]
        rw [he]
        exact continuous_const.mul (hA.comp (continuous_id.prodMk continuous_const))
      exact hc.mono hP.1
    · simp only [dif_pos τ.2, Subtype.coe_eta]
      refine ⟨M.V.mul_mem (M.V.inv_mem hv) ((hP.2.1 τ hτ v).2 hv), τ, by simp, fun w _ => ?_⟩
      simp only [map_mul, map_inv]
      group
  q := LinearEquiv.refl ℤ_[p] M.B
  hq := fun w hw => ab_conj_eq_of_mem_atEveryPrime p M hv hw

theorem innerConjSymmetry_lat_one_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (v : X.F) (hv : v ∈ M.V) :
    (innerConjSymmetryAtEveryPrime p M v hv).Lat z z 1 := by
  refine ⟨fun l j => ?_, ⟨1, fun j l => ?_, by simp, by simp⟩, fun l a => ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · simp [innerConjSymmetryAtEveryPrime, chi_map_one₂, Matrix.one_apply]
    exact (one_smul (padicAbsGaloisGroup p) (form (z.c l) a)).symm

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ab_eq_zero_of_central₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    {κ : X.F} (hκ : κ ∈ M.V) (hc : ∀ w ∈ M.V, κ * w = w * κ) : M.ab κ = 0 :=
  Pr.ap_cen_atEveryPrime M act hP 0 hκ fun w hw => by simpa using hc w hw

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

end
