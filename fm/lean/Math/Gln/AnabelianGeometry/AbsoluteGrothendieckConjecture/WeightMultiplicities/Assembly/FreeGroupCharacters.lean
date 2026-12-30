import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UniversalCrossedHomomorphisms
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis AbsoluteGrothendieck.SenWeightsSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem free_basis_of_freeSys_top {d : ℕ} {v : Fin d → (⊤ : Subgroup F)} (hv : FreeSys p ⊤ d v) :
    basis_Free p F d (fun j => (v j : F)) :=
  basis_free_map p (Subgroup.topEquiv (G := F)) continuous_subtype_val
    (continuous_id.subtype_mk _) v hv

theorem character_modP_eq_zero_of_padicHom_eq_zero {d : ℕ} {v : Fin d → (⊤ : Subgroup F)} (hv : FreeSys p ⊤ d v) {r : F}
    (hr : ∀ l, IsHom p (⊤ : Subgroup F) l → l r = 0) (l : F → ZMod p) (hl : l ∈ locallyConstantHomsZMod p F) :
    l r = 0 := by
  obtain ⟨f, ⟨hf, hfv⟩, -⟩ := (free_basis_exists_homs p F ⊤ d v isOpen_univ hv).2.1
    (fun j => ((l (v j : F)).val : ℤ_[p]))
  let f' : F → ℤ_[p] := fun x => f ⟨x, Subgroup.mem_top x⟩
  have hc : Continuous f' := hf.1.comp (continuous_id.subtype_mk _)
  have hadd : ∀ x y, f' (x * y) = f' x + f' y := fun x y =>
    hf.2 ⟨x, Subgroup.mem_top x⟩ ⟨y, Subgroup.mem_top y⟩
  have h0 : f' r = 0 := hr f' ⟨hc.continuousOn, fun x _ y _ => hadd x y⟩
  have hlc : IsLocallyConstant (PadicInt.toZMod (p := p)) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, fun y hy => ?_⟩
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    rwa [Metric.mem_ball, dist_eq_norm] at hy
  have hm : (fun x => PadicInt.toZMod (f' x)) ∈ locallyConstantHomsZMod p F :=
    ⟨hlc.comp_continuous hc, fun x y => by simp only [hadd, map_add]⟩
  have hz := basis_free_zero p (free_basis_of_freeSys_top p hv) _ ((locallyConstantHomsZMod p F).sub_mem hl hm) (fun j => by
    have : f' (v j : F) = ((l (v j : F)).val : ℤ_[p]) := hfv j
    simp [this])
  have := congrFun hz r
  simpa [h0] using this
end

theorem oneRelator_is_surfaceGroup : NondegenerateOneRelatorIsSurfaceGroup p := by
  classical
  intro F _ _ _ _ _ _ d v r ε₁ ε₂ hP hv hd h1 h2 hr hdet
  have hfree := free_basis_of_freeSys_top p hv
  have hinv : ∀ l ∈ locallyConstantHomsZMod p F, l r⁻¹ = 0 := fun l hl => by
    have e1 := hl.2 r⁻¹ r
    have e0 := hl.2 1 1
    rw [inv_mul_cancel, character_modP_eq_zero_of_padicHom_eq_zero p hv hr l hl, add_zero] at e1
    rw [one_mul] at e0
    rw [← e1]
    simpa using e0
  have hε : ∀ i, ε₁ i ∈ locallyConstantHomsZMod p F := fun i => ⟨(h1 i).1, (h1 i).2.1⟩
  obtain ⟨g, α, β, s, hs, hM⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_main p (basis_main p) F hP d d 0 v
    (fun j => (v j : F)) ![r⁻¹] hv (add_zero d) hd
    (fun l hl h0 _ => basis_free_zero p hfree l hl h0)
    (fun l hl => by
      have e1 := hl.2 r⁻¹ (Subgroup.mem_top _) r (Subgroup.mem_top _)
      have e0 := hl.2 1 (Subgroup.mem_top _) 1 (Subgroup.mem_top _)
      rw [inv_mul_cancel, hr l hl, add_zero] at e1
      rw [one_mul] at e0
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Matrix.cons_val_zero]
      rw [← e1]
      simpa using e0)
    (fun l hl _ hH => by
      have hexp : ∀ x, l x = ∑ i, l (v i : F) * ε₁ i x := by
        have hm : (∑ i, l (v i : F) • ε₁ i) ∈ locallyConstantHomsZMod p F :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hε i)
        have hz := basis_free_zero p hfree _ ((locallyConstantHomsZMod p F).sub_mem hl hm) (fun j => by
          simp [Finset.sum_apply, (h1 _).2.2 j])
        intro x
        have := congrFun hz x
        simpa [Finset.sum_apply, sub_eq_zero] using this
      have hcol : ∀ j, ∑ i, l (v i : F) * ε₂ i j r = 0 := by
        intro j
        obtain ⟨T, hT, hTm, hT0⟩ := hH (ε₁ j) (hε j) (fun e => by
          fin_cases e
          exact hinv _ (hε j))
        have hTr : T r⁻¹ = 0 := hT0 0
        have hT1 : T 1 = 0 := by
          have e0 := hTm 1 1
          have l1 : l 1 = 0 := by simpa using hl.2 1 1
          rw [one_mul, l1, zero_mul, add_zero] at e0
          simpa using e0
        have hTr' : T r = 0 := by
          have e1 := hTm r⁻¹ r
          rw [inv_mul_cancel, hT1, hTr, hinv l hl, zero_mul, add_zero, zero_add] at e1
          exact e1.symm
        have hlc : IsLocallyConstant (fun x => ∑ i, l (v i : F) * ε₂ i j x) :=
          AbsoluteGrothendieck.DualityKoszulLatticeNorm.isLocallyConstant_finset_sum Finset.univ (fun i x => l (v i : F) * ε₂ i j x)
            (fun i => (h2 i j).1.comp fun y => l (v i : F) * y)
        have hm : (fun x => T x - ∑ i, l (v i : F) * ε₂ i j x) ∈ locallyConstantHomsZMod p F := by
          refine ⟨hT.sub hlc, fun x y => ?_⟩
          simp only [hTm, (h2 _ j).2.1, mul_add, Finset.sum_add_distrib]
          rw [hexp x, Finset.sum_mul]
          simp only [mul_assoc]
          ring
        have := character_modP_eq_zero_of_padicHom_eq_zero p hv hr _ hm
        simp only [hTr', zero_sub, neg_eq_zero] at this
        exact this
      have hvec : Matrix.vecMul (fun i => l (v i : F)) (Matrix.of fun i j => ε₂ i j r) = 0 := by
        funext j
        simpa [Matrix.vecMul, dotProduct] using hcol j
      have hz := Matrix.eq_zero_of_vecMul_eq_zero hdet.ne_zero hvec
      exact basis_free_zero p hfree l hl (fun j => congrFun hz j))
  refine ⟨g, α, β, ?_⟩
  have : (fun e => s e * (![r⁻¹] : Fin 1 → F) e * (s e)⁻¹) = ![r⁻¹] := by
    funext e
    have he : e = Fin.last 0 := Fin.ext (by have := e.2; simp only [Fin.val_last]; omega)
    rw [he, hs]
    simp
  rw [← this]
  exact hM

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
