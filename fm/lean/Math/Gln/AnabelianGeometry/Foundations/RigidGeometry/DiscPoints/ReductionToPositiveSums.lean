import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.PositiveRelations
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem principal_of_relation_of (hW1 : W1) (hN : N1) (hP : PrincipalOfPositiveRelation) : PrincipalOfRelation := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd K _ C h1 h2 Q hval m hm
  have hpos := hP l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd K C h1 h2 Q hval
  let T := {p : Fin (r + 1) × B // ‖p.2‖ < 1}
  let g : T → C.toCe.Q := fun p => C.toCe.cl (C.pt p.1.1 p.1.2)
  obtain ⟨hN1, hN2, hN3⟩ := hN K C.toCe
  have hunit : ∀ v : K, U1 v → IsUnit v := fun v hv => by
    obtain ⟨v', -, hvv, -⟩ := hN1 v hv
    exact (Units.mkOfMulEqOne _ _ hvv).isUnit
  obtain ⟨N, hN0, hWN⟩ := hW1 r (IntegerSubring₃ k) S.D
  have hBac : IsAlgClosed B := Y.tt.1.ul.2.1
  have htop : IsAlgClosed (⊤ : Subfield B) := IsAlgClosed.of_ringEquiv B _ Subfield.topEquiv.symm
  have hgG : ∀ p : T, g p ∈ C.toCe.G 1 := fun p =>
    AddSubgroup.subset_closure ⟨_, ⟨principalUnit_pt C p.1.1 p.2, (principalUnit_pt C p.1.1 p.2).le⟩, rfl⟩
  have hposG : ∀ x ∈ C.toCe.G 1, ∃ n : T →₀ ℤ, (∀ p, 0 ≤ n p) ∧ Finsupp.linearCombination ℤ g n = x := by
    intro x hx
    obtain ⟨z, hzh, hz1, -, hzg⟩ := ((hN3 1 zero_le_one).1 _).1 hx
    obtain ⟨y, hy, hprod⟩ := hWN B K C ⊤ z htop hzh hz1 (fun _ _ => Subfield.mem_top _)
    have hyl : ∀ j i, ‖y j i‖ < 1 := fun j i => by
      have h := lt_of_le_of_lt (hy j i).2 hz1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 h
    refine ⟨∑ j, ∑ i, Finsupp.single (⟨(j, y j i), hyl j i⟩ : T) 1, fun p => ?_, ?_⟩
    · simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
    · rw [hzg, hprod, cl_prod_eq_sum hN C.toCe _ _ (fun j => Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2)
        isUnit_one (fun i _ => hunit _ (principalUnit_pt C j (hyl j i))))]
      simp only [map_sum, Finsupp.linearCombination_single, one_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cl_prod_eq_sum hN C.toCe _ _ (fun i => hunit _ (principalUnit_pt C j (hyl j i)))]
  let mp : T →₀ ℤ := Finsupp.mapRange (fun x : ℤ => max x 0) (by simp) m
  let mn : T →₀ ℤ := Finsupp.mapRange (fun x : ℤ => max (-x) 0) (by simp) m
  have hsplit : m = mp - mn := by
    ext p; simp only [mp, mn, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply]; omega
  have hmnG : -Finsupp.linearCombination ℤ g mn ∈ C.toCe.G 1 := by
    refine AddSubgroup.neg_mem _ ?_
    rw [Finsupp.linearCombination_apply]
    exact AddSubgroup.sum_mem _ fun p _ => AddSubgroup.zsmul_mem _ (hgG p) _
  obtain ⟨n, hn0, hn⟩ := hposG _ hmnG
  have hm' : Finsupp.linearCombination ℤ g mp = Finsupp.linearCombination ℤ g mn := by
    have := hm; rw [hsplit, map_sub] at this; exact sub_eq_zero.1 this
  have e1 := hpos (mp + n) (fun p => by
    simp only [mp, Finsupp.coe_add, Pi.add_apply, Finsupp.mapRange_apply]; have := hn0 p; omega)
    (by rw [map_add, hn, hm', add_neg_cancel])
  have e2 := hpos (mn + n) (fun p => by
    simp only [mn, Finsupp.coe_add, Pi.add_apply, Finsupp.mapRange_apply]; have := hn0 p; omega)
    (by rw [map_add, hn, add_neg_cancel])
  rw [map_add] at e1 e2
  rw [hsplit, map_sub]
  exact sub_eq_zero.2 (add_right_cancel (e1.trans e2.symm))
end PadicSections.G.LocalCurveModels
