import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.PointDivisor
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisorSums
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.TrivialClasses
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem positiveComplementSeries_of_function (hW1 : W1) (hN : N1) (hF : FunctionOfPositiveRelationMu) : PositiveComplementSeries := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U ι _ jj yy m hy
  set Cc := U.C.toCe with hCc
  obtain ⟨-, hN2, hN3⟩ := hN U.K Cc
  have hBac : IsAlgClosed B := Y.tt.1.ul.2.1
  have htop : IsAlgClosed (⊤ : Subfield B) := IsAlgClosed.of_ringEquiv B _ Subfield.topEquiv.symm
  set u := ∏ s, U.C.pt (jj s) (yy s) ^ m s with hu
  have hu1 : U1 u := principalUnit_prod₄ Cc _ _ fun s => principalUnit_pow₃ Cc (principalUnit_pt U.C (jj s) (hy s)) _
  have hG : -Cc.cl u ∈ Cc.G 1 := AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨u, ⟨hu1, hu1.le⟩, rfl⟩)
  obtain ⟨z, hzh, hz1, -, hzg⟩ := ((hN3 1 zero_le_one).1 _).1 hG
  obtain ⟨Nn, hN0, hWN⟩ := hW1 r _ S.D
  obtain ⟨y, hyy, hprod⟩ := hWN B U.K U.C ⊤ z htop hzh hz1 (fun _ _ => Subfield.mem_top _)
  have hyl : ∀ j i, ‖y j i‖ < 1 := fun j i => by
    have h := lt_of_le_of_lt (hyy j i).2 hz1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 h
  set e := (finProdFinEquiv : Fin (r + 1) × Fin Nn ≃ Fin ((r + 1) * Nn)) with he
  let jj' : Fin ((r + 1) * Nn) → Fin (r + 1) := fun s => (e.symm s).1
  let yy' : Fin ((r + 1) * Nn) → B := fun s => y (e.symm s).1 (e.symm s).2
  let m' : Fin ((r + 1) * Nn) → ℕ := fun _ => 1
  have hy' : ∀ s, ‖yy' s‖ < 1 := fun s => hyl _ _
  have hw : ∏ s, U.C.pt (jj' s) (yy' s) ^ m' s = 1 + z := by
    rw [hprod, ← Fintype.prod_prod_type']
    simp only [m', pow_one, jj', yy']
    exact Fintype.prod_equiv e.symm _ _ (fun s => rfl)
  have hw1 : U1 (1 + z) := by unfold U1; rw [add_sub_cancel_left]; exact hz1
  have hcl : Cc.cl (u * (1 + z)) = Cc.cl 1 := by
    rw [(hN2 _ _ (isUnit_of_principalUnit₄ hN Cc hu1) (isUnit_of_principalUnit₄ hN Cc hw1)).1, ← hzg, add_neg_cancel, cl_one_eq_zero hN Cc]
  obtain ⟨x0, hx0A, y0, hy0B, hx01, hy01, hxy⟩ := ((hN2 _ _ (isUnit_of_principalUnit₄ hN Cc (principalUnit_mul₆ Cc hu1 hw1)) isUnit_one).2).1 hcl
  rw [one_mul] at hxy
  have hyS : ∀ s, ‖Sum.elim yy yy' s‖ < 1 := by rintro (s | s) <;> simp [hy, hy']
  have hrel : ∏ s, U.C.pt (Sum.elim jj jj' s) (Sum.elim yy yy' s) ^ (Sum.elim m m' s) = x0 * y0 := by
    rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]; rw [hw]; exact hxy
  obtain ⟨f0, hSr, hdv⟩ := hF l f r k ρ R Ω κ F B P b a ε E Y M τ S X U (ι ⊕ Fin ((r + 1) * Nn)) (Sum.elim jj jj') (Sum.elim yy yy')
    (Sum.elim m m') hyS x0 hx0A y0 hy0B hx01 hy01 hrel
  refine ⟨(r + 1) * Nn, jj', yy', m', hy', f0, x0, hx0A, y0, hy0B, hx01, hy01, by rw [hw]; exact hxy, hSr, fun i => ?_⟩
  rw [← discPointDivisor_sum_elim]
  convert hdv i using 3
  rename_i s
  rcases s with s | s <;> rfl
end PadicSections.G.LocalCurveModels
