import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.PointDivisor
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem principalOfPositiveRelation_of_function (hN : N1) (hF : FunctionOfPositiveRelation) : PrincipalOfPositiveRelation := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd K _ C h1 h2 Q hval m hm0 hm
  obtain ⟨hN1, hN2, -⟩ := hN K C.toCe
  have hunit : ∀ v : K, U1 v → IsUnit v := fun v hv => by
    obtain ⟨v', -, hvv, -⟩ := hN1 v hv
    exact (Units.mkOfMulEqOne _ _ hvv).isUnit
  let ι := {p // p ∈ m.support}
  let jj : ι → Fin (r + 1) := fun s => s.1.1.1
  let yy : ι → B := fun s => s.1.1.2
  let mm : ι → ℕ := fun s => (m s.1).toNat
  have hyy : ∀ s, ‖yy s‖ < 1 := fun s => s.1.2
  have hpu : ∀ s, IsUnit (C.pt (jj s) (yy s)) := fun s => hunit _ (principalUnit_pt C _ (hyy s))
  have hpow : ∀ (u : K) (n : ℕ), IsUnit u → C.toCe.cl (u ^ n) = n • C.toCe.cl u := by
    intro u n hu
    induction n with
    | zero => simpa using cl_one_eq_zero hN C.toCe
    | succ n ih => rw [pow_succ, (hN2 _ _ (hu.pow n) hu).1, ih, succ_nsmul]
  set u := ∏ s, C.pt (jj s) (yy s) ^ mm s with hu
  have huu : IsUnit u := Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one (fun s _ => (hpu s).pow _)
  have hcl : C.toCe.cl u = 0 := by
    rw [hu, cl_prod_eq_sum hN C.toCe _ _ (fun s => (hpu s).pow _)]
    simp only [fun s => hpow _ (mm s) (hpu s)]
    rw [← hm, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_coe_sort m.support]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← natCast_zsmul]
    congr 1
    exact Int.toNat_of_nonneg (hm0 _)
  have h0 : C.toCe.cl u = C.toCe.cl 1 := by rw [hcl, cl_one_eq_zero hN C.toCe]
  obtain ⟨x0, hx0, y0, hy0, hux, huy, hxy⟩ := (hN2 u 1 huu isUnit_one).2.1 h0
  rw [one_mul] at hxy
  obtain ⟨f0, -, hf0⟩ := hF l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd K C h1 h2 Q hval ι jj yy mm hyy x0 hx0 y0 hy0 hux huy hxy
  funext i
  have hPrin : DiscPointDivisor₂ X L Q jj yy (fun s => (mm s : ℤ)) i ∈ Prin B (L i) := ⟨f0 i, (hf0 i).1, (hf0 i).2⟩
  have key : (Finsupp.linearCombination ℤ (fun p : {p : Fin (r + 1) × B // ‖p.2‖ < 1} =>
      (Pi.single (X.w p.1.1).1 (df (Q p.1.1 p.1.2) (Q p.1.1 0)) : ∀ i, Pic B (L i))) m) i =
      QuotientAddGroup.mk (DiscPointDivisor₂ X L Q jj yy (fun s => (mm s : ℤ)) i) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort m.support]
    simp only [DiscPointDivisor₂, Finset.sum_apply, Pi.smul_apply, QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Int.toNat_of_nonneg (hm0 _)]
    rw [QuotientAddGroup.mk_zsmul]
    congr 1
    simp only [df, jj, yy]
    exact (Pi.apply_single (fun i (D : HDiv B (L i)) => (QuotientAddGroup.mk D : Pic B (L i))) (fun i => rfl) _ _ _).symm
  rw [key]
  exact (QuotientAddGroup.eq_zero_iff _).2 hPrin
end PadicSections.G.LocalCurveModels
