import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem disc_points_class_map_of (hW1 : W1) (hN : N1) (hPt : TiltDiscPlaces) (hBw : PrincipalOfRelation) : DiscPointsClassMap := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd K _ C h1 h2
  obtain ⟨Q, hval⟩ := hPt l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1
  have hrel := hBw l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd K C h1 h2 Q hval
  let T := {p : Fin (r + 1) × B // ‖p.2‖ < 1}
  let g : T → C.toCe.Q := fun p => C.toCe.cl (C.pt p.1.1 p.1.2)
  let hh : T → ∀ i, Pic B (L i) := fun p => Pi.single (X.w p.1.1).1 (df (Q p.1.1 p.1.2) (Q p.1.1 0))
  let f2 : (T →₀ ℤ) →+ C.toCe.Q := (Finsupp.linearCombination ℤ g).toAddMonoidHom
  let f1 : (T →₀ ℤ) →+ ∀ i, Pic B (L i) := (Finsupp.linearCombination ℤ hh).toAddMonoidHom
  have hk : f2.ker ≤ f1.ker := fun m hm => hrel m hm
  let q : (T →₀ ℤ) ⧸ f2.ker →+ ∀ i, Pic B (L i) := QuotientAddGroup.lift f2.ker f1 hk
  let e : (T →₀ ℤ) ⧸ f2.ker ≃+ f2.range := QuotientAddGroup.quotientKerEquivRange f2
  obtain ⟨hN1, hN2, hN3⟩ := hN K C.toCe
  have hunit : ∀ v : K, U1 v → IsUnit v := fun v hv => by
    obtain ⟨v', -, hvv, -⟩ := hN1 v hv
    exact (Units.mkOfMulEqOne _ _ hvv).isUnit
  obtain ⟨N, hN0, hWN⟩ := hW1 r (IntegerSubring₃ k) S.D
  have hBac : IsAlgClosed B := Y.tt.1.ul.2.1
  have htop : IsAlgClosed (⊤ : Subfield B) := IsAlgClosed.of_ringEquiv B _ Subfield.topEquiv.symm
  have hle : C.toCe.G 1 ≤ f2.range := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro g' ⟨u, ⟨hu, -⟩, rfl⟩
    have hmem : C.toCe.cl u ∈ C.toCe.G 1 := AddSubgroup.subset_closure ⟨u, ⟨hu, hu.le⟩, rfl⟩
    obtain ⟨z, hzh, hz1, -, hzg⟩ := ((hN3 1 zero_le_one).1 _).1 hmem
    obtain ⟨y, hy, hprod⟩ := hWN B K C ⊤ z htop hzh hz1 (fun _ _ => Subfield.mem_top _)
    have hyl : ∀ j i, ‖y j i‖ < 1 := fun j i => by
      have h := lt_of_le_of_lt (hy j i).2 hz1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 h
    rw [hzg, hprod, cl_prod_eq_sum hN C.toCe _ _ (fun j => Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2)
      isUnit_one (fun i _ => hunit _ (principalUnit_pt C j (hyl j i))))]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [cl_prod_eq_sum hN C.toCe _ _ (fun i => hunit _ (principalUnit_pt C j (hyl j i)))]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    exact ⟨Finsupp.single ⟨(j, y j i), hyl j i⟩ 1, by simp [f2, g]⟩
  let m : C.toCe.G 1 →+ ∀ i, Pic B (L i) :=
    q.comp (e.symm.toAddMonoidHom.comp (AddSubgroup.inclusion hle))
  refine ⟨Q, m, fun j z hz => ⟨fun h => ?_, hval j z hz⟩⟩
  have h1' : e (QuotientAddGroup.mk (Finsupp.single (⟨(j, z), hz⟩ : T) 1)) = AddSubgroup.inclusion hle ⟨C.toCe.cl (C.pt j z), h⟩ := by
    apply Subtype.ext
    show f2 (Finsupp.single (⟨(j, z), hz⟩ : T) 1) = C.toCe.cl (C.pt j z)
    simp [f2, g]
  have h2' : e.symm (AddSubgroup.inclusion hle ⟨C.toCe.cl (C.pt j z), h⟩) = QuotientAddGroup.mk (Finsupp.single (⟨(j, z), hz⟩ : T) 1) := by
    rw [← h1', AddEquiv.symm_apply_apply]
  simp only [m, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, h2']
  simp [q, f1, hh]
end PadicSections.G.LocalCurveModels
