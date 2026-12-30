import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def SphericalConverse : Prop := ∀ (k : Fld) [NumberField k] (v : AutomorphicTensorProduct.Pl k) (n : ℕ) (ρ : Rp (GLv (Fin n) v)) (Z : Multiset ℂ),
  0 < n → ρ.Good → Generic ρ (ψv v) → supp (cl (x := ptV k v) ρ) = Z.map (fun z => ch (nu _ z)) →
  (∀ z ∈ Z, ∀ z' ∈ Z, |(z - z').re| < 1) → ρ.Sph
theorem glob_of (hS : RankinSelbergTheory.Sha) (hI : AutomorphicTensorProduct.IwahoriLevelIffUnramifiedSupport) (hC : SphericalConverse) : Glob := by
  intro k _ n π v hn
  refine ⟨loc_good π v, loc_gen hS π v hn, psi_good v, rank_localComponent π v, generic_localComponent hS π v hn, localComponent_dual π v,
    fun z => localComponent_twAbs π v z, fun η => ⟨localComponent_twist π v η, fun h u => tw_unitary π η h u⟩, fun σ => localComponent_galoisConj π σ v,
    fun hs => sph_clause π v hs, fun Z hZ hd => ?_,
    (hI k v n _ hn (loc_good π v) (loc_gen hS π v hn)).symm, sph_ae π⟩
  have hs := hC k v n _ Z hn (loc_good π v) (loc_gen hS π v hn) hZ hd
  refine ⟨hs, ?_⟩
  obtain ⟨-, Z', e1, e2⟩ := sph_clause π v hs
  rw [e1]; exact map_qPow_eq_of_map_charClass_eq (x := ptV k v) (e2.symm.trans hZ)
end BaseChangeAndInduction.CuspFormLocalComponents₂
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct IsQuotientOfProduct₂)
variable {x : Pt} {n : ℕ}
theorem re_eq_of_charClass_eq {z z' : ℂ} (h : ch (nu x z) = ch (nu x z')) : z.re = z'.re := by
  have e := congrArg (‖·‖) (qPow_eq_of_charClass_eq h)
  have hq : (0 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.residueCard_pos₃ _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_cpow_eq_rpow_re_of_pos hq] at e
  have := (Real.rpow_right_inj hq (SymplecticTransfer.one_lt_residueCard₇ x.v).ne').1 e
  simpa using this
theorem support_induced_segments {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ} (q : IsSegmentQuotientFamily β π Δ) (g : (parabolicProduct β π).Good) :
    supp (cl (parabolicProduct β π)) = ∑ i, (LocalHarmonicAnalysis.LinkedSegments.pts (Δ i) : Multiset (Cl x)) := by
  have gi : ∀ i, (π i).Good := fun i => by
    have := (q i).2.1
    exact LocalHarmonicAnalysis.LinkedSegments.good_cl (LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _) this
  have s : IsQuotientOfProduct₂ (cl (parabolicProduct β π)) (List.ofFn fun i => cl (π i)) :=
    ⟨_, _, β, π, g, rfl, ⟨gi, rfl⟩, AutomorphicComparison.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) LinearMap.id Function.surjective_id fun _ _ => rfl⟩
  rw [s.sq.supp, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [← LocalHarmonicAnalysis.LinkedSegments.seg_supp (q i)]
  exact congrArg supp (LocalHarmonicAnalysis.ClassTwistDual.cl_rx' (Fintype.equivFin _).symm (π i)).symm
theorem sphCv : SphericalConverse := by
  intro k _ v n ρ Z hn g w hZ hd
  have hU : ∀ a ∈ supp (cl (x := ptV k v) ρ), ∃ z, a = ch (nu _ z) := fun a ha => by
    rw [hZ] at ha; obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha; exact ⟨z, rfl⟩
  have f : Fixes ρ (Iw v n) := (AutomorphicTensorProduct.iwc k v n ρ hn g w).2 hU
  obtain ⟨β, π, Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.zelevinsky_classification.2.2.2 (ptV k v) n ρ _ hn g (WeilDeligneTheory.F.psi_good _) w
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup] at f
  obtain ⟨hσ, hc, K⟩ := AutomorphicTensorProduct.ParahoricSubgroups.key (x := ptV k v) q (AutomorphicTensorProduct.ParahoricSubgroups.fix_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.sy i) f)
  have gi : (parabolicProduct β π).Good := LocalHarmonicAnalysis.LinkedSegments.good_cl (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i).symm g
  have hs : supp (cl (x := ptV k v) (parabolicProduct β π)) = Z.map (fun z => ch (nu _ z)) := by
    rw [LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i]; exact hZ
  rw [support_induced_segments q gi] at hs
  have k0 : ∀ j, (Δ j).k = 0 := by
    intro j; by_contra hk
    obtain ⟨z, hz⟩ := hσ j
    have mem : ∀ t : Fin ((Δ j).k + 1),
        cl (x := ptV k v) ((Δ j).σ.tw ((t : ℕ) - (Δ j).k / 2)) ∈ Z.map (fun z => ch (nu _ z)) := fun t => by
      rw [← hs, Multiset.mem_sum]
      exact ⟨j, Finset.mem_univ _, Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨t, rfl⟩)⟩
    obtain ⟨z0, h0, e0⟩ := Multiset.mem_map.1 (mem ⟨0, by omega⟩)
    obtain ⟨z1, h1, e1⟩ := Multiset.mem_map.1 (mem ⟨1, by omega⟩)
    rw [← tw_nu, hz, twist_charClass, ← nu_add] at e0 e1
    have r0 := re_eq_of_charClass_eq e0
    have r1 := re_eq_of_charClass_eq e1
    have := hd z1 h1 z0 h0
    have e : (((1:ℕ):ℂ) - ((Δ j).k : ℂ) / 2 + z - (((0:ℕ):ℂ) - ((Δ j).k : ℂ) / 2 + z)) = 1 := by push_cast; ring
    rw [Complex.sub_re, r0, r1, ← Complex.sub_re] at this
    simp only [Fin.val_mk] at this
    rw [e, Complex.one_re, abs_one] at this
    exact lt_irrefl _ this
  have sub : ∀ i, Subsingleton (β.B i) := fun i =>
    Fintype.card_le_one_iff_subsingleton.1 (by rw [hc i, k0 i])
  obtain ⟨y, y0, hy⟩ := AutomorphicTensorProduct.ParahoricSubgroups.fix_iso i ((K fun _ => 0).2 ⟨Equiv.refl _, fun i a b _ => Subsingleton.elim a b⟩)
  exact ⟨y, y0, fun g hg => hy g (AutomorphicTensorProduct.ParahoricSubgroups.mem_parahoricSubgroup₂.2 ⟨hg, fun a b h => absurd h (lt_irrefl 0)⟩)⟩
theorem glob' (hS : RankinSelbergTheory.Sha) : Glob := glob_of hS AutomorphicTensorProduct.iwc sphCv
end BaseChangeAndInduction.CuspFormLocalComponents₂
end
end
