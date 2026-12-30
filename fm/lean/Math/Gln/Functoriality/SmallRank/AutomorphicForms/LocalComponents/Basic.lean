import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem loc_spec (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) : π.IsLoc v (π.loc v) := (LocalCoefficients.locF_holds k n π v).1
theorem loc_good (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) : (π.loc v).Good := (loc_spec π v).1
theorem loc_uniq (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) {ρ} (h : π.IsLoc v ρ) : localComponentClass π v = cl (x := ptV k v) ρ :=
  (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso ((LocalCoefficients.locF_holds k n π v).2.2.1 ρ h)).symm
theorem rank_localComponent (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) : dm (localComponentClass π v) = n := by
  simpa using LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV k v) (loc_good π v)
theorem localComponent_twist (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (η : Hecke k) : localComponentClass (π.tw η) v = tw (lch η v) (localComponentClass π v) := by
  rw [loc_uniq _ v ((LocalCoefficients.locF_holds k n π v).2.2.2.1 η)]; exact (tw_cl (x := ptV k v) (lch η v) (π.loc v)).symm
theorem localComponent_twAbs (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (z : ℂ) : localComponentClass (π.twAbs z) v = tw (nu _ z) (localComponentClass π v) := by
  rw [loc_uniq _ v ((LocalCoefficients.locF_holds k n π v).2.2.2.2.1 z)]; exact (tw_nu (x := ptV k v) z (π.loc v)).symm
theorem localComponent_dual (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) : localComponentClass π.dual v = mirrorClass (localComponentClass π v) := by
  rw [loc_uniq _ v ((LocalCoefficients.locF_holds k n π v).2.2.2.2.2.2.1 (AutomorphicRepresentationsGL.Red.th (π.loc v)) ⟨LinearEquiv.refl ℂ _, fun g y => rfl⟩),
    LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_cl (x := ptV k v) (π.loc v)]
  exact (LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨Fin.revPerm, LinearEquiv.refl ℂ _, fun _ _ => rfl⟩).symm
theorem tw_unitary (π : Cusp k (Fin n)) (η : Hecke k) (hη : UH η) (u : π.Unitary) : (π.tw η).Unitary := by
  obtain ⟨s, h1, h2⟩ := u
  obtain ⟨z, hz⟩ := η.exp
  have hr : z.re = 0 := by
    have := congrArg (‖·‖) (hz 1)
    simp only [Complex.norm_exp, Complex.ofReal_one, mul_one] at this
    rw [hη] at this
    exact (Real.exp_eq_one_iff _).1 this.symm
  exact ⟨_, by simp [h1, hr], π.cen_tw η h2 hz⟩
theorem sph_ae (π : Cusp k (Fin n)) : ∀ᶠ u in cofinite, (π.loc u).Sph :=
  (LocalHarmonicAnalysis.flathAll k n π).unr.mono fun u h => h _ (loc_spec π u)
theorem psi_good (v : AutomorphicTensorProduct.Pl k) : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
theorem loc_gen (hS : RankinSelbergTheory.Sha) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (hn : 0 < n) : Generic (π.loc v) (ψv v) :=
  (hS k n π v (ψv v) hn (psi_good v).1 (psi_good v).2).2
theorem generic_localComponent (hS : RankinSelbergTheory.Sha) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (hn : 0 < n) : IsGenericClass (ψv v) (localComponentClass π v) :=
  (generic_class_iff_generic (x := ptV k v) (loc_good π v)).2 (loc_gen hS π v hn)
end BaseChangeAndInduction.CuspFormLocalComponents₂
