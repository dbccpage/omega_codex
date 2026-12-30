import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.GammaFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.CasselmanUnramified
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.UnramifiedFamilies
section
open NumberField Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.CuspidalSupportGamma
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassSubquotientOfProduct)
open BaseChangeAndInduction (MeromorphicEq gam multisetGammaFactor rankinSelbergGammaFactor)
open AutomorphicComparison (Rp GLv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem generic_class_squareIntegrable (w : AdelicSymplecticBasics.Pl k) {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (δ : SymplecticTransfer.SqInt w ι) :
    IsGenericClass (AutomorphicTensorProduct.ψv w) (cl (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.squareIntegrableRep δ)) := by
  obtain ⟨l, l0, hl⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sqInt_generic (LocalHarmonicAnalysis.casselmanCriterionGL_holds _) δ (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good (k := k) w).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good (k := k) w).2
  exact (LocalHarmonicAnalysis.LinkedSegments.generic_iff_isGenericClass (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.sq_good δ)).1 ⟨l, l0, fun u hu y => hl u hu y⟩
theorem dim_class_squareIntegrable_pos (w : AdelicSymplecticBasics.Pl k) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (δ : SymplecticTransfer.SqInt w ι) :
    0 < dm (cl (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.squareIntegrableRep δ)) := by
  rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (AutomorphicComparison.sq_good δ)]; exact Fintype.card_pos
theorem fac_eq (hS : RankinSelbergTheory.Sha) {N : ℕ} (hN : 0 < N) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (w : AdelicSymplecticBasics.Pl k)
    {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] (δ : SymplecticTransfer.SqInt w ι) (l : SymplecticTransfer.LF)
    (h : UnitaryLift.IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ l) (z t : ℂ) :
    l.c * (SymplecticTransfer.qv w : ℂ) ^ (-(l.k * (t + z))) * AutomorphicRepresentationsGL.evq w l.P (t + z) / AutomorphicRepresentationsGL.evq w l.Pd (1 - (t + z)) =
      gam (AutomorphicTensorProduct.localComponentClass τ w) (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) z) (cl (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.squareIntegrableRep δ))) (AutomorphicTensorProduct.ψv w) t := by
  have G : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k w) (AutomorphicTensorProduct.ψv w) := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have gs := AutomorphicComparison.sq_good δ
  have gf : (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)).Good := AutomorphicRepresentationsGL.Lc.good_reidx _ gs
  have ga := generic_class_squareIntegrable w δ
  have da := dim_class_squareIntegrable_pos w δ
  have gb := BaseChangeAndInduction.CuspFormLocalComponents₂.generic_localComponent hS τ w hN
  have db : 0 < dm (AutomorphicTensorProduct.localComponentClass τ w) := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hN
  have cf : cl (x := WeilDeligneTheory.ptV k w) (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) = cl (AutomorphicComparison.squareIntegrableRep δ) := LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _
  have wf : AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) (AutomorphicTensorProduct.ψv w) := (BaseChangeAndInduction.generic_class_iff_generic gf).1 (cf ▸ ga)
  have L := BaseChangeAndInduction.gamLE (WeilDeligneTheory.ptV k w) N _ (τ.loc w) (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) (AutomorphicTensorProduct.ψv w) hN Fintype.card_pos G
    (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good τ w) gf (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS τ w hN) wf
  have e1 := L.1 _ _ _ h (t + z)
  have dc : 0 < dm (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) z) (cl (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.squareIntegrableRep δ))) := by
    rw [BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont z)]; exact da
  have gc := ga.tw (BaseChangeAndInduction.nu_cont (x := WeilDeligneTheory.ptV k w) z)
  have c2 : gam (AutomorphicTensorProduct.localComponentClass τ w) (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) z) (cl (AutomorphicComparison.squareIntegrableRep δ))) (AutomorphicTensorProduct.ψv w) t =
      rankinSelbergGammaFactor (τ.loc w) (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) (AutomorphicTensorProduct.ψv w) (t + z) := by
    rw [← BaseChangeAndInduction.gam_comm G dc db gc gb, BaseChangeAndInduction.gam_nu G z da db ga gb, BaseChangeAndInduction.gam_comm G da db ga gb, ← cf, L.2.1]
    rfl
  exact e1.symm.trans c2.symm
theorem fam_eq (hS : RankinSelbergTheory.Sha) {N n : ℕ} (hN : 0 < N) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (w : AdelicSymplecticBasics.Pl k)
    (L : ∀ (β : SymplecticTransfer.Blocks n) (i : Fin β.r), SymplecticTransfer.SqInt w (β.B i) → SymplecticTransfer.LF)
    (hL : ∀ β i δ, UnitaryLift.IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (L β i δ))
    (𝔣 : SymplecticTransfer.Fam n w) (z : Fin 𝔣.β.r → ℂ) (ρ : Rp (GLv (Fin n) w)) (g0 : ρ.Good) (hq : AutomorphicComparison.IsSubquotientRep (𝔣.InducedFamilySpace z) ρ) :
    MeromorphicEq (fun t => ∏ i, (L 𝔣.β i (𝔣.δ i)).c * (SymplecticTransfer.qv w : ℂ) ^ (-((L 𝔣.β i (𝔣.δ i)).k * (t + z i))) *
                  AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).P (t + z i) / AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).Pd (1 - (t + z i)))
      (multisetGammaFactor (supp (AutomorphicTensorProduct.localComponentClass τ w)) (supp (cl (x := WeilDeligneTheory.ptV k w) ρ)) (AutomorphicTensorProduct.ψv w)) := by
  have := AutomorphicRepresentationsGL.Lc.ne_B 𝔣.β
  have G : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k w) (AutomorphicTensorProduct.ψv w) := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have gb := BaseChangeAndInduction.CuspFormLocalComponents₂.generic_localComponent hS τ w hN
  have db : 0 < dm (AutomorphicTensorProduct.localComponentClass τ w) := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hN
  have e : ∀ t, (∏ i, (L 𝔣.β i (𝔣.δ i)).c * (SymplecticTransfer.qv w : ℂ) ^ (-((L 𝔣.β i (𝔣.δ i)).k * (t + z i))) *
        AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).P (t + z i) / AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).Pd (1 - (t + z i))) =
      ∏ i, gam (AutomorphicTensorProduct.localComponentClass τ w) (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) (z i)) (cl (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)))) (AutomorphicTensorProduct.ψv w) t :=
    fun t => Finset.prod_congr rfl fun i _ => fac_eq hS hN τ w (𝔣.δ i) _ (hL _ _ _) (z i) t
  have sq : ClassSubquotientOfProduct (cl (x := WeilDeligneTheory.ptV k w) ρ)
      (List.ofFn fun i => cl (x := WeilDeligneTheory.ptV k w) ((AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i))) :=
    ⟨n, ρ, 𝔣.β, fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i), g0, rfl,
      ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.sq_good _) _, rfl⟩, (congrArg (fun P => AutomorphicComparison.IsSubquotientRep P ρ)
        (AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := WeilDeligneTheory.ptV k w) (fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) z)).mpr hq⟩
  have hs : supp (cl (x := WeilDeligneTheory.ptV k w) ρ) =
      ∑ i, supp (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) (z i)) (cl (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)))) := by
    rw [sq.supp, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg supp (BaseChangeAndInduction.tw_nu (x := WeilDeligneTheory.ptV k w) (z i) (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))).symm
  rw [funext e, hs]
  refine (BaseChangeAndInduction.MeromorphicEq.prod Finset.univ fun i _ => BaseChangeAndInduction.gam_supp G db ?_ gb ((generic_class_squareIntegrable w _).tw (BaseChangeAndInduction.nu_cont _))).trans
    (BaseChangeAndInduction.MeromorphicEq.of_eq fun t => ?_)
  · rw [BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont _)]; exact dim_class_squareIntegrable_pos w _
  · exact (congrFun (BaseChangeAndInduction.multisetGamma_sum_right (S := supp (AutomorphicTensorProduct.localComponentClass τ w)) (ψ := AutomorphicTensorProduct.ψv w) Finset.univ.val _) t).symm
end UnitaryLift.CuspidalSupportGamma
end
end
section
open NumberField Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.CuspidalSupportGamma
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassSubquotientOfProduct)
open BaseChangeAndInduction (MeromorphicEq gam multisetGammaFactor rankinSelbergGammaFactor)
open AutomorphicComparison (Rp GLv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ}
theorem common_sq {w : AdelicSymplecticBasics.Pl k} (𝔣 𝔤 : SymplecticTransfer.Fam n w) (z : 𝔣.Z) (z' : 𝔤.Z)
    (ne : 𝔣.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z ⊓ 𝔤.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z' ≠ ⊥) :
    ∃ ρ : Rp (GLv (Fin n) w), ρ.Good ∧ AutomorphicComparison.IsSubquotientRep (𝔣.InducedFamilySpace z) ρ ∧ AutomorphicComparison.IsSubquotientRep (𝔤.InducedFamilySpace z') ρ := by
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good (k := k) w
  obtain ⟨a1, a2, a3⟩ := AutomorphicRepresentationsGL.Gl.whittakerFamily_invariant_smooth_subquotient (AutomorphicRepresentationsGL.Gl.jac G.1 G.2 𝔣) z
  obtain ⟨b1, -, b3⟩ := AutomorphicRepresentationsGL.Gl.whittakerFamily_invariant_smooth_subquotient (AutomorphicRepresentationsGL.Gl.jac G.1 G.2 𝔤) z'
  obtain ⟨ρ, g, ⟨A, c1, c2⟩, -⟩ := AutomorphicComparison.common (P := 𝔣.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z ⊓ 𝔤.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z')
    (Q := 𝔣.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z ⊓ 𝔤.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z')
    (fun g f hf => ⟨a1 g f hf.1, b1 g f hf.2⟩) (fun f hf => a2 f hf.1) LinearMap.id (fun f hf => hf) (fun _ _ _ => rfl)
    ((Submodule.ne_bot_iff _).1 ne)
  exact ⟨ρ, g, a3 ρ ⟨A, c1.trans inf_le_left, c2⟩, b3 ρ ⟨A, c1.trans inf_le_right, c2⟩⟩
def FamilyFactorProduct {w : AdelicSymplecticBasics.Pl k} (L : ∀ (β : SymplecticTransfer.Blocks n) (i : Fin β.r), SymplecticTransfer.SqInt w (β.B i) → SymplecticTransfer.LF) (𝔣 : SymplecticTransfer.Fam n w)
    (z : Fin 𝔣.β.r → ℂ) (t : ℂ) : ℂ :=
  ∏ i, (L 𝔣.β i (𝔣.δ i)).c * (SymplecticTransfer.qv w : ℂ) ^ (-((L 𝔣.β i (𝔣.δ i)).k * (t + z i))) *
    AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).P (t + z i) / AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).Pd (1 - (t + z i))
variable [IsCMField k]
theorem ratio {v : V k} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (y : ZZ 𝔉) (s : ℂ) :
    gN 𝔉 ℓ (fun j => y j + s) / gD 𝔉 ℓ (fun j => y j + s) = ∏ w : Ov v, FamilyFactorProduct (ℓ w) (𝔉 w) (zc y w) (s + 1 / 2) := by
  unfold gN gD eps iL iLd FamilyFactorProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => ?_
  have e1 : y ⟨w, i⟩ + s + 1 / 2 = s + 1 / 2 + zc y w i := by simp only [zc]; ring
  have e2 : 1 / 2 - (y ⟨w, i⟩ + s) = 1 - (s + 1 / 2 + zc y w i) := by simp only [zc]; ring
  simp only [lf, AutomorphicRepresentationsGL.evq, e1, e2]
theorem differentiable_gammaNumerator {v : V k} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (y : ZZ 𝔉) :
    Differentiable ℂ fun s => gN 𝔉 ℓ (fun j => y j + s) := by
  unfold gN eps iL
  have q0 : ∀ w : AdelicSymplecticBasics.Pl k, (SymplecticTransfer.qv w : ℂ) ≠ 0 := fun w => by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  beta_reduce
  refine (Differentiable.fun_finsetProd fun j _ => ?_).mul (Differentiable.fun_finsetProd fun j _ => ?_)
  · exact (differentiable_const _).mul (Differentiable.const_cpow (f := fun s => -((lf 𝔉 ℓ j).k * (y j + s + 1 / 2)))
      (by fun_prop) (.inl (q0 _)))
  · exact (lf 𝔉 ℓ j).P.differentiable.comp (Differentiable.const_cpow (f := fun s => -(y j + s + 1 / 2))
      (by fun_prop) (.inl (q0 _)))
theorem differentiable_gammaDenominator {v : V k} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (y : ZZ 𝔉) :
    Differentiable ℂ fun s => gD 𝔉 ℓ (fun j => y j + s) := by
  unfold gD iLd
  have q0 : ∀ w : AdelicSymplecticBasics.Pl k, (SymplecticTransfer.qv w : ℂ) ≠ 0 := fun w => by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  beta_reduce
  exact Differentiable.fun_finsetProd fun j _ =>
    (lf 𝔉 ℓ j).Pd.differentiable.comp (Differentiable.const_cpow (f := fun s => -(1 / 2 - (y j + s)))
      (by fun_prop) (.inl (q0 _)))
theorem meromorphic_gD_shift {v : V k} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (y : ZZ 𝔉) (h : ∀ j, (lf 𝔉 ℓ j).Pd.eval 0 = 1) :
    BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero fun s => gD 𝔉 ℓ (fun j => y j + s) := by
  unfold gD iLd
  refine BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero.prod _ fun j _ => ?_
  refine ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := WeilDeligneTheory.ptV k j.1.1) (h j)).refl (1 / 2 - y j)).congr (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_)
  simp only [AutomorphicRepresentationsGL.evq]; congr 3; ring
end UnitaryLift.CuspidalSupportGamma
namespace UnitaryLift
open UnitaryLift.CuspidalSupportGamma
open BaseChangeAndInduction (MeromorphicEq)
theorem lift_mul (hS : RankinSelbergTheory.Sha) : AllL fun _ _ _ n _ ψ m σ0 ℒ => ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z →
    ∀ v (𝔉 𝔊 : FamilyOverPlaces n v) y y', (∀ w, (𝔉 w).FamilyWhittakerModel (ψ.loc w.1) (zc y w) ⊓
    (𝔊 w).FamilyWhittakerModel (ψ.loc w.1) (zc y' w) ≠ ⊥) → ∀ s : ℂ,
    gN 𝔉 (ℒ.at σ v) (fun j => y j + s) * gD 𝔊 (ℒ.at σ v) (fun j => y' j + s) =
    gN 𝔊 (ℒ.at σ v) (fun j => y' j + s) * gD 𝔉 (ℒ.at σ v) (fun j => y j + s) := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL σ 𝒲 z hT v 𝔉 𝔊 y y' hne
  obtain ⟨-, hF⟩ := hL σ 𝒲 z hT
  have hF' : ∀ (w : AdelicSymplecticBasics.Pl k) β i δ, IsRankinSelbergLocalFactor ((τ σ).loc w) (AutomorphicTensorProduct.ψv w) δ (ℒ σ w β i δ) :=
    fun w β i δ => hψ w ▸ hF w β i δ
  have hN : 0 < 2 * n + 1 := by omega
  have key : ∀ w : Ov v, MeromorphicEq (FamilyFactorProduct (ℒ σ w.1) (𝔉 w) (zc y w)) (FamilyFactorProduct (ℒ σ w.1) (𝔊 w) (zc y' w)) := fun w => by
    obtain ⟨ρ, g, q1, q2⟩ := common_sq (𝔉 w) (𝔊 w) _ _ (hψ w.1 ▸ hne w)
    exact (fam_eq hS hN (τ σ) w.1 _ (hF' w.1) _ _ ρ g q1).trans (fam_eq hS hN (τ σ) w.1 _ (hF' w.1) _ _ ρ g q2).symm
  have E := (BaseChangeAndInduction.MeromorphicEq.prod Finset.univ fun w _ => key w).shift (1 / 2)
  have one : ∀ (𝔉 : FamilyOverPlaces n v) j, (lf 𝔉 (ℒ.at σ v) j).Pd.eval 0 = 1 := fun 𝔉 j => (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one (hF' _ _ _ _)).2
  have C : MeromorphicEq (fun s => gN 𝔉 (ℒ.at σ v) (fun j => y j + s) * gD 𝔊 (ℒ.at σ v) (fun j => y' j + s))
      (fun s => gN 𝔊 (ℒ.at σ v) (fun j => y' j + s) * gD 𝔉 (ℒ.at σ v) (fun j => y j + s)) := by
    filter_upwards [E, (meromorphic_gD_shift 𝔉 _ y (one 𝔉)).ne, (meromorphic_gD_shift 𝔊 _ y' (one 𝔊)).ne] with s h a b
    rw [← div_eq_div_iff a b, ratio, ratio]
    exact h
  exact congrFun (C.eq_of_cont ((differentiable_gammaNumerator 𝔉 _ y).mul (differentiable_gammaDenominator 𝔊 _ y')).continuous
    ((differentiable_gammaNumerator 𝔊 _ y').mul (differentiable_gammaDenominator 𝔉 _ y)).continuous)
end UnitaryLift
end
end
section
open NumberField Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.CuspidalSupportGamma
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassSubquotientOfProduct)
open BaseChangeAndInduction (MeromorphicEq gam multisetGammaFactor rankinSelbergGammaFactor)
open AutomorphicComparison (Rp GLv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem subquotient_of_whittaker_subset {w : AdelicSymplecticBasics.Pl k} {n : ℕ} {ρ : Rp (GLv (Fin n) w)} (g : ρ.Good) {ψ : AddChar (AdelicSymplecticBasics.Fv k w) Circle}
    (hg : AutomorphicRepresentationsGL.Generic ρ ψ) {P : Submodule ℂ (GLv (Fin n) w → ℂ)} (hP : AutomorphicRepresentationsGL.Wh ρ ψ ⊆ P) : AutomorphicComparison.IsSubquotientRep P ρ := by
  obtain ⟨W, ⟨Λ, hΛ, y, rfl⟩, hW⟩ := hg
  let T : ρ.Y →ₗ[ℂ] (GLv (Fin n) w → ℂ) := LinearMap.pi fun a => Λ ∘ₗ ρ.π a
  have hT : ∀ h y, T (ρ.π h y) = SymplecticTransfer.rt h (T y) := fun h y => funext fun a => by
    simp [T, SymplecticTransfer.rt, map_mul]
  have inj : Function.Injective T := AutomorphicRepresentationsGL.Loc.inj_of g.2 (fun e => hW (funext fun a => by
    simpa [T] using congrFun (LinearMap.congr_fun e y) a)) fun h y e => by rw [hT, e]; rfl
  have hA : SymplecticTransfer.IsRightInvariantSpace (LinearMap.range T) := by rintro h _ ⟨y, rfl⟩; exact ⟨ρ.π h y, hT h y⟩
  refine ⟨LinearMap.range T, ?_, hA, AutomorphicComparison.quo_of hA (LinearEquiv.ofInjective T inj).symm.toLinearMap
    (LinearEquiv.surjective _) fun h f => ?_⟩
  · rintro _ ⟨y', rfl⟩; exact hP ⟨Λ, hΛ, y', rfl⟩
  · obtain ⟨y', rfl⟩ := (LinearEquiv.ofInjective T inj).surjective f
    apply (LinearEquiv.ofInjective T inj).injective
    refine Subtype.ext ?_
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    exact (hT h y').symm
theorem bad_loc (hS : RankinSelbergTheory.Sha) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (w : AdelicSymplecticBasics.Pl k) (L : ∀ (β : SymplecticTransfer.Blocks n) (i : Fin β.r), SymplecticTransfer.SqInt w (β.B i) → SymplecticTransfer.LF)
    (hL : ∀ β i δ, UnitaryLift.IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (L β i δ)) (𝔣 : SymplecticTransfer.Fam n w) (z : 𝔣.Z)
    (hle : AutomorphicRepresentationsGL.Wh (ρ.loc w) (AutomorphicTensorProduct.ψv w) ⊆ 𝔣.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z) {P Pd : Polynomial ℂ} {ε : ℂ → ℂ}
    (hJ : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc w) (ρ.loc w) (AutomorphicTensorProduct.ψv w) P Pd ε) :
    MeromorphicEq (fun t => ε t * AutomorphicRepresentationsGL.evq w P t / AutomorphicRepresentationsGL.evq w Pd (1 - t)) (FamilyFactorProduct L 𝔣 z) := by
  have G : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k w) (AutomorphicTensorProduct.ψv w) := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have gr := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS ρ w hn
  have H := BaseChangeAndInduction.gamLE (WeilDeligneTheory.ptV k w) N n (τ.loc w) (ρ.loc w) (AutomorphicTensorProduct.ψv w) hN hn G (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good τ w)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS τ w hN) gr
  have hq := (AutomorphicRepresentationsGL.Gl.whittakerFamily_invariant_smooth_subquotient (AutomorphicRepresentationsGL.Gl.jac G.1 G.2 𝔣) z).2.2 _ (subquotient_of_whittaker_subset (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ w) gr hle)
  have F := fam_eq hS hN τ w L hL 𝔣 z (ρ.loc w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ w) hq
  refine (BaseChangeAndInduction.MeromorphicEq.of_eq fun t => (H.1 _ _ _ hJ t).symm).trans (H.2.2.trans F.symm)
theorem prod_map_sum {ι : Type} (s : Finset ι) (M : ι → Multiset ℂ) (f : ℂ → ℂ) :
    ((∑ i ∈ s, M i).map f).prod = ∏ i ∈ s, ((M i).map f).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]
theorem map_sum' {ι : Type} (s : Finset ι) (M : ι → Multiset ℂ) {β : Type*} (f : ℂ → β) :
    (∑ i ∈ s, M i).map f = ∑ i ∈ s, (M i).map f := map_sum (Multiset.mapAddMonoidHom f) M s
theorem prod_eq_multiset_map_prod {n : ℕ} (α : Fin n → ℂ) (f : ℂ → ℂ) : ∏ b, f (α b) = ((AutomorphicRepresentationsGL.ms α).map f).prod := by
  rw [AutomorphicRepresentationsGL.ms, Multiset.map_map]; rfl
theorem eval_eulerPolynomial_eq_prod₂ {w : AdelicSymplecticBasics.Pl k} {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (t : ℂ) :
    AutomorphicRepresentationsGL.evq w (RankinSelbergTheory.rankinSelbergEulerPolynomial α β) t = ∏ a, ∏ b, (1 - α a * β b * (SymplecticTransfer.qv w : ℂ) ^ (-t)) := by
  simp [AutomorphicRepresentationsGL.evq, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, RankinSelbergTheory.eul]
theorem supp_sub {w : AdelicSymplecticBasics.Pl k} {n : ℕ} (𝔣 : SymplecticTransfer.Fam n w) (z : 𝔣.Z) (ρ : Rp (GLv (Fin n) w)) (g0 : ρ.Good)
    (hq : AutomorphicComparison.IsSubquotientRep (𝔣.InducedFamilySpace z) ρ) : supp (cl (x := WeilDeligneTheory.ptV k w) ρ) =
      ∑ i, supp (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) (z i)) (cl (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)))) := by
  have sq : ClassSubquotientOfProduct (cl (x := WeilDeligneTheory.ptV k w) ρ)
      (List.ofFn fun i => cl (x := WeilDeligneTheory.ptV k w) ((AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i))) :=
    ⟨n, ρ, 𝔣.β, fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i), g0, rfl,
      ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.sq_good _) _, rfl⟩, (congrArg (fun P => AutomorphicComparison.IsSubquotientRep P ρ)
        (AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := WeilDeligneTheory.ptV k w) (fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) z)).mpr hq⟩
  rw [sq.supp, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg supp (BaseChangeAndInduction.tw_nu (x := WeilDeligneTheory.ptV k w) (z i) (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))).symm
theorem sat_fam (hS : RankinSelbergTheory.Sha) {n : ℕ} (hn : 0 < n) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (w : AdelicSymplecticBasics.Pl k) (𝔣 : SymplecticTransfer.Fam n w)
    (z : 𝔣.Z) (hle : AutomorphicRepresentationsGL.Wh (ρ.loc w) (AutomorphicTensorProduct.ψv w) ⊆ 𝔣.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z) (hρ : (ρ.loc w).Sph)
    (γ : ∀ i, Fin (Fintype.card (𝔣.β.B i)) → ℂ) (hγ : ∀ i, AutomorphicRepresentationsGL.HeckeM (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))) (γ i)) :
    ∃ α', AutomorphicRepresentationsGL.HeckeM (ρ.loc w) α' ∧
      AutomorphicRepresentationsGL.ms α' = ∑ i, Finset.univ.val.map fun a => γ i a * (SymplecticTransfer.qv w : ℂ) ^ (-z i) := by
  have G : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k w) (AutomorphicTensorProduct.ψv w) := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  have := AutomorphicRepresentationsGL.Lc.ne_B 𝔣.β
  have gρ := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ w
  obtain ⟨⟨α', hα', e1⟩, Z, e2, e3⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_clause ρ w hρ
  have hs := supp_sub 𝔣 z (ρ.loc w) gρ ((AutomorphicRepresentationsGL.Gl.whittakerFamily_invariant_smooth_subquotient (AutomorphicRepresentationsGL.Gl.jac G.1 G.2 𝔣) z).2.2 _
    (subquotient_of_whittaker_subset gρ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS ρ w hn) hle))
  choose zz hzz using fun i => (hγ i).2
  have h1 : ∀ i, supp (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) (z i)) (cl (x := WeilDeligneTheory.ptV k w) (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)))) =
      (Finset.univ.val.map fun a => zz i a + z i).map fun c => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) c) := fun i => by
    have gs : (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))).Good := AutomorphicRepresentationsGL.Lc.good_reidx _ (AutomorphicComparison.sq_good _)
    have c := LocalHarmonicAnalysis.ClassTwistDual.cl_rx' (x := WeilDeligneTheory.ptV k w) (Fintype.equivFin (𝔣.β.B i)).symm (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))
    have hb := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := WeilDeligneTheory.ptV k w) gs (hzz i).1
    have e := BaseChangeAndInduction.supp_tw (x := WeilDeligneTheory.ptV k w) (BaseChangeAndInduction.nu_cont (z i)) (dim_class_squareIntegrable_pos w (𝔣.δ i))
    refine e.trans ((congrArg (Multiset.map _) ((congrArg supp c).symm.trans hb)).trans ?_)
    rw [Multiset.map_map, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, BaseChangeAndInduction.twist_charClass, BaseChangeAndInduction.nu_add]
    rw [← BaseChangeAndInduction.nu_add, ← BaseChangeAndInduction.nu_add, add_comm]
  refine ⟨α', hα', ?_⟩
  have h2 : Z.map (fun c => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) c)) =
      (∑ i, Finset.univ.val.map fun a => zz i a + z i).map fun c => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k w) c) := by
    rw [← e3, hs]
    exact (Finset.sum_congr rfl fun i _ => h1 i).trans (map_sum' _ _ _).symm
  rw [← e1, e2]
  refine (BaseChangeAndInduction.CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq h2).trans ?_
  rw [map_sum']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, (hzz i).2 a, neg_add]
  exact Complex.cpow_add _ _ q0
theorem unr_loc (hS : RankinSelbergTheory.Sha) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (w : AdelicSymplecticBasics.Pl k) (L : ∀ (β : SymplecticTransfer.Blocks n) (i : Fin β.r), SymplecticTransfer.SqInt w (β.B i) → SymplecticTransfer.LF)
    (hL : ∀ β i δ, UnitaryLift.IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (L β i δ)) (𝔣 : SymplecticTransfer.Fam n w) (z : 𝔣.Z)
    (hu : ∀ i, ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (𝔣.β.B i), (𝔣.δ i).π g = 1)
    (hle : AutomorphicRepresentationsGL.Wh (ρ.loc w) (AutomorphicTensorProduct.ψv w) ⊆ 𝔣.FamilyWhittakerModel (AutomorphicTensorProduct.ψv w) z) (hτ : (τ.loc w).Sph) (hρ : (ρ.loc w).Sph)
    {P Pd : Polynomial ℂ} {ε : ℂ → ℂ} (hJ : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc w) (ρ.loc w) (AutomorphicTensorProduct.ψv w) P Pd ε) :
    (∀ t, AutomorphicRepresentationsGL.evq w P t = ∏ i, AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).P (t + z i)) ∧
    (∀ t, AutomorphicRepresentationsGL.evq w Pd t = ∏ i, AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).Pd (t - z i)) ∧ (SymplecticTransfer.Unram w (AutomorphicTensorProduct.ψv w) → ε = 1) := by
  have G : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k w) (AutomorphicTensorProduct.ψv w) := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  have := AutomorphicRepresentationsGL.Lc.ne_B 𝔣.β
  have gτ := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good τ w
  have wτ := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS τ w hN
  have gs : ∀ i, (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))).Good := fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (AutomorphicComparison.sq_good _)
  have ws : ∀ i, AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))) (AutomorphicTensorProduct.ψv w) := fun i => by
    have cf : cl (x := WeilDeligneTheory.ptV k w) (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))) = cl (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) := LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _
    exact (BaseChangeAndInduction.generic_class_iff_generic (gs i)).1 (cf ▸ generic_class_squareIntegrable w (𝔣.δ i))
  have ss : ∀ i, (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ i))).Sph := fun i => by
    have := (𝔣.δ i).irr.1
    obtain ⟨y, hy⟩ := exists_ne (0 : (𝔣.δ i).V)
    refine (AutomorphicRepresentationsGL.Red.sph_reidx (x := WeilDeligneTheory.ptV k w) _).2 ⟨y, hy, fun g hg => ?_⟩
    show (𝔣.δ i).π g y = y
    rw [hu i g hg]; rfl
  choose γ hγ using fun i => RankinSelbergTheory.hecke_ex (gs i) (ss i)
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex gτ hτ
  obtain ⟨α', hα', hms⟩ := sat_fam hS hn ρ w 𝔣 z hle hρ γ hγ
  obtain ⟨eP, ePd, eε⟩ := RankinSelbergTheory.le_unr hN hn gτ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ w) hα hα' G.1 G.2 wτ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS ρ w hn) hJ
  have eL := fun i => RankinSelbergTheory.le_unr hN Fintype.card_pos gτ (gs i) hα (hγ i) G.1 G.2 wτ (ws i) (hL 𝔣.β i (𝔣.δ i))
  have hX : ∀ f : ℂ → ℂ, ∏ b, f (α' b) = ∏ i, ∏ c, f (γ i c * (SymplecticTransfer.qv w : ℂ) ^ (-z i)) := fun f => by
    rw [prod_eq_multiset_map_prod, hms, prod_map_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Multiset.map_map]; rfl
  refine ⟨fun t => ?_, fun t => ?_, eε⟩
  · have r : ∀ i, AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).P (t + z i) =
        ∏ a, ∏ c, (1 - α a * γ i c * (SymplecticTransfer.qv w : ℂ) ^ (-(t + z i))) := fun i => by rw [(eL i).1, eval_eulerPolynomial_eq_prod₂]
    rw [Finset.prod_congr rfl fun i _ => r i, Finset.prod_comm, eP, eval_eulerPolynomial_eq_prod₂]
    refine Finset.prod_congr rfl fun a _ => (hX fun y => 1 - α a * y * (SymplecticTransfer.qv w : ℂ) ^ (-t)).trans ?_
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun c _ => ?_
    rw [neg_add, Complex.cpow_add _ _ q0]; ring
  · have r : ∀ i, AutomorphicRepresentationsGL.evq w (L 𝔣.β i (𝔣.δ i)).Pd (t - z i) =
        ∏ a, ∏ c, (1 - (α a)⁻¹ * (γ i c)⁻¹ * (SymplecticTransfer.qv w : ℂ) ^ (-(t - z i))) := fun i => by
      rw [(eL i).2.1, eval_eulerPolynomial_eq_prod₂]; rfl
    rw [Finset.prod_congr rfl fun i _ => r i, Finset.prod_comm, ePd, eval_eulerPolynomial_eq_prod₂]
    refine Finset.prod_congr rfl fun a _ => (hX fun y => 1 - (α a)⁻¹ * y⁻¹ * (SymplecticTransfer.qv w : ℂ) ^ (-t)).trans ?_
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun c _ => ?_
    have e : (SymplecticTransfer.qv w : ℂ) ^ (-(t - z i)) = (SymplecticTransfer.qv w : ℂ) ^ (-t) * ((SymplecticTransfer.qv w : ℂ) ^ (-z i))⁻¹ := by
      rw [show -(t - z i) = -t + z i by ring, Complex.cpow_add _ _ q0, Complex.cpow_neg (SymplecticTransfer.qv w : ℂ) (z i), inv_inv]
    rw [e, mul_inv]; ring
end UnitaryLift.CuspidalSupportGamma
end
end
section
open NumberField Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.CuspidalSupportGamma
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassSubquotientOfProduct)
open BaseChangeAndInduction (MeromorphicEq gam multisetGammaFactor rankinSelbergGammaFactor)
open AutomorphicComparison (Rp GLv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem exists_rankinSelberg_factors (hS : RankinSelbergTheory.Sha) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n)) :
    ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors τ ρ P Pd ε := by
  have h : ∀ w : AdelicSymplecticBasics.Pl k, ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc w) (ρ.loc w) (AutomorphicTensorProduct.ψv w) P Pd ε := fun w => by
    have G : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k w) (AutomorphicTensorProduct.ψv w) := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
    obtain ⟨P, Pd, ε, d⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G (a := AutomorphicTensorProduct.localComponentClass τ w) (b := AutomorphicTensorProduct.localComponentClass ρ w) (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hN)
      (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hn) (BaseChangeAndInduction.CuspFormLocalComponents₂.generic_localComponent hS τ w hN) (BaseChangeAndInduction.CuspFormLocalComponents₂.generic_localComponent hS ρ w hn)
    exact ⟨P, Pd, ε, d.any (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good τ w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ w)⟩
  choose P Pd ε h using h
  exact ⟨P, Pd, ε, h⟩
theorem hasProd_compl {β : Type} {f : β → ℂ} {c : ℂ} (h : HasProd f c) (T : Finset β) (hT : ∀ b ∈ T, f b ≠ 0) :
    HasProd (fun b : {b // b ∉ T} => f b) (c * ∏ b ∈ T, (f b)⁻¹) := by
  classical
  have h1 : HasProd (fun b => if b ∈ T then (f b)⁻¹ else 1) (∏ b ∈ T, (f b)⁻¹) := by
    have := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional β)
      (f := fun b => if b ∈ T then (f b)⁻¹ else 1) (s := T) fun b hb => if_neg hb
    rwa [Finset.prod_congr rfl fun b hb => if_pos hb] at this
  have h2 := h.mul h1
  have e : (fun b => f b * if b ∈ T then (f b)⁻¹ else 1) = Set.mulIndicator {b | b ∉ T} f := funext fun b => by
    by_cases hb : b ∈ T
    · simp [hb, hT b hb]
    · simp [hb]
  rw [e] at h2
  exact (hasProd_subtype_iff_mulIndicator (s := {b | b ∉ T})).2 h2
theorem diff_eps (hS : RankinSelbergTheory.Sha) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (w : AdelicSymplecticBasics.Pl k) {P Pd : Polynomial ℂ} {ε : ℂ → ℂ} (hJ : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc w) (ρ.loc w) (AutomorphicTensorProduct.ψv w) P Pd ε) :
    Differentiable ℂ ε := by
  have G : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k w) (AutomorphicTensorProduct.ψv w) := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  exact BaseChangeAndInduction.G.mono_diff (x := WeilDeligneTheory.ptV k w) (LocalHarmonicAnalysis.Ja.mono_LE (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good τ w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ w) G.1 G.2
    (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS τ w hN) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS ρ w hn) hJ)
theorem differentiable_eval_qPow (w : AdelicSymplecticBasics.Pl k) (P : Polynomial ℂ) : Differentiable ℂ (AutomorphicRepresentationsGL.evq w P) :=
  BaseChangeAndInduction.G.differentiable_evalQPow (x := WeilDeligneTheory.ptV k w) P
variable [IsCMField k]
theorem bad_v (hS : RankinSelbergTheory.Sha) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (ℓ : ∀ w : AdelicSymplecticBasics.Pl k, LTw n w) (hL : ∀ w β i δ, UnitaryLift.IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℓ w β i δ))
    {v : V k} (𝔉 : FamilyOverPlaces n v) (y : ZZ 𝔉)
    (hle : ∀ w : Ov v, AutomorphicRepresentationsGL.Wh (ρ.loc w.1) (AutomorphicTensorProduct.ψv w.1) ⊆ (𝔉 w).FamilyWhittakerModel (AutomorphicTensorProduct.ψv w.1) (zc y w))
    {P Pd : AdelicSymplecticBasics.Pl k → Polynomial ℂ} {ε : AdelicSymplecticBasics.Pl k → ℂ → ℂ}
    (hJ : ∀ w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc w) (ρ.loc w) (AutomorphicTensorProduct.ψv w) (P w) (Pd w) (ε w)) (s : ℂ) :
    (∏ w : Ov v, ε w.1 (s + 1 / 2) * AutomorphicRepresentationsGL.evq w.1 (P w.1) (s + 1 / 2)) * gD 𝔉 (fun w => ℓ w.1) (fun j => y j + s) =
      (∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (Pd w.1) (1 - (s + 1 / 2))) * gN 𝔉 (fun w => ℓ w.1) (fun j => y j + s) := by
  have key : ∀ w : Ov v, MeromorphicEq (fun t => ε w.1 t * AutomorphicRepresentationsGL.evq w.1 (P w.1) t / AutomorphicRepresentationsGL.evq w.1 (Pd w.1) (1 - t))
      (FamilyFactorProduct (ℓ w.1) (𝔉 w) (zc y w)) := fun w =>
    bad_loc hS hN hn τ ρ w.1 (ℓ w.1) (hL w.1) (𝔉 w) (zc y w) (hle w) (hJ w.1)
  have E := (BaseChangeAndInduction.MeromorphicEq.prod Finset.univ fun w _ => key w).shift (1 / 2)
  have m1 : BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero fun s : ℂ => ∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (Pd w.1) (1 - (s + 1 / 2)) :=
    BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero.prod _ fun w _ => ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := WeilDeligneTheory.ptV k w.1) (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one (hJ w.1)).2).refl (1 / 2)).congr
      (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => by ring_nf; rfl)
  have m2 := meromorphic_gD_shift 𝔉 (fun w => ℓ w.1) y fun j => (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one (hL _ _ _ _)).2
  have C : MeromorphicEq (fun s => (∏ w : Ov v, ε w.1 (s + 1 / 2) * AutomorphicRepresentationsGL.evq w.1 (P w.1) (s + 1 / 2)) *
      gD 𝔉 (fun w => ℓ w.1) (fun j => y j + s))
      (fun s => (∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (Pd w.1) (1 - (s + 1 / 2))) * gN 𝔉 (fun w => ℓ w.1) (fun j => y j + s)) := by
    filter_upwards [E, m1.ne, m2.ne] with s h a b
    rw [← ratio 𝔉 (fun w => ℓ w.1) y s, Finset.prod_div_distrib, div_eq_div_iff a b] at h
    linear_combination h
  refine congrFun (C.eq_of_cont ?_ ?_) s
  · exact ((Differentiable.fun_finsetProd fun w _ => (diff_eps hS hN hn τ ρ w.1 (hJ w.1)).comp
      (differentiable_id.add_const _) |>.mul ((differentiable_eval_qPow w.1 _).comp (differentiable_id.add_const _))).mul
      (differentiable_gammaDenominator 𝔉 _ y)).continuous
  · exact ((Differentiable.fun_finsetProd fun w _ => (differentiable_eval_qPow w.1 _).comp
      ((differentiable_id.add_const _).const_sub _)).mul (differentiable_gammaNumerator 𝔉 _ y)).continuous
end UnitaryLift.CuspidalSupportGamma
end
end
section
open NumberField Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.CuspidalSupportGamma
open BaseChangeAndInduction (MeromorphicEq)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem eval_qPow_ne_zero_of_re_large (w : AdelicSymplecticBasics.Pl k) (P : Polynomial ℂ) (h : P.eval 0 = 1) :
    ∃ X : ℝ, ∀ t : ℂ, X < t.re → AutomorphicRepresentationsGL.evq w P t ≠ 0 := by
  have hc : ∀ᶠ x in nhds (0 : ℂ), P.eval x ≠ 0 := P.continuous.continuousAt.eventually_ne (by rw [h]; exact one_ne_zero)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 hc
  have q1 : (1 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  refine ⟨-Real.logb (SymplecticTransfer.qv w) δ, fun t ht => hδ ?_⟩
  rw [dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
  calc SymplecticTransfer.qv w ^ (-t.re) < SymplecticTransfer.qv w ^ (Real.logb (SymplecticTransfer.qv w) δ) := Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith)
    _ = δ := Real.rpow_logb (by linarith) q1.ne' δ0
variable [IsCMField k]
theorem euler_v (hS : RankinSelbergTheory.Sha) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (ℓ : ∀ w : AdelicSymplecticBasics.Pl k, LTw n w) (hL : ∀ w β i δ, UnitaryLift.IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℓ w β i δ))
    {v : V k} (𝔉 : FamilyOverPlaces n v) (y : ZZ 𝔉)
    (hle : ∀ w : Ov v, AutomorphicRepresentationsGL.Wh (ρ.loc w.1) (AutomorphicTensorProduct.ψv w.1) ⊆ (𝔉 w).FamilyWhittakerModel (AutomorphicTensorProduct.ψv w.1) (zc y w)) (hu : IsUnramifiedFamily 𝔉)
    (hs : ∀ w : Ov v, (τ.loc w.1).Sph ∧ (ρ.loc w.1).Sph ∧ SymplecticTransfer.Unram w.1 (AutomorphicTensorProduct.ψv w.1))
    {P Pd : AdelicSymplecticBasics.Pl k → Polynomial ℂ} {ε : AdelicSymplecticBasics.Pl k → ℂ → ℂ}
    (hJ : ∀ w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc w) (ρ.loc w) (AutomorphicTensorProduct.ψv w) (P w) (Pd w) (ε w)) (t : ℂ) :
    (∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (P w.1) t = iL 𝔉 (fun w => ℓ w.1) fun j => t + y j) ∧
    (∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (Pd w.1) t = iLd 𝔉 (fun w => ℓ w.1) fun j => t - y j) ∧ ∀ w : Ov v, ε w.1 t = 1 := by
  have U := fun w : Ov v => unr_loc hS hN hn τ ρ w.1 (ℓ w.1) (hL w.1) (𝔉 w) (zc y w) (hu w).2 (hle w) (hs w).1
    (hs w).2.1 (hJ w.1)
  refine ⟨?_, ?_, fun w => by rw [(U w).2.2 (hs w).2.2]; rfl⟩
  · rw [iL, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun w _ => (U w).1 t
  · rw [iLd, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun w _ => (U w).2.1 t
theorem core (hS : RankinSelbergTheory.Sha) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (ℓ : ∀ w : AdelicSymplecticBasics.Pl k, LTw n w) (hL : ∀ w β i δ, UnitaryLift.IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℓ w β i δ))
    (F : ∀ v : V k, FamilyOverPlaces n v) (y : ∀ v, ZZ (F v))
    (hle : ∀ v (w : Ov v), AutomorphicRepresentationsGL.Wh (ρ.loc w.1) (AutomorphicTensorProduct.ψv w.1) ⊆ (F v w).FamilyWhittakerModel (AutomorphicTensorProduct.ψv w.1) (zc (y v) w))
    {a b : ℂ → ℂ} (hG : RankinSelbergTheory.Gam τ ρ a b) (T : Finset (V k))
    (hT : ∀ v ∉ T, IsUnramifiedFamily (F v) ∧ ∀ w : Ov v, (τ.loc w.1).Sph ∧ (ρ.loc w.1).Sph ∧ SymplecticTransfer.Unram w.1 (AutomorphicTensorProduct.ψv w.1)) :
    ∃ (D A B : ℂ → ℂ) (X : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∀ s : ℂ, X < s.re →
        (∃ c, HasProd (fun v : {v // v ∉ T} => (iL (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 + y v j)⁻¹) c ∧
          A s = D s * c) ∧
        ∃ c, HasProd (fun v : {v // v ∉ T} => (iLd (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 - y v j)⁻¹) c ∧
          B (-s) = D (-s) * c) ∧
      ∀ s, A s * (b (s + 1 / 2) * ∏ v ∈ T, gD (F v) (fun w => ℓ w.1) fun j => y v j + s) =
        B s * (a (s + 1 / 2) * ∏ v ∈ T, gN (F v) (fun w => ℓ w.1) fun j => y v j + s) := by
  obtain ⟨P, Pd, ε, hJ⟩ := exists_rankinSelberg_factors hS hN hn τ ρ
  obtain ⟨da, db, -, -, hg⟩ := hG
  obtain ⟨f, g, Q, df, dg, dQ, Q0, hf, hgL, hfe⟩ := hg P Pd ε hJ
  obtain ⟨x₀, hx₀⟩ := hf
  obtain ⟨x₁, hx₁⟩ := hgL
  have ne : ∀ v : V k, ∀ w : Ov v, ∃ X : ℝ, ∀ t : ℂ, X < t.re →
      AutomorphicRepresentationsGL.evq w.1 (P w.1) t ≠ 0 ∧ AutomorphicRepresentationsGL.evq w.1 (Pd w.1) t ≠ 0 := fun v w => by
    obtain ⟨X, hX⟩ := eval_qPow_ne_zero_of_re_large w.1 (P w.1) (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one (hJ w.1)).1
    obtain ⟨X', hX'⟩ := eval_qPow_ne_zero_of_re_large w.1 (Pd w.1) (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one (hJ w.1)).2
    exact ⟨max X X', fun t ht => ⟨hX t (lt_of_le_of_lt (le_max_left _ _) ht), hX' t (lt_of_le_of_lt (le_max_right _ _) ht)⟩⟩
  choose Xw hXw using ne
  set XT : ℝ := ∑ v ∈ T, ∑ w : Ov v, |Xw v w| with hXT
  have hXT' : ∀ v ∈ T, ∀ w, Xw v w ≤ XT := fun v hv w =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun w => |Xw v w|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ w)).trans (Finset.single_le_sum (f := fun v => ∑ w : Ov v, |Xw v w|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hv))
  refine ⟨fun s => Q (s + 1 / 2), fun s => f (s + 1 / 2) * ∏ v ∈ T, ∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (P w.1) (s + 1 / 2),
    fun s => g (1 / 2 - s) * ∏ v ∈ T, ∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (Pd w.1) (1 / 2 - s), |x₀| + |x₁| + XT,
    dQ.comp (differentiable_id.add_const _), fun h => Q0 (funext fun s => by simpa using congrFun h (s - 1 / 2)),
    (df.comp (differentiable_id.add_const _)).mul (Differentiable.fun_finsetProd fun v _ =>
      Differentiable.fun_finsetProd fun w _ => (differentiable_eval_qPow w.1 _).comp (differentiable_id.add_const _)),
    (dg.comp (differentiable_id.const_sub _)).mul (Differentiable.fun_finsetProd fun v _ =>
      Differentiable.fun_finsetProd fun w _ => (differentiable_eval_qPow w.1 _).comp (differentiable_id.const_sub _)),
    fun s hs => ⟨?_, ?_⟩, fun s => ?_⟩
  · have XT0 : 0 ≤ XT := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have ht : x₀ < (s + 1 / 2).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith [le_abs_self x₀, abs_nonneg x₁]
    obtain ⟨c, hc, hfc⟩ := hx₀ (s + 1 / 2) ht
    have h2 := hasProd_compl (hasProd_V hc) T fun v hv => Finset.prod_ne_zero_iff.2 fun w _ => inv_ne_zero
      (hXw v w (s + 1 / 2) (by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
        linarith [hXT' v hv w, abs_nonneg x₀, abs_nonneg x₁])).1
    refine ⟨c * ∏ v ∈ T, (∏ w : Ov v, ((P w.1).eval ((SymplecticTransfer.qv w.1 : ℂ) ^ (-(s + 1 / 2))))⁻¹)⁻¹, ?_, ?_⟩
    · convert h2 using 1
      funext v
      rw [← (euler_v hS hN hn τ ρ ℓ hL (F v.1) (y v.1) (hle v.1) (hT v.1 v.2).1 (hT v.1 v.2).2 hJ _).1,
        Finset.prod_inv_distrib]
      rfl
    · show f (s + 1 / 2) * _ = Q (s + 1 / 2) * _
      rw [hfc, mul_assoc]
      congr 1
      refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
      rw [Finset.prod_inv_distrib, inv_inv]; rfl
  · have ht : x₁ < (s + 1 / 2).re := by
      have XT0 : 0 ≤ XT := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith [le_abs_self x₁, abs_nonneg x₀]
    obtain ⟨c, hc, hgc⟩ := hx₁ (s + 1 / 2) ht
    have h2 := hasProd_compl (hasProd_V hc) T fun v hv => Finset.prod_ne_zero_iff.2 fun w _ => inv_ne_zero
      (hXw v w (s + 1 / 2) (by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
        have XT0 : 0 ≤ XT := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith [hXT' v hv w, abs_nonneg x₀, abs_nonneg x₁])).2
    refine ⟨c * ∏ v ∈ T, (∏ w : Ov v, ((Pd w.1).eval ((SymplecticTransfer.qv w.1 : ℂ) ^ (-(s + 1 / 2))))⁻¹)⁻¹, ?_, ?_⟩
    · convert h2 using 1
      funext v
      rw [← (euler_v hS hN hn τ ρ ℓ hL (F v.1) (y v.1) (hle v.1) (hT v.1 v.2).1 (hT v.1 v.2).2 hJ _).2.1,
        Finset.prod_inv_distrib]
      rfl
    · show g (1 / 2 - -s) * _ = Q (-s + 1 / 2) * _
      rw [show (1 : ℂ) / 2 - -s = s + 1 / 2 by ring, hgc]
      beta_reduce
      rw [show (1 : ℂ) - (s + 1 / 2) = -s + 1 / 2 by ring, mul_assoc]
      congr 1
      refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
      rw [Finset.prod_inv_distrib, inv_inv]; rfl
  · have hε : ∏ᶠ w, ε w (s + 1 / 2) = ∏ v ∈ T, ∏ w : Ov v, ε w.1 (s + 1 / 2) := by
      have one : ∀ v ∉ T, ∀ w : Ov v, ε w.1 (s + 1 / 2) = 1 := fun v hv =>
        (euler_v hS hN hn τ ρ ℓ hL (F v) (y v) (hle v) (hT v hv).1 (hT v hv).2 hJ (s + 1 / 2)).2.2
      rw [finprod_V (fun w => ε w (s + 1 / 2)) (ev_V.2 ((Finset.eventually_cofinite_notMem T).mono one))]
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      by_contra h
      exact hv (Finset.prod_eq_one fun w _ => one v h w)
    have e1 : ∏ v ∈ T, ((∏ w : Ov v, ε w.1 (s + 1 / 2)) * (∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (P w.1) (s + 1 / 2)) *
        gD (F v) (fun w => ℓ w.1) fun j => y v j + s) =
        ∏ v ∈ T, ((∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (Pd w.1) (1 / 2 - s)) * gN (F v) (fun w => ℓ w.1) fun j => y v j + s) :=
      Finset.prod_congr rfl fun v _ => by
        rw [← Finset.prod_mul_distrib, bad_v hS hN hn τ ρ ℓ hL (F v) (y v) (hle v) hJ s,
          show (1 : ℂ) - (s + 1 / 2) = 1 / 2 - s by ring]
    simp only [Finset.prod_mul_distrib] at e1
    have h := hfe (s + 1 / 2)
    rw [hε, show (1 : ℂ) - (s + 1 / 2) = 1 / 2 - s by ring] at h
    show f (s + 1 / 2) * _ * _ = g (1 / 2 - s) * _ * _
    linear_combination ((∏ v ∈ T, ∏ w : Ov v, AutomorphicRepresentationsGL.evq w.1 (P w.1) (s + 1 / 2)) *
      ∏ v ∈ T, gD (F v) (fun w => ℓ w.1) fun j => y v j + s) * h + (a (s + 1 / 2) * g (1 / 2 - s)) * e1
end UnitaryLift.CuspidalSupportGamma
end
end
section
open NumberField Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.CuspidalSupportGamma
theorem hasProd_extend {β : Type} [DecidableEq β] {f : β → ℂ} {c : ℂ} {S T : Finset β} (h : HasProd (fun b : {b // b ∉ T} => f b) c)
    (hST : S ⊆ T) : HasProd (fun b : {b // b ∉ S} => f b) (c * ∏ b ∈ T \ S, f b) := by
  classical
  have h0 : HasProd (Set.mulIndicator {b | b ∉ T} f) c := (hasProd_subtype_iff_mulIndicator (s := {b | b ∉ T})).1 h
  have h1 : HasProd (fun b => if b ∈ T \ S then f b else 1) (∏ b ∈ T \ S, f b) := by
    have := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional β)
      (f := fun b => if b ∈ T \ S then f b else 1) (s := T \ S) fun b hb => if_neg hb
    rwa [Finset.prod_congr rfl fun b hb => if_pos hb] at this
  have h2 := h0.mul h1
  have e : (fun b => Set.mulIndicator {b | b ∉ T} f b * if b ∈ T \ S then f b else 1) =
      Set.mulIndicator {b | b ∉ S} f := funext fun b => by
    by_cases hT : b ∈ T
    · by_cases hS : b ∈ S
      · simp [hT, hS]
      · simp [hT, hS]
    · have hS : b ∉ S := fun h => hT (hST h)
      simp [hT, hS]
  rw [e] at h2
  exact (hasProd_subtype_iff_mulIndicator (s := {b | b ∉ S})).2 h2
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k]
theorem exists_complexPlace_embedding (φ : k →+* ℂ) : ∃ w : AutomorphicRepresentationsGL.CP k, φ = w.1.embedding ∨ φ = ComplexEmbedding.conjugate w.1.embedding := by
  refine ⟨⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩, ?_⟩
  rcases InfinitePlace.embedding_mk_eq φ with h | h
  · exact .inl h.symm
  · exact .inr (by rw [h]; exact (star_star φ).symm)
theorem same_inf (hH : RankinSelbergTheory.H2) {n : ℕ} {𝒲 𝒲' : WMs k n} {a : AutomorphicRepresentationsGL.CP k → ℤ} {st : AutomorphicRepresentationsGL.CP k → ℕ}
    {τ τ' : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))} (h : IsLift 𝒲 a st τ) (h' : IsLift 𝒲' a st τ') : RankinSelbergTheory.SameInf τ τ' :=
  hH k _ τ τ' h.unit h'.unit fun φ => by
    obtain ⟨w, rfl | rfl⟩ := exists_complexPlace_embedding φ
    · rw [(h.inf w).1, (h'.inf w).1]
    · rw [(h.inf w).2, (h'.inf w).2]
open Classical in
theorem shrink {n : ℕ} (ℓ : ∀ w : AdelicSymplecticBasics.Pl k, LTw n w) (F : ∀ v : V k, FamilyOverPlaces n v) (y : ∀ v, ZZ (F v))
    (hone : ∀ v j, (lf (F v) (fun w => ℓ w.1) j).P.eval 0 = 1 ∧ (lf (F v) (fun w => ℓ w.1) j).Pd.eval 0 = 1)
    {a b : ℂ → ℂ} {S T : Finset (V k)} (hST : S ⊆ T)
    (hR : ∀ v ∈ T \ S, ∀ j, (lf (F v) (fun w => ℓ w.1) j).c = 1 ∧ (lf (F v) (fun w => ℓ w.1) j).k = 0)
    (hc : ∃ (D A B : ℂ → ℂ) (X : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∀ s : ℂ, X < s.re →
        (∃ c, HasProd (fun v : {v // v ∉ T} => (iL (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 + y v j)⁻¹) c ∧
          A s = D s * c) ∧
        ∃ c, HasProd (fun v : {v // v ∉ T} => (iLd (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 - y v j)⁻¹) c ∧
          B (-s) = D (-s) * c) ∧
      ∀ s, A s * (b (s + 1 / 2) * ∏ v ∈ T, gD (F v) (fun w => ℓ w.1) fun j => y v j + s) =
        B s * (a (s + 1 / 2) * ∏ v ∈ T, gN (F v) (fun w => ℓ w.1) fun j => y v j + s)) :
    ∃ (D A B : ℂ → ℂ) (X : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∀ s : ℂ, X < s.re →
        A s = D s * ∏' v : {v // v ∉ S}, (iL (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 + y v j)⁻¹ ∧
        B (-s) = D (-s) * ∏' v : {v // v ∉ S}, (iLd (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 - y v j)⁻¹) ∧
      ∀ s, A s * (b (s + 1 / 2) * ∏ v ∈ S, gD (F v) (fun w => ℓ w.1) fun j => y v j + s) =
        B s * (a (s + 1 / 2) * ∏ v ∈ S, gN (F v) (fun w => ℓ w.1) fun j => y v j + s) := by
  obtain ⟨D', A', B', X, dD, D0, dA, dB, hE, hF⟩ := hc
  have eN : ∀ v ∈ T \ S, ∀ s, gN (F v) (fun w => ℓ w.1) (fun j => y v j + s) = iL (F v) (fun w => ℓ w.1) (fun j => s + 1 / 2 + y v j) :=
    fun v hv s => by
      unfold gN eps
      rw [Finset.prod_eq_one fun j _ => by rw [(hR v hv j).1, (hR v hv j).2]; simp, one_mul]
      congr 1; funext j; ring
  have eD : ∀ v s, gD (F v) (fun w => ℓ w.1) (fun j => y v j + -s) = iLd (F v) (fun w => ℓ w.1) (fun j => s + 1 / 2 - y v j) :=
    fun v s => by unfold gD; congr 1; funext j; ring
  have ne : ∀ v : V k, ∃ Xv : ℝ, v ∈ T \ S → ∀ s : ℂ, Xv < s.re →
      iL (F v) (fun w => ℓ w.1) (fun j => s + 1 / 2 + y v j) ≠ 0 ∧
        iLd (F v) (fun w => ℓ w.1) (fun j => s + 1 / 2 - y v j) ≠ 0 := fun v => by
    have hj : ∀ j : FamilyBlockIndex (F v), ∃ Xj : ℝ, ∀ t : ℂ, Xj < t.re →
        AutomorphicRepresentationsGL.evq j.1.1 (lf (F v) (fun w => ℓ w.1) j).P t ≠ 0 ∧ AutomorphicRepresentationsGL.evq j.1.1 (lf (F v) (fun w => ℓ w.1) j).Pd t ≠ 0 :=
      fun j => by
        obtain ⟨X1, h1⟩ := eval_qPow_ne_zero_of_re_large (k := k) j.1.1 _ (hone v j).1
        obtain ⟨X2, h2⟩ := eval_qPow_ne_zero_of_re_large (k := k) j.1.1 _ (hone v j).2
        exact ⟨max X1 X2, fun t ht => ⟨h1 t (lt_of_le_of_lt (le_max_left _ _) ht),
          h2 t (lt_of_le_of_lt (le_max_right _ _) ht)⟩⟩
    choose Xj hXj using hj
    have bd : ∀ (s : ℂ), ∑ j, (|Xj j| + ‖y v j‖) < s.re → ∀ j, Xj j < (s + 1 / 2 + y v j).re ∧
        Xj j < (s + 1 / 2 - y v j).re := fun s hs j => by
      have h1 : |Xj j| + ‖y v j‖ ≤ ∑ j, (|Xj j| + ‖y v j‖) :=
        Finset.single_le_sum (f := fun j => |Xj j| + ‖y v j‖) (fun _ _ => by positivity) (Finset.mem_univ j)
      have h2 := abs_le.1 (Complex.abs_re_le_norm (y v j))
      simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
      constructor <;> linarith [le_abs_self (Xj j)]
    exact ⟨∑ j, (|Xj j| + ‖y v j‖), fun _ s hs => ⟨Finset.prod_ne_zero_iff.2 fun j _ => (hXj j _ (bd s hs j).1).1,
      Finset.prod_ne_zero_iff.2 fun j _ => (hXj j _ (bd s hs j).2).2⟩⟩
  choose XR hXR using ne
  have hsumAbsNonneg : 0 ≤ ∑ v ∈ T \ S, |XR v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hXR' : ∀ v ∈ T \ S, ∀ s : ℂ, ∑ v ∈ T \ S, |XR v| < s.re →
      iL (F v) (fun w => ℓ w.1) (fun j => s + 1 / 2 + y v j) ≠ 0 ∧
        iLd (F v) (fun w => ℓ w.1) (fun j => s + 1 / 2 - y v j) ≠ 0 := fun v hv s hs =>
    hXR v hv s (lt_of_le_of_lt ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun v => |XR v|) (fun _ _ => abs_nonneg _) hv)) hs)
  refine ⟨fun s => D' s * ∏ v ∈ T \ S, (gN (F v) (fun w => ℓ w.1) (fun j => y v j + s) *
      gD (F v) (fun w => ℓ w.1) (fun j => y v j + s)),
    fun s => A' s * ∏ v ∈ T \ S, gD (F v) (fun w => ℓ w.1) (fun j => y v j + s),
    fun s => B' s * ∏ v ∈ T \ S, gN (F v) (fun w => ℓ w.1) (fun j => y v j + s),
    |X| + ∑ v ∈ T \ S, |XR v| + 1,
    dD.mul (Differentiable.fun_finsetProd fun v _ => (differentiable_gammaNumerator _ _ _).mul (differentiable_gammaDenominator _ _ _)), ?_,
    dA.mul (Differentiable.fun_finsetProd fun v _ => differentiable_gammaDenominator _ _ _),
    dB.mul (Differentiable.fun_finsetProd fun v _ => differentiable_gammaNumerator _ _ _), fun s hs => ?_, fun s => ?_⟩
  · obtain ⟨s0, h0⟩ := Function.ne_iff.1 D0
    have m : BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero fun s => D' s * ∏ v ∈ T \ S, (gN (F v) (fun w => ℓ w.1) (fun j => y v j + s) *
        gD (F v) (fun w => ℓ w.1) (fun j => y v j + s)) := by
      refine (BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire dD h0).mul (BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero.prod _ fun v hv => ?_)
      refine (BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire (differentiable_gammaNumerator (F v) _ (y v)) (z := ((∑ v ∈ T \ S, |XR v| + 1 : ℝ) : ℂ)) ?_).mul
        (meromorphic_gD_shift _ _ _ fun j => (hone v j).2)
      rw [eN v hv]
      exact (hXR' v hv _ (by simp)).1
    intro h
    refine m.2 0 (meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun z => ?_))
    exact congrFun h z
  · have hX : X < s.re := by linarith [le_abs_self X]
    have hs' : ∑ v ∈ T \ S, |XR v| < s.re := by linarith [abs_nonneg X]
    obtain ⟨⟨c, hc, hA⟩, ⟨c', hc', hB⟩⟩ := hE s hX
    refine ⟨?_, ?_⟩
    · rw [(hasProd_extend (f := fun v => (iL (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 + y v j)⁻¹) hc hST).tprod_eq]
      have key : (∏ v ∈ T \ S, (gN (F v) (fun w => ℓ w.1) (fun j => y v j + s) *
          gD (F v) (fun w => ℓ w.1) (fun j => y v j + s))) *
          ∏ v ∈ T \ S, (iL (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 + y v j)⁻¹ =
          ∏ v ∈ T \ S, gD (F v) (fun w => ℓ w.1) (fun j => y v j + s) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv => ?_
        rw [eN v hv s, mul_right_comm, mul_inv_cancel₀ (hXR' v hv s hs').1, one_mul]
      show A' s * _ = D' s * _ * (c * _)
      linear_combination (∏ v ∈ T \ S, gD (F v) (fun w => ℓ w.1) (fun j => y v j + s)) * hA - (D' s * c) * key
    · rw [(hasProd_extend (f := fun v => (iLd (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 - y v j)⁻¹) hc' hST).tprod_eq]
      have key : (∏ v ∈ T \ S, (gN (F v) (fun w => ℓ w.1) (fun j => y v j + -s) *
          gD (F v) (fun w => ℓ w.1) (fun j => y v j + -s))) *
          ∏ v ∈ T \ S, (iLd (F v) (fun w => ℓ w.1) fun j => s + 1 / 2 - y v j)⁻¹ =
          ∏ v ∈ T \ S, gN (F v) (fun w => ℓ w.1) (fun j => y v j + -s) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv => ?_
        rw [eD v s, mul_assoc, mul_inv_cancel₀ (hXR' v hv s hs').2, mul_one]
      show B' (-s) * _ = D' (-s) * _ * (c' * _)
      linear_combination (∏ v ∈ T \ S, gN (F v) (fun w => ℓ w.1) (fun j => y v j + -s)) * hB - (D' (-s) * c') * key
  · have h1 := Finset.prod_sdiff (f := fun v => gD (F v) (fun w => ℓ w.1) (fun j => y v j + s)) hST
    have h2 := Finset.prod_sdiff (f := fun v => gN (F v) (fun w => ℓ w.1) (fun j => y v j + s)) hST
    show A' s * _ * _ = B' s * _ * _
    linear_combination hF s + (A' s * b (s + 1 / 2)) * h1 - (B' s * a (s + 1 / 2)) * h2
end UnitaryLift.CuspidalSupportGamma
end
end
section
open NumberField Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open UnitaryLift.CuspidalSupportGamma
theorem ne_shift {f : ℂ → ℂ} (h : f ≠ 0) : (fun s => f (s + 1 / 2)) ≠ 0 := fun e =>
  h (funext fun s => by simpa using congrFun e (s - 1 / 2))
theorem lift_rankinSelberg_functional_equation (hS : RankinSelbergTheory.Sha) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) (hH : RankinSelbergTheory.H2) : AllL fun E _ _ n _ ψ m σ0 ℒ =>
    ∀ ρ : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen ρ.1 0 → ∃ gn gd : ℂ → ℂ, Differentiable ℂ gn ∧ Differentiable ℂ gd ∧
    gn ≠ 0 ∧ gd ≠ 0 ∧ ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ (p : CuspLocalWhittakerData ψ ρ) (S : Finset (V E)),
    (∀ v ∉ S, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsUnramifiedFamily (p.F v) ∧ ∀ w : Ov v, (ρ.loc w.1).Sph) →
    ∃ (D A B : ℂ → ℂ) (X : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∀ s : ℂ, X < s.re →
        A s = D s * ∏' v : {v // v ∉ S}, (iL (p.F v) (ℒ.at σ v) fun j => s + 1 / 2 + p.Z v j)⁻¹ ∧
        B (-s) = D (-s) * ∏' v : {v // v ∉ S}, (iLd (p.F v) (ℒ.at σ v) fun j => s + 1 / 2 - p.Z v j)⁻¹) ∧
      ∀ s, A s * (gd s * ∏ v ∈ S, gD (p.F v) (ℒ.at σ v) fun j => p.Z v j + s) =
        B s * (gn s * ∏ v ∈ S, gN (p.F v) (ℒ.at σ v) fun j => p.Z v j + s) := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL ρ hρ
  have uρ : ρ.Unitary := ⟨0, by simp, hρ⟩
  have hN : 0 < 2 * n + 1 := by omega
  by_cases hT : ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
  · obtain ⟨σ₁, 𝒲₁, z₁, h₁⟩ := hT
    have L₁ := (hL σ₁ 𝒲₁ z₁ h₁).1
    obtain ⟨A0, B0, hAB⟩ := hFE k (2 * n + 1) n (τ σ₁) ρ hN hn L₁.unit uρ
    have sρ : RankinSelbergTheory.SameInf ρ ρ := hH k n ρ ρ uρ uρ fun _ => rfl
    obtain ⟨dA0, dB0, A00, B00, -⟩ := hAB (τ σ₁) ρ L₁.unit uρ (same_inf hH L₁ L₁) sρ
    refine ⟨fun s => A0 (s + 1 / 2), fun s => B0 (s + 1 / 2), dA0.comp (differentiable_id.add_const _),
      dB0.comp (differentiable_id.add_const _), ne_shift A00, ne_shift B00, ?_⟩
    intro σ 𝒲 z hσ p S hc
    have Lσ := hL σ 𝒲 z hσ
    have hG : RankinSelbergTheory.Gam (τ σ) ρ A0 B0 := hAB _ _ Lσ.1.unit uρ (same_inf hH L₁ Lσ.1) sρ
    have hL' : ∀ w β i δ, IsRankinSelbergLocalFactor ((τ σ).loc w) (AutomorphicTensorProduct.ψv w) δ (ℒ σ w β i δ) := fun w β i δ => hψ w ▸ Lσ.2 w β i δ
    have hfin : {v : V k | ¬ ∀ w : Ov v, ((τ σ).loc w.1).Sph}.Finite :=
      Filter.eventually_cofinite.1 (ev_V.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (τ σ)))
    classical
    have hle : ∀ v (w : Ov v), AutomorphicRepresentationsGL.Wh (ρ.loc w.1) (AutomorphicTensorProduct.ψv w.1) ⊆ (p.F v w).FamilyWhittakerModel (AutomorphicTensorProduct.ψv w.1) (zc (p.Z v) w) :=
      fun v w => by
        have := p.le w.1
        rw [hψ] at this
        exact this
    have hTc : ∀ v ∉ S ∪ hfin.toFinset, IsUnramifiedFamily (p.F v) ∧ ∀ w : Ov v, ((τ σ).loc w.1).Sph ∧ (ρ.loc w.1).Sph ∧
        SymplecticTransfer.Unram w.1 (AutomorphicTensorProduct.ψv w.1) := fun v hv => by
      have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
      have hv0 : ∀ w : Ov v, ((τ σ).loc w.1).Sph := by
        by_contra h; exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
      obtain ⟨hg, hu, hs⟩ := hc v hvS
      refine ⟨hu, fun w => ⟨hv0 w, hs w, ?_⟩⟩
      have := (hg.1 w).2
      rw [← hψ]; exact this
    have C := core hS hN hn (τ σ) ρ (ℒ σ) hL' p.F p.Z hle hG (S ∪ hfin.toFinset) hTc
    refine shrink (ℒ σ) p.F p.Z (fun v j => LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one (hL' _ _ _ _)) Finset.subset_union_left
      (fun v hv j => ?_) C
    obtain ⟨hg, hu, -⟩ := hc v (Finset.mem_sdiff.1 hv).2
    obtain ⟨W, -, t, -, -, hLU⟩ := hg.2
    choose χ hχ using fun w : Ov v => LocalHarmonicAnalysis.Sph.exists_sat (hu w).1
    have := hLU (p.F v) (fun j => χ j.1 j.2) hu (fun w => hχ w) j
    exact ⟨this.1, this.2.1⟩
  · exact ⟨1, 1, differentiable_const _, differentiable_const _, one_ne_zero, one_ne_zero,
      fun σ 𝒲 z h => absurd ⟨σ, 𝒲, z, h⟩ hT⟩
end UnitaryLift
end
end
