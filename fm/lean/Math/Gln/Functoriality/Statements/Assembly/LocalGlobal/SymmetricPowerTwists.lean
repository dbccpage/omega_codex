import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.LocalComponentTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Induction
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.GaloisRepresentations
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.ParameterComparison
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open NumberField Matrix CharactersWithLocalConditions SymmetricPowerDeduction.Loc Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary
namespace LocalComponentParameter
variable {x : WeilDeligneTheory.Pt} {n : ℕ}
def twW (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (z : ℂ) : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n where
  ρ := WeilDeligneTheory.twR (WeilDeligneTheory.weilNormHom WeilDeligneTheory.weil x z) V.ρ
  N := V.N
  smooth := WeilDeligneTheory.Smooth.tw WeilDeligneTheory.weil V.smooth z
  nil := V.nil
  rel w := by rw [WeilDeligneTheory.twistRep_apply₅, smul_mul_assoc, V.rel, mul_smul_comm, smul_comm]
theorem normTwist_rho (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (z : ℂ) (w : x.W) :
    (twW V z).ρ w = WeilDeligneTheory.nrm x.k x.P z w • V.ρ w := rfl
theorem Z_par_normTwist (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (z : ℂ) (t g) :
    WeilDeligneTheory.Z x (twW V z).par t g = WeilDeligneTheory.Z x V.par t g * WeilDeligneTheory.nrm x.k x.P z g := by
  rw [WeilDeligneTwist.Z_tw x V (twW V z) (WeilDeligneTheory.weilNormHom WeilDeligneTheory.weil x z) rfl (fun _ => rfl) t g]
  by_cases hg : g ∈ x.W
  · rw [WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg]; rfl
  · rw [WeilDeligneTheory.Z_not _ _ _ hg, zero_mul, zero_mul]
theorem Z_shift (φ : WeilDeligneTheory.Par x) (r : ℝ) (t g) :
    WeilDeligneTheory.Z x (shift (l := WeilDeligneTheory.locOf x) r φ : WeilDeligneTheory.Par x) t g = WeilDeligneTheory.Z x φ t g * WeilDeligneTheory.nrm x.k x.P r g := by
  refine (WeilDeligneTheory.Z_apply x _ t g).trans ?_
  refine Eq.trans ?_ (congrArg (· * WeilDeligneTheory.nrm x.k x.P r g) (WeilDeligneTheory.Z_apply x φ t g).symm)
  show ((Multiset.map (fun a : WeilDeligneTheory.IrrF x × ℝ => (a.1, a.2 + r)) φ).map fun a => WeilDeligneTheory.TwistedIrreducibleInvariant x a t g).sum = _
  rw [Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, WeilDeligneTheory.TwistedIrreducibleInvariant, Pi.mul_apply, Complex.ofReal_add, WeilDeligneTheory.nrm_add WeilDeligneTheory.weil]
  ring
theorem par_normTwist (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (r : ℝ) : (twW V r).par = shift (l := WeilDeligneTheory.locOf x) r V.par :=
  WeilDeligneTheory.Z_inj WeilDeligneTheory.weil x (funext fun t => funext fun g => by rw [Z_par_normTwist]; exact (Z_shift _ _ _ _).symm)
theorem fss_twW_of_fss {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n} (h : V.IsFrobeniusSemisimple) (z : ℂ) : (twW V z).IsFrobeniusSemisimple := fun w hw => by
  have e : (WeilDeligneTheory.nrm x.k x.P z w • V.ρ w).mulVecLin = WeilDeligneTheory.nrm x.k x.P z w • (V.ρ w).mulVecLin := by
    ext v i; simp
  rw [normTwist_rho, e]
  exact Module.End.IsSemisimple_smul _ (h w hw)
theorem symPowerMatrix_smul (j : ℕ) (c : ℂ) (g : WeilDeligneTheory.Mat 2 ℂ) : TotallyRealAndCMFunctoriality.symPowerMatrix j (c • g) = c ^ j • TotallyRealAndCMFunctoriality.symPowerMatrix j g := by
  ext i l
  have h : ∀ a b : ℂ, C (c * a) + C (c * b) * (X : ℂ[X]) = C c * (C a + C b * X) := fun a b => by
    simp only [C_mul]; ring
  simp only [TotallyRealAndCMFunctoriality.symPowerMatrix, of_apply, Matrix.smul_apply, smul_eq_mul, h, mul_pow]
  rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.2), ← C_pow, coeff_C_mul]
theorem sym_dim {j : ℕ} {φ ψ : WeilDeligneTheory.Par x} (h : TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace x j φ ψ) : parameterDim ψ = j + 1 := by
  obtain ⟨V, U, -, -, -, -, rfl⟩ := h
  exact WeilDeligneTheory.P.parFacts.dim x _ U
theorem sym_shift {j : ℕ} {φ ψ : WeilDeligneTheory.Par x} (h : TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace x j φ ψ) (t : ℝ) :
    TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace x j (shift t φ) (shift (j * t) ψ) := by
  obtain ⟨V, U, hF, rfl, hr, hN, rfl⟩ := h
  refine ⟨twW V t, twW U ((j * t : ℝ) : ℂ), fss_twW_of_fss hF _, par_normTwist V t, fun w => ?_, hN, par_normTwist U _⟩
  rw [normTwist_rho, normTwist_rho, symPowerMatrix_smul, hr]
  congr 1
  push_cast
  exact WeilDeligneTheory.nrm_nat WeilDeligneTheory.weil x j _ _
end LocalComponentParameter
end WeilDeligneDictionary
end
end
section
open NumberField Matrix CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
namespace WeilDeligneDictionary
namespace LocalComponentParameter
variable {f k : Fld} [NumberField f] [NumberField k]
theorem over_mover_of_place_over (h : f ≤ k) {u : AdelicSymplecticBasics.Pl f} {u' : AdelicSymplecticBasics.Pl k} (o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h u u') :
    WeilDeligneTheory.Ov (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u')) := by
  have q : (WeilDeligneTheory.ptV k u').P.under (𝓞 f) = u.asIdeal := by
    rw [← o, ← show (WeilDeligneTheory.ptV k u').P.under (𝓞 k) = u'.asIdeal from (WeilDeligneTheory.ptV k u').ov]; rfl
  have H := WeilDeligneTheory.weil.mv (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u') h q
  exact ⟨h, H.1, H.2⟩
theorem rel_eq (h : f ≤ k) (u : AdelicSymplecticBasics.Pl f) (w : WeilDeligneTheory.F.PlacesOverHom (AutomorphicRepresentationsGL.incl h) u) :
    (letI := (WeilDeligneTheory.F.exT w).toAlgebra; Module.finrank (WeilDeligneTheory.F.FinitePlaceCompletion u) (WeilDeligneTheory.F.FinitePlaceCompletion w.1)) =
      (WeilDeligneTheory.ptV k w.1).W.relIndex (WeilDeligneTheory.WW f (WeilDeligneTheory.ptV k w.1).P) := by
  have o := over_mover_of_place_over h ((WeilDeligneTheory.mem_plOver h u).1 (show w.1 ∈ WeilDeligneTheory.placesOver₅ h u from w.2))
  have hf : o.mid.IsExt (WeilDeligneTheory.ptV k w.1) (WeilDeligneTheory.F.exT w) := (WeilDeligneTheory.F.isExt_iff h).2 (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w)
  exact (WeilDeligneTheory.locDeg o.mid_le hf).trans (ExtensionDegreeIndex.relIndex_decomposition_eq_relIndex_weil o.mid_le)
theorem sum_rel (h : f ≤ k) (u : AdelicSymplecticBasics.Pl f) :
    ∑ w ∈ (AutomorphicRepresentationsGL.finite_placeLiesOver h u).toFinset, (WeilDeligneTheory.ptV k w).W.relIndex (WeilDeligneTheory.WW f (WeilDeligneTheory.ptV k w).P) =
      (letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; Module.finrank f k) := by
  have e : (AutomorphicRepresentationsGL.finite_placeLiesOver h u).toFinset = WeilDeligneTheory.F.PlacesOverHom (AutomorphicRepresentationsGL.incl h) u := Finset.ext fun w => by
    rw [Set.Finite.mem_toFinset]
    exact (WeilDeligneTheory.mem_plOver h u).symm
  rw [e, ← Finset.sum_coe_sort]
  exact (Finset.sum_congr rfl fun w _ => (rel_eq h u w).symm).trans (WeilDeligneTheory.F.finrank_sum u)
theorem parameterDim_finset_sum {x : WeilDeligneTheory.Pt} {ι : Type} (S : Finset ι) (g : ι → WeilDeligneTheory.Par x) :
    parameterDim (l := WeilDeligneTheory.locOf x) (∑ i ∈ S, g i) = ∑ i ∈ S, parameterDim (l := WeilDeligneTheory.locOf x) (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact parameterDim_zero
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, parameterDim_add, ih]
theorem dim_ind (h : f ≤ k) (φ' : ∀ u, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u)) (m : ℕ) (u : AdelicSymplecticBasics.Pl f) (H : ∀ u', parameterDim (φ' u') = m) :
    parameterDim (AutomorphicRepresentationsGL.indFin h φ' u) = m * (letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; Module.finrank f k) := by
  rw [← sum_rel h u, Finset.mul_sum]
  refine (parameterDim_finset_sum _ _).trans (Finset.sum_congr rfl fun w hw => ?_)
  have o := over_mover_of_place_over h ((Set.Finite.mem_toFinset (AutomorphicRepresentationsGL.finite_placeLiesOver h u)).1 hw)
  refine (WeilDeligneTheory.dim_induceParameter WeilDeligneTheory.weil o (φ' w)).trans ?_
  rw [H, mul_comm]
  rfl
theorem dim_res (h : f ≤ k) {u : AdelicSymplecticBasics.Pl f} {u' : AdelicSymplecticBasics.Pl k} (o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h u u') (φ : WeilDeligneTheory.Par (WeilDeligneTheory.ptV f u)) :
    parameterDim (AutomorphicRepresentationsGL.resP (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u')) φ) = parameterDim φ :=
  WeilDeligneTheory.dim_restrictParameter WeilDeligneTheory.weil (over_mover_of_place_over h o) φ
end LocalComponentParameter
end WeilDeligneDictionary
end
end
section
open NumberField Matrix CharactersWithLocalConditions SymmetricPowerDeduction.Loc LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
theorem gRec (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (H : LocalCorrespondence.MOD) : LocalComponentReciprocity := by
  intro a ε r hL k _ K _ _ σ n π' π v τ hc hτ M h E
  have e := (H a ε r hL (lf v) M).2.2 n τ
  rw [e]
  exact LocalComponentParameter.rec_conj S τ hc hτ M.pt h M.c M.tp E
theorem gDim : ParameterDimensionFormulas := by
  refine ⟨fun S x n π => ⟨LocalComponentParameter.dim_par S x π, LocalComponentParameter.tw_par S x π⟩,
    fun x j φ ψ h => ⟨LocalComponentParameter.sym_dim h, LocalComponentParameter.sym_shift h⟩, ?_⟩
  intro f k _ _ F K _ _ _ _ _ h s σ c
  have e : (letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; Module.finrank f k) = Module.finrank F K := by
    let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
    exact Algebra.finrank_eq_of_equiv_equiv s σ (RingHom.ext fun a => (c a).symm)
  refine ⟨fun φ' m u H => ?_, fun u u' φ o => LocalComponentParameter.dim_res h o φ⟩
  rw [LocalComponentParameter.dim_ind h φ' m u H, e]
end WeilDeligneDictionary
end
end
section
namespace WeilDeligneDictionary
theorem dict (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (d : LocalCorrespondence.ModelExistsAtPoint) (m : LocalCorrespondence.MOD) : WeilDeligneDictionary₂ :=
  have g := gMod d
  have o := gOne indep Fin1.ovFact Fin1.pRes
  have e := gEx flat pIso g o
  ⟨e, gRec S m, gLoc flat g o e Fin1.pSum Fin1.parameterTensorCompat_holds Fin1.pSym Fin1.parameterTemperedCompat_holds Fin1.pUnr, gRes g indep Fin1.ovFact Fin1.pRes,
    gInd g indep Fin1.ovFact Fin1.pInd gExt, gDim, galEx, gGal flat pIso g indep, gExt⟩
theorem more (d : LocalCorrespondence.ModelExistsAtPoint) (m : LocalCorrespondence.MOD) : AutomorphicRepComparison.CompletionExtensionClauses := gMore (gMod d) m Fin1.pSp
end WeilDeligneDictionary
end
section
namespace WeilDeligneDictionary
theorem dictionary_of_supercuspidal_correspondence (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : WeilDeligneDictionary₂ := dict S LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists S)
theorem moreS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : AutomorphicRepComparison.CompletionExtensionClauses := more LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists S)
end WeilDeligneDictionary
end
section
open LocalCorrespondence SymmetricPowerDeduction.Loc
namespace WeilDeligneDictionary
theorem support_par_of_monodromy_eq_zero {x : LF} (M : LocalFieldModel x) {n : ℕ} (V : WD x n) (h : V.N = 0) : sup (M.par V) = M.par V := by
  refine (LocalCoefficients.wlf.laws M.pt).sup_of_len fun a ha => ?_
  rw [show M.par V = _ from WeilDeligneTheory.P.par_N0 (M.fl V) h] at ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
  rfl
theorem castN0 {p q : WeilDeligneTheory.Pt} (h : p = q) (φ : WeilDeligneTheory.Par p) (e : sup φ = φ) : sup (h ▸ φ : WeilDeligneTheory.Par q) = h ▸ φ := by
  subst h; exact e
theorem gN0 : AutomorphicRepComparison.MonodromyZeroOnModel := fun k _ K _ _ σ v n V φ H h => by
  obtain ⟨M, e, E⟩ := gMod Fin0.modelExistsAtPoint_holds k K σ v
  rw [← H M e E]
  exact castN0 e _ (support_par_of_monodromy_eq_zero M V h)
end WeilDeligneDictionary
end
