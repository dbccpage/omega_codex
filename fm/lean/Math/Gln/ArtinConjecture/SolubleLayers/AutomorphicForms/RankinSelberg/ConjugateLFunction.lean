import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallFiniteParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Places
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part03
namespace ArtinSoluble.X.A12
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs SymmetricPowerDeduction.Loc ArtinGaloisProofs.SmallnessUnderOperations ComplexConjugate
namespace CConj

theorem linv_dual_conj (x : WeilDeligneTheory.Pt) (a s) : (WeilDeligneTheory.locOf x).Linv ((WeilDeligneTheory.locOf x).dual a) (conj s) = conj ((WeilDeligneTheory.locOf x).Linv a s) := by
  have l : (WeilDeligneTheory.locOf x).Laws := LocalCorrespondence.LocalFieldBasicFacts.laws x
  have k (a : (WeilDeligneTheory.locOf x).Irr) (u : WeilDeligneTheory.IsUnramifiedIrreducible a.1) := l.unr_dual (a.1, 0) ⟨rfl, u⟩
  by_cases u : WeilDeligneTheory.IsUnramifiedIrreducible a.1
  · refine (if_pos (k a u).1.2).trans (Eq.trans ?_ (congrArg _ (if_pos u)).symm)
    rw [map_sub, map_one, map_mul]
    refine congrArg (1 - ·) (congrArg₂ _ ((k a u).2.trans (Complex.inv_eq_conj (l.unr_dim (a.1, 0) ⟨rfl, u⟩).2)) ?_)
    have := Complex.cpow_conj x.q (-(s + (a.2 : ℂ) / 2)) (by simp [Real.pi_ne_zero.symm])
    simp only [map_natCast, map_neg, map_add, map_div₀, map_ofNat] at this
    exact this
  · refine (if_neg fun h => u ?_).trans ((map_one conj).symm.trans (congrArg _ (if_neg u)).symm)
    rw [← l.dual_dual a]; exact (k _ h).1.2

theorem pair_conj {l : SymmetricPowerDeduction.Loc} (L : l.Laws) (h : ∀ a s, l.Linv (l.dual a) (conj s) = conj (l.Linv a s)) {P Q : l.Par} (hP : IsSmallSymmetricParameter P) (hQ : IsSmallSymmetricParameter Q) (s) :
    ParameterLFactorInv (tenP Q (dualP P)) (conj s) = conj (ParameterLFactorInv (tenP P (dualP Q)) s) := by
  conv_lhs => rw [L.tensorComm₂, ← hP.2, ← hQ.2]
  simp only [ParameterLFactorInv, tenP, dualP, Multiset.map_bind, Multiset.prod_bind, map_multiset_prod, Multiset.map_map, Function.comp_def, ← h]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => congrArg _ (Multiset.map_congr rfl fun b _ => ?_))
  conv_lhs => rw [← L.dual_dual b.1, ← L.dual_tensor₂]
  simp

variable {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {f g : RamanujanSelberg.Form F} {φ ψ η η' : Fam F}

theorem par_cast {x n m} (M : LocalCorrespondence.LocalFieldModel x) (e : n = m) (V : LocalCorrespondence.WD x n) : M.par (e ▸ V : LocalCorrespondence.WD x m) = M.par V := by subst e; rfl

variable (T : ArtinGalois.AutomorphicAnalyticInputs.Tree) (L : LocalCorrespondence.IsLocalLanglandsData a ε r)
include T L

theorem small (hf : Sph f.φ) (h : OfForm r f φ) : ArtinGalois.Par.Small φ :=
  T.small a ε r L F (single f) φ ⟨fun _ => rfl, fun _ => hf⟩ (ArtinGaloisProofs.LocalParameterResInd.single_iff.2 h)

theorem par_eq (hf : Sph f.φ) (h : OfForm r f φ) (k : OfForm r f ψ) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v)) : M.par (φ.fin v) = M.par (ψ.fin v) := by
  obtain ⟨-, e, i⟩ := ((T.comp a ε r L F (single f) fun _ => hf).2 φ (ArtinGaloisProofs.LocalParameterResInd.single_iff.2 h)).2.2.2 ψ (ArtinGaloisProofs.LocalParameterResInd.single_iff.2 k)
  exact (par_cast M e _).symm.trans (((WeilDeligneDictionary.pIso _ M _).1 _ _).1 (i v))

theorem local_conj (hf : Sph f.φ) (hg : Sph g.φ) (h : IsRankinSelbergFamily r f g η) (k : IsRankinSelbergFamily r g f η') {v Φ} (d : LocalCorrespondence.LF.deg Φ = -1) (s) :
    (η'.fin v).WeilDeligneLFactorInv Φ (conj s) = conj ((η.fin v).WeilDeligneLFactorInv Φ s) := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (LocalCorrespondence.lf v)
  obtain ⟨φ, ψ, _, h1, h2, ⟨_, h3, -⟩, h4, -⟩ := h
  obtain ⟨_, _, _, k1, k2, ⟨_, k3, -⟩, k4, -⟩ := k
  rw [WeilDeligneDictionary.Fin1.pLE _ M _ _ _ _ d, WeilDeligneDictionary.Fin1.pLE _ M _ _ _ _ d, (WeilDeligneDictionary.Fin1.parameterTensorCompat_holds _ M _ _ _ _ _ _).1 (h4 v), (WeilDeligneDictionary.Fin1.parameterTensorCompat_holds _ M _ _ _ _ _ _).1 (k4 v),
    (WeilDeligneDictionary.Fin1.pDual _ M _ _ _).1 (h3 v), (WeilDeligneDictionary.Fin1.pDual _ M _ _ _).1 (k3 v), par_cast, par_cast, par_eq T L hg k1 h2, par_eq T L hf k2 h1]
  exact pair_conj (LocalCorrespondence.LocalFieldBasicFacts.laws _) (linv_dual_conj _) ((smallF_iff M _).1 ((small T L hf h1).1 v)) ((smallF_iff M _).1 ((small T L hg h2).1 v)) s

end CConj

theorem rankinSelberg_lFunction_conj : ArtinGalois.BaseChangeLemmaOfInputs.ConjugationOfFormOperations := by
  intro T _ a ε r L F _ _ _ f g η η' E E' hf hg h k hE hE' s
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := F) T
  have sy {f g : RamanujanSelberg.Form F} (h : ArtinGalois.Pair.Near f g) : ArtinGalois.Pair.Near g f := h.mono fun _ h m k => (h m k).symm
  have eδ : δ g f = δ f g := by rw [δ, δ, propext (Iff.intro (sy (f := f) (g := g)) sy)]
  have d : Differentiable ℂ (conj ∘ E ∘ conj) := fun _ => differentiableAt_conj_conj_iff.2 (hE.1 _)
  suffices E' = conj ∘ E ∘ conj by simp [this]
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2) (fun z _ => hE'.1.analyticAt z) (fun z _ => d.analyticAt z) ?_
  filter_upwards [(Complex.continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with z hz
  obtain ⟨x, px, ex⟩ := hE.2 Φ hΦ (conj z) hz
  obtain ⟨y, py, ey⟩ := hE'.2 Φ hΦ z hz
  replace px := px.map (starRingEnd ℂ) Complex.continuous_conj
  simp only [Function.comp_def, map_inv₀, ← fun v => CConj.local_conj T L hf.1 hg.1 h k (hΦ v), Complex.conj_conj] at px
  simp [ex, ey, eδ, py.unique px]

end ArtinSoluble.X.A12
