import Gln.ArtinConjecture.GaloisFields.LFunctions.DualFamilies.ConjugateLocalParameters
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.dualConj
open SymmetricPowerDeduction.Loc
open scoped Classical

theorem dualFactorConjugate_locOf (x : WeilDeligneTheory.Pt) : DualFactorConjugate (WeilDeligneTheory.locOf x) := by
  have L := LocalCorrespondence.LocalFieldBasicFacts.laws x
  intro a z
  obtain ⟨a1, j⟩ := a
  by_cases h : WeilDeligneTheory.IsUnramifiedIrreducible a1
  · have hu := L.unr_dual (a1, 0) ⟨rfl, h⟩
    have hn : ‖a1.1 (WeilDeligneTheory.Phi x.k x.P)‖ = 1 := (L.unr_dim (a1, 0) ⟨rfl, h⟩).2
    have h1 : WeilDeligneTheory.IsUnramifiedIrreducible ((WeilDeligneTheory.locOf x).dual (a1, j)).1 := hu.1.2
    have h2 : ((WeilDeligneTheory.locOf x).dual (a1, j)).1.1 (WeilDeligneTheory.Phi x.k x.P) = (a1.1 (WeilDeligneTheory.Phi x.k x.P))⁻¹ := hu.2
    have hinv : (a1.1 (WeilDeligneTheory.Phi x.k x.P))⁻¹ = starRingEnd ℂ (a1.1 (WeilDeligneTheory.Phi x.k x.P)) := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
    show (if WeilDeligneTheory.IsUnramifiedIrreducible ((WeilDeligneTheory.locOf x).dual (a1, j)).1 then 1 - ((WeilDeligneTheory.locOf x).dual (a1, j)).1.1 (WeilDeligneTheory.Phi x.k x.P) *
        (x.q : ℂ) ^ (-(starRingEnd ℂ z + ((j : ℕ) : ℂ) / 2)) else 1) =
      starRingEnd ℂ (if WeilDeligneTheory.IsUnramifiedIrreducible a1 then 1 - a1.1 (WeilDeligneTheory.Phi x.k x.P) * (x.q : ℂ) ^ (-(z + ((j : ℕ) : ℂ) / 2)) else 1)
    rw [if_pos h1, if_pos h, h2, hinv, map_sub, map_one, map_mul, conj_cpow_nat]
    simp [map_neg, map_add, map_div₀, map_natCast, map_ofNat]
  · have h1 : ¬ WeilDeligneTheory.IsUnramifiedIrreducible ((WeilDeligneTheory.locOf x).dual (a1, j)).1 := fun hd => by
      have hu := L.unr_dual ((WeilDeligneTheory.locOf x).dual (a1, 0)) ⟨rfl, hd⟩
      have hu2 := hu.1
      rw [L.dual_dual (a1, 0)] at hu2
      exact h hu2.2
    show (if WeilDeligneTheory.IsUnramifiedIrreducible ((WeilDeligneTheory.locOf x).dual (a1, j)).1 then 1 - ((WeilDeligneTheory.locOf x).dual (a1, j)).1.1 (WeilDeligneTheory.Phi x.k x.P) *
        (x.q : ℂ) ^ (-(starRingEnd ℂ z + ((j : ℕ) : ℂ) / 2)) else 1) =
      starRingEnd ℂ (if WeilDeligneTheory.IsUnramifiedIrreducible a1 then 1 - a1.1 (WeilDeligneTheory.Phi x.k x.P) * (x.q : ℂ) ^ (-(z + ((j : ℕ) : ℂ) / 2)) else 1)
    rw [if_neg h1, if_neg h, map_one]

def IsNegConjInvariant (P : ArtinGalois.Par.ComplexParameter₅) : Prop := P.map (fun c => (c.1, -star c.2)) = P

theorem isNegConjInvariant_dual {P : ArtinGalois.Par.ComplexParameter₅} (h : IsNegConjInvariant P) : IsNegConjInvariant (ArtinGalois.Par.dualComplex P) := by
  unfold IsNegConjInvariant ArtinGalois.Par.dualComplex at *
  conv_rhs => rw [← h]
  simp only [Multiset.map_map, Function.comp_def, star_neg]

theorem symC_tenC {P Q : ArtinGalois.Par.ComplexParameter₅} (hP : IsNegConjInvariant P) (hQ : IsNegConjInvariant Q) : IsNegConjInvariant (ArtinGalois.Par.tensorComplex P Q) := by
  have e : ∀ A B : ArtinGalois.Par.ComplexParameter₅, (ArtinGalois.Par.tensorComplex A B).map (fun c => (c.1, -star c.2)) =
      ArtinGalois.Par.tensorComplex (A.map (fun c => (c.1, -star c.2))) (B.map (fun c => (c.1, -star c.2))) := by
    intro A B
    simp only [ArtinGalois.Par.tensorComplex, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, star_add,
      neg_add]
  unfold IsNegConjInvariant at *
  rw [e, hP, hQ]

theorem invLFactorComplex_dual {P : ArtinGalois.Par.ComplexParameter₅} (h : IsNegConjInvariant P) (s : ℂ) :
    ArtinGalois.Par.invLFactorComplex (ArtinGalois.Par.dualComplex P) (starRingEnd ℂ s) = starRingEnd ℂ (ArtinGalois.Par.invLFactorComplex P s) := by
  conv_rhs => rw [← h]
  simp only [ArtinGalois.Par.invLFactorComplex, ArtinGalois.Par.dualComplex, Multiset.map_map, Function.comp_def, map_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun c _ => ?_
  rw [map_inv₀, ← gammaC_conj]
  congr 2
  simp [Int.natAbs_neg, map_ofNat]

theorem invLFactorInfinite_dual {F : Type} [Field F] [NumberField F] {φ ψ ψ' η η' : ArtinGalois.Par.Fam F} (hφ : ArtinGalois.Par.Small φ)
    (hψ : ArtinGalois.Par.Small ψ) (hd : ArtinGalois.Par.Dual ψ ψ') (ht : ArtinGalois.Par.IsTensorFamily₃ φ ψ' η) (hd' : ArtinGalois.Par.Dual η η') (s : ℂ) :
    ArtinGalois.Par.invLFactorInfinite η' (starRingEnd ℂ s) = starRingEnd ℂ (ArtinGalois.Par.invLFactorInfinite η s) := by
  obtain ⟨-, -, hdR, hdC⟩ := hd
  obtain ⟨-, htR, htC⟩ := ht
  obtain ⟨-, -, hdR', hdC'⟩ := hd'
  unfold ArtinGalois.Par.invLFactorInfinite
  rw [map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases h : w.IsReal
  · rw [dif_pos h, dif_pos h, hdR' w h, htR w h, hdR w h]
    exact parameterLFactorInv_dual₄ dualFactorConjugate_locR (sym_tenP (l := WeilDeligneTheory.locR) (hφ.2.1 w h).2 (sym_dual (l := WeilDeligneTheory.locR) (hψ.2.1 w h).2)) s
  · rw [dif_neg h, dif_neg h]
    have hc := NumberField.InfinitePlace.not_isReal_iff_isComplex.1 h
    rw [hdC' w hc, htC w hc, hdC w hc]
    exact invLFactorComplex_dual (symC_tenC (hφ.2.2 w hc).2 (isNegConjInvariant_dual (hψ.2.2 w hc).2)) s

theorem multiset_map_finset_sum₁₄ {α β ι : Type} (f : α → β) (s : Finset ι) (g : ι → Multiset α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) g s

theorem sym_small {x : LocalCorrespondence.LF} {n : ℕ} (M : LocalCorrespondence.LocalFieldModel x) (U : LocalCorrespondence.WD x n) (h : ArtinGalois.Par.SmallF U) : Sym (M.par U) := by
  obtain ⟨k, d, V, t, hV, hs, hs2⟩ := h
  have hs2' : LocalCorrespondence.WD.IsSum V (fun i => ((-t i : ℝ) : ℂ)) U := by simpa only [Complex.ofReal_neg] using hs2
  have e1 := (WeilDeligneDictionary.Fin1.pSum x M (Fin k) d V t n U).1 hs
  have e2 := (WeilDeligneDictionary.Fin1.pSum x M (Fin k) d V (fun i => -t i) n U).1 hs2'
  unfold Sym
  calc (M.par U).map (fun a => (a.1, -a.2)) = (∑ i, shift (t i) (M.par (V i))).map (fun a => (a.1, -a.2)) := by
        rw [e1]
    _ = ∑ i, shift (-t i) (M.par (V i)) := by
        rw [multiset_map_finset_sum₁₄]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨b, hb⟩ := ((WeilDeligneDictionary.Fin1.pSp x M).2.2 (d i) (V i) 0).1 (hV i).1
        rw [hb]
        simp [shift]
    _ = M.par U := e2.symm

theorem par_dual {x : LocalCorrespondence.LF} {n m : ℕ} (M : LocalCorrespondence.LocalFieldModel x) (h : n = m) (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD x m)
    (hd : (h ▸ V : LocalCorrespondence.WD x m).IsDual U) : M.par U = dualP (M.par V) := by
  subst h
  exact (WeilDeligneDictionary.Fin1.pDual x M _ V U).1 hd

theorem fin_frob {x : LocalCorrespondence.LF} {n m m' l l' : ℕ} {A : LocalCorrespondence.WD x n} {B : LocalCorrespondence.WD x m} {B' : LocalCorrespondence.WD x m'} {U : LocalCorrespondence.WD x l}
    {U' : LocalCorrespondence.WD x l'} (hA : ArtinGalois.Par.SmallF A) (hB : ArtinGalois.Par.SmallF B) (hm : m = m') (hBd : (hm ▸ B : LocalCorrespondence.WD x m').IsDual B')
    (ht : A.IsTensorProductWD B' U) (hl : l = l') (hUd : (hl ▸ U : LocalCorrespondence.WD x l').IsDual U') (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    U'.WeilDeligneLFactorInv Φ (starRingEnd ℂ s) = starRingEnd ℂ (U.WeilDeligneLFactorInv Φ s) := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [WeilDeligneDictionary.Fin1.pLE x M _ U' Φ _ hΦ, WeilDeligneDictionary.Fin1.pLE x M _ U Φ s hΦ, par_dual M hl U U' hUd,
    (WeilDeligneDictionary.Fin1.parameterTensorCompat_holds x M _ _ _ A B' U).1 ht, par_dual M hm B B' hBd]
  exact parameterLFactorInv_dual₄ (dualFactorConjugate_locOf M.pt) (sym_tenP (sym_small M A hA) (sym_dual (sym_small M B hB))) s

end ArtinGaloisProofs.dualConj
