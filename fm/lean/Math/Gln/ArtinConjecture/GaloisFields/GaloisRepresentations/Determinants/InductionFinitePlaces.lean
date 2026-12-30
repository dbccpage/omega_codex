import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedDeterminant
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.LocalInductionFormula
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
namespace ArtinGaloisProofs.DeterminantOfInduction
open LocalCorrespondence ArtinGalois.Par

theorem fin_over {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (v : RamanujanSelberg.Pl F) :
    Finite {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} := by
  have hf := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)
  haveI := hf.to_subtype
  refine Finite.of_injective (fun u : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} =>
    (⟨u.1.asIdeal, u.1.isPrime, ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal u.2).symm⟩⟩ : v.asIdeal.primesOver (𝓞 K))) ?_
  intro u1 u2 h
  apply Subtype.ext
  apply IsDedekindDomain.HeightOneSpectrum.ext
  exact congrArg Subtype.val h

theorem ext_over (hSan : LocalDataNonempty) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : RamanujanSelberg.Pl F) (u : RamanujanSelberg.Pl K) (hu : u.under (𝓞 F) = v) : ∃ e : Ext (lf v) (lf u), e.Over := by
  subst hu; exact hSan.2.2 F K u

theorem deg_pos (hDeg : ArtinGalois.AbelianUnramifiedComparison.Deg) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : RamanujanSelberg.Pl F) (u : RamanujanSelberg.Pl K) (hu : u.under (𝓞 F) = v) (e : Ext (lf v) (lf u)) (he : e.Over) : 0 < e.deg := by
  subst hu
  rw [((hDeg F K u).2 e he).1]
  apply Nat.mul_pos
  · apply Ideal.ramificationIdx_pos
  · apply Ideal.inertiaDeg_pos

theorem trick2 {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (hPsi : ArtinGalois.DeligneLocalConstants.EpsPsi) (hMono : ArtinGalois.DeligneLocalConstants.EpsMono)
    (hSan : LocalDataNonempty) {x y : LF} (e : Ext x y) (hd : 0 < e.deg) {m m1 : ℕ} (hm : m1 = m) (V : WD y m) (V1 : WD y m1)
    (U : WD x (e.deg * m)) (U1 : WD x (e.deg * m1))
    (h1 : ∀ g, V1.ρ g = 1) (hU : WD.IsInd (fun _ : Unit => e) (fun _ => V) U)
    (hU1 : WD.IsInd (fun _ : Unit => e) (fun _ => V1) U1) (w : x.W) (w' : y.W)
    (hw : (a y w' : y.K) = e.f (a x w)) : (U.ρ w).det = (U1.ρ w).det * (V.ρ w').det := by
  subst hm; exact trick hL hPsi hMono hSan e hd V V1 U U1 h1 hU hU1 w w' hw

theorem fin_eq {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (hPsi : ArtinGalois.DeligneLocalConstants.EpsPsi) (hMono : ArtinGalois.DeligneLocalConstants.EpsMono)
    (hSan : LocalDataNonempty) (hDeg : ArtinGalois.AbelianUnramifiedComparison.Deg) (hTruncatedSeriesSplitting : ArtinGalois.InducedDeterminant.IndSplit) (hSum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (φ' ω' T1' Tm' : Fam K) (φ θ T1 Tm : Fam F) (hT1 : T1'.n = ω'.n) (hTm : Tm'.n = φ'.n)
    (h1 : ∀ u g, (T1'.fin u).ρ g = 1) (hm1 : ∀ u g, (Tm'.fin u).ρ g = 1)
    (hI : Ind φ' φ) (hIθ : Ind ω' θ) (hI1 : Ind T1' T1) (hIm : Ind Tm' Tm)
    (hdet : ∀ u g, ((φ'.fin u).ρ g).det = ((ω'.fin u).ρ g).det) (v : RamanujanSelberg.Pl F) (g : (lf v).W) :
    ((φ.fin v).ρ g).det * ((T1.fin v).ρ g).det = ((Tm.fin v).ρ g).det * ((θ.fin v).ρ g).det := by
  haveI := fin_over (K := K) v
  haveI : Fintype {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} := Fintype.ofFinite _
  let eqv : Fin (Fintype.card {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}) ≃ {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} :=
    (Fintype.equivFin _).symm
  have hex : ∀ i, ∃ e : Ext (lf v) (lf (eqv i).1), e.Over := fun i => ext_over hSan v (eqv i).1 (eqv i).2
  choose e he using hex
  have hd : ∀ i, 0 < (e i).deg := fun i => deg_pos hDeg v (eqv i).1 (eqv i).2 (e i) (he i)
  obtain ⟨A, hA, hAs⟩ := hTruncatedSeriesSplitting _ _ φ'.n φ.n _ e (fun i => φ'.fin (eqv i).1) (φ.fin v) (hI.1 v _ eqv e he)
  obtain ⟨B, hB, hBs⟩ := hTruncatedSeriesSplitting _ _ T1'.n T1.n _ e (fun i => T1'.fin (eqv i).1) (T1.fin v) (hI1.1 v _ eqv e he)
  obtain ⟨C, hC, hCs⟩ := hTruncatedSeriesSplitting _ _ Tm'.n Tm.n _ e (fun i => Tm'.fin (eqv i).1) (Tm.fin v) (hIm.1 v _ eqv e he)
  obtain ⟨D, hD, hDs⟩ := hTruncatedSeriesSplitting _ _ ω'.n θ.n _ e (fun i => ω'.fin (eqv i).1) (θ.fin v) (hIθ.1 v _ eqv e he)
  rw [(hSum _ _ _ _ A _ hAs).1 g, (hSum _ _ _ _ B _ hBs).1 g, (hSum _ _ _ _ C _ hCs).1 g,
    (hSum _ _ _ _ D _ hDs).1 g, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨g', hg'⟩ := (hL.1 (lf (eqv i).1)).1 (Units.map (e i).f.toMonoidHom (a (lf v) g))
  have hw : (a (lf (eqv i).1) g' : (lf (eqv i).1).K) = (e i).f (a (lf v) g) := by rw [hg']; rfl
  rw [trick2 hL hPsi hMono hSan (e i) (hd i) hTm (φ'.fin (eqv i).1) (Tm'.fin (eqv i).1) (A i) (C i) (hm1 _)
      (hA i) (hC i) g g' hw,
    trick2 hL hPsi hMono hSan (e i) (hd i) hT1 (ω'.fin (eqv i).1) (T1'.fin (eqv i).1) (D i) (B i) (h1 _)
      (hD i) (hB i) g g' hw, hdet]
  ring
end ArtinGaloisProofs.DeterminantOfInduction
