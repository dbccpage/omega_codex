import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianPlaceComparison.WeilGroupMap
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedExtensions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicRestrictionMultiplicity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem open_deg {x : LocalCorrespondence.LF} (ν : x.W →* ℂˣ) (h : IsOpen {w | ν w = 1}) :
    IsOpen {w | ν w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} :=
  h.union ((isOpen_discrete {d : Multiplicative ℤ | d.toAdd ≠ 0}).preimage (continuous_snd.comp continuous_subtype_val))

theorem place (hM : Main) (hWa : ArtinGalois.EL.WDa) (hWb : ArtinGalois.EL.WDb) (hWc : ArtinGalois.EL.WDc) (hCj : ArtinGalois.AbelianExtensionCharacters.Conj)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (hG : IsGalois F K)
    (A' : RamanujanSelberg.RealIsobaricSum K) (b : Dat F) (X θ θ' : Fam K) (φ Ψ η : Fam F) (hA' : IsSum A') (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K b))
    (hX : OfSum r A' X) (hRes : Res φ θ) (hIX : Ind X Ψ) (hIθ : Ind θ' η)
    (hθθ : ∀ w', (θ'.fin w').tr = (θ.fin w').tr) (v : RamanujanSelberg.Pl F)
    (hmult : ∀ μ : (lf v).W →* ℂˣ, IsOpen {g | μ g = 1} → mult (Ψ.fin v) μ = mult (η.fin v) μ)
    (w : RamanujanSelberg.Pl K) (hw : w.under (𝓞 F) = v) (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over)
    (μ : (lf v).W →* ℂˣ) (μ' : (lf w).W →* ℂˣ) (hμ : IsOpen {g | μ g = 1})
    (hμμ : ∀ g' g, e.Im g' g → μ' g' = μ g) : mult (X.fin w) μ' = mult (θ.fin w) μ' := by
  have hs : ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) w', ∃! g, e.Im w' g := hM.llc.2.1.2.1
  obtain ⟨Z, -, hZtr⟩ := (hWb (lf v)).1 μ (open_deg μ hμ)
  have hhom : ArtinGalois.EL.hom (Ψ.fin v) Z = ArtinGalois.EL.hom (η.fin v) Z := by
    rw [← (hWb (lf v)).2.1 _ (Ψ.fin v) Z μ hZtr, ← (hWb (lf v)).2.1 _ (η.fin v) Z μ hZtr]
    exact hmult μ hμ
  obtain ⟨Y₀, hY₀⟩ := ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex e Z
  have hY₀tr : Y₀.tr = fun g => (μ' g : ℂ) := by
    funext g
    obtain ⟨g0, hg0, -⟩ := hs _ _ e g
    rw [ArtinGaloisProofs.e_l2c.tr_of_res e hY₀ hg0, hZtr, hμμ g g0 hg0]
  haveI := ArtinGaloisProofs.e_e51.finite_over (K := K) v
  letI : Fintype {w' : RamanujanSelberg.Pl K // w'.under (𝓞 F) = v} := Fintype.ofFinite _
  set k := Fintype.card {w' : RamanujanSelberg.Pl K // w'.under (𝓞 F) = v}
  let eqv : Fin k ≃ {w' : RamanujanSelberg.Pl K // w'.under (𝓞 F) = v} := (Fintype.equivFin _).symm
  have hex : ∀ w' : {w' : RamanujanSelberg.Pl K // w'.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf w'.1), e.Over := by
    rintro ⟨w', hw'⟩
    subst hw'
    exact hM.llc.2.1.2.2 F K w'
  choose E hE using fun i : Fin k => hex (eqv i)
  obtain ⟨h, hR, -⟩ := hRes
  have hRv : ∀ (w' : RamanujanSelberg.Pl K) (hw' : w'.under (𝓞 F) = v) (e : LocalCorrespondence.Ext (lf v) (lf w')), e.Over →
      WD.IsRes e (h ▸ φ.fin v : WD (lf v) θ.n) (θ.fin w') := by
    intro w' hw' e he
    subst hw'
    exact hR w' e he
  choose Y hY using fun i : Fin k => ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex (E i) Z
  have hIndX := hIX.1 v (Fin k) eqv E hE
  have hIndθ := hIθ.1 v (Fin k) eqv E hE
  have hsX : ArtinGalois.EL.hom (Ψ.fin v) Z = ∑ i, ArtinGalois.EL.hom (X.fin (eqv i).1) (Y i) :=
    (hWc (lf v) k Ψ.n (fun i => lf (eqv i).1) E X.n (fun i => X.fin (eqv i).1) (Ψ.fin v) hIndX).1 1 Z Y hY
  have hsθ : ArtinGalois.EL.hom (η.fin v) Z = ∑ i, ArtinGalois.EL.hom (θ.fin (eqv i).1) (Y i) := by
    rw [(hWc (lf v) k η.n (fun i => lf (eqv i).1) E θ'.n (fun i => θ'.fin (eqv i).1) (η.fin v) hIndθ).1 1 Z Y hY]
    exact Finset.sum_congr rfl fun i _ => ArtinGaloisProofs.e_l2c.hom_tr_left hWa _ _ _ (hθθ _)
  have hconjX : ∀ i, ArtinGalois.EL.hom (X.fin (eqv i).1) (Y i) = ArtinGalois.EL.hom (X.fin w) Y₀ := fun i =>
    ((hCj a ε r hL F K hG v (eqv i).1 w (E i) e (hE i) he 1 Z (Y i) Y₀ (hY i) hY₀).2 A' b X hA' hAE hX)
  have hconjθ : ∀ i, ArtinGalois.EL.hom (θ.fin (eqv i).1) (Y i) = ArtinGalois.EL.hom (θ.fin w) Y₀ := fun i =>
    ((hCj a ε r hL F K hG v (eqv i).1 w (E i) e (hE i) he 1 Z (Y i) Y₀ (hY i) hY₀).1 θ.n _ (θ.fin (eqv i).1)
      (θ.fin w) (hRv _ (eqv i).2 (E i) (hE i)) (hRv w hw e he))
  have hk : 0 < k := Fintype.card_pos_iff.2 ⟨⟨w, hw⟩⟩
  have key : ArtinGalois.EL.hom (X.fin w) Y₀ = ArtinGalois.EL.hom (θ.fin w) Y₀ := by
    have e := hsX.symm.trans (hhom.trans hsθ)
    rw [Finset.sum_congr rfl fun i _ => hconjX i, Finset.sum_congr rfl fun i _ => hconjθ i] at e
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e
    exact Nat.eq_of_mul_eq_mul_left hk e
  rw [(hWb (lf w)).2.1 _ (X.fin w) Y₀ μ' hY₀tr, (hWb (lf w)).2.1 _ (θ.fin w) Y₀ μ' hY₀tr]
  exact key

end ArtinGaloisProofs.CyclicRestrictionMultiplicity
