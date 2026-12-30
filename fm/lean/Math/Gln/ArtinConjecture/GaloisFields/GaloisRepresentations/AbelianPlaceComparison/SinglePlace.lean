import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianPlaceComparison.TrivialCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_l2c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem place (hM : Main) (hWa : ArtinGalois.EL.WDa) (hWb : ArtinGalois.EL.WDb) (hWc : ArtinGalois.EL.WDc) (hCj : ArtinGalois.AbelianExtensionCharacters.Conj)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (hG : IsGalois F K)
    (A' : RamanujanSelberg.RealIsobaricSum K) (b : Dat F) (X θ θ' : Fam K) (φ Ψ η : Fam F) (hA' : IsSum A') (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K b))
    (hX : OfSum r A' X) (hRes : Res φ θ) (hIX : Ind X Ψ) (hIθ : Ind θ' η)
    (hθθ : ∀ w', (θ'.fin w').tr = (θ.fin w').tr) (hn : X.n = θ.n) (v : RamanujanSelberg.Pl F) (hAb : Abel (φ.fin v))
    (hmult : ∀ μ : (lf v).W →* ℂˣ, IsOpen {g | μ g = 1} → mult (Ψ.fin v) μ = mult (η.fin v) μ)
    (w : RamanujanSelberg.Pl K) (hw : w.under (𝓞 F) = v) : (X.fin w).tr = (θ.fin w).tr := by
  have hs : ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) w', ∃! g, e.Im w' g := hM.llc.2.1.2.1
  obtain ⟨μ, hμo, hμ⟩ := ((hWb (lf v)).2.2.2.1 φ.n (φ.fin v)).1 hAb
  have hZex : ∀ j, ∃ c : WD (lf v) 1, c.N = 0 ∧ c.tr = fun g => (μ j g : ℂ) := fun j => (hWb (lf v)).1 (μ j) (hμo j)
  choose Z _hZN hZtr using hZex
  have hZsum : (φ.fin v).tr = ∑ j, (Z j).tr := by
    rw [hμ]; funext g; simp [Finset.sum_apply, hZtr]
  have hopen : ∀ j, IsOpen {g | μ j g = 1} := by
    intro j
    have : {g | μ j g = 1} = {g | (Z j).ρ g = 1} := by
      ext g
      simp only [Set.mem_setOf_eq]
      have ht : ((Z j).ρ g).trace = (μ j g : ℂ) := congrFun (hZtr j) g
      constructor
      · intro h1; apply matrix_fin_one_eq_of_trace_eq; rw [ht, h1]; simp
      · intro h1; rw [h1] at ht; simp at ht; exact Units.val_eq_one.1 ht.symm
    rw [this]; exact (Z j).smooth
  have hhom : ∀ j, ArtinGalois.EL.hom (Ψ.fin v) (Z j) = ArtinGalois.EL.hom (η.fin v) (Z j) := by
    intro j
    rw [← (hWb (lf v)).2.1 _ (Ψ.fin v) (Z j) (μ j) (hZtr j), ← (hWb (lf v)).2.1 _ (η.fin v) (Z j) (μ j) (hZtr j)]
    exact hmult (μ j) (hopen j)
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
  have hVtr : (h ▸ φ.fin v : WD (lf v) θ.n).tr = ∑ j, (Z j).tr := by rw [cast_tr]; exact hZsum
  have hYex : ∀ j i, ∃ Y : WD (lf (eqv i).1) 1, WD.IsRes (E i) (Z j) Y := fun j i =>
    res_char hWb (E i) (hs _ _ (E i)) _ (θ.fin (eqv i).1) (hRv _ (eqv i).2 (E i) (hE i))
      (cast_abel h _ hAb) Z hVtr j
  choose Y hY using hYex
  have hIndX := hIX.1 v (Fin k) eqv E hE
  have hIndθ := hIθ.1 v (Fin k) eqv E hE
  have hsX : ∀ j, ArtinGalois.EL.hom (Ψ.fin v) (Z j) = ∑ i, ArtinGalois.EL.hom (X.fin (eqv i).1) (Y j i) := fun j =>
    (hWc (lf v) k Ψ.n (fun i => lf (eqv i).1) E X.n (fun i => X.fin (eqv i).1) (Ψ.fin v) hIndX).1 1 (Z j) (Y j) (hY j)
  have hsθ : ∀ j, ArtinGalois.EL.hom (η.fin v) (Z j) = ∑ i, ArtinGalois.EL.hom (θ.fin (eqv i).1) (Y j i) := by
    intro j
    rw [(hWc (lf v) k η.n (fun i => lf (eqv i).1) E θ'.n (fun i => θ'.fin (eqv i).1) (η.fin v) hIndθ).1 1 (Z j) (Y j) (hY j)]
    exact Finset.sum_congr rfl fun i _ => hom_tr_left hWa _ _ _ (hθθ _)
  set i0 : Fin k := eqv.symm ⟨w, hw⟩
  have hconjX : ∀ j i, ArtinGalois.EL.hom (X.fin (eqv i).1) (Y j i) = ArtinGalois.EL.hom (X.fin (eqv i0).1) (Y j i0) := fun j i =>
    ((hCj a ε r hL F K hG v (eqv i).1 (eqv i0).1 (E i) (E i0) (hE i) (hE i0) 1 (Z j) (Y j i) (Y j i0)
      (hY j i) (hY j i0)).2 A' b X hA' hAE hX)
  have hconjθ : ∀ j i, ArtinGalois.EL.hom (θ.fin (eqv i).1) (Y j i) = ArtinGalois.EL.hom (θ.fin (eqv i0).1) (Y j i0) := fun j i =>
    ((hCj a ε r hL F K hG v (eqv i).1 (eqv i0).1 (E i) (E i0) (hE i) (hE i0) 1 (Z j) (Y j i) (Y j i0)
      (hY j i) (hY j i0)).1 θ.n _ (θ.fin (eqv i).1) (θ.fin (eqv i0).1) (hRv _ (eqv i).2 (E i) (hE i))
      (hRv _ (eqv i0).2 (E i0) (hE i0)))
  have key : ∀ j, ArtinGalois.EL.hom (X.fin (eqv i0).1) (Y j i0) = ArtinGalois.EL.hom (θ.fin (eqv i0).1) (Y j i0) := by
    intro j
    have e := (hsX j).symm.trans ((hhom j).trans (hsθ j))
    rw [Finset.sum_congr rfl fun i _ => hconjX j i, Finset.sum_congr rfl fun i _ => hconjθ j i] at e
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e
    exact Nat.eq_of_mul_eq_mul_left i0.pos e
  have hT : (θ.fin (eqv i0).1).tr = ∑ j, (Y j i0).tr := by
    funext g
    have hg := weilGroupExtensionHom_spec (E i0) (hs _ _ (E i0)) g
    rw [tr_of_res (E i0) (hRv _ (eqv i0).2 (E i0) (hE i0)) hg, hVtr, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (tr_of_res (E i0) (hY j i0) hg).symm
  have hfin : (X.fin (eqv i0).1).tr = (θ.fin (eqv i0).1).tr := by
    rw [← cast_tr hn (X.fin (eqv i0).1)]
    refine count hWa _ (θ.fin (eqv i0).1) (fun j => Y j i0) hT fun j => ?_
    rw [hom_tr_left hWa _ (X.fin (eqv i0).1) _ (cast_tr hn _)]
    exact key j
  have e1 : (eqv i0).1 = w := congrArg Subtype.val (eqv.apply_symm_apply ⟨w, hw⟩)
  rw [e1] at hfin
  exact hfin

end ArtinGaloisProofs.e_l2c
