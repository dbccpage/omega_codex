import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CuspidalChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CharacterOperations
set_option autoImplicit false
open NumberField IsDedekindDomain
open DworkFamily.St (Fld Qb)
open ArtinGalois.Fam (PlaceLiesAbove TorAll L3a IsAlmostSphericalCuspForm mkF)
open LocalCorrespondence (WD LF Ext)
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

def EOv {A B : Fld} [NumberField A] [NumberField B] {v : RamanujanSelberg.Pl A} {w : RamanujanSelberg.Pl B} (e : Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) : Prop :=
  ∀ (a : A) (b : B), (a : Qb) = (b : Qb) → e.f (algebraMap A _ a) = algebraMap B (LocalCorrespondence.lf w).K b

theorem extOver_of_over {A B : Fld} [NumberField A] [NumberField B] (h : A ≤ B) {v : RamanujanSelberg.Pl A} {w : RamanujanSelberg.Pl B}
    (e : Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over) : EOv e := by
  let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro a b hab
  rw [he a]
  exact congrArg _ (Subtype.ext hab)

theorem extension_eq_on_completion {A B : Fld} [NumberField A] [NumberField B] (h : A ≤ B) {v : RamanujanSelberg.Pl A} {w : RamanujanSelberg.Pl B}
    {e e' : Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)} (he : EOv e) (he' : EOv e') : e.f = e'.f := by
  refine RingHom.ext fun z => congrFun
    ((HeightOneSpectrum.denseRange_algebraMap A v).equalizer e.cont e'.cont (funext fun a => ?_)) z
  exact (he a (IntermediateField.inclusion h a) rfl).trans (he' a _ rfl).symm

theorem eOv_extComp {A M B : Fld} [NumberField A] [NumberField M] [NumberField B] (h : A ≤ M) {v : RamanujanSelberg.Pl A}
    {u : RamanujanSelberg.Pl M} {w : RamanujanSelberg.Pl B} {e : Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf u)} {e' : Ext (LocalCorrespondence.lf u) (LocalCorrespondence.lf w)} (he : EOv e)
    (he' : EOv e') : EOv (extComp e e') := by
  intro a b hab
  show e'.f (e.f _) = _
  rw [he a (IntermediateField.inclusion h a) rfl]
  exact he' _ b hab

def Below {A B : Fld} [NumberField A] [NumberField B] {n : ℕ} (r : LocalCorrespondence.Rec) (φ : RamanujanSelberg.G A n → ℂ) (w : RamanujanSelberg.Pl B)
    (V' : WD (LocalCorrespondence.lf w) n) : Prop :=
  ∃ (v : RamanujanSelberg.Pl A) (e : Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (V : WD (LocalCorrespondence.lf v) n), PlaceLiesAbove w v ∧ EOv e ∧ ArtinGalois.Aut.HasFiniteLocalParameter r v φ V ∧
    ∀ U : Fin n → WD (LocalCorrespondence.lf v) 1, WD.IsSum U 0 V → ∃ U' : Fin n → WD (LocalCorrespondence.lf w) 1, WD.IsSum U' 0 V' ∧
      ∀ i g' g, e.Im g' g → (U' i).ρ g' 0 0 = (U i).ρ g 0 0

theorem place_over_trans₃ {A M B : Fld} [NumberField A] [NumberField M] [NumberField B] (h : A ≤ M) {v : RamanujanSelberg.Pl A}
    {u : RamanujanSelberg.Pl M} {w : RamanujanSelberg.Pl B} (h1 : PlaceLiesAbove u v) (h2 : PlaceLiesAbove w u) : PlaceLiesAbove w v := by
  obtain ⟨P, hP, e1, e2⟩ := h2
  refine ⟨P, hP, e1, ?_⟩
  let _ : Algebra A M := (IntermediateField.inclusion h).toRingHom.toAlgebra
  rw [← under_comap h P, e2, ← under_of_over₂ h h1]
  rfl

theorem below_chain (hL : L3a) (hC : LocalCorrespondence.LLC) (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) {n : ℕ} {hn : 0 < n} {A B : Fld}
    [NumberField A] [NumberField B] {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G B n → ℂ} (hφ : IsAlmostSphericalCuspForm φ) (ht : TorAll φ)
    (hc : WChain n hn A φ B φ') {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hI : LocalCorrespondence.IsLocalLanglandsData a ε r) :
    ∀ (w : RamanujanSelberg.Pl B) (V' : WD (LocalCorrespondence.lf w) n), ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V' → Below r φ w V' := by
  induction hc with
  | refl =>
    intro w V' hV'
    obtain ⟨P, hP, e⟩ := lies_ex w
    exact ⟨w, ⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩, V', ⟨P, hP, e, e⟩,
      fun a b h => congrArg (algebraMap A (LocalCorrespondence.lf w).K) (Subtype.ext h : a = b), hV', fun U hU => ⟨U, hU, fun i g' g hg => by
        have : g = g' := by
          obtain ⟨_, _, hu⟩ := hC.2.1.2.1 _ _ (⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩ :
            Ext (LocalCorrespondence.lf w) (LocalCorrespondence.lf w)) g'
          exact (hu g hg).trans (hu g' fun z => rfl).symm
        rw [this]⟩⟩
  | @tail K1 K2 _ _ φ1 φ2 h h1 h2 hd hbc hc ih =>
    intro w V'' hV''
    have hA : A ≤ K1 := le_of_wChain hc
    let _ : Algebra K1 K2 := (IntermediateField.inclusion h).toRingHom.toAlgebra
    obtain ⟨e12, he12⟩ := hC.2.1.2.2 K1 K2 w
    have hcu : IsAlmostSphericalCuspForm φ1 := by
      refine ⟨h1, ?_⟩
      exact hbc.1
    obtain ⟨⟨V1, hV1⟩, -, -⟩ := (hs K1 n φ1 hn hcu).1 a ε r hI (w.under (𝓞 K1))
    obtain ⟨v, e, V, hov, he, hV, hU⟩ := ih (w.under (𝓞 K1)) V1 hV1
    obtain ⟨P, hP, ew⟩ := lies_ex w
    have ho : PlaceLiesAbove w (w.under (𝓞 K1)) := ⟨P, hP, ew, by
      show P.under (𝓞 K1) = w.asIdeal.under (𝓞 K1)
      rw [← ew]; exact (under_comap h P).symm⟩
    refine ⟨v, extComp e e12, V, place_over_trans₃ hA hov ho, eOv_extComp hA he (extOver_of_over h e12 he12), hV, fun U hUs => ?_⟩
    obtain ⟨U1, hU1, hval⟩ := hU U hUs
    have ht1 := torAll_chain hL hC.2.1 hc ht (w.under (𝓞 K1))
    obtain ⟨hiff, hperm⟩ := hL K1 K2 h n hn φ1 φ2 h1 h2 hd.1 hd.2.1 hd.2.2 hbc w e12 he12
    obtain ⟨U2, hU2, -⟩ := (hiff.1 ht1).1 a ε r hI V'' hV''
    obtain ⟨σ, hσ⟩ := hperm ht1 a ε r hI V1 V'' hV1 hV'' U1 U2 hU1 hU2
    refine ⟨U2 ∘ σ, ArtinGaloisProofs.f42.sum_perm hU2 σ, fun i g'' g hg => ?_⟩
    obtain ⟨g', hg', -⟩ := hC.2.1.2.1 _ _ e12 g''
    obtain ⟨g0, hg0, -⟩ := hC.2.1.2.1 _ _ e g'
    obtain ⟨_, _, huniq⟩ := hC.2.1.2.1 _ _ (extComp e e12) g''
    obtain rfl : g = g0 := (huniq _ hg).trans (huniq _ (im_comp hg0 hg')).symm
    exact (character_entry_eq_of_isRes (hσ i) hg').trans (hval i g' g hg0)

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
