import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedCharacterIsobaricSum
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem normPow_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem iso_of {x : LocalCorrespondence.LF} {n m : ℕ} (h21 : SmallIsoOfTraceEq) (h : n = m) (U : WD x n) (V : WD x m) (hU : SmallF U) (hV : SmallF V)
    (ht : U.tr = V.tr) : (h ▸ U : WD x m).Iso V := by
  subst h
  exact h21 x n U V hU hV ht

theorem isobaricDatum_single_eq_formDatum {F : Type} [Field F] [NumberField F] (g : RamanujanSelberg.Form F) : isobaricSumDatum (single g) = cuspFormDatum g := by
  funext v m
  show ∑ i : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  simp [single]

section
variable {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem sph_of {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : Sph f.φ := by
  obtain ⟨_, π, ψ, ⟨-, -, hs⟩, -⟩ := h
  exact hs.mono fun v ⟨b, hb, _⟩ => ⟨b, hb⟩

theorem n_eq {φ ψ : Fam F} (h : ∀ v, (φ.fin v).tr = (ψ.fin v).tr) : φ.n = ψ.n := by
  obtain ⟨v⟩ : Nonempty (RamanujanSelberg.Pl F) := inferInstance
  have h' := congrFun (h v) 1
  simpa [WD.tr] using h'

theorem sameSemisimplification_of_ofForm (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hC : Comp) (hX : OpsEx) {f : RamanujanSelberg.Form F} {φ ψ : Fam F} (hφ : OfForm r f φ)
    (hψ : OfForm r f ψ) : SameSemisimplification φ ψ := by
  obtain ⟨-, -, hX3, -, -, hX6⟩ := hX a ε r hL F F
  obtain ⟨-, -, -, hu⟩ := (hC a ε r hL F (single f) fun _ => sph_of hφ).2 φ ((hX6 f φ).2 hφ)
  exact ((hX3 φ ψ φ φ).2.2 (hu ψ ((hX6 f ψ).2 hψ))).2.1

theorem sum_form (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hC : Comp) (hX : OpsEx) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {S : RamanujanSelberg.RealIsobaricSum F} (hS : S.Unitary)
    {X : Fam F} (h : OfSum r S X) (ψ : Fin S.r → Fam F) (hψ : ∀ i, OfForm r (S.f i) (ψ i)) :
    (∀ v, (X.fin v).tr = ∑ i, ((ψ i).fin v).tr) ∧ (∀ w hw, X.re w hw = ∑ i, (ψ i).re w hw) ∧
      ∀ w hw, X.co w hw = ∑ i, (ψ i).co w hw := by
  obtain ⟨θ, hθ, hf, hr, hc⟩ := h
  have hs := fun i => sameSemisimplification_of_ofForm hL hC hX (hθ i) (hψ i)
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [(hR.2.2.1 _ _ _ _ _ _ _ (hf v)).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).1 v]
    funext w
    simp [hS i, normPow_zero]
  · rw [hr w hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congrFun (congrFun (hs i).2.1 w) hw]
    simp [hS i]
  · rw [hc w hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congrFun (congrFun (hs i).2.2 w) hw]
    simp [hS i]

theorem ofSum_of (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hX : OpsEx) (h21 : SmallIsoOfTraceEq) (hsm : SmallSum) {S : RamanujanSelberg.RealIsobaricSum F} {X φ : Fam F}
    (hS : IsSum S) (h : OfSum r S X) (hφ : Small φ) (he : SameSemisimplification X φ) : OfSum r S φ := by
  obtain ⟨-, -, hX3, -, -, -⟩ := hX a ε r hL F F
  have hn := n_eq he.1
  have hX' := hsm a ε r hL F S X hS h
  exact ((hX3 X φ X X).2.2 ⟨he.2, hn, fun v => iso_of h21 hn _ _ (hX'.1 v) (hφ.1 v) (he.1 v)⟩).2.2.2 S h

end

theorem artin_sum {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hC : Comp) (hsm : SmallSum) (hO : Ops)
    (hM : MonoFun) (h21 : SmallIsoOfTraceEq) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (F : Fld) [NumberField F] (hSA : ∀ d, StrongArtinUpToDimension F d) {n : ℕ}
    {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) {A : Fam F} (hA : OfArtin F ρ A) :
    ∃ T : RamanujanSelberg.RealIsobaricSum F, IsSum T ∧ OfSum r T A := by
  obtain ⟨k, d, σ, B, hB, hAB, -⟩ := (hO.2.2.2.1 F F le_rfl n ρ).2.2.2 A hρ hA
  have hf := fun i => hSA (d i) (d i) (σ i) le_rfl (hB i).1 (hB i).2.1
  choose f hfs hfp using hf
  have hA' := fun i => hfp i a ε r hL
  choose A' hA1 hA2 using hA'
  let T : RamanujanSelberg.RealIsobaricSum F := ⟨k, f, fun _ => 0⟩
  have hT : IsSum T := ⟨fun _ => rfl, hfs⟩
  obtain ⟨⟨Y, hY⟩, -⟩ := hC a ε r hL F T hfs
  obtain ⟨h1, h2, h3⟩ := sum_form hL hC hO.1 hR hT.1 hY A' hA2
  obtain ⟨-, -, hX3, -, -, -⟩ := hO.1 a ε r hL F F
  have hs : ∀ i, SameSemisimplification (A' i) (B i) := fun i =>
    ((hX3 (A' i) (B i) A A).2.2 (hR.2.2.2.2.2 F (d i) (σ i) (A' i) (B i) (hB i).1 (hA1 i) (hB i).2.2)).2.1
  have hsA : Small A := (hM.1 a ε r hL F A ((hM.2.2 a ε r hL F n ρ hρ).2 A hA).1).1
  refine ⟨T, hT, ofSum_of hL hO.1 h21 hsm hT hY hsA ⟨fun v => ?_, ?_, ?_⟩⟩
  · have e := hAB.1 v
    rw [Fintype.sum_unique] at e
    rw [h1, e]
    exact Finset.sum_congr rfl fun i _ => (hs i).1 v
  · funext w hw
    have e := hAB.2.1 w hw
    rw [Fintype.sum_unique] at e
    rw [h2, e]
    exact Finset.sum_congr rfl fun i _ => congrFun (congrFun (hs i).2.1 w) hw
  · funext w hw
    have e := hAB.2.2 w hw
    rw [Fintype.sum_unique] at e
    rw [h3, e]
    exact Finset.sum_congr rfl fun i _ => congrFun (congrFun (hs i).2.2 w) hw

end ArtinGaloisProofs.InducedCharacterIsobaricSum
