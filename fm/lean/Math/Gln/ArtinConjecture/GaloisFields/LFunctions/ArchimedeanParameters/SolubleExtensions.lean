import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanParameters.Hypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.GaloisConjugates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ScalarProducts.Adjointness
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.FieldTowers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.BoundedData
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.infGamS
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

def G (P : Multiset (ℤ × ℂ)) : Multiset ℂ := P.map fun c => c.2 + (c.1.natAbs : ℂ) / 2

theorem G_orient {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : InfinitePlace F) (w : InfinitePlace K) (P : Multiset (ℤ × ℂ)) : G (orient v w P) = G P := by
  unfold orient
  split_ifs with h
  · rfl
  · simp [G, Multiset.map_map]

def Same (r : LocalCorrespondence.Rec) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) : Prop :=
  ∀ φ X, OfSum r A φ → OfSum r A' X → ∀ (w : InfinitePlace K) (hw : w.IsComplex)
    (hv : (w.comap (algebraMap F K)).IsComplex), G (X.co w hw) = G (φ.co (w.comap (algebraMap F K)) hv)

section type_level
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem step (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsTotallyComplex F] (hg : IsGalois F K) (hp : (Module.finrank F K).Prime)
    (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (hA : IsSum A) (hA' : IsSum A')
    (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (ArtinGalois.Pair.res K (isobaricSumDatum A))) : Same r A A' := by
  intro φ X hφ hX
  obtain ⟨θ, hθ⟩ := (((env hM).2.2.1.1 a ε r hL F K).1 φ φ).2.2.2.2
  obtain ⟨hI, -⟩ := hM.split a ε r hL F K inferInstance hg hp A A' φ θ X hA hA' hAE hφ hθ hX
  obtain ⟨hn, -, -, -, hc⟩ := hθ
  intro w hw hv
  rw [hI.2, hc w hw hv, G_orient]

theorem isTotallyComplex_of_algebra₂ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsTotallyComplex F] : IsTotallyComplex E := by
  refine ⟨fun w => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  exact fun hr => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) (hr.comap (algebraMap F E))

theorem sol (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) : ∀ (n : ℕ) (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] [IsTotallyComplex F], IsGalois F K → Group.IsSolvable (K ≃ₐ[F] K) →
    Module.finrank F K = n → n ≠ 1 →
    ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K), IsSum A → IsSum A' → EqAtAlmostAllPlaces (isobaricSumDatum A') (ArtinGalois.Pair.res K (isobaricSumDatum A)) → Same r A A' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F K _ _ _ _ _ _ hg hs hn h1 A A' hA hA' hAE
    by_cases hp : (Module.finrank F K).Prime
    · exact step hM hL hg hp A A' hA hA' hAE
    haveI := hg
    haveI : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
    obtain ⟨E, hEg, hEp⟩ := ArtinGaloisProofs.e_towers.field_step (F := F) (K := K) (L := K) (hn ▸ h1)
      (Or.inr ⟨hs, fun x => ⟨x, rfl⟩⟩)
    haveI : FiniteDimensional ℚ E := Module.Finite.trans F E
    haveI : NumberField E := ⟨⟩
    haveI : IsTotallyComplex E := isTotallyComplex_of_algebra₂ (F := F)
    haveI := hEg
    haveI : Group.IsSolvable (E ≃ₐ[F] E) := by
      haveI := Fact.mk hEp
      haveI : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
      letI := IsCyclic.commGroup (α := E ≃ₐ[F] E)
      exact inferInstance
    have ht : SolubleTowers.IsTower F E := ArtinGaloisProofs.e_towers.tower (F := F) (K := E) (L := E) (Or.inr ⟨inferInstance, fun y => ⟨y, rfl⟩⟩)
    obtain ⟨B, hB, hBA'⟩ := (((env hM).2.1.solC F E (Or.inl inferInstance)).1 ht).1 (isobaricSumDatum A) ⟨A, hA, ArtinGaloisProofs.e_core.ae_refl _⟩
    have hBA : EqAtAlmostAllPlaces (isobaricSumDatum B) (ArtinGalois.Pair.res E (isobaricSumDatum A)) := ArtinGaloisProofs.e_core.ae_symm hBA'
    haveI : IsGalois E K := IsGalois.tower_top_of_isGalois F E K
    have hsE : Group.IsSolvable (K ≃ₐ[E] K) :=
      Group.isSolvable_of_isSolvable_injective
      (f := ({ toFun := AlgEquiv.restrictScalars F, map_one' := rfl, map_mul' := fun _ _ => rfl } :
        (K ≃ₐ[E] K) →* (K ≃ₐ[F] K))) (AlgEquiv.restrictScalars_injective F)
    have hm := Module.finrank_mul_finrank F E K
    have hK1 : Module.finrank E K ≠ 1 := by
      intro e
      rw [e, mul_one] at hm
      exact hp (hm ▸ hEp)
    have hlt : Module.finrank E K < n := by
      have := hEp.two_le
      have : 0 < Module.finrank E K := Module.finrank_pos
      rw [← hn, ← hm]
      nlinarith
    have hAE' : EqAtAlmostAllPlaces (isobaricSumDatum A') (ArtinGalois.Pair.res K (isobaricSumDatum B)) := by
      refine ArtinGaloisProofs.e_core.ae_trans hAE ?_
      rw [← ArtinGaloisProofs.e_s1.res_res (F := F) (K := E) (M := K)]
      exact ArtinGaloisProofs.SolvableBaseChangeClauses.ae_res (ArtinGaloisProofs.e_core.ae_symm hBA)
    intro φ X hφ hX
    obtain ⟨ψ, hψ⟩ := (hM.comp a ε r hL E B hB.2).1
    have h1' := step hM hL hEg hEp A B hA hB hBA φ ψ hφ hψ
    have h2' := ih _ hlt E K (IsGalois.tower_top_of_isGalois F E K) hsE rfl hK1 B A' hB hA' hAE' ψ X hψ hX
    intro w hw hv
    have hu : (w.comap (algebraMap E K)).IsComplex := IsTotallyComplex.isComplex _
    rw [h2' w hw hu]
    have key : (w.comap (algebraMap E K)).comap (algebraMap F E) = w.comap (algebraMap F K) := by
      rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq]
    rw [h1' _ hu (key ▸ hv)]
    congr 2

end type_level

theorem same_ae (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hsmo : ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F : Type} [Field F] [NumberField F] {S S' : RamanujanSelberg.RealIsobaricSum F} (hS : ∀ i, Sph (S.f i).φ)
    (hS' : ∀ i, Sph (S'.f i).φ) (hAE : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum S')) {φ φ' : Fam F} (hφ : OfSum r S φ)
    (hφ' : OfSum r S' φ') : φ.co = φ'.co := by
  obtain ⟨θ, hθ, -, -, hc⟩ := hφ
  obtain ⟨θ', hθ', -, -, hc'⟩ := hφ'
  obtain ⟨e, he⟩ := hsmo F S S' hS hS' hAE
  have hco : ∀ i, (θ' (e i)).co = (θ i).co := fun i => by
    have h := (((env hM).2.1.nearPar a ε r hL F (S.f i) (θ i) (hθ i)).1 _ (hS' (e i)) (he i).2)
    have hs := ((env hM).2.2.1.1 a ε r hL F F).2.2.2.2.2 (S'.f (e i))
    exact (((hM.comp a ε r hL F (single (S'.f (e i))) fun _ => hS' (e i)).2 _ ((hs _).2 (hθ' (e i)))).2.2.2 _
      ((hs _).2 h)).1.2
  funext w hw
  rw [hc w hw, hc' w hw, ← Equiv.sum_comp e fun j => ((θ' j).co w hw).map fun c => (c.1, c.2 + (S'.x j : ℂ))]
  exact Finset.sum_congr rfl fun i _ => by rw [hco i, (he i).1]

section fld
open DworkFamily.St
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem same_sol (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hsmo : ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K)
    [IsTotallyComplex F] (hg : letI := ArtinGalois.alg h; IsGalois F K)
    (hs : letI := ArtinGalois.alg h; Group.IsSolvable (K ≃ₐ[F] K)) (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (hA : IsSum A)
    (hA' : IsSum A') (hAE : letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum A') (ArtinGalois.Pair.res K (isobaricSumDatum A))) :
    letI := ArtinGalois.alg h; Same r A A' := by
  letI := ArtinGalois.alg h
  by_cases h1 : Module.finrank F K = 1
  swap
  · exact sol hM hL _ F K hg hs rfl h1 A A' hA hA' hAE
  have hb : Function.Surjective (algebraMap F K) := fun y => by
    have := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h1 y
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc⟩
  have e : F = K := le_antisymm h fun x hx => by
    obtain ⟨y, hy⟩ := hb ⟨x, hx⟩
    have e' : (y : Qb) = x := congrArg Subtype.val hy
    rw [← e']; exact y.2
  subst e
  have hid : ∀ x : F, algebraMap F F x = x := fun _ => rfl
  rw [ArtinGaloisProofs.BaseChangeFibres.res_self hid] at hAE
  intro φ X hφ hX w hw hv
  have e' : w.comap (algebraMap F F) = w := by
    rw [show algebraMap F F = RingHom.id F from RingHom.ext hid]; exact InfinitePlace.comap_id w
  rw [same_ae hM hsmo hL hA'.2 hA.2 hAE hX hφ]
  congr 2

end fld
end ArtinGaloisProofs.infGamS
