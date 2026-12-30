import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.ArtinTraces
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.Determination
set_option autoImplicit false
open NumberField
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.CyclicStepCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat Qb)

section core
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
include hL

theorem family_iso_of_same_form (hC : Comp) (hX : OpsEx) {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} {φ ψ : Fam F}
    (hφ : OfForm r f φ) (hψ : OfForm r f ψ) : IsLocallyIsomorphicFamily φ ψ := by
  obtain ⟨-, -, -, -, -, hX6⟩ := hX a ε r hL F F
  exact ((hC a ε r hL F (single f) fun _ => ArtinGaloisProofs.InducedCharacterIsobaricSum.sph_of hφ).2 φ ((hX6 f φ).2 hφ)).2.2.2 ψ ((hX6 f ψ).2 hψ)

theorem artin_of (hC : Comp) (hX : OpsEx) {F : Fld} [NumberField F] {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {f : RamanujanSelberg.Form F}
    (hA : IsArtinParameterOf F ρ f) {φ : Fam F} (hφ : OfForm r f φ) : OfArtin F ρ φ := by
  obtain ⟨A, hA1, hA2⟩ := hA a ε r hL
  exact ofArtin_of_family_iso hA1 (family_iso_of_same_form hL hC hX hA2 hφ)

theorem exists_restricted_families_ofForm (hX : OpsEx) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {f : RamanujanSelberg.Form F} {g : RamanujanSelberg.Form K} (h : ExB f (single g)) : ∃ φ θ, OfForm r f φ ∧ Res φ θ ∧ OfForm r g θ := by
  obtain ⟨φ, θ, h1, h2, h3⟩ := h.2 a ε r hL
  obtain ⟨-, -, -, -, -, hX6⟩ := hX a ε r hL K K
  exact ⟨φ, θ, h1, h2, (hX6 g θ).1 h3⟩

theorem small_of (hX : OpsEx) (hsm : SmallSum) {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} {φ : Fam F}
    (hφ : OfForm r f φ) : Small φ := by
  obtain ⟨-, -, -, -, -, hX6⟩ := hX a ε r hL F F
  exact hsm a ε r hL F (single f) φ ⟨fun _ => rfl, fun _ => ArtinGaloisProofs.InducedCharacterIsobaricSum.sph_of hφ⟩ ((hX6 f φ).2 hφ)

theorem dat_form (hC : Comp) (hX : OpsEx) {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} {φ : Fam F}
    (hφ : OfForm r f φ) : HasDat φ (cuspFormDatum f) := by
  obtain ⟨-, -, -, -, -, hX6⟩ := hX a ε r hL F F
  have := ((hC a ε r hL F (single f) fun _ => ArtinGaloisProofs.InducedCharacterIsobaricSum.sph_of hφ).2 φ ((hX6 f φ).2 hφ)).2.1
  rwa [ArtinGaloisProofs.InducedCharacterIsobaricSum.isobaricDatum_single_eq_formDatum] at this


theorem core (hM : Main) (hB : Base) (hO : Ops) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hD : ArtinGalois.AbelianUnramifiedComparison.Deg)
    (h21 : SmallIsoOfTraceEq) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {k k' : Fld} [NumberField k] [NumberField k'] (hle : k ≤ k') [inst : Algebra k k'] (hA : inst = ArtinGalois.Top.alg hle)
    [Algebra k F] [Algebra k' K] [Algebra k K] [IsScalarTower k F K] [IsScalarTower k k' K]
    (hk1 : Module.finrank k F = 1) (hk1' : Module.finrank k' K = 1) {d : ℕ} (hd : Module.finrank k k' = d)
    (α' : Fin d → RamanujanSelberg.Form k) (α : Fin d → RamanujanSelberg.Form F) (ρ : Fin d → AbsGaloisRat → GL (Fin 1) ℂ)
    (hρ : ∀ j, ArtinRep k (ρ j)) (hα' : ∀ j, IsArtinParameterOf k (ρ j) (α' j)) (hα : ∀ j, ExB (α' j) (single (α j)))
    (htr : ∀ g ∈ DworkFamily.St.Gal k, (∑ j, (ρ j g).val.trace) = if g ∈ DworkFamily.St.Gal k' then (d : ℂ) else 0)
    (hreps : ∃ s : Finset AbsGaloisRat, (∀ t ∈ s, t ∈ DworkFamily.St.Gal k) ∧ (∀ g ∈ DworkFamily.St.Gal k, ∃! t, t ∈ s ∧ t⁻¹ * g ∈ DworkFamily.St.Gal k') ∧
      ∀ g ∈ DworkFamily.St.Gal k, (∑ t ∈ s, if t⁻¹ * g * t ∈ DworkFamily.St.Gal k' then (1 : ℂ) else 0) =
        if g ∈ DworkFamily.St.Gal k' then (d : ℂ) else 0)
    (u' : RamanujanSelberg.Form k') (u : RamanujanSelberg.Form K) (hu' : IsArtinParameterOf k' triv u') (hu : ExB u' (single u)) :
    ∃ ψ θ, OfForm r u ψ ∧ Ind ψ θ ∧ OfSum r ⟨d, α, fun _ => 0⟩ θ ∧ HasDat θ (ind F (cuspFormDatum u)) ∧
      HasDat θ (isobaricSumDatum ⟨d, α, fun _ => 0⟩) := by
  subst hA
  letI : Algebra k k' := ArtinGalois.Top.alg hle
  have hLL : LocalCorrespondence.LLC := hM.llc
  have hC := hM.comp
  have hsm := hM.small
  have hX := hO.1
  obtain ⟨φ₁, ψ, hφ₁, hRes, hψ⟩ := exists_restricted_families_ofForm hL hX hu
  have hφ₁A : OfArtin k' triv φ₁ := artin_of hL hC hX hu' hφ₁
  obtain ⟨ψ₂, hI₂⟩ := (hX a ε r hL k' K).2.1 ψ
  have hsψ := small_of hL hX hsm hψ
  have hsψ₂ := ((hO.2.1 a ε r hL k' K).1 ψ ψ₂ hI₂).1 hsψ
  have hfi : IsLocallyIsomorphicFamily φ₁ ψ₂ := family_iso_of_sameSemisimplification h21 (sameSemisimplification_below hD hk1' (trace_relation_of_restriction hRes) (trace_relation_of_induction hD hk1' hI₂))
    (small_of hL hX hsm hφ₁) hsψ₂
  have hψ₂A : OfArtin k' triv ψ₂ := ofArtin_of_family_iso hφ₁A hfi
  obtain ⟨θ₃, hI₃⟩ := (hX a ε r hL k k').2.1 ψ₂
  obtain ⟨ρ₀, hρ₀, hθ₃A, -, hform⟩ := hAI k k' hle 1 triv ψ₂ θ₃ (triv_artin k') hψ₂A hI₃
  obtain ⟨s, hs1, hs2, hs3⟩ := hreps
  have htr₀ : ∀ g ∈ DworkFamily.St.Gal k, (ρ₀ g).val.trace = ∑ j, (ρ j g).val.trace := fun g hg => by
    rw [hform s hs1 hs2 g hg, htr g hg, ← hs3 g hg]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp [triv_tr]
  have hn : θ₃.n = d := by rw [(hR.1 k k' ψ₂ θ₃ hI₃), hψ₂A.1, hd, mul_one]
  choose φs θs hφs hRs hθs using fun j => exists_restricted_families_ofForm hL hX (hα j)
  have hφsA : ∀ j, OfArtin k (ρ j) (φs j) := fun j => artin_of hL hC hX (hα' j) (hφs j)
  have hsα : ∀ j, Sph (α j).φ := fun j => ArtinGaloisProofs.InducedCharacterIsobaricSum.sph_of (hθs j)
  have hsα' : ∀ j, Sph (α' j).φ := fun j => ArtinGaloisProofs.InducedCharacterIsobaricSum.sph_of (hφs j)
  obtain ⟨X', hX'⟩ := (hC a ε r hL k ⟨d, α', fun _ => 0⟩ hsα').1
  have hX'A : OfArtin k ρ₀ X' := sum_artin hL hC hX hR α' ρ φs hρ hφsA hφs ρ₀ hn hρ₀ htr₀ hX'
  have hF3 : IsLocallyIsomorphicFamily X' θ₃ := hR.2.2.2.2.2 k θ₃.n ρ₀ X' θ₃ hρ₀ hX'A hθ₃A
  let S : RamanujanSelberg.RealIsobaricSum F := ⟨d, α, fun _ => 0⟩
  have hSS : IsSum S := ⟨fun _ => rfl, hsα⟩
  obtain ⟨X, hXS⟩ := (hC a ε r hL F S hsα).1
  obtain ⟨θ, hIθ⟩ := (hX a ε r hL F K).2.1 ψ
  obtain ⟨θ₂, hIθ₂⟩ := (hX a ε r hL k F).2.1 θ
  have hIa : Ind ψ θ₂ := ((hO.2.2.1 k F).2.2.2.2 K θ₂ θ ψ).2 hIθ hIθ₂
  have hIb : Ind ψ θ₃ := ((hO.2.2.1 k k').2.2.2.2 K θ₃ ψ₂ ψ).2 hI₂ hI₃
  have hF23 : IsLocallyIsomorphicFamily θ₂ θ₃ := ((hX a ε r hL k K).2.2.2.1 ψ θ₂ θ₃ hIa).1 hIb
  have hS' : SameSemisimplification X' θ₂ := sameSemisimplification_trans (family_iso_sameSemisimplification hF3) (sameSemisimplification_symm (family_iso_sameSemisimplification hF23))
  obtain ⟨a1, a2, a3⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.sum_form hL hC hX hR (S := S) (fun _ => rfl) hXS θs hθs
  obtain ⟨b1, b2, b3⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.sum_form hL hC hX hR (S := ⟨d, α', fun _ => 0⟩) (fun _ => rfl) hX' φs hφs
  have hRLX : IsFamilyRestriction X' X := trace_relation_sum (fun j => trace_relation_of_restriction (hRs j)) b1 b2 b3 a1 a2 a3
  have hRLθ : IsFamilyRestriction θ₂ θ := trace_relation_of_induction hD hk1 hIθ₂
  have hSXθ : SameSemisimplification X θ := sameSemisimplification_above hLL hk1 hRLX hRLθ hS'
  have hsθ : Small θ := ((hO.2.1 a ε r hL F K).1 ψ θ hIθ).1 hsψ
  have hθS : OfSum r S θ := ArtinGaloisProofs.InducedCharacterIsobaricSum.ofSum_of hL hX h21 hsm hSS hXS hsθ hSXθ
  refine ⟨ψ, θ, hψ, hIθ, hθS, ((hO.2.1 a ε r hL F K).1 ψ θ hIθ).2.2.2 _ (dat_form hL hC hX hψ), ?_⟩
  exact ((hC a ε r hL F S hsα).2 θ hθS).2.1


theorem data (hM : Main) (hO : Ops) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {k k' : Fld} [NumberField k] [NumberField k'] (hle : k ≤ k') [inst : Algebra k k'] (hA : inst = ArtinGalois.Top.alg hle)
    [Algebra k F] [Algebra k' K] [Algebra k K] [IsScalarTower k F K] [IsScalarTower k k' K]
    {d : ℕ} (α' : Fin d → RamanujanSelberg.Form k) (α : Fin d → RamanujanSelberg.Form F) (ρ : Fin d → AbsGaloisRat → GL (Fin 1) ℂ)
    (hρ : ∀ j, ArtinRep k (ρ j)) (hα' : ∀ j, IsArtinParameterOf k (ρ j) (α' j)) (hα : ∀ j, ExB (α' j) (single (α j)))
    (hpow : ∀ j, ∀ g ∈ k.fixingSubgroup, (ρ j g).val.trace ^ d = 1)
    (hgal : ∀ j, ∀ g ∈ k'.fixingSubgroup, (ρ j g).val.trace = 1)
    (u' : RamanujanSelberg.Form k') (u : RamanujanSelberg.Form K) (hu' : IsArtinParameterOf k' triv u') (hu : ExB u' (single u)) :
    EqAtAlmostAllPlaces (cuspFormDatum u) 1 ∧ ∀ j, EqAtAlmostAllPlaces (cuspFormDatum (α j) ^ d) 1 ∧ EqAtAlmostAllPlaces (res K (cuspFormDatum (α j))) 1 := by
  subst hA
  letI : Algebra k k' := ArtinGalois.Top.alg hle
  have hLL : LocalCorrespondence.LLC := hM.llc
  have hC := hM.comp
  have hX := hO.1
  refine ⟨?_, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨φ₁, ψ, hφ₁, hRes, hψ⟩ := exists_restricted_families_ofForm hL hX hu
    have hφ₁A : OfArtin k' triv φ₁ := artin_of hL hC hX hu' hφ₁
    have ht := trace_property_transfer hLL (trace_relation_of_restriction hRes) (· = 1) fun v x => by
      obtain ⟨g, -, hg⟩ := tr_of_artin hφ₁A v x
      rw [hg, triv_tr]
    exact (dat_of hLL (dat_form hL hC hX hψ) (· = 1) ht).mono fun v hv m hm => hv m hm
  · obtain ⟨φ, θ, hφ, hRs, hθ⟩ := exists_restricted_families_ofForm hL hX (hα j)
    have hφA : OfArtin k (ρ j) φ := artin_of hL hC hX (hα' j) hφ
    have ht := trace_property_transfer hLL (trace_relation_of_restriction hRs) (· ^ d = 1) fun v x => by
      obtain ⟨g, hg1, hg⟩ := tr_of_artin hφA v x
      show _ ^ d = 1
      rw [hg]; exact hpow j g hg1
    exact (dat_of hLL (dat_form hL hC hX hθ) (· ^ d = 1) ht).mono fun v hv m hm => by
      simp only [Pi.pow_apply, Pi.one_apply]; exact hv m hm
  · obtain ⟨φ, θ, hφ, hRs, hθ⟩ := exists_restricted_families_ofForm hL hX (hα j)
    have hφA : OfArtin k (ρ j) φ := artin_of hL hC hX (hα' j) hφ
    obtain ⟨C, hθC⟩ := ((hX a ε r hL F K).1 θ θ).2.2.2.2
    have hdC := ((hO.2.1 a ε r hL F K).2.1 θ C hθC).2.2.2 _ (dat_form hL hC hX hθ)
    have hφC : Res φ C := ((hO.2.2.1 k F).2.2.2.2 K φ θ C).1 hRs hθC
    obtain ⟨D, hφD⟩ := ((hX a ε r hL k k').1 φ φ).2.2.2.2
    obtain ⟨E, hDE⟩ := ((hX a ε r hL k' K).1 D D).2.2.2.2
    have hφE : Res φ E := ((hO.2.2.1 k k').2.2.2.2 K φ D E).1 hφD hDE
    have hCE : IsLocallyIsomorphicFamily C E := ((hX a ε r hL k K).2.2.2.2.1 φ C E hφC).1 hφE
    have hDA : OfArtin k' (ρ j) D := (hO.2.2.2.1 k k' hle 1 (ρ j)).1 φ D (hρ j) hφA hφD
    have ht := trace_property_transfer hLL (trace_relation_of_restriction hDE) (· = 1) fun v x => by
      obtain ⟨g, hg1, hg⟩ := tr_of_artin hDA v x
      show _ = 1
      rw [hg]; exact hgal j g hg1
    have ht' : ∀ w b, (C.fin w).tr b = 1 := fun w b => by rw [← trace_eq_of_family_iso₂ hCE w]; exact ht w b
    exact (dat_of hLL hdC (· = 1) ht').mono fun v hv m hm => hv m hm

end core
end ArtinGaloisProofs.CyclicStepCharacters
