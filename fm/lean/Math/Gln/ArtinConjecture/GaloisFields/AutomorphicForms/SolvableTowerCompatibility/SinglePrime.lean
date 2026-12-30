import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.SolvableTotallyReal
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterLocalExtension
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL
open LocalCorrespondence (lf WD)

theorem roots_one {n : ℕ} (hn : n = 1) (M : Matrix (Fin n) (Fin n) ℂ) (hd : M.det = 1) :
    M.charpoly.roots = {1} := by
  subst hn
  rw [Matrix.det_fin_one] at hd
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix, hd]
  rw [show (Polynomial.X - 1 : Polynomial ℂ) = Polynomial.X - Polynomial.C 1 by simp, Polynomial.roots_X_sub_C]

theorem sumDatum_single_eq {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : isobaricSumDatum (single f) = cuspFormDatum f := by
  funext v m
  show ∑ i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum f v m = cuspFormDatum f v m
  simp

section triv
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem triv (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hOE : OpsEx) (hC : Comp) (hS : LocalCorrespondence.LocalDataNonempty) (hM : Main) (hB : Base)
    (F : Type) [Field F] [NumberField F] : ∃ χ : RamanujanSelberg.Form F, χ.n = 1 ∧ Sph χ.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum χ) 1 := by
  have hk : IsUnitaryHeckeCharacter₇ (1 : (RamanujanSelberg.Ad F)ˣ →* Circle) := ⟨continuous_const, fun _ => rfl⟩
  obtain ⟨hcusp, hsph⟩ := (hB.hk F).1 1 hk
  let χ : RamanujanSelberg.Form F := ⟨1, Nat.one_pos, _, hcusp⟩
  have hχ : ∀ g, χ.φ g = 1 := fun g => by simp [χ]
  refine ⟨χ, rfl, hsph, ?_⟩
  obtain ⟨c, hc⟩ := (hC a ε r hL F (single χ) fun _ => hsph).1
  have hc' : OfForm r χ c := ((hOE a ε r hL F F).2.2.2.2.2 χ c).1 hc
  have hn : c.n = 1 := by obtain ⟨h, -⟩ := hc'; exact h.symm
  obtain ⟨-, hsat, -⟩ := hB.nearPar a ε r hL F χ c hc'
  have hdet := (hM.compOne a ε r hL F χ c rfl hc').1
  filter_upwards [hsph] with v hv m hm
  have hs : RamanujanSelberg.Sat v χ.φ (sat χ.φ v) := by
    unfold sat; rw [dif_pos hv]; exact hv.choose_spec
  obtain ⟨Φ, hΦ⟩ := (hS.1 (lf v)).2.2
  have h1 : ((c.fin v).ρ Φ).det = 1 := by
    have := hdet v Φ 1
    rw [hχ, hχ, mul_one] at this
    exact this.symm
  have hr := (hsat v _ hs).2 Φ hΦ
  rw [roots_one hn _ h1] at hr
  simp [cuspFormDatum, ← hr, ps]
end triv

section partB
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
variable (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hOP : OpsProj) (hC : Comp) (hD : WeakTransferIffDataEq)
  (hS : LocalCorrespondence.LocalDataNonempty) (hM : Main) (ha : WDa) (hL2 : L2c) (hTw : Towers)
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
  (hnil : Group.IsNilpotent Gal(M/K)) {σ : RamanujanSelberg.Form K} (hT : HasTowerBaseChanges σ) (htw : IsTw σ σ) {φ : Fam K} {l : RamanujanSelberg.Pl ℚ}
  (hAb : ∀ u : RamanujanSelberg.Pl K, u.under (𝓞 ℚ) = l → Abel (φ.fin u))
include hL hR hOE hOP hC hD hS hM ha hL2 hTw hnil hT htw hAb

theorem inv_singlePrime_of_prime_degree_step (E E' : IntermediateField K M) (h : E ≤ E') (hg : IsGalois E (IntermediateField.extendScalars h))
    (hp : (Module.finrank E (IntermediateField.extendScalars h)).Prime)
    (hE : Inv r φ (cuspFormDatum σ) (fun x => x = l) E) : Inv r φ (cuspFormDatum σ) (fun x => x = l) E' := by
  letI := incAlg h
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI := ext_galois h hg
  have hp' : (Module.finrank E E').Prime := ext_finrank h ▸ hp
  obtain ⟨S, hS1, hS2, -⟩ := hT σ htw E' ((hTw K E' M).1 hnil)
  exact inv_l2 (B := K) (E₁ := E) (E₂ := E') (Q := fun x => x = l) hL hR hOE hC hD hS hOP ha hL2 hp' hAb hS1 hS2 hE

theorem inv_singlePrime_of_spherical_ofForm (hσ : Sph σ.φ) (hφ : OfForm r σ φ) : Inv r φ (cuspFormDatum σ) (fun x => x = l) M := by
  have ht : SolubleTowers.IsTower K M := (hTw K M M).2 (by haveI := hnil; infer_instance)
  have hb : Module.finrank K (⊥ : IntermediateField K M) = 1 := IntermediateField.finrank_bot
  have hx := oneEx (E := K) (E' := (⊥ : IntermediateField K M)) hM hb
  have hs : OfSum r (single σ) φ := ((hOE a ε r hL K K).2.2.2.2.2 σ φ).2 hφ
  have h0 := inv_base (B := K) (Φ := φ) (Q := fun x => x = l) (E := (⊥ : IntermediateField K M)) (A₀ := single σ)
    hL hR hOE hC hD hS hx ⟨fun _ => rfl, fun _ => hσ⟩ hs
  rw [sumDatum_single_eq] at h0
  have hTop := chain (fun E : IntermediateField K M => Inv r φ (cuspFormDatum σ) (fun x => x = l) E) h0
    (fun E E' h hg hp hE => inv_singlePrime_of_prime_degree_step hL hR hOE hOP hC hD hS hM ha hL2 hTw hnil hT htw hAb E E' h hg hp hE) ht
  have htop : Module.finrank (⊤ : IntermediateField K M) M = 1 := IntermediateField.finrank_top
  have hy := oneEx (E := (⊤ : IntermediateField K M)) (E' := M) hM htop
  exact inv_exact (B := K) (Φ := φ) (d := cuspFormDatum σ) (Q := fun x => x = l) (E₁ := (⊤ : IntermediateField K M))
    (E₂ := M) hL hR hOE hC hD hS hOP hy hTop
end partB
end ArtinGaloisProofs.AbelianParameterLocalExtension
