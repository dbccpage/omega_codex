import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FiniteProductMean.Gluing
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FinitePlacesProduct
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGaloisProofs.LocalTraceVariables

theorem pFin_of_localMean_of_powerSum (hC : LocalMeanWithTestPolynomial) (hR : DatumIsPowerSumOfRoots) : SmallPlacesMeanContinuation := by
  intro hSU hSp hB hPl hA k _ _ k' L K _ _ hS T gc hbase R
  obtain ⟨n₁, hcore⟩ := hC hSU hSp R
  obtain ⟨N₀, hN₀⟩ := hA k k' L K hS T ⟨0, 0, 0⟩
  obtain ⟨Cs, hCs0, hCs⟩ := sum_q2 (B := base T) (hPl k)
  refine ⟨max n₁ N₀, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨O, K₁, hloc⟩ := hcore n hn1
  refine ⟨max O 0, fun Tw hTw σ₀ => ?_⟩
  obtain ⟨hp1, hp2, ⟨Ksup, hsup⟩, -, -⟩ := hN₀ Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hbase hTw
    (by rw [hTw]; omega)
  have hprob : ∀ v, IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := hp1
  have hinv : ∀ v, ((W0 T Tw n gc).hμ v).IsMulLeftInvariant := hp2
  have hsup' : ∀ i (l : ℝ), 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l, ∀ g, ‖f g‖ ≤ Ksup * l * (W0 T Tw n gc).integralLpNorm 2 f :=
    hsup
  have hq : ∀ v, 2 ≤ (base T).q v := fun v => (hPl k).1 v
  have hroots := hR hB hPl k k' L K hS T gc hbase
  refine ⟨Real.sqrt (Real.exp (max K₁ 0 * Cs)), fun i l hl f hf m m' π ρ hπ hρ => ?_⟩
  have hπR : ∀ a, (base T).rank (π a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hπ
  have hρR : ∀ j, (base T).rank (ρ j) ≤ 2 * R := fun j =>
    le_trans (Finset.single_le_sum (f := fun j => (base T).rank (ρ j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hρ
  have key : ∀ v : (base T).V, ∃ (φ : ℕ → grp (W0 T Tw n gc).n ((base T).split v) → ℂ) (dg : ℕ → ℕ)
      (c : ℕ → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ),
      (∀ j, Continuous (φ j)) ∧ (∀ j, ∃ C : ℝ, ∀ g, ‖φ j g‖ ≤ C) ∧
      (∀ j k, ∫ g, φ j g * conj (φ k g) ∂(W0 T Tw n gc).hμ v = if j = k then 1 else 0) ∧
      (∀ e, {j | dg j ≤ e}.Finite) ∧
      (∀ e, ∀ h ∈ LocPoly (W0 T Tw n gc).n ((base T).split v) ((W0 T Tw n gc).ζ i v : ℂ) e, ∀ j, e < dg j →
        ∫ g, h g * φ j g ∂(W0 T Tw n gc).hμ v = 0) ∧
      (∀ j, DifferentiableOn ℂ (c j) (Uset (th R) m m')) ∧
      (∀ z, Reg (th R) 0 z → v ∉ (W0 T Tw n gc).S → ∃ cc : PlaceSide ((base T).split v) → ℕ+ → ℂ,
        (∀ s k, dz (W0 T Tw n gc) π ρ z (mkP v s k) = cc s k) ∧
        (Summable fun sk : PlaceSide ((base T).split v) × ℕ+ => ‖cc sk.1 sk.2‖) ∧
        ∀ e, ∀ h ∈ LocPoly (W0 T Tw n gc).n ((base T).split v) ((W0 T Tw n gc).ζ i v : ℂ) e,
          ∫ g, h g * LocalFactorOnLocalGroup (W0 T Tw n gc).n ((base T).split v) ((W0 T Tw n gc).ζ i v : ℂ) cc g ∂(W0 T Tw n gc).hμ v =
            ∑' j, c j z * ∫ g, h g * φ j g ∂(W0 T Tw n gc).hμ v) ∧
      (∀ σ z, 0 ≤ σ → Reg (th R) σ z → ∀ s : Finset ℕ,
        ∑ j ∈ s, ‖c j z‖ ^ 2 * ((base T).q v : ℝ) ^ (-2 * (σ + max O 0) * dg j) ≤
          1 + max K₁ 0 * ((base T).q v : ℝ) ^ (-2 : ℝ)) := by
    intro v
    obtain ⟨φ, dg, hφc, hφb, hon, hfd, horth, hrest⟩ := hloc ((base T).split v) ((W0 T Tw n gc).hμ v) (hprob v)
      (hinv v) ((W0 T Tw n gc).ζ i v)
    choose rA hA1 hA2 hA3 using fun a => hroots R (π a) (hπR a) v
    choose rB hB1 hB2 hB3 using fun j => hroots (2 * R) (ρ j) (hρR j) v
    have cA : ∀ s, ∑ a, (rA a s).card ≤ R := fun s => le_trans (Finset.sum_le_sum fun a _ => hA1 a s) hπ
    have cB : ∀ s, ∑ j, (rB j s).card ≤ 2 * R := fun s => le_trans (Finset.sum_le_sum fun j _ => hB1 j s) hρ
    obtain ⟨c, hcd, hagr, hbd⟩ := hrest ((base T).q v) (hq v) m m' rA rB cA cB hA2 hB2
    refine ⟨φ, dg, c, hφc, hφb, hon, hfd, horth, hcd, fun z hz hvS => ?_, fun σ z hσ hz s => ?_⟩
    · refine ⟨PLc ((base T).q v) rA rB z, shiftedData_eq_localCoefficient (W0 T Tw n gc) π ρ v hvS rA rB (fun a s k => hA3 a (mkP v s k) rfl)
        (fun j s k => hB3 j (mkP v s k) rfl) z, summable_norm_localCoefficient R _ (hq v) rA rB cA cB hA2 hB2 z hz, ?_⟩
      intro e h hh
      exact hagr z hz e h hh
    · have hq1 : (1 : ℝ) ≤ (base T).q v := by have := hq v; exact_mod_cast (by omega : 1 ≤ (base T).q v)
      calc ∑ j ∈ s, ‖c j z‖ ^ 2 * ((base T).q v : ℝ) ^ (-2 * (σ + max O 0) * dg j)
          ≤ ∑ j ∈ s, ‖c j z‖ ^ 2 * ((base T).q v : ℝ) ^ (-2 * (σ + O) * dg j) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
            have h1 : O ≤ max O 0 := le_max_left _ _
            have h2 : (0 : ℝ) ≤ dg j := Nat.cast_nonneg _
            nlinarith
        _ ≤ 1 + K₁ * ((base T).q v : ℝ) ^ (-2 : ℝ) := hbd σ z hσ hz s
        _ ≤ 1 + max K₁ 0 * ((base T).q v : ℝ) ^ (-2 : ℝ) := by
            gcongr
            exact le_max_left _ _
  choose φ dg c hφc hφb hon hfd horth hcd hag hbd using key
  obtain ⟨F, hF1, hF2, hF3⟩ := finiteProductMean_gluing (W0 T Tw n gc) hprob hq (fin_places (hPl k)) Cs hCs i l hl
    (fun f hf => ⟨_, hsup' i l hl f hf⟩) φ dg hφc hφb hon hfd horth (Uset (th R) m m') (dz (W0 T Tw n gc) π ρ)
    (Reg (th R) 0) (fun σ z => Reg (th R) σ z) c (max O 0) (max K₁ 0) (le_max_right _ _) (le_max_right _ _)
    (fun z v hv p hp => dz_eq_zero_of_mem_S (W0 T Tw n gc) π ρ v hv z p hp) hcd (fun z hz v hv => hag v z hz hv) (fun σ z hσ hz v s => hbd v σ z hσ hz s) f hf
  exact ⟨F, hF1, hF2, fun σ z hσ _ hz => hF3 σ z hσ hz⟩
end ArtinGaloisProofs.FinitePlacesProduct
