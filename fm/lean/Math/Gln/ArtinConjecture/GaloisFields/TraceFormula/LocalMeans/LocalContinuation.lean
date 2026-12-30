import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.DatumInBall
import Gln.ArtinConjecture.GaloisFields.NumberFields.Places.NormCount
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.FinitePlacesProduct ArtinGaloisProofs.LocalTraceVariables ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
open scoped ComplexConjugate

theorem strip_one {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (v : B.V) (a : B.P → ℂ) (f : grp W.n (B.split v) → ℂ)
    (hf : f = 1) : ∫ g, f (g v) * LocalExponentialFactor₂ W i v a g ∂W.μK = LocalFactorMean W i v a := by
  subst hf; simp [LocalFactorMean]

theorem locCont9_of (hSU : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (hSp : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) (hB : SatakeBoundAndDual) (hA3 : ArtinGalois.PW.CompactGroupMomentBounds) (hL6 : L6)
    (hPF : ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanFactorsOverPlaces) (hPL : ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanContinuationBound) (hPC : ArtinGalois.AutomorphicHeckeAnalysis.Lf.LocalMeanWithTestPolynomial) : LocCont9 := by
  intro k _ _ k' L K _ _ hS T gc hk g R
  have hAx := ArtinGalois.PW.placeNormCount_holds k
  have hq : ∀ v, 2 ≤ (base T).q v := fun v => hAx.1 v
  obtain ⟨n1, K1, hPL'⟩ := hPL hSU hSp hB ArtinGalois.PW.placeNormCount_holds hA3 k k' L K hS T gc hk R
  obtain ⟨n2, hL6'⟩ := hL6 k k' L K hS T gc hk R
  obtain ⟨n3, hPC'⟩ := hPC hSU hSp R
  obtain ⟨N4, hyp248⟩ := hPF hSU hSp ArtinGalois.PW.placeNormCount_holds hA3 k k' L K hS T gc hk ⟨R, 0, 0⟩
  obtain ⟨N5, hA3'⟩ := hA3 k k' L K hS T ⟨0, 0, 0⟩
  obtain ⟨KB, hKB⟩ := (hB k k' L K hS T gc hk).1 R
  have hstar := (hB k k' L K hS T gc hk).2
  have hroots := local_data_as_roots hB ArtinGalois.PW.placeNormCount_holds k k' L K hS T gc hk
  refine ⟨max (max n1 n2) (max n3 (max N4 (max N5 1))), fun n hn O => ⟨0, fun M0 hM0 => ⟨0,
    fun κ hκ Tw hTw S M hSX hM hM' r hr => ?_⟩⟩⟩
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : N4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn5 : N5 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn6 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  obtain ⟨hprob, hinv, -, -, -⟩ := hA3' Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hk hTw (by rw [hTw]; omega)
  have hr' := Finset.mem_Icc.mp hr
  intro i μ hμ f hmono hone c
  have hth := th_pos R
  have hsumπ : ∑ a, (base T).rank (c.2.1 a) ≤ R := by rw [c.2.2]; exact hr'.2
  have hrankπ : ∀ a, (base T).rank (c.2.1 a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (c.2.1 a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)) hsumπ
  have hrankρ : ∀ a, (base T).rank ((base T).star (c.2.1 a)) ≤ R := fun a => by
    rw [show (base T).rank ((base T).star (c.2.1 a)) = (base T).rank (c.2.1 a) from (hstar (c.2.1 a)).2.1]
    exact hrankπ a
  have hsumρ : ∑ a, (base T).rank ((base T).star (c.2.1 a)) ≤ 2 * R := by
    have e : ∀ a, (base T).rank ((base T).star (c.2.1 a)) = (base T).rank (c.2.1 a) := fun a => (hstar (c.2.1 a)).2.1
    simp_rw [e]; omega
  set l : ℝ := max 1 (len μ : ℝ) with hl
  have hl1 : (1 : ℝ) ≤ l := le_max_left _ _
  have hmon : mon T Tw n gc i μ ∈ (W0 T Tw n gc).LenK i l :=
    Submodule.subset_span ⟨μ, hμ, le_max_right _ _, rfl⟩
  obtain ⟨O2, hL6n⟩ := hL6' n hn2
  obtain ⟨K6, hK6⟩ := hL6n Tw hTw 0
  obtain ⟨G6, hG6, -⟩ := hK6 i l hl1 _ hmon c.1 c.1 c.2.1 (fun a => (base T).star (c.2.1 a)) hsumπ hsumρ
  refine ⟨⟨G6, hG6⟩, ?_⟩
  obtain ⟨hP, hPd, hPb⟩ := hPL' n hn1 Tw hTw i c.1 c.1 c.2.1 (fun a => (base T).star (c.2.1 a)) hsumπ hsumρ
  obtain ⟨O3, K3, hloc⟩ := hPC' n hn3
  have hloc' : ∀ (sp : Prop) (μ' : Measure (grp (W0 T Tw n gc).n sp)), IsProbabilityMeasure μ' → μ'.IsMulLeftInvariant →
      ∀ ζ : Circle, ∃ (φ : ℕ → grp (W0 T Tw n gc).n sp → ℂ) (dg : ℕ → ℕ),
        (∀ j, Continuous (φ j)) ∧ (∀ j, ∃ C : ℝ, ∀ g, ‖φ j g‖ ≤ C) ∧
        (∀ j k, ∫ g, φ j g * conj (φ k g) ∂μ' = if j = k then 1 else 0) ∧
        (∀ e, {j | dg j ≤ e}.Finite) ∧
        (∀ e, ∀ h ∈ LocPoly (W0 T Tw n gc).n sp (ζ : ℂ) e, ∀ j, e < dg j → ∫ g, h g * φ j g ∂μ' = 0) ∧
        ∀ q : ℕ, 2 ≤ q → ∀ (m m' : ℕ) (A : Fin m → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ),
        (∀ s, ∑ a, (A a s).card ≤ R) → (∀ s, ∑ j, (B j s).card ≤ 2 * R) →
        (∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-th R)) → (∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-th (2 * R))) →
        ∃ c : ℕ → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ, (∀ j, DifferentiableOn ℂ (c j) (Uset (th R) m m')) ∧
          (∀ z, Reg (th R) 0 z → ∀ e, ∀ h ∈ LocPoly (W0 T Tw n gc).n sp (ζ : ℂ) e,
            ∫ g, h g * LocalFactorOnLocalGroup (W0 T Tw n gc).n sp (ζ : ℂ) (PLc q A B z) g ∂μ' = ∑' j, c j z * ∫ g, h g * φ j g ∂μ') ∧
          True := by
    intro sp μ' h1 h2 ζ
    obtain ⟨φ, dg, a1, a2, a3, a4, a5, a6⟩ := hloc sp μ' h1 h2 ζ
    exact ⟨φ, dg, a1, a2, a3, a4, a5, fun q hq' m m' A B cA cB hA hB' => by
      obtain ⟨cc, d1, d2, -⟩ := a6 q hq' m m' A B cA cB hA hB'
      exact ⟨cc, d1, d2, trivial⟩⟩
  set Ps := μ.support.image pl with hPs
  have hex : ∀ v, v ∈ Ps → ∃ F : (Fin c.1 → ℂ) × (Fin c.1 → ℂ) → ℂ, DifferentiableOn ℂ F (Uset (th R) c.1 c.1) ∧
      ∀ z, Reg (th R) 0 z → F z = ∫ g, f v (g v) * LocalExponentialFactor₂ (W0 T Tw n gc) i v
        (dz (W0 T Tw n gc) c.2.1 (fun a => (base T).star (c.2.1 a)) z) g ∂(W0 T Tw n gc).μK := by
    intro v hv
    have hvS : v ∉ (W0 T Tw n gc).S := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact hμ p hp
    obtain ⟨C, hC⟩ := fact_local (W0 T Tw n gc) hn6 i μ f hmono hone v
    choose rA hA1 hA2 hA3r using fun a => hroots R (c.2.1 a) (hrankπ a) v
    choose rB hB1 hB2 hB3 using fun j => hroots (2 * R) ((base T).star (c.2.1 j)) (le_trans (hrankρ j) (by omega)) v
    have cA : ∀ s, ∑ a, (rA a s).card ≤ R := fun s => le_trans (Finset.sum_le_sum fun a _ => hA1 a s) hsumπ
    have cB : ∀ s, ∑ j, (rB j s).card ≤ 2 * R := fun s => le_trans (Finset.sum_le_sum fun j _ => hB1 j s) hsumρ
    have hfv : f v = C • localMonomial (W0 T Tw n gc).n ((base T).split v) ((W0 T Tw n gc).ζ i v) (nuOf (B := base T) v μ) := by
      funext y; rw [hC y]; rfl
    refine loc_cont (W0 T Tw n gc) R hq hprob hinv hloc' i v hvS c.2.1 (fun a => (base T).star (c.2.1 a)) rA rB cA cB
      hA2 hB2 (fun a s k => hA3r a (mkP v s k) rfl) (fun j s k => hB3 j (mkP v s k) rfl) (f v) (localWeightedDegree (nuOf (B := base T) v μ)) ?_ ?_
    · rw [hfv]; exact Submodule.smul_mem _ C (lmono_mem _ _ _ _)
    · rw [hfv]; exact (lmono_cont _ _ _ _).const_smul C
  choose! Fv hFv using hex
  have hfc : ∀ v, Continuous (f v) := by
    intro v
    obtain ⟨C, hC⟩ := fact_local (W0 T Tw n gc) hn6 i μ f hmono hone v
    have hfv : f v = C • localMonomial (W0 T Tw n gc).n ((base T).split v) ((W0 T Tw n gc).ζ i v) (nuOf (B := base T) v μ) := by
      funext y; rw [hC y]; rfl
    rw [hfv]; exact (lmono_cont _ _ _ _).const_smul C
  have hf1 : ∀ v, v ∉ Ps → f v = 1 := fun v hv => hone v fun p hp hpv => hv (hpv ▸ Finset.mem_image_of_mem pl hp)
  set hv : (places k).V → (Fin c.1 → ℂ) × (Fin c.1 → ℂ) → ℂ := fun v => if v ∈ Ps then Fv v else hP v with hhv
  obtain ⟨Cs, hCs0, hCs⟩ := sum_q2 (B := base T) hAx
  have hsumu : Summable fun v : (places k).V => |K1| * ((base T).q v : ℝ) ^ (-2 : ℝ) :=
    summable_of_sum_le (fun v => by positivity) fun s => by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hCs s) (abs_nonneg _)
  have hstrip : ∀ v z, Reg (th R) 0 z → hv v z = ∫ g, f v (g v) * LocalExponentialFactor₂ (W0 T Tw n gc) i v
      (dz (W0 T Tw n gc) c.2.1 (fun a => (base T).star (c.2.1 a)) z) g ∂(W0 T Tw n gc).μK := by
    intro v z hz
    by_cases hvP : v ∈ Ps
    · simp only [hhv, if_pos hvP]; exact (hFv v hvP).2 z hz
    · show (if v ∈ Ps then Fv v else hP v) z = _
      rw [if_neg hvP, (hPd v).2 z hz]
      exact (strip_one _ _ _ _ _ (hf1 v hvP)).symm
  have hbd : ∀ᶠ v in Filter.cofinite, ∀ z ∈ Uset (th R) c.1 c.1, ‖hv v z - 1‖ ≤ |K1| * ((base T).q v : ℝ) ^ (-2 : ℝ) := by
    have hfinP : ∀ᶠ v in Filter.cofinite, v ∉ Ps := Filter.eventually_cofinite.mpr (by simp)
    filter_upwards [hfinP] with v hvP z hz
    simp only [hhv, if_neg hvP]
    obtain ⟨σ, hσ, hzσ⟩ := hz
    have h1 := hPb v σ z hσ hzσ
    have hq1 : (1 : ℝ) ≤ (base T).q v := by exact_mod_cast (by have := hq v; omega : 1 ≤ (base T).q v)
    have h2 : ((base T).q v : ℝ) ^ (-2 - σ) ≤ ((base T).q v : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have h3 : (0 : ℝ) ≤ ((base T).q v : ℝ) ^ (-2 - σ) := by positivity
    calc ‖hP v z - 1‖ ≤ K1 * ((base T).q v : ℝ) ^ (-2 - σ) := h1
      _ ≤ |K1| * ((base T).q v : ℝ) ^ (-2 - σ) := mul_le_mul_of_nonneg_right (le_abs_self _) h3
      _ ≤ |K1| * ((base T).q v : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  refine ⟨hv, fun v => |K1| * ((base T).q v : ℝ) ^ (-2 : ℝ), hsumu, fun v => ?_, hstrip, hbd, fun z hz => ?_⟩
  · by_cases hvP : v ∈ Ps
    · simp only [hhv, if_pos hvP]; exact (hFv v hvP).1
    · simp only [hhv, if_neg hvP]; exact (hPd v).1
  have hKB' : ∀ (π : (base T).Form) p, (base T).rank π ≤ R → ‖(base T).dat π p‖ ≤ max KB 0 * (nm p : ℝ) ^ (-th R) :=
    fun π p hπ => (hKB π p hπ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hϑc : (⟨R, 0, 0⟩ : Consts).ϑ ≤ th R := by
    unfold Consts.ϑ Consts.R th
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    have h0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  have hball := fun p => norm_dz_le_of_reg_zero (W0 T Tw n gc) hq (max KB 0) (le_max_right _ _) hKB' c.2.1
    (fun a => (base T).star (c.2.1 a)) hrankπ hrankρ _ hϑc z hz p
  obtain ⟨-, hfactEq⟩ := hyp248 Tw n hTw (by rw [hTw]; omega) _ i l hl1 _ hmon _ hball
  have hbor : ∀ w : (base T).V, BorelSpace (grp (W0 T Tw n gc).n ((base T).split w)) := fun w => ⟨rfl⟩
  have hmeasV : ∀ v, Measurable (LocalFactorOnLocalGroup (W0 T Tw n gc).n ((base T).split v) ((W0 T Tw n gc).ζ i v)
      (fun s k => dz (W0 T Tw n gc) c.2.1 (fun a => (base T).star (c.2.1 a)) z (mkP v s k))) := by
    intro v
    have hζ : ‖((W0 T Tw n gc).ζ i v : ℂ)‖ = 1 := Circle.norm_coe _
    by_cases hvS : v ∈ (W0 T Tw n gc).S
    · have e : (fun s k => dz (W0 T Tw n gc) c.2.1 (fun a => (base T).star (c.2.1 a)) z (mkP v s k)) =
          fun (_ : PlaceSide ((base T).split v)) (_ : ℕ+) => (0 : ℂ) := by
        funext s k; exact dz_eq_zero_of_mem_S (W0 T Tw n gc) _ _ v hvS z _ rfl
      rw [e]
      exact (continuous_localFactorOnLocalGroup _ _ _ hζ _ (by simp)).measurable
    · choose rA hA1 hA2 hA3r using fun a => hroots R (c.2.1 a) (hrankπ a) v
      choose rB hB1 hB2 hB3 using fun j => hroots (2 * R) ((base T).star (c.2.1 j)) (le_trans (hrankρ j) (by omega)) v
      have cA : ∀ s, ∑ a, (rA a s).card ≤ R := fun s => le_trans (Finset.sum_le_sum fun a _ => hA1 a s) hsumπ
      have cB : ∀ s, ∑ j, (rB j s).card ≤ 2 * R := fun s => le_trans (Finset.sum_le_sum fun j _ => hB1 j s) hsumρ
      have e : (fun s k => dz (W0 T Tw n gc) c.2.1 (fun a => (base T).star (c.2.1 a)) z (mkP v s k)) =
          PLc ((base T).q v) rA rB z := by
        funext s k
        exact shiftedData_eq_localCoefficient (W0 T Tw n gc) _ _ v hvS rA rB (fun a s k => hA3r a (mkP v s k) rfl)
          (fun j s k => hB3 j (mkP v s k) rfl) z s k
      rw [e]
      exact (continuous_localFactorOnLocalGroup _ _ _ hζ _ (summable_norm_localCoefficient R _ (hq v) rA rB cA cB hA2 hB2 z hz)).measurable
  have hsumz : Summable fun v => ‖hv v z - 1‖ :=
    Summable.of_norm_bounded_eventually hsumu (by
      filter_upwards [hbd] with v hv' using by
        rw [norm_norm]; exact hv' z ⟨0, le_rfl, hz⟩)
  exact prod_ident (W0 T Tw n gc) hq hAx hprob i μ f hmono hone hfc l (le_max_right _ _) _ hmeasV
    (fun v => hv v z) (fun v => hstrip v z hz) hsumz hfactEq
end ArtinGaloisProofs.a12_l7n_norm7
