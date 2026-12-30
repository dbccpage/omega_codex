import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MeanLocalContinuation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.MeanContinuation.DiagonalUniqueness
import Gln.ArtinConjecture.GaloisFields.TraceFormula.MeanContinuation.SmallTail
import Gln.ArtinConjecture.GaloisFields.TraceFormula.MeanContinuation.ShiftedDataBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_l6h
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity

theorem Uset_open (ϑ : ℝ) (m m' : ℕ) : IsOpen (Uset ϑ m m') := by
  have e : Uset ϑ m m' = ⋃ σ ∈ Set.Ici (0 : ℝ), {z | Reg ϑ σ z} := by
    ext z; simp [Uset]
  rw [e]
  refine isOpen_biUnion fun σ _ => ?_
  have e2 : {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} =
      (⋂ i, {z : (Fin m → ℂ) × (Fin m' → ℂ) | |(z.1 i).re - σ| < ϑ / 8}) ∩
        ⋂ j, {z : (Fin m → ℂ) × (Fin m' → ℂ) | -σ - ϑ / 8 < (z.2 j).re} := by
    ext z; simp [Reg]
  rw [e2]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) (isOpen_iInter_of_finite fun j => ?_)
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt continuous_const (by fun_prop)

theorem expo (R : ℕ) : -th (2 * R) + th R / 8 ≤ -(Consts.ϑ ⟨2 * R + 1, 1, 1⟩) / 2 := by
  unfold th Consts.ϑ Consts.R
  push_cast
  set x : ℝ := (R : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg R
  have h1 : 1 / ((2 * (2 * x + 1) + 1) ^ 2 + 1) ≤ (1 / ((2 * x) ^ 2 + 1)) / 4 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : 1 / (x ^ 2 + 1) ≤ 7 * (1 / ((2 * x) ^ 2 + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

theorem one_mem {B : Base} (W : TowerWithFamilies B) (i : W.Fam) : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
  apply Submodule.subset_span
  refine ⟨0, by simp, by simp [len], ?_⟩
  funext g; simp [mono]
end ArtinGaloisProofs.a12_l6h

open NumberField MeasureTheory Complex Filter Topology
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6

theorem ArtinGalois.AutomorphicHeckeAnalysis.L6.groupMomentMeanOfLocalFactors_holds : ArtinGalois.AutomorphicHeckeAnalysis.L6.GroupMomentMeanOfLocalFactors := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L6.GroupMomentMeanOfLocalFactors ArtinGalois.BaseChangeLemmaOfInputs.GroupMomentMeanOfWeylIntegration ArtinGalois.BaseChangeLemmaOfInputs.GroupMomentMeanReduction
  intro hF hLoc hPr hW1 hW2 hB hP hA hL
  unfold L6H
  intro k _ _ k' L K _ _ hS T gc hk R
  have hAx : (base T).toPlaces.HasBoundedNormMultiplicity := hP k
  obtain ⟨n₁, K₁, HL⟩ := hLoc hW1 hW2 hB hP hA k k' L K hS T gc hk R
  let c : Consts := ⟨2 * R + 1, 1, 1⟩
  obtain ⟨N₀, HF⟩ := hF hW1 hW2 hP hA k k' L K hS T gc hk c
  obtain ⟨N₁, HA⟩ := hA k k' L K hS T c
  obtain ⟨K₂, HB⟩ := (hB k k' L K hS T gc hk).1 (2 * R)
  have hst := (hB k k' L K hS T gc hk).2
  obtain ⟨σ₁, hσ₁, HT⟩ := ArtinGaloisProofs.a12_l6h.small_tail (base T).toPlaces hAx K₁
  refine ⟨max n₁ (max N₀ N₁), σ₁, fun n hn Tw hN i m π σ t hR hσ => ?_⟩
  have hn₁ : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hN₀ : N₀ ≤ Tw.N := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn); omega
  have hN₁ : N₁ ≤ Tw.N := by
    have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn); omega
  have hprob : ∀ v, IsProbabilityMeasure ((W0 T Tw n gc).hμ v) :=
    (HA Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hk hN hN₁).1
  have hμK : IsProbabilityMeasure (W0 T Tw n gc).μK := by
    unfold TowerWithFamilies.μK; infer_instance
  have hq2 : ∀ v, (2 : ℝ) ≤ (((base T).q v : ℕ) : ℝ) := fun v => by exact_mod_cast hAx.1 v
  have hq : ∀ p : (base T).P, 1 ≤ (nm p : ℝ) := by
    intro p
    have : 1 ≤ nm p := Nat.one_le_pow _ _ (by have := hAx.1 (pl p); omega)
    exact_mod_cast this
  let ρ : Fin m → (base T).Form := fun a => (base T).star (π a)
  have hrk : ∀ a, (base T).rank (π a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hR
  have hρrk : ∀ a, (base T).rank (ρ a) = (base T).rank (π a) := fun a => (hst (π a)).2.1
  have hρR : ∑ a, (base T).rank (ρ a) ≤ 2 * R := by
    simp only [hρrk]; omega
  obtain ⟨h, hh1, hhb⟩ := HL n hn₁ Tw hN i m m π ρ hR hρR
  have hbdU : ∀ v, ∀ z ∈ Uset (th R) m m, ‖h v z - 1‖ ≤ |K₁| * (((base T).q v : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    intro v z hz
    obtain ⟨σ', hσ', hreg⟩ := hz
    refine (hhb v σ' z hσ' hreg).trans ?_
    have hqv : 0 < (((base T).q v : ℕ) : ℝ) := by linarith [hq2 v]
    have e1 : (((base T).q v : ℕ) : ℝ) ^ (-2 - σ') ≤ (((base T).q v : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hq2 v]) (by linarith)
    calc K₁ * (((base T).q v : ℕ) : ℝ) ^ (-2 - σ') ≤ |K₁| * (((base T).q v : ℕ) : ℝ) ^ (-2 - σ') :=
          mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
      _ ≤ |K₁| * (((base T).q v : ℕ) : ℝ) ^ (-(2 : ℝ)) := by gcongr
  have hsumU : Summable fun v : (base T).V => |K₁| * (((base T).q v : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
    (ArtinGaloisProofs.a12_l6h.summable_q (base T).toPlaces hAx 2 (by norm_num)).mul_left _
  obtain ⟨hPd, -⟩ := hPr ((Fin m → ℂ) × (Fin m → ℂ)) (base T).V (Uset (th R) m m) h _
    (ArtinGaloisProofs.a12_l6h.Uset_open _ m m) hsumU (fun v => (hh1 v).1) hbdU
  have hfp : ∀ a, TruncatedProductMean (W0 T Tw n gc) i 1 1 a = 1 := by
    intro a
    unfold TruncatedProductMean
    have hv1 : ∀ g, (1 : (W0 T Tw n gc).K → ℂ) g *
        ∏ᶠ (v : (base T).V) (_ : (((base T).q v : ℕ) : ℝ) ≤ 1), LocalExponentialFactor₂ (W0 T Tw n gc) i v a g = 1 := by
      intro g
      have : ∀ v : (base T).V, (∏ᶠ (_ : (((base T).q v : ℕ) : ℝ) ≤ 1), LocalExponentialFactor₂ (W0 T Tw n gc) i v a g) = 1 := by
        intro v
        rw [finprod_eq_if, if_neg]
        have := hq2 v; linarith
      rw [finprod_congr this, finprod_one]; simp
    simp_rw [hv1]
    simp
  have norms_le_uniformBound : ∀ v : (base T).V, (1 : ℝ) < (((base T).q v : ℕ) : ℝ) := fun v => by linarith [hq2 v]
  have hPmean : IsMean (W0 T Tw n gc) (th R) i 1 π ρ (fun z => ∏' v, h v z) := by
    refine ⟨hPd, fun z hz => ?_⟩
    have hball : ∀ p, ‖dz (W0 T Tw n gc) π ρ z p‖ ≤ ((m + m : ℕ) * |K₂|) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
      intro p
      have hπb : ∀ a p, ‖(base T).dat (π a) p‖ ≤ |K₂| * (nm p : ℝ) ^ (-th (2 * R)) := fun a p =>
        (HB (π a) p (by have := hrk a; omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have hρb : ∀ a p, ‖(base T).dat (ρ a) p‖ ≤ |K₂| * (nm p : ℝ) ^ (-th (2 * R)) := fun a p =>
        (HB (ρ a) p (by rw [hρrk a]; have := hrk a; omega)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have h1 : ∀ a, -(z.1 a).re ≤ th R / 8 := fun a => by
        have := hz.1 a; rw [sub_zero, abs_lt] at this; linarith
      have h2 : ∀ j, -(z.2 j).re ≤ th R / 8 := fun j => by
        have := hz.2 j; linarith
      have hb := ArtinGaloisProofs.a12_l6h.norm_shiftedData_le (W0 T Tw n gc) π ρ |K₂| (th (2 * R)) (th R / 8) hq hπb hρb z h1 h2 p
      unfold dz
      refine hb.trans ?_
      gcongr
      · exact hq p
      · exact ArtinGaloisProofs.a12_l6h.expo R
    obtain ⟨-, hfact⟩ := HF Tw n hN hN₀ ((m + m : ℕ) * |K₂|) i 1 le_rfl 1 (ArtinGaloisProofs.a12_l6h.one_mem _ i)
      (dz (W0 T Tw n gc) π ρ z) hball
    show (∏' v, h v z) = (W0 T Tw n gc).placewiseMean i 1 (dz (W0 T Tw n gc) π ρ z)
    rw [hfact, hfp, one_mul]
    have e := (Equiv.subtypeUnivEquiv norms_le_uniformBound).tprod_eq (fun v => LocalFactorMean (W0 T Tw n gc) i v (dz (W0 T Tw n gc) π ρ z))
    exact (tprod_congr fun v => (hh1 v).2 z hz).trans e.symm
  have hex : ∃ G, IsMean (W0 T Tw n gc) (th R) i 1 π (fun a => (base T).star (π a)) G :=
    ⟨fun z => ∏' v, h v z, hPmean⟩
  have hσ0 : 0 ≤ σ := le_trans hσ₁.le hσ
  unfold ContinuedMean
  rw [dif_pos hex]
  rw [ArtinGaloisProofs.a12_l6h.uniq (th R) (ArtinGaloisProofs.a12_l6h.th_pos R) _ _ hex.choose_spec.1 hPmean.1
    (fun z hz => (hex.choose_spec.2 z hz).trans (hPmean.2 z hz).symm) σ hσ0 t]
  obtain ⟨hsum, hsmall⟩ := HT σ hσ
  have hreg : Reg (th R) σ (line σ t, -line σ t) := by
    have := ArtinGaloisProofs.a12_l6h.th_pos R
    refine ⟨fun a => ?_, fun j => ?_⟩
    · simp [line]; positivity
    · simp [line]; linarith
  refine (ArtinGaloisProofs.a12_l6h.tprod_sub_one_le _ _ (fun v => by positivity) hsum (fun v => ?_)).trans hsmall
  exact (hhb v σ _ hσ0 hreg).trans (mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity))
