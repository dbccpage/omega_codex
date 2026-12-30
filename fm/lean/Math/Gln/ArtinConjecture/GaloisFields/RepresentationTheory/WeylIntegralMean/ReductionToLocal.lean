import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.EulerProductMean.Factorization
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeanBound.Assembly
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeanBound.DataAsRoots
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.LocalMeanOne
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGaloisProofs.LocalTraceVariables

theorem multiset_sum_map_finsetSum {m : ℕ} (f : ℂ → ℂ) (M : Fin m → Multiset ℂ) :
    ((∑ j, M j).map f).sum = ∑ j, ((M j).map f).sum := by
  have h := map_sum ((Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom f)) M Finset.univ
  simpa only [AddMonoidHom.coe_comp, Function.comp_apply, Multiset.coe_sumAddMonoidHom,
    Multiset.coe_mapAddMonoidHom] using h

theorem localCoeff_of_empty_left (q : ℕ) {sp : Prop} {m' : ℕ} (A : Fin 0 → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ)
    (z : (Fin 0 → ℂ) × (Fin m' → ℂ)) :
    PLc q A B z = cR (fun s => ∑ j, (B j s).map fun β => β * (q : ℂ) ^ (-z.2 j)) := by
  funext s k
  unfold PLc cR
  rw [multiset_sum_map_finsetSum]
  simp [Multiset.map_map]

theorem sh_ball (x u : ℂ) (N : ℕ) (hN : 1 ≤ N) (K θ ϑ : ℝ) (hx : ‖x‖ ≤ K * (N : ℝ) ^ (-θ)) (hu : -θ / 8 < u.re)
    (hθ : 0 ≤ θ) (hϑ : ϑ ≤ θ) : ‖x * (N : ℂ) ^ (-u)‖ ≤ max K 0 * (N : ℝ) ^ (-ϑ / 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [norm_mul, norm_natCast_cpow_of_pos (by omega) (-u), neg_re]
  have hx' : ‖x‖ ≤ max K 0 * (N : ℝ) ^ (-θ) :=
    hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc ‖x‖ * (N : ℝ) ^ (-u.re) ≤ max K 0 * (N : ℝ) ^ (-θ) * (N : ℝ) ^ (θ / 8) :=
        mul_le_mul hx' (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
          (by positivity)
    _ = max K 0 * (N : ℝ) ^ (-θ + θ / 8) := by rw [mul_assoc, ← Real.rpow_add hN0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
          (le_max_right _ _)

theorem theta_le₂ (R : ℕ) : (⟨R, 0, 0⟩ : Consts).ϑ ≤ th R := by
  unfold Consts.ϑ Consts.R th
  simp only
  apply one_div_le_one_div_of_le (by positivity)
  have : (R : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : R ≤ 2 * R + 1)
  have h0 : (0 : ℝ) ≤ R := by positivity
  nlinarith

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity

set_option maxHeartbeats 800000 in
theorem meanOne_of (hL : LocOne) : ArtinGalois.BaseChangeLemmaOfInputs.EMeanOne := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.EMeanOne ArtinGalois.BaseChangeLemmaOfInputs.MeanOne
  intro hSU hSp hB hPl hA k _ _ k' L K _ _ hS T gc hbase R
  obtain ⟨N₀, hF⟩ := ArtinGalois.AutomorphicHeckeAnalysis.L6.xFact_holds hSU hSp hPl hA k k' L K hS T gc hbase ⟨R, 0, 0⟩
  obtain ⟨N₁, hN₁⟩ := hA k k' L K hS T ⟨0, 0, 0⟩
  obtain ⟨K₁, hK⟩ := (hB k k' L K hS T gc hbase).1 R
  have hroots := local_data_as_roots hB hPl k k' L K hS T gc hbase
  refine ⟨N₀ + N₁ + R, fun n hn Tw hTw i m π z hπ hz => ?_⟩
  obtain ⟨hp1, hp2, -⟩ := hN₁ Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hbase hTw (by rw [hTw]; omega)
  have hprob : ∀ v, IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := hp1
  have hinv : ∀ v, ((W0 T Tw n gc).hμ v).IsMulLeftInvariant := hp2
  have hq : ∀ v, 2 ≤ (base T).q v := fun v => (hPl k).1 v
  have hπR : ∀ a, (base T).rank (π a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hπ
  have hnm : ∀ p : (base T).P, 1 ≤ nm p := fun p =>
    Nat.one_le_pow _ _ (by have := hq (pl p); omega)
  have hball : ∀ p, ‖(∑ a, sh ((W0 T Tw n gc).dat (π a)) (z a)) p‖ ≤
      ((m : ℝ) * max K₁ 0) * (nm p : ℝ) ^ (-(⟨R, 0, 0⟩ : Consts).ϑ / 2) := by
    intro p
    rw [Finset.sum_apply]
    calc _ ≤ ∑ a, ‖sh ((W0 T Tw n gc).dat (π a)) (z a) p‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin m, max K₁ 0 * (nm p : ℝ) ^ (-(⟨R, 0, 0⟩ : Consts).ϑ / 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          simp only [sh, TowerWithFamilies.dat, off]
          split_ifs with hS'
          · rw [zero_mul, norm_zero]; positivity
          · exact sh_ball _ _ _ (hnm p) K₁ (th R) _ (hK (π a) p (hπR a)) (hz a) (th_pos R).le (theta_le₂ R)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have h1 : (1 : (W0 T Tw n gc).K → ℂ) ∈ (W0 T Tw n gc).LenK i 1 := by
    refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
    funext g
    simp [mono]
  obtain ⟨-, heq⟩ := hF Tw n hTw (by rw [hTw]; omega) _ i 1 le_rfl 1 h1 _ hball
  rw [heq]
  have hFp : TruncatedProductMean (W0 T Tw n gc) i 1 1 (∑ a, sh ((W0 T Tw n gc).dat (π a)) (z a)) = 1 := by
    have hc : ∀ v : (base T).V, ¬ (((base T).q v : ℕ) : ℝ) ≤ 1 := fun v => by
      have : (2 : ℝ) ≤ ((base T).q v : ℝ) := by exact_mod_cast hq v
      linarith
    have := hprob
    unfold TruncatedProductMean
    simp only [hc, finprod_false, finprod_one, Pi.one_apply, mul_one]
    rw [integral_const]
    simp [TowerWithFamilies.μK]
  have ha : (∑ a, sh ((W0 T Tw n gc).dat (π a)) (z a)) =
      dz (W0 T Tw n gc) (Fin.elim0 : Fin 0 → (base T).Form) π (Fin.elim0, z) := by
    unfold dz; simp
  have hHl : ∀ v, LocalFactorMean (W0 T Tw n gc) i v (∑ a, sh ((W0 T Tw n gc).dat (π a)) (z a)) = 1 := by
    intro v
    rw [ha]
    by_cases hvS : v ∈ (W0 T Tw n gc).S
    · exact localMean_eq_one (W0 T Tw n gc) hprob i v _
        (fun p hp => dz_eq_zero_of_mem_S (W0 T Tw n gc) (Fin.elim0 : Fin 0 → (base T).Form) π v hvS (Fin.elim0, z) p hp)
    · choose rB hB1 hB2 hB3 using fun j => hroots R (π j) (hπR j) v
      let rA : Fin 0 → PlaceSide ((base T).split v) → Multiset ℂ := Fin.elim0
      have cA : ∀ s, ∑ a, (rA a s).card ≤ R := fun s => by simp
      have cB : ∀ s, ∑ j, (rB j s).card ≤ 2 * R := fun s =>
        le_trans (Finset.sum_le_sum fun j _ => hB1 j s) (le_trans hπ (by omega))
      have hB2' : ∀ j s, ∀ β ∈ rB j s, ‖β‖ ≤ ((base T).q v : ℝ) ^ (-th (2 * R)) := fun j s β hβ =>
        (hB2 j s β hβ).trans (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by have := hq v; omega : 1 ≤ (base T).q v)) (by linarith [th_anti R]))
      have hReg : Reg (th R) 0 ((Fin.elim0, z) : (Fin 0 → ℂ) × (Fin m → ℂ)) :=
        ⟨fun a => Fin.elim0 a, fun j => by simp only [neg_zero, zero_sub]; linarith [hz j]⟩
      have hac : ∀ s k, dz (W0 T Tw n gc) (Fin.elim0 : Fin 0 → (base T).Form) π (Fin.elim0, z) (mkP v s k) =
          PLc ((base T).q v) rA rB (Fin.elim0, z) s k :=
        shiftedData_eq_localCoefficient (W0 T Tw n gc) _ π v hvS rA rB (fun a => Fin.elim0 a)
          (fun j s k => hB3 j (mkP v s k) rfl) _
      have hcs := summable_norm_localCoefficient R _ (hq v) rA rB cA cB (fun a => Fin.elim0 a) hB2' _ hReg
      have hζ : ‖(((W0 T Tw n gc).ζ i v : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
      have hfun : (fun y => LocalExponentialFactor₂ (W0 T Tw n gc) i v
          (dz (W0 T Tw n gc) (Fin.elim0 : Fin 0 → (base T).Form) π (Fin.elim0, z)) (Pi.mulSingle v y)) =
          LocalFactorOnLocalGroup (W0 T Tw n gc).n _ ((W0 T Tw n gc).ζ i v) (PLc ((base T).q v) rA rB (Fin.elim0, z)) :=
        funext (localFactor_mulSingle₂ (W0 T Tw n gc) i v _ _ hac)
      rw [localMean_eq_marginal_integral (W0 T Tw n gc) hprob i v _ (by rw [hfun]; exact continuous_localFactorOnLocalGroup _ _ _ hζ _ hcs), hfun, localCoeff_of_empty_left]
      refine hL hSU hSp n _ _ (hprob v) (hinv v) _ _ (fun s => ?_) (fun s β hβ => ?_)
      · rw [Multiset.card_sum]
        simp only [Multiset.card_map]
        calc _ ≤ ∑ j, (base T).rank (π j) := Finset.sum_le_sum fun j _ => hB1 j s
          _ ≤ n := by omega
      · obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hβ
        obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hj
        have hq1 : (1 : ℝ) < ((base T).q v : ℝ) := by exact_mod_cast (by have := hq v; omega : 1 < (base T).q v)
        have ht := th_pos R
        have hb := term_bound ((base T).q v) (hq v) (th R) (th R / 8) (th R / 2) γ (z j) (hB2 j s γ hγ)
          (by linarith [hz j]) (by linarith) 1
        rw [pow_one, pow_one] at hb
        exact lt_of_le_of_lt hb (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))
  rw [hFp, one_mul]
  rw [tprod_congr (fun v : Big (base T) 1 => hHl v.1)]
  exact tprod_one

end ArtinGaloisProofs.MatchedMeanOne
