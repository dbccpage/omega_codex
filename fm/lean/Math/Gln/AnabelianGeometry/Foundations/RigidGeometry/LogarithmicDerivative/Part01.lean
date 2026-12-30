import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.InverseFamily
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem LtL_O2_A_key (h1 : L1) (h3 : L3) (T : Tm E S S') (W : DoubleSeries S S') (α αi : W.K) (hααi : α * αi = 1)
    (hspan : Submodule.span W.C.A {α, α * T.g W 0} = Submodule.span W.C.A {1, T.g W 1, T.g W 2, T.g W 1 * T.g W 2})
    (m0 n0 m1 n1 m2 n2 : Fin 2 → W.K) (e00 : m0 0 = 1) (e01 : m0 1 = T.g W 0) (e10 : m1 0 = 1) (e11 : m1 1 = T.g W 1)
    (e20 : m2 0 = 1) (e21 : m2 1 = T.g W 2) (s0 : ∑ k, n0 k * m0 k = 1) (s1 : ∑ k, n1 k * m1 k = 1) (s2 : ∑ k, n2 k * m2 k = 1)
    (A0 : ∀ j k, n0 j * m0 k ∈ W.C.A) (A1 : ∀ j k, n1 j * m1 k ∈ W.C.A) (A2 : ∀ j k, n2 j * m2 k ∈ W.C.A) :
    (αi * CoeffDerivation₃ h1 S W α + ∑ k, n0 k * CoeffDerivation₃ h1 S W (m0 k)) -
      (∑ k, n1 k * CoeffDerivation₃ h1 S W (m1 k) + ∑ k, n2 k * CoeffDerivation₃ h1 S W (m2 k)) ∈ W.C.A := by
  set δ := CoeffDerivation₃ h1 S W with hδ
  have hmul := coeffDerivation_mul₃ h1 W
  have hgen : ∀ p : Fin 2 × Fin 2, m1 p.1 * m2 p.2 ∈ Submodule.span W.C.A ({1, T.g W 1, T.g W 2, T.g W 1 * T.g W 2} : Set W.K) := by
    intro p
    apply Submodule.subset_span
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [e10, e11, e20, e21]
  have hc := fun l => exists_coeffs_of_mem_span_four W.C.A _ _ _ _ (α * m0 l) (by
    rw [← hspan]; apply Submodule.subset_span
    fin_cases l <;> simp [e00, e01])
  choose c hcA hceq using hc
  set a : Fin 2 → Fin 2 × Fin 2 → W.K := fun l p => ![![c l 0, c l 2], ![c l 1, c l 3]] p.1 p.2 with ha
  have key := sum_mul_derivation_sub_mem W.C.A δ hmul (coeffDerivation_mem_A h1 h3 W) (fun p : Fin 2 × Fin 2 => m1 p.1 * m2 p.2)
    (fun p => n1 p.1 * n2 p.2) (fun l => α * m0 l) (fun l => n0 l * αi) a
    (fun l p => by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [ha, hcA])
    (fun l => by rw [hceq l, Fintype.sum_prod_type]; simp [ha, Fin.sum_univ_two, e10, e11, e20, e21]; ring)
    (by rw [Fintype.sum_prod_type]
        calc ∑ x, ∑ y, n1 x * n2 y * (m1 x * m2 y) = (∑ x, n1 x * m1 x) * ∑ y, n2 y * m2 y := by
              rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = 1 := by rw [s1, s2, one_mul])
    (by calc ∑ l, n0 l * αi * (α * m0 l) = ∑ l, n0 l * m0 l := Finset.sum_congr rfl fun l _ => by linear_combination (n0 l * m0 l) * hααi
          _ = 1 := s0)
    (fun q p => by
      rw [show n1 q.1 * n2 q.2 * (m1 p.1 * m2 p.2) = (n1 q.1 * m1 p.1) * (n2 q.2 * m2 p.2) by ring]
      exact W.C.A.mul_mem (A1 _ _) (A2 _ _))
    (fun l p => by
      have hp := hgen p
      rw [← hspan] at hp
      obtain ⟨d1, hd1, d2, hd2, hd⟩ := exists_coeffs_of_mem_span_pair W.C.A _ _ _ hp
      rw [hd, show n0 l * αi * (d1 * α + d2 * (α * T.g W 0)) = (α * αi) * (d1 * (n0 l * m0 0) + d2 * (n0 l * m0 1)) by rw [e00, e01]; ring,
        hααi, one_mul]
      exact W.C.A.add_mem (W.C.A.mul_mem hd1 (A0 _ _)) (W.C.A.mul_mem hd2 (A0 _ _)))
  rw [sum_mul_derivation_scale δ hmul m0 n0 s0 α αi hααi] at key
  rw [sum_mul_derivation_prod δ hmul m1 n1 m2 n2 s1 s2] at key
  exact key

theorem logDerivativeFirstClause_holds : LogDerivativeFirstClause := by
  intro h1 h3 n3 r1 l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W α w η hA hη γ
  have hmul := coeffDerivation_mul₃ h1 W
  have hL3 := h3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C
  have hcB : ∀ s, S.C.c s ∈ S.C.B := fun s => ((hL3.2.1) s 1).2.1
  have hcA : ∀ s, S.C.c s ∈ S.C.A := fun s => ((hL3.2.1) s 1).1
  have hu0 := isUnit_psi_x_sub_point T W 0 S.C.A (isClosed_A_of_ck S.C) hcA T.sh.2.1 (fun j hj => by simpa using (T.on 0).2.2.2.2 j hj)
  have hu1 := isUnit_psi_x_sub_point T W 1 S.C.B S.C.um.2.2.2 hcB T.sh.2.2.2.1 (fun j hj => by simpa using (T.on 1).2.2.2.2 j hj)
  obtain ⟨s2, hs2⟩ := T.sh.2.2.2.2.2.2.1
  obtain ⟨t2, ht2⟩ := T.sh.2.2.2.2.2.2.2
  have hu2 := isUnit_psi_x_sub_point T W 2 S.C.B S.C.um.2.2.2 hcB (by rw [← hs2]; exact hcB _) (fun j hj => by simpa using (T.on 2).2.2.2.2 j hj)
  obtain ⟨z0, -, hz0, -⟩ := (T.on 0).2.2.2.1
  obtain ⟨z1, -, hz1, -⟩ := (T.on 1).2.2.2.1
  obtain ⟨z2, -, hz2, -⟩ := (T.on 2).2.2.2.1
  obtain ⟨m0, n0, e00, e01, s0, A0, d0⟩ := chord_module_inverse_family_derivation h1 h3 T W 0 z0 hz0 hu0
  obtain ⟨m1, n1, e10, e11, s1, A1, d1⟩ := chord_module_inverse_family_derivation h1 h3 T W 1 z1 hz1 hu1
  obtain ⟨m2, n2, e20, e21, s2', A2, d2⟩ := chord_module_inverse_family_derivation h1 h3 T W 2 z2 hz2 hu2
  obtain ⟨hw, -, ⟨β, hβB, ⟨βi, hβiB, hββ, -⟩, -, hαeq⟩, hspan⟩ := hA
  have : CompleteSpace W.K := W.C.um.2.1
  have hU1 : U1 w := hw.trans_lt P.ul.2.2.2.1
  have hw1 : ‖1 - w‖ < 1 := by rw [norm_sub_rev]; exact hU1
  obtain ⟨wi, hwwi⟩ : ∃ wi, w * wi = 1 := ⟨_, by have := mul_neg_geom_series (1 - w) hw1; rwa [sub_sub_cancel] at this⟩
  have h11 : ‖(1 : S.K)‖ ≤ 1 := W.C.ul.2.2
  have hmoeq : W.C.of (fun j => Pi.single (T.e j : ℤ) 1) = ScaledDiscMonomial W.C.toLr (fun j => -(T.e j : ℤ)) (fun _ => 1) := by
    unfold ScaledDiscMonomial; congr 1; funext j n; simp [Pi.single_apply]
  have hmomo := scaledDiscMonomial_mul_inv W.C.toLr (fun j => -(T.e j : ℤ)) (fun _ => (1 : S.K)) (fun _ => 1) (fun _ => h11) (fun _ => h11) (fun _ => one_mul 1)
  have hδmo : CoeffDerivation₃ h1 S W (ScaledDiscMonomial W.C.toLr (fun j => -(T.e j : ℤ)) (fun _ => 1)) = 0 := by
    apply boundedLaurentRing_ext W.C.toLr
    funext j n
    rw [coeff_coeffDerivation₃, coeff_scaledDiscMonomial W.C.toLr _ _ (fun _ => h11), map_zero, Pi.zero_apply, Pi.zero_apply]
    beta_reduce
    split_ifs
    · rw [show (1 : S.K) = S.C.c 1 from (map_one _).symm, laurent_deriv_const]
    · exact (CoverDerivAddHom h1 S).map_zero
  set mo := ScaledDiscMonomial W.C.toLr (fun j => -(T.e j : ℤ)) (fun _ => (1 : S.K)) with hmo
  set moi := ScaledDiscMonomial W.C.toLr (fun j => - -(T.e j : ℤ)) (fun _ => (1 : S.K)) with hmoi
  have hααi : α * (moi * βi * wi) = 1 := by
    rw [hαeq, hmoeq]; linear_combination (β * βi * (w * wi)) * hmomo + (w * wi) * hββ + hwwi
  have hdα : moi * βi * wi * CoeffDerivation₃ h1 S W α = βi * CoeffDerivation₃ h1 S W β + wi * CoeffDerivation₃ h1 S W w := by
    rw [hαeq, hmoeq, hmul, hmul, hδmo]
    linear_combination (β * βi * wi * CoeffDerivation₃ h1 S W w + w * wi * βi * CoeffDerivation₃ h1 S W β) * hmomo +
      (wi * CoeffDerivation₃ h1 S W w) * hββ + (βi * CoeffDerivation₃ h1 S W β) * hwwi
  have key := LtL_O2_A_key h1 h3 T W α (moi * βi * wi) hααi hspan m0 n0 m1 n1 m2 n2 e00 e01 e10 e11 e20 e21 s0 s1 s2' A0 A1 A2
  rw [d0, d1, d2, hdα, ← hs2, ← ht2] at key
  simp only [laurent_deriv_const, mul_zero, map_zero, zero_mul, add_zero] at key
  have hh := doubleSeries_h_eq_zero_of_mem_A W _ key
  simp only [map_add, map_sub, doubleSeries_h_const_mul h3 W, doubleSeries_h_eq_zero_of_mem_A W _ (const_mem_doubleSeries_A h3 W _),
    doubleSeries_h_eq_zero_of_mem_B W _ (W.C.B.mul_mem hβiB (coeffDerivation_mem_B h1 W β hβB)), ← coeffDerivation_log h1 h3 n3 W w wi hU1 hwwi,
    ← (coeffDerivation_a_and_h h1 h3 W (lo l w)).2, zero_add] at hh
  have hpo := congrArg (fun x => W.C.co x γ.1 (-((γ.2 : ℤ) + 1))) hh
  simp only [map_add, map_sub, map_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, coeff_const_mul_logDeriv, coeff_coeffDerivation₃] at hpo
  obtain ⟨hinv0, -⟩ := inverse_two_mul_eq_and_mem S.C.c ⊤ (fun _ => Subring.mem_top _) _ z0 (Subring.mem_top _) hz0
  obtain ⟨hinv1, -⟩ := inverse_two_mul_eq_and_mem S.C.c ⊤ (fun _ => Subring.mem_top _) _ z1 (Subring.mem_top _) hz1
  rw [hη 0 γ, hη 1 γ]
  have c0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have c1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  rw [c0, c1, hinv0, hinv1]
  unfold DoubleSeries.la
  simp only [po]
  linear_combination -hpo
end
end PadicSections.G.LocalCurveModels
