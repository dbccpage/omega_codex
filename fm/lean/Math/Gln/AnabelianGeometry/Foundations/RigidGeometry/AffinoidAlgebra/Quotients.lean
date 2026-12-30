import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.PolarBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.FinitePolarPart
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_finite_extension_ge_family {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] (k0 : FinitePadicSubfield l) (f : ι → FinitePadicSubfield l) :
    ∃ kk : FinitePadicSubfield l, k0.1 ≤ kk.1 ∧ ∀ i, (f i).1 ≤ kk.1 := by
  haveI := k0.2
  haveI : ∀ i, FiniteDimensional ℚ_[l] (f i).1 := fun i => (f i).2
  exact ⟨⟨k0.1 ⊔ ⨆ i, (f i).1, inferInstance⟩, le_sup_left,
    fun i => le_sup_of_le_right (le_iSup (fun i => (f i).1) i)⟩

section X
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]
  {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem mk_co_mul (j : Fin (r + 1)) {a c : K} (ha : ∀ i < (0 : ℤ), C.co a j i = 0)
    (hc : ∀ i < (0 : ℤ), C.co c j i = 0) :
    PowerSeries.mk (fun n : ℕ => C.co (a * c) j n) =
      PowerSeries.mk (fun n : ℕ => C.co a j n) * PowerSeries.mk (fun n : ℕ => C.co c j n) := by
  ext m
  rw [PowerSeries.coeff_mk, co_mul_eq_sum_Icc C.toLr ha hc, sum_Icc_eq_coeff_mk_mul_mk]

theorem ex_mul_unit_inv_mem_B_and_co_mem (k' : FinitePadicSubfield l) (x2 : K) (hB : x2 ∈ C.B) (hu : IsUnit x2) (hc : ∀ j n, C.co x2 j n ∈ k'.1) :
    ∃ Pi : F, Pi ≠ 0 ∧ X.ex Pi ∈ C.B ∧ X.ex Pi * ↑hu.unit⁻¹ ∈ C.B ∧ ∃ kk : FinitePadicSubfield l, k'.1 ≤ kk.1 ∧
      ∀ j n, C.co (X.ex Pi * ↑hu.unit⁻¹) j n ∈ kk.1 := by
  have hneg : ∀ j, ∀ i < (0 : ℤ), C.co x2 j i = 0 := fun j => Q.co_eq_zero_of_neg hB j
  have hW : ∀ j, ∃ (P : Polynomial ℂ_[l]) (u v : PowerSeries ℂ_[l]), P ≠ 0 ∧ (∀ i, P.coeff i ∈ k'.1) ∧
      (∀ n, PowerSeries.coeff n u ∈ k'.1 ∧ ‖PowerSeries.coeff n u‖ ≤ 1) ∧
      (∀ n, PowerSeries.coeff n v ∈ k'.1 ∧ ‖PowerSeries.coeff n v‖ ≤ 1) ∧ u * v = 1 ∧
      PowerSeries.mk (fun n : ℕ => C.co x2 j n) = (P : PowerSeries ℂ_[l]) * u := by
    intro j
    refine weierstrass_preparation_bounded_series k' (fun n : ℕ => C.co x2 j n) (fun n => hc j n)
      ⟨‖x2‖, fun n => (C.nr x2 ‖x2‖ (norm_nonneg _)).1 le_rfl j n⟩ ?_
    intro e
    apply co_ne_zero_of_isUnit C.toLr hu j
    funext i
    rw [Pi.zero_apply]
    by_cases hi : i < 0
    · exact hneg j i hi
    · have := congrFun e i.toNat
      simp only [Pi.zero_apply] at this
      rw [show (i.toNat : ℤ) = i by omega] at this
      exact this
  choose P u v hP0 hPk hu' hv' huv hx2 using hW
  have halg : ∀ c ∈ k'.1, ∃ ω : Ω, b.j ω = c := by
    intro c hc
    haveI : FiniteDimensional ℚ_[l] k'.1 := k'.2
    have h1 : IsAlgebraic ℚ_[l] (⟨c, hc⟩ : k'.1) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic ℚ_[l] c := IntermediateField.isAlgebraic_iff.1 h1
    exact RingHom.mem_range.1 ((b.ok.2.2.2 c).2 h2)
  have hL : ∀ j, ∃ g : F, X.ex g ∈ C.B ∧ (∀ n : ℤ, n < 0 → C.co (X.ex g) j n = 0) ∧
      PowerSeries.mk (fun n : ℕ => C.co (X.ex g) j n) = (P j : PowerSeries ℂ_[l]) :=
    fun j => exists_regular_mk_co_eq_polynomial X (P j) (fun i => halg _ (hPk j i)) j
  choose g hgB hgn hgP using hL
  have hg0 : ∀ j, g j ≠ 0 := by
    intro j e
    apply hP0 j
    have := hgP j
    rw [e, map_zero, map_zero] at this
    rw [← Polynomial.coe_eq_zero_iff, ← this]
    ext n; simp
  set Pi := ∏ j, g j with hPi
  have hPi0 : Pi ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hg0 j
  have hPiB : X.ex Pi ∈ C.B := by rw [hPi, map_prod]; exact C.B.prod_mem fun j _ => hgB j
  have hEx : X.ex Pi * ↑hu.unit⁻¹ * x2 = X.ex Pi := by rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hR : ∀ j, ∃ kR : FinitePadicSubfield l, ∀ n, C.co (X.ex (∏ j' ∈ Finset.univ.erase j, g j')) j n ∈ kR.1 := fun j => by
    obtain ⟨kR, hkR⟩ := (X.xp.2.2 (∏ j' ∈ Finset.univ.erase j, g j')).2.1
    exact ⟨kR, fun n => hkR j n⟩
  choose kR hkR using hR
  obtain ⟨kk, hk1, hk2⟩ := exists_finite_extension_ge_family k' kR
  have hdisc : ∀ j, ∀ n : ℤ, C.co (X.ex Pi * ↑hu.unit⁻¹) j n = if 0 ≤ n then PowerSeries.coeff n.toNat
      (PowerSeries.mk (fun m : ℕ => C.co (X.ex (∏ j' ∈ Finset.univ.erase j, g j')) j m) * v j) else 0 := by
    intro j
    have hRB : X.ex (∏ j' ∈ Finset.univ.erase j, g j') ∈ C.B := by
      rw [map_prod]; exact C.B.prod_mem fun j' _ => hgB j'
    refine co_quotient_eq_coeff_on_disc C.toLr j hu hEx (hneg j) (Q.co_eq_zero_of_neg hPiB j) (P j) _ (u j) (v j)
      ⟨1, fun n => (hv' j n).2⟩ ⟨‖X.ex (∏ j' ∈ Finset.univ.erase j, g j')‖, fun n => ?_⟩ (huv j) (hx2 j) ?_
    · rw [PowerSeries.coeff_mk]
      exact (C.nr _ _ (norm_nonneg _)).1 le_rfl j n
    · rw [hPi, ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j), map_mul,
        mk_co_mul j (hgn j) (Q.co_eq_zero_of_neg hRB j), hgP j]
  refine ⟨Pi, hPi0, hPiB, Q.mem_of_coeff_neg_eq_zero fun j i hi => by rw [hdisc j i, if_neg (by omega)],
    kk, hk1, fun j n => ?_⟩
  rw [hdisc j n]
  split_ifs
  · rw [PowerSeries.coeff_mul]
    refine kk.1.sum_mem fun p _ => kk.1.mul_mem ?_ ?_
    · rw [PowerSeries.coeff_mk]; exact hk2 j (hkR j _)
    · exact hk1 (hv' j _).1
  · exact kk.1.zero_mem
end X

theorem affinoidQuotients_of_divisibility (hDv : AffinoidDivisibility) : AffinoidQuotients := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X k' x hc h0 h0' h1 h2 h3 hu he
  obtain ⟨y, hyA, a0, ha0, hy⟩ := hDv l Ω κ F b M k r D K τ C X k' (x 0) (hc 0) h0 h0'
  obtain ⟨Pi, hPi0, -, hEB, kk, hk1, hkE⟩ := ex_mul_unit_inv_mem_B_and_co_mem X k' (x 2) h2 hu (hc 2)
  obtain ⟨h1', hh1, -, -, N1, -, hN1'⟩ := exists_mul_polar_bound_of_ne_zero l Ω κ F b M k r D K τ C X a0 ha0
  obtain ⟨h2', hh2, -, hA2', N2, hN2, -⟩ :=
    exists_mul_polar_bound_of_ne_zero l Ω κ F b M k r D K τ C X (h1' * Pi) (mul_ne_zero hh1 hPi0)
  have hWA : x 1 * y * X.ex (h2' * h1' * Pi) ∈ C.A :=
    C.A.mul_mem (C.A.mul_mem h1 hyA) (by rw [mul_assoc]; exact hA2')
  have e1 : x 1 * y * x 2 = X.ex a0 * x 3 := by
    rw [mul_right_comm, he, mul_right_comm, hy]
  have e2 : x 1 * y = X.ex a0 * x 3 * ↑hu.unit⁻¹ := by
    rw [← e1, mul_assoc, IsUnit.mul_val_inv, mul_one]
  have hW2 : x 1 * y * X.ex (h2' * h1' * Pi) =
      X.ex (h2' * h1' * a0) * x 3 * (X.ex Pi * ↑hu.unit⁻¹) := by
    rw [e2]; simp only [map_mul]; ring
  have hFa : ∀ j, ∀ n < -(N2 : ℤ) + -(N1 : ℤ), C.co (X.ex (h2' * h1' * a0)) j n = 0 := by
    intro j n hn
    rw [mul_assoc, map_mul]
    exact Q.coeff_mul_eq_zero_of_lt_add C.toLr (hN2 j) (hN1' j) n hn
  have hW3 := fun j => Q.coeff_mul_eq_zero_of_lt_add C.toLr (hFa j) (Q.co_eq_zero_of_neg h3 j)
  have hWn : ∀ j n, n < -((N2 + N1 : ℕ) : ℤ) → C.co (x 1 * y * X.ex (h2' * h1' * Pi)) j n = 0 := by
    intro j n hn
    rw [hW2]
    exact Q.coeff_mul_eq_zero_of_lt_add C.toLr (hW3 j) (Q.co_eq_zero_of_neg hEB j) n (by push_cast at hn; omega)
  obtain ⟨kh, hkh⟩ := (X.xp.2.2 (h2' * h1' * a0)).2.1
  obtain ⟨k2, hk21, hk22⟩ := exists_finite_extension_ge_family kk (fun _ : Unit => kh)
  have hWk : ∀ j n, C.co (x 1 * y * X.ex (h2' * h1' * Pi)) j n ∈ k2.1 := by
    intro j n
    rw [hW2]
    have hin : ∀ i, C.co (X.ex (h2' * h1' * a0) * x 3) j i ∈ k2.1.toSubalgebra.toSubring := fun i =>
      co_mul_mem_subring C.toLr (hFa j) (Q.co_eq_zero_of_neg h3 j) k2.1.toSubalgebra.toSubring
        (fun i' => hk22 () (hkh j i')) (fun i' => hk21 (hk1 (hc 3 j i'))) i
    exact co_mul_mem_subring C.toLr (hW3 j) (Q.co_eq_zero_of_neg hEB j) k2.1.toSubalgebra.toSubring hin
      (fun i => hk21 (hkE j i)) n
  obtain ⟨c, hcW⟩ := exists_ex_eq_of_finite_polar_part X k2 _ hWA hWk (N2 + N1) hWn
  have hd0 : a0 * (h2' * h1' * Pi) ≠ 0 := mul_ne_zero ha0 (mul_ne_zero (mul_ne_zero hh2 hh1) hPi0)
  refine ⟨c * (a0 * (h2' * h1' * Pi))⁻¹, ?_⟩
  have key : x 0 * X.ex c = x 1 * X.ex (a0 * (h2' * h1' * Pi)) := by
    rw [hcW, map_mul X.ex a0, ← hy]; ring
  have hinv : X.ex (a0 * (h2' * h1' * Pi)) * X.ex (a0 * (h2' * h1' * Pi))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hd0, map_one]
  calc x 1 = x 1 * X.ex (a0 * (h2' * h1' * Pi)) * X.ex (a0 * (h2' * h1' * Pi))⁻¹ := by
        rw [mul_assoc, hinv, mul_one]
    _ = x 0 * X.ex c * X.ex (a0 * (h2' * h1' * Pi))⁻¹ := by rw [key]
    _ = X.ex (c * (a0 * (h2' * h1' * Pi))⁻¹) * x 0 := by rw [map_mul]; ring
end PadicSections.G.LocalCurveModels
