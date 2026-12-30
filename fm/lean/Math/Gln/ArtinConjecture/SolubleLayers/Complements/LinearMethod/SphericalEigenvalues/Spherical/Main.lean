import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Spherical.LocalOperator
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Spherical.HypothesesHold
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.SphericalTraceIntegrality
open ArtinGalois.Fam Filter Topology Module
open DworkFamily.St (Ql)
variable [CanP] {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ₀ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ₀} {w : RamanujanSelberg.Pl D.K}

variable (up : Up) (fake : FamilyThroughAnchorTheorems) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (can : ∃ (W : BasicWeightData D) (C : ArtinGalois.Fam.Cx D c (RamifiedHeckeFunction D c W)), C.Spec2 W ∧ 𝔊 = C.loci) (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w)
include up fake hO hS can hw

theorem exists_isHeckeInterpolated_eigenvalue {σ : Ap 𝓕 → ℕ → LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}
    (loc : ∀ j, ∀ᶠ n in hyperfilter ℕ, ArtinGalois.Aut.Loc w (j.φ n) (σ j n) ∧ ∃ y ≠ 0, ∀ k ∈ RamanujanSelberg.KO w D.N, (σ j n).π k y = y) (t) (l : Ap 𝓕 → ℕ → ℂ)
    (eig : ∀ j, ∀ᶠ n in hyperfilter ℕ, Eig (RamanujanSelberg.KO w D.N) t (σ j n).π (l j n)) : ∃ o : c.O, o ≠ 0 ∧ IsHeckeInterpolated fun j n => o * B.iC.symm (l j n) := by
  obtain ⟨W, C, spec, rfl⟩ := can
  have hC := hyp 𝓕.ok.1 spec
  obtain ⟨R, bd⟩ : ∃ R, ∀ n, C.rk n D.β ≤ R := hC.1.rankBounded.elim fun R h => ⟨_, (h · _)⟩
  choose hh a a0 op using exists_op hw 𝓕.ok.1 spec
  have tl (t) := trace_lim bd up fake hO hS hC (𝓕 := 𝓕) (hh t)
  have mu (j : Ap 𝓕) : ∀ τ, j.χ.m τ = 0 := by
    obtain ⟨-, -, -, ex, uq, -⟩ := hS B D c
    obtain ⟨χ, a, b, m, -⟩ := ex _ _ j.appr.1.2.1 j.χ.fδ
    rwa [uq _ _ a b] at m
  have one (j n) : Eig (RamanujanSelberg.KO w D.N) 1 (σ j n).π 1 := (eig_central Commute.one_right).2 (by simp)
  have this (j) : ∃ k ∈ Set.Ioc 0 R.factorial, ∀ᶠ n in hyperfilter ℕ,
      R.factorial * finrank ℂ (FixedVectorsOfSet (σ j n) (RamanujanSelberg.KO w D.N)) = finrank ℂ (FixedVectorsOfSet (σ j n) (Ucg (D := D) w)) * k := by
    refine (Ultrafilter.eventually_exists_mem_iff (Set.finite_Ioc ..)).1 ?_
    filter_upwards [loc j, j.spec.1, (tl 1).1 j] with n ⟨l, y, y0, fix⟩ f ne
    obtain ⟨d, e, -⟩ := op 1 j.appr.1.2.1 (mu j) f.1 f.2 l (one j n) ne
    obtain ⟨k, ek⟩ := (Dvd.intro_left _ e.symm).trans (cohomologyDim_dvd_factorial bd ne)
    have pos := CanonicallyOrderedAdd.mul_pos.1 (ek ▸ R.factorial_pos)
    have := FiniteDimensional.of_finrank_pos pos.1
    have le : FixedVectorsOfSet (σ j n) (RamanujanSelberg.KO w D.N) ≤ FixedVectorsOfSet (σ j n) (Ucg (D := D) w) := biInf_mono (ArtinGaloisProofs.F8B_lev.congruenceSet_subset_integralPoints w)
    have := Submodule.finiteDimensional_of_le le
    rw [ek, mul_assoc]
    exact ⟨_, ⟨Nat.mul_pos pos.2 (finrank_pos_iff_exists_ne_zero.2 ⟨(⟨y, mem_fix.2 fix⟩ : FixedVectorsOfSet (σ j n) (RamanujanSelberg.KO w D.N)), by simpa⟩),
      (Nat.mul_le_mul_left k (Submodule.finrank_mono le)).trans_eq (mul_comm ..)⟩, rfl⟩
  choose k mk ek using this
  have R0 : (R.factorial : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have key (t) (l : Ap 𝓕 → ℕ → ℂ) (eig : ∀ j, ∀ᶠ n in hyperfilter ℕ, Eig (RamanujanSelberg.KO w D.N) t (σ j n).π (l j n)) : IsHeckeInterpolated fun j n => a t * k j * B.iC.symm (l j n) := by
    refine ((tl t).2 (fun j n => a t * k j * B.iC.symm (l j n) / R.factorial) fun j => ?_).imp fun _ h j => (h j).congr fun n => mul_div_cancel₀ _ R0
    filter_upwards [loc j, j.spec.1, (tl 1).1 j, eig j, ek j] with n loc f ne eig ek
    obtain ⟨d, e, tr⟩ := op t j.appr.1.2.1 (mu j) f.1 f.2 loc.1 eig ne
    convert tr using 1
    have := congrArg (Nat.cast (R := Ql B.p)) ek
    rw [e, ← mul_div_assoc, div_eq_iff R0]
    push_cast at this ⊢
    linear_combination (-(d * a t * B.iC.symm (l j n))) * this
  obtain ⟨A, hA⟩ := key 1 (fun _ _ => 1) fun j => .of_forall (one j)
  let cst (m : ℕ) : 𝓕.TT := algebraMap (WeightDiamondIwasawaAlgebra D c) _ (algebraMap c.O _ (a 1 * m))
  have ec (j : Ap 𝓕) (m) : j.x (A - cst m) = 0 ↔ k j = m := by
    rw [map_sub, ← tendsto_const_nhds_iff.1 (hA j), show j.x (cst m) = _ from j.appr.1.2.2.1 _]; simp [sub_eq_zero, a0]
  obtain ⟨m, mm, e⟩ := Finset.prod_eq_zero_iff.1 (Ap.dense up fake 𝓕 (∏ m ∈ .Ioc 0 R.factorial, (A - cst m)) fun j =>
    (map_prod ..).trans (Finset.prod_eq_zero (Finset.mem_Ioc.2 (mk j)) ((ec j _).2 rfl)))
  obtain rfl : k = fun _ => m := funext fun j => (ec j m).1 (by rw [e, map_zero])
  exact ⟨a t * m, mul_ne_zero (a0 t) (Nat.cast_ne_zero.2 (Finset.mem_Ioc.1 mm).1.ne'), key t l eig⟩

theorem isHeckeInterpolated_satake_esymm (smo : StrongMultiplicityOneHypothesis) (unr : ∀ j : Ap 𝓕, ∀ᶠ n in hyperfilter ℕ, UnrAt w (j.φ n)) : ∃ a : Ap 𝓕 → ℕ → Multiset ℂ,
    (∀ j, ∀ᶠ n in hyperfilter ℕ, SatAt w (j.φ n) (a j n) ∧ (a j n).esymm D.N ≠ 0) ∧
    (∀ᶠ k in atTop, ∀ i ≤ D.N, IsHeckeInterpolated fun j n => (B.p : Ql B.p) ^ k * B.iC.symm ((a j n).esymm i)) ∧
    ∃ k, IsHeckeInterpolated fun j n => (B.p : Ql B.p) ^ k * B.iC.symm ((a j n).esymm D.N)⁻¹ := by
  choose a sat using fun j => (unr j).choice
  have this (j : Ap 𝓕) : ∀ᶠ n in hyperfilter ℕ, ∃ σ, ArtinGalois.Aut.Loc w (j.φ n) σ := (j.sph.and j.spec.1).mono fun n h =>
    ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' ⟨D.N, (lastIndex₂ D).pos, _, h.2.1.1⟩ (N := D.N) rfl h.1 w
  choose σ loc using fun j => (this j).choice
  have h (j : Ap 𝓕) := ((j.sph.and j.spec.1).and ((loc j).and (sat j))).mono fun n h => eig_sat smo ⟨h.1.2.1.1, h.1.1⟩ h.2.1 h.2.2
  have key := exists_isHeckeInterpolated_eigenvalue up fake hO hS can hw fun j => (loc j).and ((h j).mono fun _ => (·.1))
  obtain ⟨ϖ, u⟩ := (RamanujanSelberg.hkL D.K D.N w).2.2.1
  have cm (g) : Commute g (RamanujanSelberg.blockScalarDiagonal (n := D.N) D.N ϖ) := Units.ext (by ext : 2; simp [RamanujanSelberg.blockScalarDiagonal, mul_comm])
  have inv (j) : ∀ᶠ n in hyperfilter ℕ, (a j n).esymm D.N ≠ 0 ∧ Eig (RamanujanSelberg.KO w D.N) (RamanujanSelberg.blockScalarDiagonal D.N ϖ)⁻¹ (σ j n).π ((a j n).esymm D.N)⁻¹ := by
    filter_upwards [h j] with n ⟨⟨y, y0, fix⟩, e⟩
    have e (y f) := congrArg ((σ j n).π (RamanujanSelberg.blockScalarDiagonal D.N ϖ)⁻¹) ((eig_central cm).1 (e ϖ u _ le_rfl) y f)
    simp only [Representation.inv_self_apply, Nat.sub_self, mul_zero, pow_zero, one_mul, _root_.map_smul] at e
    have ne : (a j n).esymm D.N ≠ 0 := left_ne_zero_of_smul ((e y fix).symm.trans_ne y0)
    exact ⟨ne, (eig_central fun g => (cm g).inv_right).2 fun y f => (eq_inv_smul_iff₀ ne).2 (e y f).symm⟩
  refine ⟨a, fun j => (sat j).and ((inv j).mono fun _ => (·.1)), (Set.finite_Iic _).eventually_all.2 fun i le => ?_,
    (key _ _ fun j => (inv j).mono fun _ => (·.2)).elim fun o h => (h.2.cancel o h.1).exists⟩
  obtain ⟨o, ne, h⟩ := key _ _ fun j => (h j).mono fun _ h => h.2 ϖ u i le
  obtain ⟨k, ek⟩ : 2 ∣ i * (D.N - i) := by
    have : ¬ Even D.N := Nat.not_even_iff_odd.2 ⟨_, B.hp⟩
    rw [← even_iff_two_dvd, Nat.even_mul, Nat.even_sub le]; clear * - this; tauto
  rw [ek, pow_mul, RamanujanSelberg.q, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  exact IsHeckeInterpolated.cancel (o * Ideal.absNorm w.asIdeal ^ k) (by simp [ne, Ideal.absNorm_eq_zero_iff, w.ne_bot]) (by simpa [mul_assoc] using h)
end ArtinSoluble.SphericalTraceIntegrality
