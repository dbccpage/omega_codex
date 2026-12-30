import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.SatakeProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeExactness
open DworkFamily.St

theorem norm_prod {M : Fld} [NumberField M] (f : RamanujanSelberg.Form M) {w : RamanujanSelberg.Pl M} {b : Multiset ℂ}
    (h : RamanujanSelberg.Sat w f.φ b) : ‖b.prod‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.g1true.unifEx w
  obtain ⟨z, hz⟩ : ∃ z : (RamanujanSelberg.Ad M)ˣ, RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal f.n ϖ) = (RamanujanSelberg.blockScalarDiagonal f.n z : RamanujanSelberg.G M f.n) :=
    ArtinGaloisProofs.g1true.emb_scalar _ ϖ
  have key : ∀ g, f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * g) = b.prod * f.φ g := ArtinGaloisProofs.g1true.sat_prod_eq h ϖ hϖ z hz
  have pw : ∀ m : ℕ, ∀ g, f.φ ((RamanujanSelberg.blockScalarDiagonal f.n z : RamanujanSelberg.G M f.n) ^ m * g) = b.prod ^ m * f.φ g := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih => intro g; rw [pow_succ', mul_assoc, key, ih, pow_succ', mul_assoc]
  have pw' : ∀ m : ℕ, ∀ g, f.φ g = b.prod ^ m * f.φ (((RamanujanSelberg.blockScalarDiagonal f.n z : RamanujanSelberg.G M f.n) ^ m)⁻¹ * g) := by
    intro m g
    rw [← pw, mul_inv_cancel_left]
  obtain ⟨C, hC⟩ := f.cusp.bdd
  obtain ⟨x, hx⟩ : ∃ x, f.φ x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact f.cusp.ne (funext hne)
  have hxpos : 0 < ‖f.φ x‖ := norm_pos_iff.2 hx
  rcases lt_trichotomy ‖b.prod‖ 1 with hl | he | hg
  · exfalso
    have ht : Tendsto (fun m : ℕ => ‖b.prod‖ ^ m * C) atTop (𝓝 (0 * C)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl).mul_const C
    rw [zero_mul] at ht
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hxpos)).exists
    have e := pw' m x
    have : ‖f.φ x‖ ≤ ‖b.prod‖ ^ m * C := by
      rw [e, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)
    linarith
  · exact he
  · exfalso
    have ht : Tendsto (fun m : ℕ => ‖b.prod‖ ^ m * ‖f.φ x‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hg).atTop_mul_const hxpos
    obtain ⟨m, hm⟩ := (ht.eventually (eventually_gt_atTop C)).exists
    have := hC ((RamanujanSelberg.blockScalarDiagonal f.n z : RamanujanSelberg.G M f.n) ^ m * x)
    rw [pw, norm_mul, norm_pow] at this
    linarith

theorem unitary_of_sat {M : Fld} [NumberField M] (B : RamanujanSelberg.RealIsobaricSum M) {w : RamanujanSelberg.Pl M} {a : Multiset ℂ}
    (h : B.HasIsobaricSatakeParameters w a) (ha : ∀ z ∈ a, ‖z‖ = 1) : B.Unitary := by
  obtain ⟨b, hb, rfl⟩ := h
  intro i
  set r : ℝ := RamanujanSelberg.q w ^ (-B.x i) with hr
  have hq : 1 < RamanujanSelberg.q w := ArtinGaloisProofs.e_adj.one_lt_residueCard₁₈ w
  have rpos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hy : ∀ y ∈ b i, ‖y‖ * r = 1 := by
    intro y hy
    have hm : y * (r : ℂ) ∈ ∑ j, (b j).map fun z : ℂ => z * (RamanujanSelberg.q w ^ (-B.x j) : ℝ) :=
      Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map.2 ⟨y, hy, rfl⟩⟩
    have := ha _ hm
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rpos] at this
  have hnp := norm_prod (B.f i) (hb i)
  have hcard : (b i).card = (B.f i).n := (hb i).1
  have hprod : ‖(b i).prod‖ = r⁻¹ ^ (B.f i).n := by
    have e1 : ‖(b i).prod‖ = ((b i).map (fun y => ‖y‖)).prod := by
      simpa using map_multiset_prod (normHom : ℂ →*₀ ℝ) (b i)
    rw [e1, Multiset.map_congr rfl (fun y hy' => (eq_inv_of_mul_eq_one_left (hy y hy') : ‖y‖ = r⁻¹)), ← hcard]
    simp
  rw [hprod] at hnp
  have hr1 : r⁻¹ = 1 := by
    rcases (pow_eq_one_iff_of_nonneg (inv_nonneg.2 rpos.le) (B.f i).pos.ne').1 hnp with h1
    exact h1
  have hr1' : r = 1 := by simpa using hr1
  rcases lt_trichotomy (B.x i) 0 with hx | hx | hx
  · exfalso
    have : 1 < r := Real.one_lt_rpow hq (by linarith)
    linarith
  · exact hx
  · exfalso
    have : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
    linarith

end ArtinGaloisProofs.BaseChangeExactness
