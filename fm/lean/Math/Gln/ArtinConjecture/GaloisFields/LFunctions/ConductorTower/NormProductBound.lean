import Gln.ArtinConjecture.GaloisFields.LFunctions.ConductorTower.TowerDescent
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.condJ

section prod
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem absNorm_under (w : RamanujanSelberg.Pl K) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (HeightOneSpectrum.under (𝓞 k) w).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 k) := by
  have : w.asIdeal.LiesOver (HeightOneSpectrum.under (𝓞 k) w).asIdeal := ⟨rfl⟩
  have := (HeightOneSpectrum.under (𝓞 k) w).isMaximal
  have := w.isMaximal
  rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (HeightOneSpectrum.under (𝓞 k) w).asIdeal
    (HeightOneSpectrum.under (𝓞 k) w).isPrime (HeightOneSpectrum.under (𝓞 k) w).ne_bot,
    Ideal.inertiaDeg'_eq_inertiaDeg]

theorem q_under (w : RamanujanSelberg.Pl K) :
    RamanujanSelberg.q w = RamanujanSelberg.q (HeightOneSpectrum.under (𝓞 k) w) ^ w.asIdeal.inertiaDeg (𝓞 k) := by
  unfold RamanujanSelberg.q
  rw [absNorm_under (k := k) w]
  push_cast; rfl

theorem one_le_q (w : RamanujanSelberg.Pl K) : (1 : ℝ) ≤ RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h0

theorem sum_ramificationIdx_mul_inertiaDeg_le (v : RamanujanSelberg.Pl k) (t : Finset (RamanujanSelberg.Pl K)) (ht : ∀ w ∈ t, HeightOneSpectrum.under (𝓞 k) w = v) :
    ∑ w ∈ t, w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k) ≤ Module.finrank k K := by
  classical
  haveI : Fintype (v.asIdeal.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  rw [IsFractionRing.finrank_eq (𝓞 k) k (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 K)]
  have hmem : ∀ w ∈ t, w.asIdeal ∈ v.asIdeal.primesOver (𝓞 K) := fun w hw =>
    ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal (ht w hw)).symm⟩⟩
  let φ : t → v.asIdeal.primesOver (𝓞 K) := fun w => ⟨w.1.asIdeal, hmem w.1 w.2⟩
  have hφ : Function.Injective φ := by
    intro a b h
    apply Subtype.ext
    exact HeightOneSpectrum.ext (congrArg Subtype.val h)
  let G : v.asIdeal.primesOver (𝓞 K) → ℕ := fun q =>
    (q : Ideal (𝓞 K)).ramificationIdx (𝓞 k) * (q : Ideal (𝓞 K)).inertiaDeg (𝓞 k)
  calc ∑ w ∈ t, w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k)
        = ∑ w : t, G (φ w) := (Finset.sum_coe_sort t _).symm
    _ = ∑ q ∈ Finset.univ.image φ, G q := (Finset.sum_image fun a _ b _ h => hφ h).symm
    _ ≤ ∑ q, G q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem prod_bound (Sd : Finset (RamanujanSelberg.Pl k)) (S : Finset (RamanujanSelberg.Pl K)) (M : ℕ) :
    ∏ u ∈ S, RamanujanSelberg.q u ^ (if HeightOneSpectrum.under (𝓞 k) u ∈ Sd then u.asIdeal.ramificationIdx (𝓞 k) * M else 0) ≤
      (∏ w ∈ Sd, RamanujanSelberg.q w) ^ (M * Module.finrank k K) := by
  classical
  set T := (over_fin (F' := K) (Sd : Set (RamanujanSelberg.Pl k)) Sd.finite_toSet).toFinset with hT
  have hT' : ∀ u, u ∈ T ↔ HeightOneSpectrum.under (𝓞 k) u ∈ Sd := fun u => by simp [hT]
  have h1 : ∏ u ∈ S, RamanujanSelberg.q u ^ (if HeightOneSpectrum.under (𝓞 k) u ∈ Sd then
      u.asIdeal.ramificationIdx (𝓞 k) * M else 0) ≤
      ∏ u ∈ T, RamanujanSelberg.q u ^ (u.asIdeal.ramificationIdx (𝓞 k) * M) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun u => HeightOneSpectrum.under (𝓞 k) u ∈ Sd)]
    have e2 : ∏ u ∈ S.filter (fun u => HeightOneSpectrum.under (𝓞 k) u ∉ Sd), RamanujanSelberg.q u ^ (if HeightOneSpectrum.under (𝓞 k) u ∈ Sd then
        u.asIdeal.ramificationIdx (𝓞 k) * M else 0) = 1 :=
      Finset.prod_eq_one fun u hu => by rw [if_neg (Finset.mem_filter.1 hu).2, pow_zero]
    rw [e2, mul_one]
    rw [Finset.prod_congr rfl fun u hu => by rw [if_pos (Finset.mem_filter.1 hu).2]]
    refine Finset.prod_le_prod_of_subset_of_one_le₀ (fun u hu => (hT' u).2 (Finset.mem_filter.1 hu).2)
      (fun u _ => pow_nonneg (by linarith [one_le_q u]) _) ?_
    intro u _ _
    exact one_le_pow₀ (one_le_q u)
  refine h1.trans ?_
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun u => HeightOneSpectrum.under (𝓞 k) u)
    (fun u hu => (hT' u).1 hu), ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun w _ => Finset.prod_nonneg fun u _ => pow_nonneg (by linarith [one_le_q u]) _) ?_
  intro w _
  have e3 : ∀ u ∈ T.filter (fun u => HeightOneSpectrum.under (𝓞 k) u = w),
      RamanujanSelberg.q u ^ (u.asIdeal.ramificationIdx (𝓞 k) * M) =
        RamanujanSelberg.q w ^ (u.asIdeal.ramificationIdx (𝓞 k) * u.asIdeal.inertiaDeg (𝓞 k) * M) := by
    intro u hu
    rw [q_under (k := k) u, (Finset.mem_filter.1 hu).2, ← pow_mul]
    ring_nf
  rw [Finset.prod_congr rfl e3, Finset.prod_pow_eq_pow_sum]
  refine pow_le_pow_right₀ (one_le_q w) ?_
  rw [← Finset.sum_mul, mul_comm M]
  exact Nat.mul_le_mul_right _ (sum_ramificationIdx_mul_inertiaDeg_le w _ fun u hu => (Finset.mem_filter.1 hu).2)
end prod
end ArtinGaloisProofs.condJ
