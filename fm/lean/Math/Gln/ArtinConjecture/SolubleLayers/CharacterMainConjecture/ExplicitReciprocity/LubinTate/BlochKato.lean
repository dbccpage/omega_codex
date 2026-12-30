import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.BlochKatoPolarPart
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.KummerPeriod
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}

theorem BlochKato.per_mu (z : P.Roots p) : C.ExponentialPeriods.mu z = W.dD p (Rec.mu z) := by
  obtain ⟨y, h, e⟩ := open Rec.ReciprocityPeriods in mu_spec z
  have k := fun n => ((open Rec.ReciprocityPeriods in isTilt_iff).1 h n).trans (Kummer.zeta_spec z n).symm
  obtain rfl : y = C.ExponentialPeriods.zeta z := tilt_ext_untilt_rt fun n => Subtype.ext (k n)
  rw [e, C.ExponentialPeriods.mu, map_sub (aD p), map_one]

theorem exists_isExp (z : P.Roots p) {χ : Γ p → Qp p} {n : ℕ} (hn : 1 ≤ n) {y : TensorAinf p} {x : BdRPlus p}
    (inv : ∀ g ∈ K.fixingSubgroup, ofA (xi0 p ^ n) * ofA (σA (s * g * s⁻¹) (xi0 p ^ n)) ∣
      χ g • tiltEndomorphismMap (σF (s * g * s⁻¹)) y * ofA (xi0 p ^ n) - y * ofA (σA (s * g * s⁻¹) (xi0 p ^ n)))
    (only : ∀ j : Γ p, (∀ a : K, j (s a) = s a) ∨ aD p (xi0 p ^ n) ∣ cmp j y)
    (lead : Rec.mu z ^ n * cmp 1 y = aD p (xi0 p ^ n) * x) (ne : thD p x ≠ 0) (χ0 : ∀ g, χ g ≠ 0) :
    ∃ h, IsExp K z χ s n h ∧ ∀ g ∈ comm K, χ g = 1 → tiltEndomorphismMap (σF (s * g * s⁻¹)) y = y →
      (kap (s * g * s⁻¹) (xi0 p ^ n) y : ℂ_[p]) = thD p x * h g := by
  obtain ⟨N, a, v, fix, hy⟩ : ∃ (N : ℕ) (a : Fin N → Qp p) (v : Fin N → Ainf p),
      (∀ i g, tiltEndomorphismMap (σF g) y = y → σA g (v i) = v i) ∧ y = ∑ i, a i ⊗ₜ v i := by
    obtain ⟨N, a, w, e⟩ := Submodule.mem_span_set'.1 (P.Cris.fixed_induction (WittVector.p_nonzero p (Fl p)) y
      (.span _ (ofA '' {b | ∀ g, tiltEndomorphismMap (σF g) y = y → σA g b = b})) fun b h => Submodule.subset_span ⟨b, fun g => h (σA g), rfl⟩)
    choose v f k using fun i => (w i).2
    exact ⟨N, a, v, f, e.symm.trans (by simp only [← k, BlochKato.ofA_eq_one_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one])⟩
  choose b m u e k using fun i => BlochKato.exists_artinSchreier_blochKato_element n (v i)
  obtain ⟨a, hy⟩ : ∃ a : Fin N → Qp p, y = ∑ i, a i ⊗ₜ (p ^ n • v i) :=
    ⟨fun i => a i / (p ^ n : ℕ), hy.trans (Finset.sum_congr rfl fun i _ => by
      rw [← TensorProduct.smul_tmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne _))])⟩
  have d0 : aD p (xi0 p ^ n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ((xi0_associated_xi.map (aD p)).ne_zero_iff.2 G.xB_ne_zero)
  have du := PeriodModulesAndTowers.PeriodRingRegularity.D_field ((map_ne_zero_iff _ W.dD_injective).2 d0)
  have ma := open Rec.ReciprocityPeriods in mu_assoc z
  have n0 : n ≠ 0 := by omega
  have wt := BlochKato.wt_of_pole (μ := fun g => .mk0 _ (χ0 g)) n0 d0
    (eventually_of_mem (K.fixingSubgroup_isOpen.mem_nhds (one_mem _)) inv) ma lead ne
  choose! c hc using fun g hg => BlochKato.exists_coboundary a du m e (hy ▸ inv g hg)
  have pole : ∀ j : Γ p, ∃ w, W.dD p (aD p (xi0 p ^ n)) * (∑ i, C.ExponentialPeriods.alg (j (a i)) * b i - W.dD p w) = W.dD p (cmp j y) := fun j => by
    refine ⟨∑ i, G.fD p (j (a i)) * u i, ?_⟩
    simp only [hy, map_sum, cmp_tmul, map_mul, ← e, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [show C.ExponentialPeriods.alg (j (a i)) = W.dD p (G.fD p (j (a i))) from rfl]; ring
  refine ⟨fun g => c g / thD p x, ⟨mod_cast hn, fun g => .mk0 _ (χ0 g), c, thD p x, fun _ => rfl, mod_cast wt,
    ⟨n, N, a, b, hn, wt, m, ?_, ne, fun g hg => ?_, hc⟩, fun _ _ => rfl⟩, fun g hg one f => ?_⟩
  · obtain ⟨w, h⟩ := pole 1
    refine ⟨x + Rec.mu z ^ n * w, du.mul_left_cancel ?_, by simp [(G.thetaBdR_eq_zero_iff_xi_dvd _).2 ma.symm.dvd, n0]⟩
    have l := congrArg (W.dD p) lead
    simp only [BlochKato.per_mu, map_add, map_mul, map_pow, AlgEquiv.one_apply] at h l ⊢
    linear_combination l + W.dD p (Rec.mu z) ^ n * h
  · obtain ⟨w, h⟩ := pole (s * g * s⁻¹)
    obtain ⟨r, hr⟩ := (only (s * g * s⁻¹)).resolve_left fun h => hg fun a => by simpa using h a
    rw [hr, map_mul] at h
    exact ⟨r + w, du.mul_left_cancel (by rw [map_add]; linear_combination -h)⟩
  · choose t t1 t2 using fun i => k i _ (Subgroup.Normal.conj_mem (H := commutator (Γ p)) inferInstance g
      (Subgroup.commutator_mono le_top le_top hg) s) (fix i _ f)
    have : FaithfulSMul ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
    rw [mul_div_cancel₀ _ ne]
    refine congrArg _ (Algebra.TensorProduct.includeLeft_injective (R := ℤ_[p]) (S := ℤ_[p]) (B := BdR p) (fun a b h => ?_)
      (Eq.trans ?_ (hc g (Subgroup.commutator_le_self _ hg))))
    · have := congrArg (thD p) (W.dD_injective (show W.dD p (aD p (algebraMap _ _ a)) = W.dD p (aD p (algebraMap _ _ b)) from h))
      rw [G.thetaBdR_padicInt, G.thetaBdR_padicInt] at this
      exact PadicInt.ext (RingHom.injective _ this)
    · rw [hy, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_eq_smul_one_tmul (a i) (p ^ n • v i), map_smul, ← BlochKato.ofA_eq_one_tmul, t2, t1, one, one_mul, TensorProduct.tmul_add,
        add_sub_cancel_left, ← TensorProduct.smul_tmul, smul_eq_mul, mul_smul_one]
      rfl

end ArtinSoluble.C.Rec.Leg
