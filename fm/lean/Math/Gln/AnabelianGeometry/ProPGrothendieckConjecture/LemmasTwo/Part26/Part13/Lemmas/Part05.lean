import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part28

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Multiplicative MulAut
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsFreeQuotient IsInertiaFrame)
theorem freeQuotientInertiaStatement_of_towerGaloisCorrespondence (_ : B.ST) (ix : LayerPairingIndexMultiple) (pg : T1.G.TamePartOfMap) (cm : T1.G.ComplementsStatement₂) (ga : T1.G.IsotropicLatticesFromFreeQuotients) : FreeQuotientInertiaStatement := by
  intro p hp X c J S O Λ τ j j0 cJ kJ ts on la ij h3 hτ tΛ
  have hc : ∀ E ∈ Λ, Continuous E ∧ ∀ a b, E (a * b) = E a + E b := fun E m => ⟨(la E m).1, (la E m).2.1⟩
  obtain ⟨O', le, dj, lq, ri, onO, fr, li⟩ := level_dividedLattice_inclusion_eq_smul J O Λ j hc ij
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ Module.finrank ℤ_[p] Λ by omega)
  have r0 : r ≠ 0 := by omega
  have r1 : ∀ x : O'.toSubgroup, ∀ E ∈ Λ, (p : ℤ_[p]) ^ j ∣ E (Subgroup.inclusion le x) := fun x E m => ((dj x.1).1 x.2).2 E m
  have kO' : StabilisesSubgroupJointly c S.toSubgroup O'.toSubgroup := fun d hd => by
    obtain ⟨m, h⟩ := (dj d).1 hd
    refine ⟨(dj _).2 ⟨(ts.2.2.1 d m).1, fun E hE => ?_⟩, fun s hs => (dj _).2 ⟨(ts.2.2.1 d m).2 s hs, fun E hE => ?_⟩⟩
    · exact h _ ((la E hE).2.2 (fun y => ⟨c y, (ts.2.2.1 y y.2).1⟩) (.inl fun _ => rfl))
    · exact h _ ((la E hE).2.2 (fun y => ⟨s * y * s⁻¹, (ts.2.2.1 y y.2).2 s hs⟩) (.inr ⟨s, hs, fun _ => rfl⟩))
  obtain ⟨S', lS, g, gJ, gO, ts', on'⟩ := exists_complement_conj_twist pg cm cJ kJ ts on le lq kO' onO
  have kc : ∀ y : O.toSubgroup, (conj g * c) y ∈ O.toSubgroup := fun y => mul_mem (mul_mem gO (ts.2.2.1 y y.2).1) (inv_mem gO)
  have stA : ∀ E ∈ Λ, (E ∘ fun y : O.toSubgroup => (⟨(conj g * c) y, kc y⟩ : O.toSubgroup)) ∈ Λ := fun E hE =>
    (la _ ((la E hE).2.2 (fun y => ⟨g * y * g⁻¹, mul_mem (mul_mem gO y.2) (inv_mem gO)⟩) (.inr ⟨g, ts.2.2.2.1 gO, fun _ => rfl⟩))).2.2 (fun y => ⟨c y, (ts.2.2.1 y y.2).1⟩) (.inl fun _ => rfl)
  have la' : T1.G.IsStableClassLattice (conj g * c) S'.toSubgroup (restrictedClassesDividedByPow Λ (Subgroup.inclusion le) j) := fun E' m =>
    ⟨continuous_of_mem_dividedLattice (continuous_inclusion le) (fun E h => (hc E h).1) m, map_mul_of_mem_dividedLattice (fun E h => (hc E h).2) (Subgroup.inclusion le) j m, fun k hk => by
      rcases hk with hk | ⟨s, hs, hk⟩
      · exact comp_mem_dividedLattice (kA := fun y => ⟨(conj g * c) y, kc y⟩) (fun x => Subtype.ext (hk x)) stA m
      · exact comp_mem_dividedLattice (kA := fun y => ⟨s * y * s⁻¹, (ts.2.2.1 y y.2).2 s (lS hs)⟩) (fun x => Subtype.ext (hk x)) (fun E hE => (la E hE).2.2 _ (.inr ⟨s, lS hs, fun _ => rfl⟩)) m⟩
  obtain ⟨t, tm, ht⟩ := exists_mem_dividedLattice_eq_pow_mul (Subgroup.inclusion le) j r1 _ tΛ
  have cjτ : ∀ s y : X.P, τ (s * y * s⁻¹) = τ y := fun s y => by rw [map_mul, map_mul, map_inv, mul_comm (τ s), mul_inv_cancel_right]
  have lat : T1.G.IsStableClassLattice (conj g * c) S'.toSubgroup (Submodule.span ℤ_[p] {t}) := fun E m => by
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 m
    have a := la' t tm
    refine ⟨a.1.const_smul q, fun x y => by simp [a.2.1, mul_add], fun k hk => Submodule.mem_span_singleton.2 ⟨q, funext fun x => ?_⟩⟩
    have e : τ (k x).1 = τ x.1 := by
      rcases hk with hk | ⟨s, hs, hk⟩
      · rw [hk]; exact (cjτ g _).trans (hτ _)
      · rw [hk]; exact cjτ s _
    have e2 : t (k x) = t x := mul_left_cancel₀ (padicInt_prime_pow_ne_zero₂ (p := p) j) (by rw [← ht, ← ht]; exact congrArg toAdd e)
    simp only [Function.comp, Pi.smul_apply, e2]
  obtain ⟨a, b, sf⟩ := X.sq.2 O' p hp.out
  have pr : ∀ E' ∈ restrictedClassesDividedByPow Λ (Subgroup.inclusion le) j, ∀ G' ∈ restrictedClassesDividedByPow Λ (Subgroup.inclusion le) j, (p : ℤ_[p]) ^ (r * j) ∣ ∑ i, (E' (a i) * G' (b i) - E' (b i) * G' (a i)) := fun E' hE' G' hG' => by
    obtain ⟨E, mE, eE⟩ := mem_dividedLattice_iff.1 hE'
    obtain ⟨G, mG, eG⟩ := mem_dividedLattice_iff.1 hG'
    have h := ix p X O O' le _ a b lq sf E (Submodule.subset_span (hc E mE)) G (Submodule.subset_span (hc G mG)) _ rfl
    have e : ∑ k, (E (Subgroup.inclusion le (a k)) * G (Subgroup.inclusion le (b k)) - E (Subgroup.inclusion le (b k)) * G (Subgroup.inclusion le (a k))) =
        (p : ℤ_[p]) ^ (2 * j) * ∑ i, (E' (a i) * G' (b i) - E' (b i) * G' (a i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [eE, eG, eE, eG]; ring
    rw [e, ri, hr, show (r + 2) * j = 2 * j + r * j by ring, pow_add] at h
    push_cast at h
    exact (mul_dvd_mul_iff_left (padicInt_prime_pow_ne_zero₂ (p := p) (2 * j))).1 h
  obtain ⟨N, fq, kN, tN, eN, lN⟩ := ga p X (conj g * c) S' O' ts' (restrictedClassesDividedByPow Λ (Subgroup.inclusion le) j) _ a b (r * j) t tm sf la'
    (fun E' m h => let ⟨E'', m'', e⟩ := li Set.univ (fun _ _ => trivial) E' m fun x _ => h x trivial; ⟨E'', m'', by rw [e, Nat.cast_smul_eq_nsmul]⟩) (by rw [fr]; omega) lat (mul_ne_zero r0 j0) pr
  refine ⟨S', lS, O', g, gJ, N, dj, ⟨ts', kN, fq, on', on_of_forall_dvd_imp_eq_smul cJ fq lN fun E' m h => li {x | x.1 ∈ J} (fun _ hx => hx) E' m h⟩, ?_, fun d hd => ?_, fun E hE => ?_⟩
  · rw [← B.proPQuotientKernel_eq_of_normal_pPower_layer (O := O') (U := O) le lq]
    exact fq.2.1
  · have e := ht ⟨d, fq.2.2.1 hd⟩
    rw [tN _ hd, mul_zero] at e
    exact toAdd_eq_zero.1 e
  · obtain ⟨E', mE', hE'⟩ := exists_mem_dividedLattice_eq_pow_mul (Subgroup.inclusion le) j r1 E hE
    obtain ⟨e, ke, he⟩ := eN E' mE'
    refine ⟨e ^ p ^ j, ⟨ke.1, ke.2.1.pow _, fun d hd => by rw [MonoidHom.pow_apply, ke.2.2 d hd, one_pow]⟩, fun d m => ?_⟩
    obtain ⟨z, hz⟩ := he d
    refine ⟨z, ?_⟩
    have e1 : E ⟨d, m⟩ = (p : ℤ_[p]) ^ j * E' d := hE' d
    rw [MonoidHom.pow_apply, toAdd_pow, e1, hr, show (r + 2 - 1) * j = j + r * j by rw [show r + 2 - 1 = r + 1 by omega]; ring, pow_add, nsmul_eq_mul]
    push_cast
    linear_combination (p : ℤ_[p]) ^ j * hz
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
