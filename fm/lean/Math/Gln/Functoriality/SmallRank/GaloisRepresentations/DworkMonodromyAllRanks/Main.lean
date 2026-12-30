import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TraceIdentity
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.KummerCovers
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.BigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.DecompositionAndGeometricGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.CyclotomicResultantBound
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GeometricMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.GeometricElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Goursat
section

namespace DworkFamily.DworkMonodromyAllRanks
theorem geometricMonodromyNotDiagonal_of_trace (tr : TraceIdentityAnyRank₂) (kl : TraceIdentityImpossibleAnyRank) : GeometricMonodromyNotDiagonal := by
  intro N n u p _ j J F p0 X0 hP hp hn h0 hd
  obtain ⟨θ, e, b, B, h1, h2⟩ := tr N n u p j J F p0 X0 hP hp hn h0 hd
  exact kl N n u p j J θ e b B hP hp hn h1 h2
theorem geometricMonodromyNotDiagonal_of_charSum (sb : CharSumIdentityAnyRank) (sc : DworkCharacterSumEvaluation) : GeometricMonodromyNotDiagonal :=
  geometricMonodromyNotDiagonal_of_trace (dwork_trace_identity_of_kummer DworkFamily.M.kummer_covers_holds) (traceIdentityImpossibleAnyRank_of_sums sb sc DworkFamily.M.powerResidueJacobiSumChar_holds DworkFamily.M.art)
end DworkFamily.DworkMonodromyAllRanks

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.ImprimitiveMonodromyBlocks
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation

variable {N n u p : ℕ}

lemma mem_groupZero_of_mem_fixingSubgroup (P : IsDworkParameterAnyRank N n u) {g : Kb ≃ₐ[Qb] Kb} (hg : g ∈ GaloisGroupFixing Qb Kb (ww N)) : ScalesParameterByRootOfUnity N n u (tg g) := by
  obtain ⟨z, hz, ht⟩ := fix_t (by have := P.three; omega) hg
  exact ⟨1, 1, z, toClosureAut_over_one g, memPowersMod_one₅ N n u P.np.pos, actsOnRootsOfUnityByPow_one_of_fixed P.three (fun _ _ => rfl), hz, ht⟩

lemma exists_conj_acting_by_galois_conjugate_root {M : ℕ} (hM : 0 < M) {y : Kb} (hy : y ^ M = ww N) (h0 : y ≠ 0)
    {σ : G} {s : GK} (ho : Over s σ) (hsw : s (ww N) = ww N) {h : Kb ≃ₐ[Qb] Kb} (hPi : h ∈ GaloisGroupFixing Qb Kb (ww N))
    {ξ : Qb} (hh : h y = kc ξ * y) :
    ∃ h' : Kb ≃ₐ[Qb] Kb, h' ∈ GaloisGroupFixing Qb Kb (ww N) ∧ tg h' * s = s * tg h ∧ h' y = kc (σ ξ) * y := by
  have hsw' : s.symm (ww N) = ww N := by
    rw [RingEquiv.symm_apply_eq, hsw]
  have hc : ∀ x : Qb, s (h (s.symm (algebraMap Qb Kb x))) = algebraMap Qb Kb x := fun x => by
    have e : s.symm (kc x) = kc (σ.symm x) := by
      rw [RingEquiv.symm_apply_eq, ho]
      simp
    rw [← constEmbed_eq_algebraMap, e, algEquiv_constEmbed, ho]
    simp
  let h' : Kb ≃ₐ[Qb] Kb := AlgEquiv.ofRingEquiv (f := (s.symm.trans (tg h)).trans s) hc
  have hap : ∀ z, h' z = s (h (s.symm z)) := fun _ => rfl
  refine ⟨h', ?_, ?_, ?_⟩
  · show h' (ww N) = ww N
    rw [hap, hsw', show h (ww N) = ww N from hPi, hsw]
  · ext z
    show h' (s z) = s (h z)
    rw [hap, s.symm_apply_apply]
  · obtain ⟨η, -, e⟩ := kummer hM hy h0 (c := s.symm y) (by
      rw [← map_pow, hy, hsw'])
    have e2 : y = kc (σ η) * s y := by
      have := congrArg s e
      rwa [s.apply_symm_apply, map_mul, ho] at this
    rw [hap, e, map_mul, algEquiv_constEmbed, hh, map_mul, map_mul, ho, ho]
    calc kc (σ η) * (kc (σ ξ) * s y) = kc (σ ξ) * (kc (σ η) * s y) := by ring
      _ = kc (σ ξ) * y := by rw [← e2]

section rho
variable [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)
include F

lemma rhob_map_one (P : IsDworkParameterAnyRank N n u) : F.rhob 1 = 1 := by
  have h : ScalesParameterByRootOfUnity N n u (1 : GK) := by
    have := mem_groupZero_of_mem_fixingSubgroup P (one_pi N)
    rwa [toClosureAut_one] at this
  have e := F.mul 1 1 h h
  rw [mul_one] at e
  simpa using e

lemma rhob_eq_one_of_inertia_smooth_fibre (P : IsDworkParameterAnyRank N n u) {a : Qb} (ha : a ≠ 0) {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (h0 : t0 ≠ 0)
    (h1 : t0 ^ N = 1 - a) {g : Kb ≃ₐ[Qb] Kb} (hg : g ∈ GaloisGroupFixing Qb Kb (ww N))
    (hd : MoretBaillyTheory.DecOn p (tg g) Set.univ ((1 : G) : Qb → Qb)) : F.rhob (tg g) = 1 := by
  have hN : 0 < N := by have := P.three; omega
  have hne : t0 ^ N ≠ 1 := fun h => ha (by rw [h] at h1; linear_combination h1)
  obtain ⟨X, hX⟩ := F.spec t0 p h0 hne
  rw [hX (tg g) 1 (mem_groupZero_of_mem_fixingSubgroup P hg) hd, red_one F hN _ _ (inv_ne_zero (pow_ne_zero _ h0)) (by
    rw [one_pow]; intro h; exact hne (by rw [← inv_inj, ← h, inv_one]))]
  simp
end rho

section
variable [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J) (X0 : GL (Fin n) (kl p))

def monodromyPermHomAnyRank (P : IsDworkParameterAnyRank N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) :
    GaloisGroupFixing Qb Kb (ww N) →* Equiv.Perm (Fin n) :=
  MonoidHom.mk' (fun a => (hM a).choose) fun a b => mono_unique (hM (a * b)).choose_spec (by
    have e : tg ((a * b : GaloisGroupFixing Qb Kb (ww N)) : Kb ≃ₐ[Qb] Kb) = tg a * tg b := rfl
    rw [e, monodromyMatrix_mul F X0 (mem_groupZero_of_mem_fixingSubgroup P a.2) (mem_groupZero_of_mem_fixingSubgroup P b.2)]
    exact mono_mul (hM a).choose_spec (hM b).choose_spec)

variable {F X0}
lemma monodromyPermHomAnyRank_spec (P : IsDworkParameterAnyRank N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ)
    (a : GaloisGroupFixing Qb Kb (ww N)) : LarsenPink.Mono (mm F X0 (tg a)) (monodromyPermHomAnyRank F X0 P hM a) := (hM a).choose_spec

lemma monodromyPermHomAnyRank_eq (P : IsDworkParameterAnyRank N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ)
    (a : GaloisGroupFixing Qb Kb (ww N)) {τ : Equiv.Perm (Fin n)} (h : LarsenPink.Mono (mm F X0 (tg a)) τ) :
    monodromyPermHomAnyRank F X0 P hM a = τ := mono_unique (monodromyPermHomAnyRank_spec P hM a) h

lemma permCharAnyRank_eq_one_of_mem_inertia (P : IsDworkParameterAnyRank N n u) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0)
    (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) {a : Qb} (ha : a ≠ 0)
    {O : ValuationSubring Kb} (hO : IsPlaceOver Qb Kb (ww N) a O) {g : Kb ≃ₐ[Qb] Kb}
    (hg : g ∈ Ine Qb Kb (ww N) O) : monodromyPermHomAnyRank F X0 P hM ⟨g, hg.1⟩ = 1 := by
  have hN : 0 < N := by have := P.three; omega
  obtain ⟨t0, q, ht, hq⟩ := exists_place hN hO
  have hd := decOn_tg_one_of_mem_inertia hg q hq
  by_cases h0 : t0 = 0
  · subst h0
    obtain ⟨-, hI, -, -⟩ := MoretBaillyTheory.placeExtension_holds Qb
    obtain ⟨h, hh, hm, -⟩ := MoretBaillyTheory.ValuationIntegrality.conj hI p0 q
    obtain ⟨b, hb, rfl⟩ := geo_pi N (lineGeometric_geo hh)
    let b' : GaloisGroupFixing Qb Kb (ww N) := ⟨b, hb⟩
    let g' : GaloisGroupFixing Qb Kb (ww N) := b'⁻¹ * ⟨g, hg.1⟩ * b'
    have hg' : MoretBaillyTheory.DecOn p0 (tg g'.1) Set.univ ((1 : G) : Qb → Qb) := by
      refine ⟨fun z => ?_, fun c _ => algEquiv_constEmbed g'.1 c⟩
      have e : tg b (tg g'.1 z) = tg g (tg b z) := by
        show b (b.symm (g (b z))) = _
        exact b.apply_symm_apply _
      rw [← hm (tg g'.1 z), e, hd.1, hm]
    obtain ⟨z, hz, hzt⟩ := fix_t hN g'.2
    have h1 : monodromyPermHomAnyRank F X0 P hM g' = 1 := by
      apply monodromyPermHomAnyRank_eq
      rw [mm_eq_rd_V0_at_zero hA (mem_groupZero_of_mem_fixingSubgroup P g'.2) hg' hzt]
      exact mono_v0 F hz
    have e : (⟨g, hg.1⟩ : GaloisGroupFixing Qb Kb (ww N)) = b' * g' * b'⁻¹ := by
      simp only [g']; group
    rw [e, map_mul, map_mul, h1, mul_one, map_inv, mul_inv_cancel]
  · apply monodromyPermHomAnyRank_eq
    have h1 := rhob_eq_one_of_inertia_smooth_fibre F P ha q h0 ht hg.1 hd
    have e : mm F X0 (tg g) = 1 := by
      unfold mm
      rw [h1]; group
    show LarsenPink.Mono (mm F X0 (tg g)) 1
    rw [e]
    intro i c hic
    exact Matrix.one_apply_ne hic

lemma permCharAnyRank_eq_one_of_rhob_eq_one (P : IsDworkParameterAnyRank N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ)
    (g : GaloisGroupFixing Qb Kb (ww N)) (h1 : F.rhob (tg g) = 1) : monodromyPermHomAnyRank F X0 P hM g = 1 := by
  apply monodromyPermHomAnyRank_eq
  have e : mm F X0 (tg g) = 1 := by
    unfold mm
    rw [h1]; group
  rw [e]
  intro i c hic
  exact Matrix.one_apply_ne hic

def HkX (P : IsDworkParameterAnyRank N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) :
    Subgroup (Kb ≃ₐ[Qb] Kb) := (monodromyPermHomAnyRank F X0 P hM).ker.map (GaloisGroupFixing Qb Kb (ww N)).subtype

lemma mem_permKernel_iff_permCharAnyRank_eq_one (P : IsDworkParameterAnyRank N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ)
    (a : Kb ≃ₐ[Qb] Kb) (ha : a ∈ GaloisGroupFixing Qb Kb (ww N)) : a ∈ HkX P hM ↔ monodromyPermHomAnyRank F X0 P hM ⟨a, ha⟩ = 1 := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro h
    exact ⟨⟨a, ha⟩, h, rfl⟩

lemma sc_applyX (P : IsDworkParameterAnyRank N n u) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0)
    (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) :
    ∃ (M : ℕ) (y : Kb), 0 < M ∧ y ^ M = ww N ∧
      ∀ (g : Kb ≃ₐ[Qb] Kb) (hg : g ∈ GaloisGroupFixing Qb Kb (ww N)), monodromyPermHomAnyRank F X0 P hM ⟨g, hg⟩ = 1 ↔ g y = y := by
  have hN : 0 < N := by have := P.three; omega
  obtain ⟨S, hS⟩ := F.cont
  have h1 : HkX P hM ≤ GaloisGroupFixing Qb Kb (ww N) := Subgroup.map_subtype_le _
  have h2 : ∀ g ∈ GaloisGroupFixing Qb Kb (ww N), ∀ h ∈ HkX P hM, g * h * g⁻¹ ∈ HkX P hM := fun g hg h hh => by
    have hh' := h1 hh
    have hm := (GaloisGroupFixing Qb Kb (ww N)).mul_mem ((GaloisGroupFixing Qb Kb (ww N)).mul_mem hg hh') ((GaloisGroupFixing Qb Kb (ww N)).inv_mem hg)
    refine (mem_permKernel_iff_permCharAnyRank_eq_one P hM _ hm).2 ?_
    have e : (⟨g * h * g⁻¹, hm⟩ : GaloisGroupFixing Qb Kb (ww N)) = ⟨g, hg⟩ * ⟨h, hh'⟩ * (⟨g, hg⟩ : GaloisGroupFixing Qb Kb (ww N))⁻¹ := rfl
    rw [e, map_mul, map_mul, (mem_permKernel_iff_permCharAnyRank_eq_one P hM h hh').1 hh, mul_one, map_inv, mul_inv_cancel]
  have h3 : ∀ g ∈ GaloisGroupFixing Qb Kb (ww N), (∀ y ∈ S, g y = y) → g ∈ HkX P hM := fun g hg hf => by
    refine (mem_permKernel_iff_permCharAnyRank_eq_one P hM g hg).2 (permCharAnyRank_eq_one_of_rhob_eq_one P hM ⟨g, hg⟩ ?_)
    have h0 : ScalesParameterByRootOfUnity N n u (1 : GK) := by
      have := mem_groupZero_of_mem_fixingSubgroup P (one_pi N)
      rwa [toClosureAut_one] at this
    rw [hS (tg g) 1 (mem_groupZero_of_mem_fixingSubgroup P hg) h0 hf]
    exact rhob_map_one F P
  have h4 : ∀ (a : Qb) (O : ValuationSubring Kb), a ≠ 0 → IsPlaceOver Qb Kb (ww N) a O →
      Ine Qb Kb (ww N) O ⊆ HkX P hM := fun a O ha hO g hg =>
    (mem_permKernel_iff_permCharAnyRank_eq_one P hM g hg.1).2 (permCharAnyRank_eq_one_of_mem_inertia P hA hM ha hO hg)
  obtain ⟨M, y, hM0, hy, hH⟩ := DworkFamily.M.sc Qb Kb (ww N) (HkX P hM) S (transc hN) (alg hN) h1 h2 h3 h4
  exact ⟨M, y, hM0, hy, fun g hg => (mem_permKernel_iff_permCharAnyRank_eq_one P hM g hg).symm.trans (hH g hg)⟩
end

end DworkFamily.DworkMonodromyAllRanks.ImprimitiveMonodromyBlocks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.ImprimitiveMonodromyBlocks
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} {F : Fam N n u p j J}
  {X0 : GL (Fin n) (kl p)}

lemma ex_cyc [NeZero n] (P : IsDworkParameterAnyRank N n u) (hpN : ¬ p ∣ N) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0) :
    ∃ (s : GK) (σ : G), ScalesParameterByRootOfUnity N n u s ∧ Over s σ ∧ s (ww N) = ww N ∧
      LarsenPink.Mono (mm F X0 s) (Equiv.addRight (1 : Fin n))⁻¹ := by
  have hN : N ≠ 0 := by have := P.three; omega
  obtain ⟨s, z, ζ, -, hz, hrs, hζ, hdiag⟩ := DworkMonodromySubgroups.ex_xN P F hA hpN
  obtain ⟨s1, -, hphi⟩ := DworkMonodromySubgroups.ex_phi P F hA hz.pow_eq_one P.np.one_lt
  rw [← hrs] at hphi
  have hc := (DworkFamily.Q.CompositeTorusExponents.cycle_on_eigenlines_of_conj_eq_pow hN P.ord hζ hdiag hphi).2
  obtain ⟨σ, a0, z', hσ, ha0, hO, hz', ht'⟩ := id s1.2
  refine ⟨s1.1, σ, s1.2, hσ, ?_, hc⟩
  unfold ww
  rw [map_sub, map_one, map_pow, ht', mul_pow, ← constEmbed_pow, hz', constEmbed_one, one_mul]

lemma permCharAnyRank_comm_of_kummer (P : IsDworkParameterAnyRank N n u) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0)
    (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) {s : GK} {σ : G}
    {c : Equiv.Perm (Fin n)} (hs0 : ScalesParameterByRootOfUnity N n u s) (hso : Over s σ) (hsw : s (ww N) = ww N)
    (hc : LarsenPink.Mono (mm F X0 s) c) (hv : GaloisGroupFixing Qb Kb (ww N)) (hne : monodromyPermHomAnyRank F X0 P hM hv ≠ 1)
    (hsq : monodromyPermHomAnyRank F X0 P hM hv ^ 2 = 1) : monodromyPermHomAnyRank F X0 P hM hv * c = c * monodromyPermHomAnyRank F X0 P hM hv := by
  have hN : 0 < N := by have := P.three; omega
  obtain ⟨M, y, hM0, hy, hH⟩ := sc_applyX P hA hM
  have hy0 : y ≠ 0 := fun e => auxConstant_ne_zero hN (by rw [← hy, e, zero_pow hM0.ne'])
  have hyy : (hv.1 y) ^ M = ww N := by
    rw [← map_pow, hy]; exact hv.2
  obtain ⟨ξ, -, hξ⟩ := kummer hM0 hy hy0 hyy
  have hξ1 : ξ ≠ 1 := fun e =>
    hne ((hH hv.1 hv.2).2 (by rw [hξ, e, constEmbed_one, one_mul]))
  have hξ2 : ξ ^ 2 = 1 := by
    have hm : hv.1 ^ 2 ∈ GaloisGroupFixing Qb Kb (ww N) := (GaloisGroupFixing Qb Kb (ww N)).pow_mem hv.2 2
    have h2 := (hH _ hm).1 (by
      have e : (⟨hv.1 ^ 2, hm⟩ : GaloisGroupFixing Qb Kb (ww N)) = hv ^ 2 := rfl
      rw [e, map_pow, hsq])
    rw [pow_act hv.1 hξ 2] at h2
    exact constEmbed_inj (by rw [constEmbed_one]; exact mul_right_cancel₀ hy0 (by rw [h2, one_mul]))
  have hξm : ξ = -1 := by
    have : (ξ - 1) * (ξ + 1) = 0 := by linear_combination hξ2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hξ1
    · exact eq_neg_of_add_eq_zero_left h
  have hσξ : σ ξ = ξ := by
    rw [hξm, map_neg, map_one]
  obtain ⟨h', hp', hcm, hact⟩ := exists_conj_acting_by_galois_conjugate_root hM0 hy hy0 hso hsw hv.2 hξ
  have he : mm F X0 (tg h') * mm F X0 s = mm F X0 s * mm F X0 (tg hv.1) := by
    rw [← monodromyMatrix_mul F X0 (mem_groupZero_of_mem_fixingSubgroup P hp') hs0, ← monodromyMatrix_mul F X0 hs0 (mem_groupZero_of_mem_fixingSubgroup P hv.2), hcm]
  have h3 : monodromyPermHomAnyRank F X0 P hM ⟨h', hp'⟩ * c = c * monodromyPermHomAnyRank F X0 P hM hv := by
    have a := mono_mul (monodromyPermHomAnyRank_spec P hM ⟨h', hp'⟩) hc
    have b := mono_mul hc (monodromyPermHomAnyRank_spec P hM hv)
    rw [he] at a
    exact mono_unique a b
  have hm4 : hv.1⁻¹ * h' ∈ GaloisGroupFixing Qb Kb (ww N) :=
    (GaloisGroupFixing Qb Kb (ww N)).mul_mem ((GaloisGroupFixing Qb Kb (ww N)).inv_mem hv.2) hp'
  have h4 : monodromyPermHomAnyRank F X0 P hM ⟨hv.1⁻¹ * h', hm4⟩ = 1 := (hH _ hm4).2 (by
    show hv.1.symm (h' y) = y
    rw [AlgEquiv.symm_apply_eq, hact, hσξ, hξ])
  have h5 : monodromyPermHomAnyRank F X0 P hM ⟨h', hp'⟩ = monodromyPermHomAnyRank F X0 P hM hv := by
    have e : (⟨hv.1⁻¹ * h', hm4⟩ : GaloisGroupFixing Qb Kb (ww N)) = hv⁻¹ * ⟨h', hp'⟩ := rfl
    rw [e, map_mul, map_inv, inv_mul_eq_one] at h4
    exact h4.symm
  rwa [h5] at h3
end DworkFamily.DworkMonodromyAllRanks.ImprimitiveMonodromyBlocks

namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation ImprimitiveMonodromyBlocks

theorem inertiaFixesBlocks_holds : DworkFamily.DworkMonodromyAllRanks.InertiaFixesBlocks := by
  intro N n u p _ _ j J F p0 X0 H P hpN hPL hA hB t0 q g ht0 hD hmove
  obtain ⟨i, i', hne, hnot⟩ := hmove
  have hgeo : Geo g := ⟨fun x => hD.1.2 x (Set.mem_univ _), hD.2⟩
  have hg0 : ScalesParameterByRootOfUnity N n u g := DworkMonodromySubgroups.geo_g0 P hgeo
  have hR : ∀ a b c d, ((mm F X0 g).val - 1) a c * ((mm F X0 g).val - 1) b d =
      ((mm F X0 g).val - 1) a d * ((mm F X0 g).val - 1) b c := fun a b c d =>
    minor_zero _ (by
      show ((X0⁻¹ * F.rhob g * X0).val - 1).rank ≤ 1
      rw [rank_conj]
      exact hPL t0 q g ht0 hD.1 hD.2) a b c d
  have hH : H = ⊥ := h_bot hR (hB g hg0) hne hnot
  subst hH
  have hii : i ≠ i' := fun e => hnot (by simp [e])
  have hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ := fun a =>
    mono_of_bot (hB _ (mem_groupZero_of_mem_fixingSubgroup P a.2))
  obtain ⟨a, ha, rfl⟩ := geo_pi N hgeo
  obtain ⟨s, σ, hs0, hso, hsw, hc⟩ := ex_cyc P hpN hA
  have hτ : monodromyPermHomAnyRank F X0 P hM ⟨a, ha⟩ = Equiv.swap i' i :=
    swap_of hR (monodromyPermHomAnyRank_spec P hM ⟨a, ha⟩) hne hii
  have h1 := permCharAnyRank_comm_of_kummer P hA hM hs0 hso hsw hc ⟨a, ha⟩
    (by rw [hτ]; exact fun e => hii (Equiv.swap_eq_one_iff.1 e).symm)
    (by rw [hτ, pow_two, Equiv.swap_mul_self])
  rw [hτ] at h1
  exact no_comm P.n3 hii h1
end DworkFamily.DworkMonodromyAllRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.GeometricMonodromyLift
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation

lemma transc_tt : Transcendental Qb tt := by
  intro ⟨p, hp, h0⟩
  apply hp
  apply algebraMap_polynomial_injective
  rw [map_zero, ← aeval_tt]
  exact h0

lemma alg_tt : Algebra.IsAlgebraic (IntermediateField.adjoin Qb {tt}) Kb := by
  set L := IntermediateField.adjoin Qb {tt} with hL
  let A := algebraicClosure L Kb
  have hwL : tt ∈ L := IntermediateField.subset_adjoin _ _ rfl
  have ht : tt ∈ A := by
    rw [mem_algebraicClosure_iff']
    have : tt = algebraMap L Kb ⟨tt, hwL⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hc : ∀ c, kc c ∈ A := fun c => by
    rw [constEmbed_eq_algebraMap, mem_algebraicClosure_iff']
    have : algebraMap Qb Kb c = algebraMap L Kb (algebraMap Qb L c) := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hF : ∀ y : FractionRing Qb[X], algebraMap (FractionRing Qb[X]) Kb y ∈ A := fun y => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Qb[X]) y
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (algebraMap_polynomial_mem_subring₃ A.toSubring hc ht a) (algebraMap_polynomial_mem_subring₃ A.toSubring hc ht b)
  let f : FractionRing Qb[X] →+* A := (algebraMap (FractionRing Qb[X]) Kb).codRestrict A.toSubring hF
  have hA : Algebra.IsAlgebraic A Kb := ⟨fun x => by
    obtain ⟨p, hp, h0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := FractionRing Qb[X]) x
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).2 hp, ?_⟩
    rw [aeval_def, eval₂_map]
    exact h0⟩
  exact Algebra.IsAlgebraic.trans L A Kb

lemma geo_of_pi {g : Kb ≃ₐ[Qb] Kb} (hg : g ∈ GaloisGroupFixing Qb Kb tt) : MoretBaillyTheory.Geo (tg g) := fun p => by
  have h1 : g tt = tt := hg
  rw [tg_apply_eq, ← aeval_tt]
  have h2 := Polynomial.aeval_algHom_apply (g : Kb →ₐ[Qb] Kb) tt p
  refine h2.symm.trans ?_
  show aeval (g tt) p = _
  rw [h1]

lemma isPlaceOver_zero (q : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) : IsPlaceOver Qb Kb tt 0 q.O := by
  refine ⟨fun c => ?_, (q.pol X).1, ?_⟩
  · rw [← constEmbed_eq_algebraMap]; exact (q.pol (C c)).1
  · rw [map_zero, sub_zero]
    exact (MoretBaillyTheory.InertiaFieldUnramified.pol_lt q X).2 (by simp)

lemma mem_inertia_of_stabilizes_place (q : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) {g : Kb ≃ₐ[Qb] Kb} (hg : g ∈ GaloisGroupFixing Qb Kb tt)
    (hO : ∀ z, g z ∈ q.O ↔ z ∈ q.O) : g ∈ Ine Qb Kb tt q.O := by
  refine ⟨hg, hO, fun z hz => ?_⟩
  have hI := (MoretBaillyTheory.inf MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds) Qb 0 q).1 (tg g) (geo_of_pi hg) hO z
  have hp : q.π (g z) = q.π z := hI.2 hz
  have h1 := MoretBaillyTheory.InertiaFieldUnramified.res q z ((q.O.valuation_le_one_iff _).2 hz)
  have h2 := MoretBaillyTheory.InertiaFieldUnramified.res q (g z) ((q.O.valuation_le_one_iff _).2 ((hO z).2 hz))
  rw [hp] at h2
  have := Valuation.map_sub_lt q.O.valuation h2 h1
  rwa [sub_sub_sub_cancel_right] at this

lemma geo_lift {h : GK} (hh : MoretBaillyTheory.Geo h) : ∃ a : Kb ≃ₐ[Qb] Kb, a ∈ GaloisGroupFixing Qb Kb tt ∧ tg a = h := by
  have hc : ∀ x : Qb, h (algebraMap Qb Kb x) = algebraMap Qb Kb x := fun x => by
    rw [← constEmbed_eq_algebraMap]; exact hh (C x)
  exact ⟨AlgEquiv.ofRingEquiv (f := h) hc, hh X, by ext x; rfl⟩

lemma root_one (q : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) {M : ℕ} {y : Kb} (hM : 0 < M) (hy : y ^ M = tt)
    (hfix : ∀ g ∈ Ine Qb Kb tt q.O, g y = y) : M = 1 := by
  set v := q.O.valuation with hv
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne'] at hy
    exact tt_ne hy.symm
  have htl : v tt < 1 := (MoretBaillyTheory.InertiaFieldUnramified.pol_lt q X).2 (by simp)
  have hv1 : v y < 1 := by
    by_contra hn
    have : 1 ≤ v y ^ M := one_le_pow₀ (not_lt.1 hn)
    rw [← map_pow, hy] at this
    exact absurd htl (not_lt.2 this)
  have hle := (MoretBaillyTheory.inf MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds) Qb 0 q).2 y hv1 fun h hh hO => by
    obtain ⟨a, ha, rfl⟩ := geo_lift hh
    exact hfix a (mem_inertia_of_stabilizes_place q ha hO)
  have hX : algebraMap Qb[X] Kb (X - C 0) = y ^ M := by
    rw [hy]; simp [tt]
  rw [hX, map_pow] at hle
  by_contra hne
  have hpos : 0 < v y := zero_lt_iff.2 ((map_ne_zero v).2 hy0)
  exact absurd hle (not_le.2 (pow_lt_self_of_lt_one₀ hpos hv1 (by omega)))

end DworkFamily.DworkMonodromyAllRanks.GeometricMonodromyLift

namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks.GeometricMonodromyLift

theorem affineLineSimplyConnected_holds : AffineLineSimplyConnected := by
  intro H S hH hN hS hI
  obtain ⟨M, y, hM, hy, hiff⟩ := sc Qb Kb tt H S transc_tt alg_tt hH hN hS fun a O _ hP => hI a O hP
  obtain ⟨q⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  have h1 : M = 1 := root_one q hM hy fun g hg =>
    (hiff g hg.1).1 (hI 0 q.O (isPlaceOver_zero q) hg)
  subst h1
  rw [pow_one] at hy
  subst hy
  exact fun g hg => (hiff g hg).2 hg

end DworkFamily.DworkMonodromyAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks.GeometricMonodromyLift

section mat
variable {n : ℕ} [NeZero n] {k : Type} [Field k] {H : AddSubgroup (Fin n)}

lemma bd_one : IsCosetBlockDiagonal H (1 : GL (Fin n) k) := fun i j h => by
  have e : i = j := by
    by_contra hne
    exact h (by simp [Matrix.one_apply_ne hne])
  rw [e, sub_self]
  exact H.zero_mem

lemma ex_mul {a b : GL (Fin n) k} {i j : Fin n} (h : (a * b).val i j ≠ 0) :
    ∃ m, a.val i m ≠ 0 ∧ b.val m j ≠ 0 := by
  by_contra hn
  push_neg at hn
  apply h
  show (a.val * b.val) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : a.val i m = 0
  · rw [hm, zero_mul]
  · rw [hn m hm, mul_zero]

lemma bd_mul {a b : GL (Fin n) k} (ha : IsCosetBlockDiagonal H a) (hb : IsCosetBlockDiagonal H b) : IsCosetBlockDiagonal H (a * b) := fun i j h => by
  obtain ⟨m, h1, h2⟩ := ex_mul h
  have := H.add_mem (ha _ _ h1) (hb _ _ h2)
  rwa [sub_add_sub_cancel] at this

lemma bd_pow {a : GL (Fin n) k} (ha : IsCosetBlockDiagonal H a) (m : ℕ) : IsCosetBlockDiagonal H (a ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact bd_one
  | succ m ih => rw [pow_succ]; exact bd_mul ih ha

lemma bd_inv {a : GL (Fin n) k} (ha : IsCosetBlockDiagonal H a) (ho : IsOfFinOrder a) : IsCosetBlockDiagonal H a⁻¹ := by
  obtain ⟨m, hm, e⟩ := ho.exists_pow_eq_one
  have : a⁻¹ = a ^ (m - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hm, e]
  rw [this]
  exact bd_pow ha _

lemma bd_conj {P D : GL (Fin n) k} (hP : Q.BlockP H P) (hQ : Q.BlockP H P⁻¹) (hD : IsCosetBlockDiagonal H D) :
    IsCosetBlockDiagonal H (P * D * P⁻¹) := fun i j h => by
  obtain ⟨l, h1, h2⟩ := ex_mul h
  obtain ⟨c, h3, h4⟩ := ex_mul h1
  have hjj : (P * P⁻¹).val j j ≠ 0 := by
    rw [mul_inv_cancel]
    simp
  obtain ⟨m, h5, h6⟩ := ex_mul hjj
  have hlm : l - m ∈ H := hQ _ _ _ _ h2 h6 (by rw [sub_self]; exact H.zero_mem)
  have h7 := H.add_mem (hD _ _ h4) hlm
  rw [sub_add_sub_cancel] at h7
  exact hP _ _ _ _ h3 h5 h7

lemma bd_of_mono {D : GL (Fin n) k} (hD : LarsenPink.Mono D 1) : IsCosetBlockDiagonal H D := fun i j h => by
  have e : i = j := by
    by_contra hne
    exact h (hD i j hne)
  rw [e, sub_self]
  exact H.zero_mem
end mat

end DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks.GeometricMonodromyLift

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma pi_geo {a : Kb ≃ₐ[Qb] Kb} (ha : a ∈ GaloisGroupFixing Qb Kb tt) : Geo (tg a) := lineGeometric_geo (geo_of_pi ha)

lemma geo_tt {g : GK} (h : Geo g) : ∃ a : Kb ≃ₐ[Qb] Kb, a ∈ GaloisGroupFixing Qb Kb tt ∧ tg a = g := by
  have hc : ∀ x : Qb, g (algebraMap Qb Kb x) = algebraMap Qb Kb x := fun x => by
    rw [← constEmbed_eq_algebraMap, h.1 x]; rfl
  exact ⟨AlgEquiv.ofRingEquiv (f := g) hc, h.2, by ext x; rfl⟩

lemma geo_in (P : IsDworkParameterAnyRank N n u) {g : GK} (h : Geo g) : ScalesParameterByRootOfUnity N n u g := DworkMonodromySubgroups.geo_g0 P h

lemma geometric_of_isGeometricInertiaAt {t0 : Qb} {q : MoretBaillyTheory.PlaceOverPoint₂ t0} {g : GK} (h : IsGeometricInertiaAt q g) : Geo g :=
  ⟨fun x => h.1.2 x (Set.mem_univ _), h.2⟩

lemma g0_inv (P : IsDworkParameterAnyRank N n u) {g : GK} (h : ScalesParameterByRootOfUnity N n u g) : ScalesParameterByRootOfUnity N n u g⁻¹ :=
  (DworkMonodromySubgroups.G0 N n u P).inv_mem h

lemma conjMonodromy_eq_of_mem_groupZero (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X0 : GL (Fin n) (kl p)) {g : GK} (h : ScalesParameterByRootOfUnity N n u g) :
    mm F X0 g = DworkMonodromySubgroups.rr P F X0 ⟨g, h⟩ := rfl

lemma conjMonodromy_one (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X0 : GL (Fin n) (kl p)) : mm F X0 1 = 1 :=
  map_one (DworkMonodromySubgroups.rr P F X0)

lemma conjMonodromy_inv (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X0 : GL (Fin n) (kl p)) {g : GK} (h : ScalesParameterByRootOfUnity N n u g) :
    mm F X0 g⁻¹ = (mm F X0 g)⁻¹ :=
  map_inv (DworkMonodromySubgroups.rr P F X0) (⟨g, h⟩ : DworkMonodromySubgroups.G0 N n u P)

lemma residualRep_inertia_eq_one_of_pow_ne_one (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {a : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ^ N ≠ 1) {g : GK}
    (hg : IsGeometricInertiaAt q g) : F.rhob g = 1 := by
  have hN : 0 < N := by have := P.three; omega
  have hG := geo_in P (geometric_of_isGeometricInertiaAt hg)
  have hd : MoretBaillyTheory.DecOn q g Set.univ ((1 : G) : Qb → Qb) := hg.1
  by_cases h0 : a = 0
  · subst h0
    obtain ⟨X, hX⟩ := F.spec0 q
    have h1 : (1 : G) ∈ Gal (K0 N n u) := (Gal (K0 N n u)).one_mem
    have hv : F.V0 1 1 = 1 := by
      have e := F.v0mul 1 1 1 1 h1 h1 (one_pow _) (one_pow _)
      have e1 : (1 : G) * 1 = 1 := mul_one _
      have e2 : (1 : Qb) * (1 : G) 1 = 1 := by simp
      rw [e1, e2] at e
      exact (left_eq_mul.1 e)
    rw [hX g 1 1 hG hd (by rw [constEmbed_one, one_mul]; exact hg.2), hv]
    simp
  · obtain ⟨X, hX⟩ := F.spec a q h0 ha
    rw [hX g 1 hG hd, red_one F hN _ _ (inv_ne_zero (pow_ne_zero _ h0)) (by
      rw [one_pow]; intro h; exact ha (by rw [← inv_inj, ← h, inv_one]))]
    simp

lemma exists_place_of_isPlaceOver {a : Qb} {O : ValuationSubring Kb} (hO : IsPlaceOver Qb Kb tt a O) : ∃ q : MoretBaillyTheory.PlaceOverPoint₂ a, q.O = O := by
  obtain ⟨hc, ht, hv⟩ := hO
  have hc' : ∀ c, kc c ∈ O.toSubring := fun c => by rw [constEmbed_eq_algebraMap]; exact hc c
  have hA : ∀ q : Qb[X], algebraMap Qb[X] Kb q ∈ O := algebraMap_polynomial_mem_subring₃ O.toSubring hc' ht
  refine MoretBaillyTheory.FunctionFieldPlaceExtension.exists_place_of_valuationSubring a O hA ((ValuationSubring.mem_nonunits_iff O).2 ?_)
  have : algebraMap Qb[X] Kb (X - C a) = tt - algebraMap Qb Kb a := by
    rw [map_sub, ← constEmbed_eq_algebraMap]; rfl
  show O.valuation (algebraMap Qb[X] Kb (X - C a)) < 1
  rw [this]
  exact hv

theorem geo_mem (aff : AffineLineSimplyConnected) (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X0 : GL (Fin n) (kl p))
    (B : Subgroup (GL (Fin n) (kl p)))
    (hN : ∀ g, Geo g → ∀ b ∈ B, mm F X0 g * b * (mm F X0 g)⁻¹ ∈ B)
    (hq : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → mm F X0 g ∈ B) :
    ∀ g, Geo g → mm F X0 g ∈ B := by
  have inG : ∀ {a : Kb ≃ₐ[Qb] Kb}, a ∈ GaloisGroupFixing Qb Kb tt → ScalesParameterByRootOfUnity N n u (tg a) := fun h => geo_in P (pi_geo h)
  let Hs : Subgroup (Kb ≃ₐ[Qb] Kb) :=
    { carrier := {a | a ∈ GaloisGroupFixing Qb Kb tt ∧ mm F X0 (tg a) ∈ B}
      one_mem' := ⟨(GaloisGroupFixing Qb Kb tt).one_mem, by rw [toClosureAut_one, conjMonodromy_one P]; exact B.one_mem⟩
      mul_mem' := fun {a b} ha hb => ⟨(GaloisGroupFixing Qb Kb tt).mul_mem ha.1 hb.1, by
        rw [tg_map_mul, monodromyMatrix_mul F X0 (inG ha.1) (inG hb.1)]; exact B.mul_mem ha.2 hb.2⟩
      inv_mem' := fun {a} ha => ⟨(GaloisGroupFixing Qb Kb tt).inv_mem ha.1, by
        have e : tg a⁻¹ = (tg a)⁻¹ := rfl
        rw [e, conjMonodromy_inv P F X0 (inG ha.1)]; exact B.inv_mem ha.2⟩ }
  obtain ⟨S, hS⟩ := F.cont
  have hone : ∀ {a : Kb ≃ₐ[Qb] Kb}, a ∈ GaloisGroupFixing Qb Kb tt → F.rhob (tg a) = 1 → a ∈ Hs := fun {a} ha h1 =>
    ⟨ha, by
      show X0⁻¹ * F.rhob (tg a) * X0 ∈ B
      rw [h1, mul_one, inv_mul_cancel]; exact B.one_mem⟩
  have key : GaloisGroupFixing Qb Kb tt ≤ Hs := by
    refine aff Hs S (fun a ha => ha.1) ?_ ?_ ?_
    · intro g hg h hh
      refine ⟨(GaloisGroupFixing Qb Kb tt).mul_mem ((GaloisGroupFixing Qb Kb tt).mul_mem hg hh.1) ((GaloisGroupFixing Qb Kb tt).inv_mem hg), ?_⟩
      have e : tg (g * h * g⁻¹) = tg g * tg h * (tg g)⁻¹ := rfl
      rw [e, monodromyMatrix_mul F X0 ((DworkMonodromySubgroups.G0 N n u P).mul_mem (inG hg) (inG hh.1)) (g0_inv P (inG hg)),
        monodromyMatrix_mul F X0 (inG hg) (inG hh.1), conjMonodromy_inv P F X0 (inG hg)]
      exact hN _ (pi_geo hg) _ hh.2
    · intro g hg hf
      have h1 := hS (tg g) 1 (inG hg) (DworkMonodromySubgroups.G0 N n u P).one_mem hf
      have h2 : F.rhob 1 = 1 := by
        have e := F.mul 1 1 (DworkMonodromySubgroups.G0 N n u P).one_mem (DworkMonodromySubgroups.G0 N n u P).one_mem
        rw [mul_one] at e
        exact left_eq_mul.1 e
      exact hone hg (h1.trans h2)
    · intro a O hP g hg
      obtain ⟨q, rfl⟩ := exists_place_of_isPlaceOver hP
      have hd : IsGeometricInertiaAt q (tg g) := ⟨⟨fun z => hg.2.1 z, fun c _ => algEquiv_constEmbed g c⟩, hg.1⟩
      by_cases ha : a ^ N = 1
      · exact ⟨hg.1, hq a q _ ha hd⟩
      · exact hone hg.1 (residualRep_inertia_eq_one_of_pow_ne_one P F q ha hd)
  intro g hg
  obtain ⟨a, ha, rfl⟩ := geo_tt hg
  exact (key ha).2

end DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks.GeometricMonodromyLift

variable {N n u p : ℕ} [Fact p.Prime] [NeZero n] {j : Qb →+* Ql p} {J : Jac p j}

lemma geo_bd (aff : AffineLineSimplyConnected) (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X0 : GL (Fin n) (kl p))
    (H : AddSubgroup (Fin n)) (hB : ∀ g, ScalesParameterByRootOfUnity N n u g → Q.BlockP H (mm F X0 g))
    (hq : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → IsCosetBlockDiagonal H (mm F X0 g)) :
    ∀ g, Geo g → IsCosetBlockDiagonal H (mm F X0 g) := by
  have hfin := DworkMonodromySubgroups.fin_range P F X0
  have hr : ∀ {g}, ScalesParameterByRootOfUnity N n u g → mm F X0 g ∈ (DworkMonodromySubgroups.rr P F X0).range := fun h => ⟨⟨_, h⟩, rfl⟩
  let B : Subgroup (GL (Fin n) (kl p)) :=
    { carrier := {x | x ∈ (DworkMonodromySubgroups.rr P F X0).range ∧ IsCosetBlockDiagonal H x}
      one_mem' := ⟨Subgroup.one_mem _, bd_one⟩
      mul_mem' := fun ha hb => ⟨Subgroup.mul_mem _ ha.1 hb.1, bd_mul ha.2 hb.2⟩
      inv_mem' := fun {x} ha => ⟨Subgroup.inv_mem _ ha.1, bd_inv ha.2
        ((DworkMonodromySubgroups.rr P F X0).range.subtype.isOfFinOrder
          (isOfFinOrder_of_finite (⟨x, ha.1⟩ : (DworkMonodromySubgroups.rr P F X0).range)))⟩ }
  intro g hg
  refine (geo_mem aff P F X0 B (fun g hg b hb => ?_) (fun t0 q g h1 h2 => ?_) g hg).2
  · have hG := geo_in P hg
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (hr hG) hb.1) (Subgroup.inv_mem _ (hr hG)), ?_⟩
    refine bd_conj (hB g hG) ?_ hb.2
    rw [← conjMonodromy_inv P F X0 hG]
    exact hB _ (g0_inv P hG)
  · exact ⟨hr (geo_in P (geometric_of_isGeometricInertiaAt h2)), hq t0 q g h1 h2⟩

lemma over_bd (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (hA : IsAdaptedBasisAtZero F p0 X0) {H : AddSubgroup (Fin n)} (hG : ∀ g, Geo g → IsCosetBlockDiagonal H (mm F X0 g)) {g : GK}
    (hg : ScalesParameterByRootOfUnity N n u g) (ho : Over g 1) : IsCosetBlockDiagonal H (mm F X0 g) := by
  have hN : 0 < N := by have := P.three; omega
  obtain ⟨σ, a, z, hσ, -, -, hz, ht⟩ := id hg
  obtain ⟨d, hd, hdd, hdt⟩ := exists_dec hN p0 hz
  have hdG : ScalesParameterByRootOfUnity N n u (tg d) := ⟨1, 1, z, toClosureAut_over_one d, DworkMonodromySubgroups.memPowersMod_one₆ P, DworkMonodromySubgroups.actsOnRootsOfUnityByPow_one₃ P, hz, hdt⟩
  have hgeo : Geo ((tg d)⁻¹ * g) := by
    refine ⟨fun x => ?_, ?_⟩
    · show (tg d)⁻¹ (g (kc x)) = kc x
      have e : g (kc x) = kc x := ho x
      have e2 : tg d (kc x) = kc x := algEquiv_constEmbed d x
      rw [e]
      conv_lhs => rw [← e2]
      exact DworkMonodromySubgroups.inv_ap _ _
    · show (tg d)⁻¹ (g tt) = tt
      have e : g tt = tg d tt := by rw [ht, tg_apply_eq, hdt]
      rw [e]
      exact DworkMonodromySubgroups.inv_ap _ _
  have e := monodromyMatrix_mul F X0 hdG (geo_in P hgeo)
  rw [mul_inv_cancel_left] at e
  rw [e, mm_eq_rd_V0_at_zero hA hdG hdd hdt]
  exact bd_mul (bd_of_mono (mono_v0 F hz)) (hG _ hgeo)

end DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy

namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy

theorem monodromyNotImprimitive_of_simplyConnected (aff : AffineLineSimplyConnected) (ca : InertiaFixesBlocks) (tv : BlockDiagonalMonodromyCriterion) (c1 : GeometricMonodromyNotDiagonal) : MonodromyNotImprimitive := by
  intro N n u p _ _ j J F p0 X0 H P hp norms_le_uniformBound hPL hA hH hB
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  by_cases hex : ∃ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 ∧ IsGeometricInertiaAt q g ∧
      ∃ i i' : Fin n, (X0⁻¹ * F.rhob g * X0).val i i' ≠ 0 ∧ i - i' ∉ H
  · obtain ⟨t0, q, g, h1, h2, h3⟩ := hex
    exact ca N n u p j J F p0 X0 H P hpN hPL hA hB t0 q g h1 h2 h3
  have hbd : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → IsCosetBlockDiagonal H (mm F X0 g) :=
    fun t0 q g h1 h2 i i' hne => by
      by_contra hi
      exact hex ⟨t0, q, g, h1, h2, i, i', hne, hi⟩
  have hGb := geo_bd aff P F X0 H hB hbd
  have hC := tv N n u p j J F p0 X0 H P hpN hPL hA hH hB fun g hg ho => over_bd P F hA hGb hg ho
  have hD := geo_mem aff P F X0 ⊥ (fun g _ b hb => by
      rw [Subgroup.mem_bot] at hb ⊢
      rw [hb, mul_one, mul_inv_cancel])
    (fun t0 q g h1 h2 => by
      rw [Subgroup.mem_bot]
      show X0⁻¹ * F.rhob g * X0 = 1
      rw [hC t0 q g h1 h2, mul_one, inv_mul_cancel])
  refine c1 N n u p j J F p0 X0 P hp norms_le_uniformBound hA fun g hg i i' hi => ?_
  have e : X0⁻¹ * F.rhob g * X0 = 1 := Subgroup.mem_bot.1 (hD g hg)
  rw [e]
  exact Matrix.one_apply_ne hi

end DworkFamily.DworkMonodromyAllRanks

end
end
section

namespace DworkFamily.DworkMonodromyAllRanks
theorem geometricMonodromyNotDiagonal_holds : GeometricMonodromyNotDiagonal := geometricMonodromyNotDiagonal_of_charSum charSumIdentityAnyRank_holds dworkCharacterSumEvaluation_holds
theorem monodromyNotImprimitive_holds : MonodromyNotImprimitive := monodromyNotImprimitive_of_simplyConnected affineLineSimplyConnected_holds inertiaFixesBlocks_holds blockDiagonalMonodromyCriterion_holds geometricMonodromyNotDiagonal_holds
theorem big_monodromy_any_rank : BigMonodromyAnyRank := dwork_big_image_of_specialLinear_blocks gtX monodromyNotImprimitive_holds
theorem big2qX : BigMonodromyGoursatAnyRank := big2qX_of gtX monodromyNotImprimitive_holds DworkFamily.M.goursatSimpleFactor_holds
theorem goursat_structure_any_rank (geo : DworkFamily.DeterminantClassAllRanks.GeometricDetClassTrivialAnyRank) : DworkFamily.FontaineMazurAllRanks.DworkBigImageGoursat := goursat_structure_of_big_monodromy big2qX geo
end DworkFamily.DworkMonodromyAllRanks

end
