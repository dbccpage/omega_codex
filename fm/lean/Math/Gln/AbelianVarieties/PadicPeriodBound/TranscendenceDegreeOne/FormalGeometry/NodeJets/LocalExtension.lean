import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets

open Filter Topology Matrix NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open PeriodBoundConeSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem gm_ext {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ) [NumberField K] (f : K →+* ℂ_[p]) : ∃ io : ℂ →+* ℂ_[p], ∀ x : K, io x = f x := by
  letI := f.toAlgebra
  have : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K ℂ_[p]
  have c1 : Cardinal.continuum ≤ Cardinal.mk ℂ_[p] := continuum_le_cardinal_of_nontriviallyNormedField _
  have le : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht Cardinal.mk_le_aleph0 (Cardinal.aleph0_lt_continuum.trans_le c1)]
    exact (Cardinal.mk_set_le s).trans (Cardinal.mk_complex.trans_le c1)
  obtain ⟨e⟩ := le
  have ai := ht.1.comp e e.injective
  let A := Algebra.adjoin K (Set.range ((↑) : s → ℂ))
  let φ : A →ₐ[K] ℂ_[p] := (MvPolynomial.aeval (Subtype.val ∘ e)).comp hs.1.aevalEquiv.symm.toAlgHom
  have inj : Function.Injective φ := fun a b h => hs.1.aevalEquiv.symm.injective (algebraicIndependent_iff_injective_aeval.1 ai h)
  letI := φ.toRingHom.toAlgebra
  have := hs.isAlgebraic
  have : FaithfulSMul A ℂ_[p] := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  exact ⟨(IsAlgClosed.lift (R := A) (S := ℂ) (M := ℂ_[p])).toRingHom, fun x =>
    ((IsAlgClosed.lift (R := A) (S := ℂ) (M := ℂ_[p])).commutes (algebraMap K A x)).trans (φ.commutes x)⟩

section
variable {L : Type} [Field L] [NumberField L] (v : Plc L)
theorem gm_ne : v.I ≠ ⊥ := fun h => by
  have := v.mem
  rw [h, Ideal.mem_bot] at this
  exact v.p.2.ne_zero (by exact_mod_cast this)
theorem gm_char : CharP v.k v.p.1 := (CharP.charP_iff_prime_eq_zero v.p.2).2 (by
  rw [← map_natCast v.ρ]; exact Ideal.Quotient.eq_zero_iff_mem.2 v.mem)
theorem gm_dvd (w : ℕ) : ∀ m : ℤ, (m : 𝓞 L) ∈ v.I ^ w → (v.p.1 : ℤ) ^ w ∣ m := by
  have := gm_char v
  have pr : Prime v.I := Ideal.prime_of_isPrime (gm_ne v) v.max.isPrime
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 v.mem
  have nJ : ¬v.I ∣ J := fun h => v.unr (Ideal.dvd_span_singleton.1 (by rw [hJ, sq]; exact mul_dvd_mul_left _ h))
  induction w with
  | zero => simp
  | succ w ih =>
    intro m h
    obtain ⟨m, rfl⟩ : (v.p.1 : ℤ) ∣ m := (CharP.intCast_eq_zero_iff v.k _ m).1 (by
      rw [← map_intCast v.ρ]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_self w.succ_ne_zero h))
    rw [← Ideal.dvd_span_singleton, Int.cast_mul, Int.cast_natCast, ← Ideal.span_singleton_mul_span_singleton, hJ, pow_succ', mul_assoc,
      mul_dvd_mul_iff_left pr.ne_zero] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih m (Ideal.dvd_span_singleton.1 (pr.pow_dvd_of_dvd_mul_left w nJ h)))
theorem gm_int (h : Nat.card v.k = v.p.1) (w : ℕ) (a : 𝓞 L) : ∃ m : ℤ, a - m ∈ v.I ^ w := by
  have := gm_char v
  have := v.max.isPrime
  have : Finite v.k := Nat.finite_of_card_ne_zero (h ▸ v.p.2.ne_zero)
  have sj : Function.Surjective (ZMod.castHom dvd_rfl v.k : ZMod v.p.1 →+* v.k) :=
    ((Nat.bijective_iff_injective_and_card _).2 ⟨RingHom.injective _, by rw [h, Nat.card_zmod]⟩).2
  induction w with
  | zero => simp
  | succ w ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨d, e, he, q⟩ := Ideal.exists_mul_add_mem_pow_succ (gm_ne v) ((v.p.1 : 𝓞 L) ^ w) _ (Ideal.pow_mem_pow v.mem w) (fun k => by
      have := Int.le_of_dvd (by have := v.p.2.pos; positivity) (gm_dvd v (w + 1) (v.p.1 ^ w) (by simpa using k))
      exact absurd this (not_le.2 (pow_lt_pow_right₀ (by exact_mod_cast v.p.2.one_lt) w.lt_succ_self))) hm
    obtain ⟨t, ht⟩ := sj (v.ρ d)
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
    rw [map_intCast, ← map_intCast v.ρ] at ht
    refine ⟨m + v.p.1 ^ w * t, ?_⟩
    convert add_mem (pow_succ v.I w ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow v.mem w) (Ideal.Quotient.eq.1 ht.symm)) he using 1
    push_cast; linear_combination -q
theorem gm_hom (h : Nat.card v.k = v.p.1) : ∃ ι : 𝓞 L →+* ℤ_[v.p.1], Function.Injective ι ∧ ∀ a, ‖ι a‖ < 1 ↔ a ∈ v.I := by
  have sj : ∀ w, Function.Surjective (Int.castRingHom (𝓞 L ⧸ v.I ^ w)) := fun w x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨m, hm⟩ := gm_int v h w a
    exact ⟨m, (Ideal.Quotient.eq.2 hm).symm⟩
  let f : ∀ w, 𝓞 L →+* ZMod (v.p.1 ^ w) := fun w => ((Int.castRingHom _).liftOfSurjective (sj w) ⟨Int.castRingHom (ZMod (v.p.1 ^ w)), fun m k =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd m (v.p.1 ^ w)).2 (by
      push_cast; exact gm_dvd v w m (Ideal.Quotient.eq_zero_iff_mem.1 k))⟩).comp (Ideal.Quotient.mk _)
  have f0 : ∀ w, ∀ a ∈ v.I ^ w, f w a = 0 := fun w a k => by simp only [f, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 k, map_zero]
  have f1 : ∀ w (a : 𝓞 L) (m : ℤ), a - m ∈ v.I ^ w → f w a = m := fun w a m k => by simpa [sub_eq_zero] using f0 w _ k
  have f2 : ∀ w a, f w a = 0 → a ∈ v.I ^ w := fun w a k => by
    obtain ⟨m, hm⟩ := gm_int v h w a
    obtain ⟨t, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((f1 w a m hm).symm.trans k)
    simpa using add_mem hm (Ideal.mul_mem_right (t : 𝓞 L) _ (Ideal.pow_mem_pow v.mem w))
  have c : ∀ k1 k2 (hk : k1 ≤ k2), (ZMod.castHom (pow_dvd_pow v.p.1 hk) _).comp (f k2) = f k1 := fun k1 k2 hk => RingHom.ext fun a => by
    obtain ⟨m, hm⟩ := gm_int v h k2 a
    rw [RingHom.comp_apply, f1 _ a m hm, f1 _ a m (Ideal.pow_le_pow_right hk hm), map_intCast]
  have s : ∀ w a, PadicInt.toZModPow w (PadicInt.lift c a) = f w a := fun w a => DFunLike.congr_fun (PadicInt.lift_spec c w) a
  refine ⟨PadicInt.lift c, (injective_iff_map_eq_zero _).2 fun a k => ?_, fun a => ?_⟩
  · rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain v.I v.max.ne_top, Ideal.mem_iInf]
    exact fun w => f2 w a (by rw [← s, k, map_zero])
  · rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← pow_one (v.p.1 : ℤ_[v.p.1]), ← PadicInt.ker_toZModPow, RingHom.mem_ker, s]
    exact ⟨fun k => pow_one v.I ▸ f2 1 a k, fun k => f0 1 a (by rwa [pow_one])⟩
end

theorem local_extension_holds : LocalNodeJetLemma := fun K _ v h => by
  have := gm_char v
  obtain ⟨ι, inj, hι⟩ := gm_hom v h
  let κ : K →+* ℚ_[v.p.1] := IsFractionRing.lift (g := PadicInt.Coe.ringHom.comp ι) (Subtype.val_injective.comp inj)
  have hκ : ∀ a : 𝓞 K, κ a = ι a := fun a => IsFractionRing.lift_algebraMap _ a
  obtain ⟨io, hio⟩ := gm_ext K ((algebraMap ℚ_[v.p.1] ℂ_[v.p.1]).comp κ)
  let O := (PadicInt.subring v.p.1).comap κ
  let φ : O →+* ℤ_[v.p.1] := κ.restrict O (PadicInt.subring v.p.1) fun _ k => k
  let s : ℤ_[v.p.1] →+* WittVector v.p.1 v.k := (WittVector.map (ZMod.castHom dvd_rfl v.k)).comp (WittVector.equiv v.p.1).symm.toRingHom
  have one : ∀ b ∉ v.I, ‖κ b‖ = 1 := fun b k => by
    rw [hκ]; exact (ι b).2.antisymm (not_lt.1 fun q => k ((hι b).1 q))
  have le : ∀ a : 𝓞 K, ‖κ a‖ ≤ 1 := fun a => hκ a ▸ (ι a).2
  refine ⟨{ O := O, mem := fun x => ⟨fun (k : ‖κ x‖ ≤ 1) => ?_, fun ⟨a, b, k, e⟩ => ?_⟩, ρ := WittVector.constantCoeff.comp (s.comp φ), ρ_eq := fun a k => ?_
            s := s.comp φ, s_eq := fun _ => rfl, int := fun x w => ?_, io := io, io_mem := fun x k => ⟨_, (hio ⟨x, k⟩).symm⟩
            io_le := fun x => by rw [hio, RingHom.comp_apply, norm_algebraMap']; rfl }⟩
  · obtain ⟨a, d, e | e⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨v.I, v.max.isPrime, gm_ne v⟩ x
    · exact ⟨a, d, d.2, (mul_comm _ _).trans e⟩
    · refine ⟨d, a, fun q => ?_, (mul_comm _ _).trans e⟩
      have a1 : ‖κ a‖ < 1 := hκ a ▸ (hι a).2 q
      have := (congrArg (fun y => ‖κ y‖) e).trans (one d d.2)
      rw [map_mul, norm_mul] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_right k (norm_nonneg _) a1).ne this
  · have := le a
    rwa [← e, map_mul, norm_mul, one b k, one_mul] at this
  · obtain ⟨m, hm⟩ := gm_int v h 1 a
    rw [pow_one] at hm
    obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 ((hι _).2 hm)
    have e : φ ⟨a, k⟩ = m + v.p.1 * t := Subtype.ext ((hκ a).trans (congrArg _ (by rw [← ht]; simp)))
    let r : ℤ_[v.p.1] →+* v.k := WittVector.constantCoeff.comp s
    refine (congrArg r e).trans (Eq.trans ?_ ((Ideal.Quotient.eq.2 hm).trans (map_intCast v.ρ m)).symm)
    rw [r.map_add, r.map_mul, map_intCast r, map_natCast r, CharP.cast_eq_zero v.k, zero_mul, add_zero]
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec w (φ x))
    have p0 : (v.p.1 : K) ^ w ≠ 0 := pow_ne_zero _ (by exact_mod_cast v.p.2.ne_zero)
    have e : κ ((x - ((φ x).appr w : ℕ)) / v.p.1 ^ w) = t := by
      rw [map_div₀, div_eq_iff ((map_ne_zero κ).2 p0), map_sub, map_pow, map_natCast, map_natCast, mul_comm]
      exact_mod_cast congrArg Subtype.val ht
    exact ⟨(φ x).appr w, ⟨_, show κ _ ∈ PadicInt.subring v.p.1 from e ▸ t.2⟩, Subtype.ext (by
      push_cast; exact (mul_div_cancel₀ _ p0).symm)⟩

end TranscendenceDegreeOne.E
