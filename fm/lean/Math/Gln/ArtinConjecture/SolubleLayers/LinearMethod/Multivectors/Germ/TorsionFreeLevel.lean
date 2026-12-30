import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.LayerLemmas
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam NumberField IsDedekindDomain Filter
variable {B : ArtinGalois.Fam.Base} (D : Datum B) {k l : DworkFamily.St.Fld}

theorem liesOver_iff_eq [NumberField k] {v w : RamanujanSelberg.Pl k} : PlaceLiesAbove w v ↔ w = v := by
  obtain ⟨w, rfl⟩ := Main.LayerFamilies.place_surjective₃ w
  rw [Main.LayerFamilies.place_lies_over_iff le_rfl, eq_comm]

theorem natCast_mem_asIdeal_iff_of_liesOver₃ {v : RamanujanSelberg.Pl k} {w : RamanujanSelberg.Pl l} (h : PlaceLiesAbove w v) (n : ℕ) : ↑n ∈ w.asIdeal ↔ ↑n ∈ v.asIdeal := by
  obtain ⟨P, -, a, b⟩ := h
  rw [← a, ← b, Ideal.mem_comap, Ideal.mem_comap, map_natCast, map_natCast]

section
variable {F : Type} [Field F] [NumberField F] {v w : RamanujanSelberg.Pl F}
theorem ext_place (f : v.adicCompletion F →+* w.adicCompletion F) (c : Continuous f)
    (h : ∀ a : F, f (FinitePlace.embedding v a) = FinitePlace.embedding w a) : v = w :=
  HeightOneSpectrum.ext <| v.isMaximal.eq_of_le w.isPrime.ne_top fun x m => by
    rw [← FinitePlace.norm_lt_one_iff_mem (K := F), ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at m ⊢
    simpa only [Function.comp_def, map_pow, h, map_zero] using (c.tendsto _).comp m

theorem ext_id (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf v)) (h : ∀ a : F, e.f (algebraMap _ _ a) = algebraMap _ _ a) (x) : e.f x = x ∧ e.nm x = x := by
  obtain ⟨f, c, _, _⟩ := e
  obtain rfl : f = .id _ := DFunLike.ext' ((v.denseRange_algebraMap F).equalizer c continuous_id (funext h))
  exact ⟨rfl, DFunLike.congr_fun (Algebra.norm_self (R := (LocalCorrespondence.lf v).K)) x⟩
end

theorem exists_free : ∃ v : RamanujanSelberg.Pl D.F, ↑B.p ∉ v.asIdeal ∧ ∀ i n, D.q i n ≠ v := by
  have hp := B.fp.out
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((B.p + 1) ^ Module.finrank ℤ (𝓞 D.F)) hp.one_lt
  obtain ⟨M, hM⟩ := Finite.exists_le fun x : Fin D.r × Fin k => Ideal.absNorm (D.q x.1 x.2).asIdeal
  obtain ⟨q, big, pr, e⟩ := Nat.forall_exists_prime_gt_and_modEq (M + B.p) (q := B.p ^ k) (a := B.p + 1) (NeZero.ne _) (.pow_right _ (by simp))
  have nq : Ideal.absNorm (.span {(q : 𝓞 D.F)}) = q ^ Module.finrank ℤ (𝓞 D.F) := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap]; simp
  obtain ⟨I, mx, le⟩ := Ideal.exists_le_maximal (.span {(q : 𝓞 D.F)}) fun h =>
    (Nat.one_lt_pow Module.finrank_pos.ne' pr.one_lt).ne' (nq.symm.trans (Ideal.absNorm_eq_one_iff.2 h))
  have m := le (Ideal.mem_span_singleton_self _)
  obtain ⟨f, fl, ef⟩ := (Nat.dvd_prime_pow pr).1 (nq ▸ Ideal.absNorm_dvd_absNorm_of_le le)
  have f0 : f ≠ 0 := fun h => mx.ne_top (Ideal.absNorm_eq_one_iff.1 (by rw [ef, h, pow_zero]))
  refine ⟨⟨I, mx.isPrime, fun h => by simp [h, pr.ne_zero] at m⟩, fun h => ?_, fun i n h => ?_⟩
  · obtain ⟨a, b, c⟩ := ((Nat.coprime_primes pr hp).2 (by omega)).cast (R := 𝓞 D.F)
    exact mx.ne_top (I.eq_top_iff_one.2 (c ▸ I.add_mem (I.mul_mem_left _ m) (I.mul_mem_left _ h)))
  have h : Ideal.absNorm (D.q i n).asIdeal = q ^ f := by rw [h, ef]
  obtain lt | ge := lt_or_ge n k
  · have := ((Nat.le_self_pow f0 q).trans h.ge).trans (hM (i, ⟨n, lt⟩)); omega
  have := D.qnorm i n
  rw [h, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at this
  have a := Nat.one_lt_pow f0 (Nat.succ_lt_succ hp.pos)
  have b := (Nat.pow_le_pow_right B.p.succ_pos fl).trans_lt hk
  exact a.ne' (((e.pow f).symm.trans (this.of_dvd (pow_dvd_pow _ ge))).eq_of_lt_of_lt b (a.trans b))

structure Alt where
  S0 : Finset (RamanujanSelberg.Pl D.F)
  sub : D.S0 ⊆ S0
  qS : ∀ i n, D.q i n ∉ S0
  nn : Ideal (𝓞 D.F)
  hnn : nn ≠ ⊥

variable {D} in
abbrev Alt.datum (a : Alt D) : Datum B := { D with S0 := a.S0, hS0 := fun v h => a.sub (D.hS0 v h), qS := a.qS, nn := a.nn, hnn := a.hnn }

theorem exists_alt : ∃ a : Alt D, a.datum.SatisfiesStandingConditions ∧ ∀ u : RamanujanSelberg.Pl D.F, ↑B.p ∈ u.asIdeal → ¬ a.nn ≤ u.asIdeal := by
  classical
  obtain ⟨v, np, nq⟩ := exists_free D
  let a : Alt D := ⟨insert v D.S0, Finset.subset_insert .., fun i n => by simp [nq, D.qS], _, D.hnn⟩
  have nP : v ∉ D.P := by
    unfold Datum.P; split_ifs
    exacts [fun ⟨w, a, _, b⟩ => np ((natCast_mem_asIdeal_iff_of_liesOver₃ a _).1 ((natCast_mem_asIdeal_iff_of_liesOver₃ b _).2 D.hvv)), id]
  obtain ⟨w, (e : FrobeniusInertiaGalois₂.placeUnder₆ D.F w.ideal = v)⟩ := Main.LayerFamilies.place_surjective₃ v
  obtain ⟨nn, hnn, ok, s⟩ := Main.LayerFamilies.LayerGroundFields.exists_level a.datum w.ideal (Set.mem_of_eq_of_mem e ⟨Finset.mem_insert_self .., nP⟩)
  exact ⟨{ a with nn, hnn }, ok, fun u m le => np ((s u le).trans e ▸ m)⟩

set_option synthInstance.maxHeartbeats 200000 in
variable {D} in
def Alt.lies (a : Alt D) : DatumLiesOver D a.datum where
  hF := le_rfl
  reach := .refl
  hP v := ⟨fun h => ⟨v, h, liesOver_iff_eq.2 rfl⟩, fun ⟨u, h, o⟩ => liesOver_iff_eq.1 o ▸ h⟩
  ρ := id
  hR := .of_forall fun n => by
    have : FiniteDimensional ℚ ↥(B.E ⊔ D.F) := .of_injective (IntermediateField.inclusion (sup_le D.hEK D.hFK)).toLinearMap (IntermediateField.inclusion_injective (sup_le D.hEK D.hFK))
    have : NumberField ↥(B.E ⊔ D.F) := ⟨⟩
    refine ⟨fun i => ⟨liesOver_iff_eq.2 rfl, liesOver_iff_eq.2 rfl⟩, fun i v h => ⟨i, rfl, liesOver_iff_eq.1 h⟩, fun _ _ _ => inf_le_right,
      fun i e h => (ext_id (v := D.q i n) e h _).1, fun i y y' t t' e h h' => ?_⟩
    obtain rfl : y' = y := RingOfIntegers.ext (Subtype.ext e)
    exact congrArg (D.lg i n) (Units.ext (h'.trans h.symm))
  ν := MonoidHom.id (WeightGroup D × Dg D)
  cont := continuous_id
  νW := by
    rintro ⟨v', _⟩ ⟨v, _⟩ e h x' x k
    obtain rfl : v = v' := ext_place e.f e.cont h
    obtain rfl : x' = x := Units.ext (Subtype.ext ((ext_id (v := v) e h _).2.symm.trans k))
    rfl
  νD (z : Fin D.r → _) := by
    have : z = fun i => ∑ j with j = i, z j := by simp [Finset.sum_filter]
    exact Prod.ext rfl (congrArg Multiplicative.ofAdd this)

end ArtinSoluble.L.Multivectors.Germ
