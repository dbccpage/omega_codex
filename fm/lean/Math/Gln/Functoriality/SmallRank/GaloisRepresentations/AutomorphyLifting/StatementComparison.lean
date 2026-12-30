import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.PolarisedVariant
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.KrasnerCrystalline
section

open NumberField IsDedekindDomain Polynomial Filter DworkFamily.St
noncomputable section
namespace AutomorphyLifting.SplitPrimesAndLiftingRestatement
variable {l n : ℕ} [Fact l.Prime] {F : Fld} [NumberField F]

def plP (F : Fld) [NumberField F] (P : Ideal Zb) (hP : P.IsMaximal) : HeightOneSpectrum (𝓞 F) :=
  haveI : (P.under (𝓞 F)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  ⟨P.under (𝓞 F), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField F)⟩

theorem ex_over (v : RamanujanSelberg.Pl F) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 F) = v.asIdeal := by
  have := v.isMaximal
  obtain ⟨P, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 F) Zb)).1
        (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
  exact ⟨P, h1, h2⟩

theorem ex_p (v : RamanujanSelberg.Pl F) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
  have := v.isMaximal
  have hN : Ideal.absNorm v.asIdeal ≠ 0 := fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 F ⧸ v.asIdeal)
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F ⧸ v.asIdeal) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.absNorm_mem v.asIdeal)
    simpa using this
  have hd : p ∣ Ideal.absNorm v.asIdeal := (CharP.cast_eq_zero_iff _ p _).1 h0
  have hp0 : p ≠ 0 := fun e => hN (by simpa [e] using hd)
  refine ⟨p, (CharP.char_is_prime_or_zero (𝓞 F ⧸ v.asIdeal) p).resolve_right hp0, ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.1
  simpa using CharP.cast_eq_zero (𝓞 F ⧸ v.asIdeal) p

theorem mem_P {P : Ideal Zb} {v : RamanujanSelberg.Pl F} (e : v.asIdeal = P.under (𝓞 F)) {p : ℕ} (h : (p : 𝓞 F) ∈ v.asIdeal) :
    (p : Zb) ∈ P := by
  rw [e] at h
  simpa [Ideal.under, Ideal.mem_comap] using h

theorem exists_finset_off_imp_notMem {T : Set (RamanujanSelberg.Pl F)} (hT : T.Finite) : ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), Off B P →
    v.asIdeal = P.under (𝓞 F) → v ∉ T := by
  classical
  choose pf h1 h2 using ex_p (F := F)
  refine ⟨hT.toFinset.image pf, fun P v o e m => ?_⟩
  exact o (pf v) (Finset.mem_image_of_mem _ (hT.mem_toFinset.2 m)) (h1 v) (mem_P e (h2 v))

theorem ev_off (B : Finset ℕ) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ P : Ideal Zb, v.asIdeal = P.under (𝓞 F) → Off B P := by
  rw [eventually_cofinite]
  refine (((B.filter Nat.Prime).finite_toSet.biUnion (t := fun p : ℕ =>
      {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ Ideal.span {(p : 𝓞 F)}})
      fun p hp => Ideal.finite_factors (I := Ideal.span {(p : 𝓞 F)}) (by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
        exact (Finset.mem_filter.1 hp).2.ne_zero))).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨P, e, o⟩ := hv
  simp only [Off, not_forall] at o
  obtain ⟨p, a, b, c⟩ := o
  refine Set.mem_biUnion (Finset.mem_filter.2 ⟨a, b⟩) (Ideal.dvd_span_singleton.2 ?_)
  rw [e]
  have : algebraMap (𝓞 F) Zb (p : 𝓞 F) ∈ P := by
    rw [map_natCast]
    exact not_not.1 c
  exact this

theorem unif_ex (v : RamanujanSelberg.Pl F) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h0 : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    have := v.valuedAdicCompletion_eq_valuation' π
    rw [h, map_zero, hπ] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v (π : v.adicCompletion F) = _
  rw [v.valuedAdicCompletion_eq_valuation' π, hπ]

theorem sat_unique {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {v : RamanujanSelberg.Pl F} {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra! e
    exact h.ne (funext e)
  have hq : 0 < RamanujanSelberg.q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
  refine RamanujanSelberg.HeckeCosetSatake.vieta (ha.1.trans hb.1.symm) fun i hi => ?_
  have hi' : i ≤ n := ha.1 ▸ hi
  have e := (ha.2.2 ϖ hϖ i hi' g).symm.trans (hb.2.2 ϖ hϖ i hi' g)
  have h2 : (√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) ≠ 0 := by
    refine pow_ne_zero _ ?_
    exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  exact mul_left_cancel₀ h2 (mul_right_cancel₀ hg e)

theorem aut_of {ι : Ql l ≃+* ℂ} {u : ℕ} {ρ : Rep l n} [IsCMField F] (h : AutomorphyLifting.LiftingStatements.Aut F ι u ρ) : AutomorphyLiftingRestated.Aut F ι u ρ := by
  obtain ⟨hn, φ, hφ, c, i, B, m⟩ := h
  refine ⟨hn, φ, hφ, c, i, ?_⟩
  filter_upwards [ev_off (F := F) B] with v hv
  obtain ⟨P0, h0, e0⟩ := ex_over v
  obtain ⟨a, s, -⟩ := m P0 v h0 (hv P0 e0.symm) e0.symm
  refine ⟨a, s, fun P hP e g hg => ?_⟩
  obtain ⟨a', s', t⟩ := m P v hP (hv P e) e
  obtain rfl := sat_unique hφ s s'
  exact t g hg

theorem img_sub {G M : Type*} [Group G] [Group M] (K : Subgroup G) (f : G → M)
    (hf : ∀ g ∈ K, ∀ h ∈ K, f (g * h) = f g * f h) : ∃ T : Subgroup M, (T : Set M) = f '' K := by
  refine ⟨(MonoidHom.mk' (fun x : K => f x) fun a b => hf a a.2 b b.2).range, ?_⟩
  ext x
  simp [MonoidHom.mem_range]

theorem adequate_coe_of_adequate_restated {T : Subgroup (GL (Fin n) (AutomorphyLifting.LiftingStatements.ladicResidueField l))} (h : AutomorphyLiftingRestated.Adequate T) :
    AutomorphyLifting.LiftingStatements.Adequate (T : Set (GL (Fin n) (AutomorphyLifting.LiftingStatements.ladicResidueField l))) where
  h1 c hc g hg := by
    have e := congrArg (fun φ : T →* Multiplicative (AutomorphyLifting.LiftingStatements.ladicResidueField l) => φ ⟨g, hg⟩)
      (h.1 (MonoidHom.mk' (fun x : T => Multiplicative.ofAdd (c x)) fun a b => by
        show Multiplicative.ofAdd (c (a.1 * b.1)) = _
        rw [hc _ a.2 _ b.2]
        rfl))
    exact Multiplicative.ofAdd.injective e
  h1_adjoint c hc := by
    obtain ⟨m, hm⟩ := h.2.1 (fun x => c x) fun g k => by
      obtain ⟨a, e⟩ := hc _ g.2 _ k.2
      exact ⟨a, by simp [Subgroup.coe_mul, e]⟩
    refine ⟨m, fun g hg => ?_⟩
    obtain ⟨t, e⟩ := hm ⟨g, hg⟩
    exact ⟨t, by rw [← e]; abel⟩
  span := by
    rw [eq_top_iff, ← h.2.2]
    refine Submodule.span_mono ?_
    rintro x ⟨g, hg, c, rfl⟩
    exact ⟨g, hg, (Nat.Prime.coprime_iff_not_dvd Fact.out).1 c.symm, rfl⟩

end AutomorphyLifting.SplitPrimesAndLiftingRestatement
end
end
section

open NumberField IsDedekindDomain Polynomial Filter DworkFamily.St
noncomputable section
namespace AutomorphyLifting.SplitPrimesAndLiftingRestatement
variable {l n : ℕ} [Fact l.Prime] {F : Fld} [NumberField F]

theorem red_mul {r : AbsGaloisRat → GL (Fin n) (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing l)} (hr : IsRep F (AutomorphyLifting.LiftingStatements.gen r)) {g h : AbsGaloisRat} (hg : g ∈ Gal F)
    (hh : h ∈ Gal F) : AutomorphyLifting.LiftingStatements.red r (g * h) = AutomorphyLifting.LiftingStatements.red r g * AutomorphyLifting.LiftingStatements.red r h := by
  have e : r (g * h) = r g * r h := by
    have t : Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing l).subtype (r (g * h)) =
        Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing l).subtype (r g) *
          Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing l).subtype (r h) := hr.1 g hg h hh
    rw [← map_mul] at t
    exact Units.ext (Matrix.map_injective (f := (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing l).subtype) Subtype.val_injective (congrArg Units.val t))
  simp [AutomorphyLifting.LiftingStatements.red, e]

theorem adequate_of₂ {r : AbsGaloisRat → GL (Fin n) (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing l)} (hr : IsRep F (AutomorphyLifting.LiftingStatements.gen r))
    (h : AutomorphyLiftingRestated.Adequate (Subgroup.closure (AutomorphyLiftingRestated.bar r '' (Gal (F ⊔ cyc l) : Subgroup AbsGaloisRat)))) :
    AutomorphyLifting.LiftingStatements.Adequate (AutomorphyLifting.LiftingStatements.red r '' (Gal F ⊓ Gal (cyc l) : Subgroup AbsGaloisRat)) := by
  obtain ⟨T, hT⟩ := img_sub (Gal F ⊓ Gal (cyc l)) (AutomorphyLifting.LiftingStatements.red r) fun g hg k hk => red_mul hr hg.1 hk.1
  have e : (Gal (F ⊔ cyc l) : Subgroup AbsGaloisRat) = Gal F ⊓ Gal (cyc l) := IntermediateField.fixingSubgroup_sup
  rw [← hT]
  apply adequate_coe_of_adequate_restated
  rw [e] at h
  have e2 : AutomorphyLiftingRestated.bar r '' ((Gal F ⊓ Gal (cyc l) : Subgroup AbsGaloisRat) : Set AbsGaloisRat) = (T : Set _) := hT.symm
  rw [e2, Subgroup.closure_eq] at h
  exact h

theorem hyp_of [IsCMField F] {ι : Ql l ≃+* ℂ} {f : RamanujanSelberg.Form F} {r : AbsGaloisRat → GL (Fin f.n) (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing l)}
    (S : AutomorphyLiftingRestated.Setting F ι f r) : AutomorphyLifting.LiftingStatements.Hyp F ι f r where
  reg := S.reg
  conjSelfDual₂ := S.conjSelfDual₂
  rep := S.rep
  pol := S.pol
  unr := by
    obtain ⟨B, hB⟩ := exists_finset_off_imp_notMem (eventually_cofinite.1 S.unr)
    exact ⟨B, fun P hP o g hg => not_not.1 (hB P (plP F P hP) o rfl) P hP rfl g hg⟩
  cong := by
    obtain ⟨B, hB⟩ := exists_finset_off_imp_notMem (eventually_cofinite.1 S.cong)
    refine ⟨B, fun P v hP o e => ?_⟩
    obtain ⟨a, s, t⟩ := not_not.1 (hB P v o e)
    refine ⟨a, s, fun g hg i => ?_⟩
    rw [Polynomial.coeff_map]
    exact t P hP e g hg i
  adequate₂ := adequate_of₂ S.rep S.adequate₃

theorem restated_liftG_of_liftG (h : AutomorphyLifting.LiftingStatements.AutomorphyLiftingFiniteInertia) : AutomorphyLiftingRestated.LiftG := by
  intro F _ _ l _ ι f r u a S hu hl h2 ha hin hc
  refine aut_of (h l u a F ι f r (lt_of_lt_of_le one_lt_two S.two) hu hl ha ?_ (hyp_of S) hin ?_)
  · intro e z hz
    obtain ⟨x, hx⟩ := h2 e
    have hx' : (x : Qb) ^ 2 = -1 := by exact_mod_cast congrArg (fun y : F => (y : Qb)) hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hz.trans hx'.symm) with e | e
    · exact e ▸ x.2
    · exact e ▸ F.neg_mem x.2
  · intro P hP hlP
    refine ⟨AutomorphyLifting.KrasnerCrystalline.krasner F hP hlP r fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨⟨H, -, c⟩, -⟩ := hc P j hj
      exact ⟨H, c⟩
    · obtain ⟨-, d, t⟩ := hc P j hj
      have e : (fun k : ℕ => a + (u : ℤ) * k) = fun i : ℕ => a + i * u := by
        funext k
        ring
      refine ⟨d, ?_⟩
      rw [e]
      exact t 1

theorem restated_liftB_of_liftB (h : AutomorphyLifting.LiftingStatements.AutomorphyLiftingWeightZeroSplit) : AutomorphyLiftingRestated.LiftB := fun n hn => by
  obtain ⟨C, hC⟩ := h n
  refine ⟨C, fun F _ _ l _ ι f r e hl hs S hi ho hc => ?_⟩
  subst e
  refine aut_of (hC l F ι f r rfl (by omega) hl ?_ (hyp_of S) hi ho ?_)
  · exact fun P hP m => dec_le F Fact.out hs hP m
  · intro P hP m j hj
    obtain ⟨c, t⟩ := hc P j hj
    obtain ⟨M, a, b⟩ := t 1
    exact ⟨c, PadicHodge.W.deRham_of_crystalline c, M, a, b⟩

end AutomorphyLifting.SplitPrimesAndLiftingRestatement

theorem AutomorphyLifting.LiftingStatements.automorphyLiftingRestated_of_lift (h : AutomorphyLifting.LiftingStatements.Lift) : AutomorphyLiftingRestated.LiftG ∧ AutomorphyLiftingRestated.LiftB :=
  ⟨AutomorphyLifting.SplitPrimesAndLiftingRestatement.restated_liftG_of_liftG h.1, AutomorphyLifting.SplitPrimesAndLiftingRestatement.restated_liftB_of_liftB h.2⟩

end
end
