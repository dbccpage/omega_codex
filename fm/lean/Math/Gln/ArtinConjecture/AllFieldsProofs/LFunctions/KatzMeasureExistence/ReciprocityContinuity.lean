import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

open ArtinSoluble ArtinSoluble.Z Filter Topology

namespace ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.ReciprocityContinuity

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace} {f : GQ → ℂ_[p]}

theorem isOpen_grp : IsOpen (C.Zeta.grp K : Set GQ) := IntermediateField.fixingSubgroup_isOpen K

theorem isCompact_grp : IsCompact (C.Zeta.grp K : Set GQ) :=
  (Subgroup.isClosed_of_isOpen _ (isOpen_grp (K := K))).isCompact

variable (hf : IsFn (C.Zeta.grp K) S f)

include hf in
omit [NumberField K] in
theorem conj_eq {g h x : GQ} (hg : g ∈ C.Zeta.grp K) (hh : h ∈ C.Zeta.grp K) (hx : x ∈ C.Zeta.grp K) :
    f (g * (h * x * h⁻¹)) = f (g * x) := by
  rw [mul_assoc h, hf.comm g hg h hh (x * h⁻¹) (mul_mem hx (inv_mem hh)), inv_mul_cancel_right]

def stab (f : GQ → ℂ_[p]) (ε : ℝ) (e0 : 0 ≤ ε) : Subgroup (C.Zeta.grp K) where
  carrier := {h | ∀ g ∈ C.Zeta.grp K, ‖f (g * h) - f g‖ ≤ ε}
  one_mem' := fun g _ => by simpa using e0
  mul_mem' := fun {a b} ha hb g hg => by
    rw [← sub_add_sub_cancel _ (f (g * a)), Subgroup.coe_mul, ← mul_assoc]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb _ (mul_mem hg a.2)) (ha g hg))
  inv_mem' := fun {a} ha g hg => by
    have := ha _ (mul_mem hg (inv_mem a.2))
    rwa [inv_mul_cancel_right, norm_sub_rev] at this

variable {ε : ℝ}

include hf in
omit [NumberField K] in
theorem stab_normal (e0 : 0 ≤ ε) : (stab (K := K) f ε e0).Normal :=
  ⟨fun x hx h g hg => by
    simpa [conj_eq hf hg h.2 x.2] using hx g hg⟩

include hf in
omit [NumberField K] in
theorem stab_comm (e0 : 0 ≤ ε) (a b : C.Zeta.grp K) : a * b * a⁻¹ * b⁻¹ ∈ stab (K := K) f ε e0 := fun g hg => by
  have e : g * ((a * b * a⁻¹ * b⁻¹ : C.Zeta.grp K) : GQ) = g * a * ((b : GQ) * ((a : GQ)⁻¹ * (b : GQ)⁻¹)) := by
    simp [mul_assoc]
  rw [e, hf.comm _ (mul_mem hg a.2) _ b.2 _ (mul_mem (inv_mem a.2) (inv_mem b.2)),
    show g * a * ((a : GQ)⁻¹ * (b : GQ)⁻¹ * b) = g by simp [mul_assoc]]
  simpa using e0

include hf in
theorem near_one (e0 : 0 < ε) : ∀ᶠ h : GQ in 𝓝 1, h ∈ C.Zeta.grp K ∧ ∀ g ∈ C.Zeta.grp K, ‖f (g * h) - f g‖ < ε := by
  have key : ∀ g ∈ C.Zeta.grp K, ∀ᶠ z : GQ × GQ in 𝓝 (1, g), ‖f (z.2 * z.1) - f z.2‖ < ε := by
    intro g hg
    have c : ContinuousAt f g := hf.cont.continuousAt ((isOpen_grp (K := K)).mem_nhds hg)
    have c1 : ContinuousAt (fun z : GQ × GQ => f (z.2 * z.1) - f z.2) (1, g) := by
      refine ContinuousAt.sub ?_ (ContinuousAt.comp (f := Prod.snd) c continuousAt_snd)
      refine ContinuousAt.comp (g := f) (f := fun z : GQ × GQ => z.2 * z.1) ?_ (by fun_prop)
      simpa using c
    exact c1.norm.eventually_lt continuousAt_const (by simpa using e0)
  exact ((isOpen_grp (K := K)).eventually_mem (one_mem (C.Zeta.grp K))).and
    ((isCompact_grp (K := K)).eventually_forall_of_forall_eventually key)

include hf in
theorem stab_field (e0 : 0 < ε) : ∃ N : IntermediateField ℚ Qb, FiniteDimensional ℚ N ∧
    ∀ g ∈ N.fixingSubgroup, ∃ m : g ∈ C.Zeta.grp K, (⟨g, m⟩ : C.Zeta.grp K) ∈ stab (K := K) f ε e0.le := by
  obtain ⟨N, hN, sub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (near_one hf e0)
  exact ⟨N, hN, fun g hg => ⟨(sub hg).1, fun g' hg' => ((sub hg).2 g' hg').le⟩⟩

theorem finite_quot {H : Subgroup (C.Zeta.grp K)} {N : IntermediateField ℚ Qb} [FiniteDimensional ℚ N]
    (h : ∀ g ∈ N.fixingSubgroup, ∃ m : g ∈ C.Zeta.grp K, (⟨g, m⟩ : C.Zeta.grp K) ∈ H) : Finite (C.Zeta.grp K ⧸ H) := by
  have : CompactSpace (C.Zeta.grp K) := isCompact_iff_compactSpace.1 (isCompact_grp (K := K))
  refine Subgroup.quotient_finite_of_isOpen H (H.isOpen_of_mem_nhds (g := 1) ?_)
  refine mem_of_superset ((IntermediateField.fixingSubgroup_isOpen N).preimage continuous_subtype_val |>.mem_nhds (show ((1 : C.Zeta.grp K) : GQ) ∈ N.fixingSubgroup from one_mem _)) ?_
  intro g hg
  exact (h g.1 hg).2

open PadicHeckeCharacter in
include hf in
theorem recip_cont (v : QPlace) (e0 : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : (AdelicSymplecticBasics.Fv K (C.Zeta.pl K v))ˣ), ∀ w w' : (pt K v).W, (recip K v w)⁻¹ * recip K v w' ∈ U →
      ∀ g ∈ C.Zeta.grp K, ‖f (g * w') - f (g * w)‖ ≤ ε := by
  set H := stab (K := K) f ε e0.le
  have := stab_normal hf e0.le
  obtain ⟨N, hN, hNH⟩ := stab_field hf e0
  have := finite_quot hNH
  let _ : CommGroup (C.Zeta.grp K ⧸ H) :=
    { (inferInstance : Group (C.Zeta.grp K ⧸ H)) with
      mul_comm := fun a b => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, mul_inv_rev]
        simpa [mul_assoc] using stab_comm hf e0.le a b }
  let inc : (pt K v).W →* C.Zeta.grp K := (pt K v).W.subtype.codRestrict _ mem_grp
  let q : (pt K v).W →* C.Zeta.grp K ⧸ H := (QuotientGroup.mk' H).comp inc
  have hχ : ∀ ω : (C.Zeta.grp K ⧸ H) →* ℂˣ, ∃ χ : (AdelicSymplecticBasics.Fv K (C.Zeta.pl K v))ˣ →* ℂˣ, Continuous χ ∧
      ∀ w, ω (q w) = χ (recip K v w) := by
    intro ω
    let ρ : WeilDeligneTheory.WW (pt K v).k (pt K v).P →* Matrix (Fin 1) (Fin 1) ℂ :=
      ((Matrix.scalar (Fin 1)).toMonoidHom.comp ((Units.coeHom ℂ).comp (ω.comp q)))
    have sm : WeilDeligneTheory.IsCh (pt K v).k (pt K v).P 1 (WeilDeligneTheory.ch ρ) := by
      refine ⟨ρ, ⟨N, hN, fun g _ hg => ?_⟩, rfl⟩
      have : q g = 1 := (QuotientGroup.eq_one_iff _).2 (hNH g.1 hg).2
      simp [ρ, this]
    obtain ⟨χ, c, e⟩ := (LocalCoefficients.Loc.WeilGroupRankOne.rc.ch1 (pt K v) _).1 sm
    refine ⟨χ, c, fun w => Units.ext ?_⟩
    have := congrFun e w.1
    simp only [WeilDeligneTheory.ch, WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos w.2] at this
    simp [ρ, Matrix.trace] at this
    exact this
  choose χ hc he using hχ
  refine ⟨⋂ ω, {y | (χ ω y : ℂ) ∉ ((fun x => (ω x : ℂ)) '' {x | ω x ≠ 1})}, ?_, fun w w' hw g hg => ?_⟩
  · refine iInter_mem.2 fun ω => ?_
    refine ((((Set.toFinite _).isClosed).isOpen_compl).preimage (Units.continuous_val.comp (hc ω))).mem_nhds ?_
    rintro ⟨x, hx, e⟩
    exact hx (Units.ext (by simpa using e))
  · have hq : q (w⁻¹ * w') = 1 := by
      by_contra h
      obtain ⟨ω, hω⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (C.Zeta.grp K ⧸ H) ℂ h
      refine Set.mem_iInter.1 hw ω ⟨_, hω, ?_⟩
      change ((ω (q (w⁻¹ * w')) : ℂˣ) : ℂ) = _
      rw [he, map_mul, map_inv]
    have := (QuotientGroup.eq_one_iff _).1 hq (g * w) (mul_mem hg (mem_grp w))
    have e : ((inc (w⁻¹ * w') : C.Zeta.grp K) : GQ) = (w : GQ)⁻¹ * w' := rfl
    rwa [e, mul_assoc g, mul_inv_cancel_left] at this

end ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.ReciprocityContinuity
