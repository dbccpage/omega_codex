import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Families.Bases.PrincipalUnits
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
noncomputable section
namespace ArtinGaloisProofs.f6_65

theorem isFiniteZpModule_pi_units_mod_torsion {ι : Type} [Finite ι] (O : ι → Type) [∀ i, CommRing (O i)] [∀ i, TopologicalSpace (O i)]
    [∀ i, IsTopologicalRing (O i)] [∀ i, CompactSpace (O i)] [∀ i, T2Space (O i)] {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hn : ∀ i, ∀ x : O i, x * (p : O i) = 0 → x = 0)
    (hb : ∀ i, (∀ n, IsOpen ((Ideal.span {(p : O i) ^ n} : Ideal (O i)) : Set (O i))) ∧
      ∀ s ∈ 𝓝 (0 : O i), ∃ n, ((Ideal.span {(p : O i) ^ n} : Ideal (O i)) : Set (O i)) ⊆ s) :
    ArtinSoluble.IsFiniteZpModule p ((∀ i, (O i)ˣ) ⧸ CommGroup.torsion (∀ i, (O i)ˣ)) := by
  have hspan : ∀ n, ((Ideal.span {(p : ∀ i, O i) ^ n} : Ideal (∀ i, O i)) : Set (∀ i, O i)) =
      Set.pi Set.univ fun i => ((Ideal.span {(p : O i) ^ n} : Ideal (O i)) : Set (O i)) := fun n => by
    ext x
    refine ⟨fun h i _ => ?_, fun h => ?_⟩
    · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 h
      exact Ideal.mem_span_singleton.2 ⟨y i, rfl⟩
    · choose y hy using fun i => Ideal.mem_span_singleton.1 (h i (Set.mem_univ i))
      exact Ideal.mem_span_singleton.2 ⟨y, funext hy⟩
  have hnz : (p : ∀ i, O i) ∈ nonZeroDivisors (∀ i, O i) := by
    rw [mem_nonZeroDivisors_iff_right]
    exact fun x hx => funext fun i => hn i _ (congrFun hx i)
  obtain ⟨tc, hz⟩ := isFiniteZpModule_units_mod_torsion (R := ∀ i, O i) hp h2 hnz
    (fun n => by rw [hspan]; exact isOpen_set_pi Set.finite_univ fun i _ => (hb i).1 n)
    (fun s hs => by
      rw [nhds_pi, Filter.mem_pi] at hs
      obtain ⟨I, hI, t, ht, hts⟩ := hs
      choose m hm using fun i => (hb i).2 (t i) (ht i)
      refine ⟨hI.toFinset.sup m, fun x hx => hts fun i hi => hm i ?_⟩
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
      exact Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (Finset.le_sup (f := m) (hI.mem_toFinset.2 hi))).trans ⟨y i, rfl⟩))
  let e : (∀ i, O i)ˣ ≃ₜ* ∀ i, (O i)ˣ := ContinuousMulEquiv.piUnits
  let f := QuotientGroup.map (CommGroup.torsion (∀ i, O i)ˣ) (CommGroup.torsion (∀ i, (O i)ˣ)) e.toMulEquiv.toMonoidHom
    fun u hu => (CommGroup.mem_torsion _).2 (MonoidHom.isOfFinOrder _ ((CommGroup.mem_torsion _).1 hu))
  have hf : Continuous f := (QuotientGroup.continuous_mk.comp e.continuous).quotient_lift _
  have hs : Function.Surjective f := fun x => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨QuotientGroup.mk (e.symm y), congrArg QuotientGroup.mk (e.apply_symm_apply y)⟩
  have : IsClosed ((CommGroup.torsion (∀ i, (O i)ˣ) : Subgroup (∀ i, (O i)ˣ)) : Set (∀ i, (O i)ˣ)) := by
    convert tc.preimage e.symm.continuous using 1
    ext u
    simp only [SetLike.mem_coe, CommGroup.mem_torsion, Set.mem_preimage]
    exact ⟨fun h => MonoidHom.isOfFinOrder e.symm.toMulEquiv.toMonoidHom h, fun h => by
      have h' := MonoidHom.isOfFinOrder e.toMulEquiv.toMonoidHom h
      exact (e.apply_symm_apply u) ▸ h'⟩
  exact ArtinSoluble.IsFiniteZpModule.of_surjective ⟨f, hf⟩ hs

variable {B : Base} {D : Datum B}

theorem p_mem {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at hv
  split_ifs at hv with h
  · obtain ⟨w, ⟨P, hP, hPw, hPv⟩, ⟨e, ⟨P', hP', hP'w, hP'e⟩, hind⟩, -⟩ := hv
    have h1 : (B.p : 𝓞 B.E) ∈ e.asIdeal := by
      rw [hind]
      simpa using LocalLiftingRing.norm_natCast_coefficientRing_lt_one (l := B.p) (E := ⊥)
    rw [← hP'e, Ideal.mem_comap, map_natCast] at h1
    have h2 : (B.p : 𝓞 D.kF) ∈ w.asIdeal := by rw [← hP'w, Ideal.mem_comap, map_natCast]; exact h1
    rw [← hPw, Ideal.mem_comap, map_natCast] at h2
    rw [← hPv, Ideal.mem_comap, map_natCast]; exact h2
  · exact hv.elim

theorem P_finite : Finite D.P :=
  (D.S0.finite_toSet.subset fun v hv => D.hS0 v (p_mem hv)).to_subtype

theorem p_ne (v : RamanujanSelberg.Pl D.F) : ((B.p : ℕ) : v.adicCompletion D.F) ≠ 0 := by
  rw [← map_natCast (algebraMap D.F (v.adicCompletion D.F))]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : B.p.Prime).ne_zero)

theorem ball (v : D.P) :
    (∀ n, IsOpen ((Ideal.span {(B.p : v.1.adicCompletionIntegers D.F) ^ n} : Ideal (v.1.adicCompletionIntegers D.F)) : Set (v.1.adicCompletionIntegers D.F))) ∧
      ∀ s ∈ 𝓝 (0 : v.1.adicCompletionIntegers D.F), ∃ n,
        ((Ideal.span {(B.p : v.1.adicCompletionIntegers D.F) ^ n} : Ideal (v.1.adicCompletionIntegers D.F)) : Set (v.1.adicCompletionIntegers D.F)) ⊆ s := by
  constructor
  · intro n
    have h := ((Homeomorph.mulLeft₀ _ (pow_ne_zero n (p_ne v.1))).isOpenMap _
      (Valued.isOpen_valuationSubring (v.1.adicCompletion D.F))).preimage
      (continuous_subtype_val : Continuous fun x : v.1.adicCompletionIntegers D.F => (x : v.1.adicCompletion D.F))
    convert h using 1
    ext x
    simp only [SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, y.2, by simp⟩
    · rintro ⟨y, hy, hxy⟩; exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using hxy.symm)⟩
  · intro s hs
    obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.1 hs
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    have hp1 : ‖(B.p : v.1.adicCompletion D.F)‖ < 1 := by
      rw [Valued.toNormedField.norm_lt_one_iff]
      rw [← map_natCast (algebraMap D.F (v.1.adicCompletion D.F))]
      refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := v.1) ((B.p : ℕ) : D.F)).trans_lt ?_
      rw [← map_natCast (algebraMap (𝓞 D.F) D.F)]
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (p_mem v.2)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
    refine ⟨n, fun x hx => hts (hεt ?_)⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    rw [Metric.mem_ball, ZeroMemClass.coe_zero, dist_zero_right]
    refine lt_of_le_of_lt ?_ hn
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) ((SymplecticTransfer.mem_int_iff _).1 y.2)

variable (D) in
theorem weightGroup_isFiniteZpModule_and_torsionFree : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) ∧ IsMulTorsionFree (WeightGroup D) := by
  refine ⟨?_, inferInstance⟩
  have := P_finite (D := D)
  have hc : ∀ v : D.P, CompactSpace (v.1.adicCompletionIntegers D.F) := fun v =>
    isCompact_iff_compactSpace.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact v.1)
  have hp2 : B.p ≠ 2 := by have := B.h7; omega
  exact isFiniteZpModule_pi_units_mod_torsion (fun v : D.P => v.1.adicCompletionIntegers D.F) (Fact.out : B.p.Prime) hp2
    (fun v x hx => by
      have e := congrArg Subtype.val hx
      push_cast at e
      exact Subtype.ext ((mul_eq_zero.1 e).resolve_right (p_ne v.1))) ball

theorem coefficientRing_noetherian_normal_complete (c : Coef B) :
    IsNoetherianRing c.O ∧ IsIntegrallyClosed c.O ∧ ArtinSoluble.PComplete B.p c.O := by
  have e : Oof B c.Ep = LocalLiftingRing.OE (l := B.p) c.Ep := rfl
  have : FiniteDimensional ℚ_[B.p] c.Ep := c.fin
  obtain ⟨-, ⟨ϖ, h1, h2⟩, hn, ha, hl, -, hm⟩ := LocalLiftingRing.oEx B.p c.Ep this
  have nf : ¬ IsField (LocalLiftingRing.OE (l := B.p) c.Ep) := fun h => by
    have e := IsLocalRing.isField_iff_maximalIdeal_eq.1 h
    have a : (B.p : LocalLiftingRing.OE (l := B.p) c.Ep) ∈ IsLocalRing.maximalIdeal _ := (hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    rw [e, Ideal.mem_bot] at a
    exact LocalLiftingRing.l_ne (l := B.p) (by simpa using congrArg Subtype.val a)
  have mp : (IsLocalRing.maximalIdeal (LocalLiftingRing.OE (l := B.p) c.Ep)).IsPrincipal := ⟨ϖ, le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o ((hm o).1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 ((hm _).2 h1))⟩
  have d : IsDiscreteValuationRing (LocalLiftingRing.OE (l := B.p) c.Ep) := ((IsDiscreteValuationRing.TFAE _ nf).out 1 5).2 mp
  show IsNoetherianRing (Oof B c.Ep) ∧ IsIntegrallyClosed (Oof B c.Ep) ∧ ArtinSoluble.PComplete B.p (Oof B c.Ep)
  rw [e]
  exact ⟨hn, inferInstance, ⟨ha⟩⟩

variable (D) in
theorem isMulTorsionFree_weightGroup_prod : IsMulTorsionFree (WeightGroup D × Dg D) := by
  have := (weightGroup_isFiniteZpModule_and_torsionFree D).2
  infer_instance

theorem weightAlgebra_isDomain_isIntegrallyClosed (c : Coef B) : IsDomain (WeightIwasawaAlgebra D c) ∧ IsIntegrallyClosed (WeightIwasawaAlgebra D c) := by
  obtain ⟨_, _⟩ := weightGroup_isFiniteZpModule_and_torsionFree D
  obtain ⟨_, _, _⟩ := coefficientRing_noetherian_normal_complete c
  exact ⟨inferInstance, inferInstance⟩

theorem sr_normal (c : Coef B) : IsDomain (WeightDiamondIwasawaAlgebra D c) ∧ IsIntegrallyClosed (WeightDiamondIwasawaAlgebra D c) := by
  obtain ⟨_, _⟩ := weightGroup_isFiniteZpModule_and_torsionFree D
  obtain ⟨_, _, _⟩ := coefficientRing_noetherian_normal_complete c
  have := isMulTorsionFree_weightGroup_prod D
  exact ⟨inferInstance, inferInstance⟩

theorem familyBase_isDomain_isIntegrallyClosed {c : Coef B} (b : Bse D c) : IsDomain b.A ∧ IsIntegrallyClosed b.A := by
  rcases b.kind with ⟨e, -⟩ | ⟨b', e, -⟩
  · obtain ⟨_, _⟩ := sr_normal (D := D) c
    exact ⟨e.toMulEquiv.isDomain, .of_equiv e.symm⟩
  · obtain ⟨_, _⟩ := weightAlgebra_isDomain_isIntegrallyClosed (D := D) b'.c'
    exact ⟨e.toMulEquiv.isDomain, .of_equiv e.symm⟩

end ArtinGaloisProofs.f6_65
