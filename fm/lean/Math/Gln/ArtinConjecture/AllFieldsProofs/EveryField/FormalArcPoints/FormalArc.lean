import Gln.ArtinConjecture.AllFields.EveryField.Companions.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.AbstractRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped PowerSeries
namespace ArtinAllFieldsProofs.FormalArcTruncation
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
open ArtinSoluble.L.Loc (Z2 Q2)
open ArtinSoluble.L.Multivectors.Germ (isLocalHom_of_finite isPoint_of_finite)
open PowerSeries

theorem finite_quotient_pow {O R : Type} [CommRing O] [CommRing R] [IsNoetherianRing R] {i : O →+* R} {I : Ideal R}
    (h : ((Ideal.Quotient.mk I).comp i).Finite) (n : ℕ) : ((Ideal.Quotient.mk (I ^ n)).comp i).Finite := by
  algebraize [i]
  have hq : ∀ J : Ideal R, ((Ideal.Quotient.mk J).comp i).Finite ↔ Module.Finite O (R ⧸ J) := fun J => by
    rw [show (Ideal.Quotient.mk J).comp i = algebraMap O (R ⧸ J) from rfl]
    exact RingHom.finite_algebraMap
  rw [hq] at h ⊢
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := O) (M := R ⧸ I)
  choose b' hb' using fun j => Ideal.Quotient.mk_surjective (b j)
  let S : Submodule O R := Submodule.span O (Set.range b')
  have hS : ⊤ ≤ S ⊔ I.restrictScalars O := fun x _ => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 (hb ▸ Submodule.mem_top (x := Ideal.Quotient.mk I x))
    refine Submodule.mem_sup.2 ⟨∑ j, c j • b' j, Submodule.sum_mem _ fun j _ => S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩),
      x - ∑ j, c j • b' j, ?_, add_sub_cancel _ _⟩
    rw [Submodule.restrictScalars_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, ← hc]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, hb']; rfl
  have step : ∀ n, ∃ P : Submodule O R, P.FG ∧ ⊤ ≤ P ⊔ (I ^ n).restrictScalars O := by
    intro n
    induction n with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp [Ideal.one_eq_top]⟩
    | succ n ih =>
      obtain ⟨P, hP, le⟩ := ih
      obtain ⟨g, hg⟩ := (I ^ n).fg_of_isNoetherianRing
      refine ⟨P ⊔ S * Submodule.span O (g : Set R),
        hP.sup ((Submodule.fg_span (Set.finite_range b')).mul (Submodule.fg_span g.finite_toSet)),
        le.trans (sup_le (le_sup_left.trans le_sup_left) fun x hx => ?_)⟩
      rw [Submodule.restrictScalars_mem, ← hg] at hx
      obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 hx
      refine Submodule.sum_mem _ fun y hy => ?_
      obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.1 (hS (Submodule.mem_top (x := c y)))
      rw [smul_eq_mul, ← e, add_mul]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mul_mem_mul hs (Submodule.subset_span hy))))
        (Submodule.mem_sup_right ?_)
      rw [Submodule.restrictScalars_mem, pow_succ']
      exact Ideal.mul_mem_mul ht (hg ▸ Submodule.subset_span hy)
  obtain ⟨P, hP, le⟩ := step n
  refine ⟨?_⟩
  have : P.map (Ideal.Quotient.mkₐ O (I ^ n)).toLinearMap = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha, t, ht, e⟩ := Submodule.mem_sup.1 (le (Submodule.mem_top (x := x)))
    refine ⟨a, ha, ?_⟩
    rw [← e, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ht, add_zero]; rfl
  exact this ▸ hP.map _

theorem isNilpotent_X {C A : Type} [Field C] [IsAlgClosed C] [CommRing A] [Algebra C A] [Module.Finite C A]
    (q : C⟦X⟧ →ₐ[C] A) : IsNilpotent (q PowerSeries.X) := by
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro P (hP : P.IsPrime)
  have : Module.Finite C (A ⧸ P) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ C P).toLinearMap Ideal.Quotient.mk_surjective
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C) (K := A ⧸ P)).2 (Ideal.Quotient.mk P (q PowerSeries.X))
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hc]
  by_contra ne
  have hu : IsUnit (PowerSeries.X - PowerSeries.C c : C⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using (fun e : c = 0 => ne (by simp [e])))
  have z : Ideal.Quotient.mk P (q (PowerSeries.X - PowerSeries.C c)) = 0 := by
    rw [map_sub, map_sub, show PowerSeries.C c = algebraMap C C⟦X⟧ c from rfl, q.commutes, Ideal.Quotient.mk_algebraMap, hc, sub_self]
  have := (hu.map q).map (Ideal.Quotient.mk P)
  rw [z] at this
  exact not_isUnit_zero this

theorem eq_C_of_pow_eq_one {C : Type} [Field C] [CharZero C] {s : C⟦X⟧} {n : ℕ} (hn : n ≠ 0) (h : s ^ n = 1) :
    s = PowerSeries.C (constantCoeff s) := by
  set c := constantCoeff s with hc
  have c1 : c ^ n = 1 := by rw [hc, ← map_pow, h, map_one]
  have c0 : c ≠ 0 := fun e => by simp [e, zero_pow hn] at c1
  have key := geom_sum₂_mul s (PowerSeries.C c) n
  rw [h, ← map_pow, c1, map_one, sub_self] at key
  refine sub_eq_zero.1 ((IsUnit.mul_right_eq_zero (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_))).1 key)
  simp only [map_sum, map_mul, map_pow, constantCoeff_C, ← hc, ← pow_add]
  rw [Finset.sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))]]
  simp [Finset.card_range, hn, c0]

variable {p : ℕ} [Fact p.Prime]

theorem z2_ext {A : Type} [NormedCommRing A] [NormedAlgebra ℂ_[p] A] (f g : Z2 p →+* A) (M : ℝ)
    (hM : ∀ z, ‖f z - g z‖ ≤ M) (root : ∀ z : Z2 p, z ^ (p ^ 2 - 1) = 1 → f z = g z) : f = g := by
  have hpu : IsUnit (p : A) := by
    simpa using (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ_[p]) ≠ 0)).map (algebraMap ℂ_[p] A)
  have zp_mem : ∀ a : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) a ∈ Z2 p := fun a =>
    ⟨(Q2 p).algebraMap_mem _, by rw [norm_algebraMap']; exact a.2⟩
  let u : ℤ_[p] →+* Z2 p := ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).codRestrict (Z2 p) zp_mem
  have hu : ∀ a, f (u a) = g (u a) := fun a => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (x := Filter.atTop)
      (f := fun n : ℕ => ‖(p : ℂ_[p])‖ ^ n * M) ?_ fun n => ?_))
    · have lt : ‖(p : ℂ_[p])‖ < 1 := by
        rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).mul_const M
    · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n a)
      rw [sub_eq_iff_eq_add] at hb
      have e : f (u a) - g (u a) = ((p : ℂ_[p]) ^ n) • (f (u b) - g (u b)) := by
        rw [hb]; simp [Algebra.smul_def, mul_sub]
      rw [e]
      refine (norm_smul_le _ _).trans ?_
      rw [norm_pow]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have key : ∀ x ∈ Q2 p, ∃ (k : ℕ) (z : Z2 p), (z : PadicAlgCl p) = (p : PadicAlgCl p) ^ k * x ∧ f z = g z := by
    intro x hx
    have hx' : x ∈ Algebra.adjoin ℚ_[p] (Polynomial.nthRootsFinset (p ^ 2 - 1) (1 : PadicAlgCl p) : Set (PadicAlgCl p)) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun y _ => Algebra.IsAlgebraic.isAlgebraic y)]
      exact hx
    induction hx' using Algebra.adjoin_induction with
    | mem y hy =>
      have h1 : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt)
      have hy1 : y ^ (p ^ 2 - 1) = 1 := (Polynomial.mem_nthRootsFinset h1 1).1 hy
      have hn : ‖y‖ = 1 := by
        have := congrArg norm hy1
        rw [norm_pow, norm_one] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h1.ne').1 this
      exact ⟨0, ⟨y, IntermediateField.subset_adjoin _ _ hy, hn.le⟩, by simp, root _ (Subtype.ext hy1)⟩
    | algebraMap c =>
      obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * c‖ ≤ 1 := by
        have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const c).norm
        rw [zero_mul, norm_zero] at this
        exact (this.eventually_le_const one_pos).exists
      exact ⟨k, u ⟨_, hk⟩, show algebraMap ℚ_[p] (PadicAlgCl p) ((p : ℚ_[p]) ^ k * c) = _ by rw [map_mul, map_pow, map_natCast], hu _⟩
    | add a b ha hb iha ihb =>
      obtain ⟨k, z, e, h⟩ := iha ((IntermediateField.algebra_adjoin_le_adjoin ℚ_[p] _) ha)
      obtain ⟨l, z', e', h'⟩ := ihb ((IntermediateField.algebra_adjoin_le_adjoin ℚ_[p] _) hb)
      refine ⟨k + l, (p : Z2 p) ^ l * z + (p : Z2 p) ^ k * z', by simp [e, e']; ring, by simp [h, h']⟩
    | mul a b ha hb iha ihb =>
      obtain ⟨k, z, e, h⟩ := iha ((IntermediateField.algebra_adjoin_le_adjoin ℚ_[p] _) ha)
      obtain ⟨l, z', e', h'⟩ := ihb ((IntermediateField.algebra_adjoin_le_adjoin ℚ_[p] _) hb)
      exact ⟨k + l, z * z', by simp [e, e']; ring, by simp [h, h']⟩
  ext z
  obtain ⟨k, z', e, h⟩ := key z z.2.1
  have ez : z' = (p : Z2 p) ^ k * z := Subtype.ext (by simpa using e)
  rw [ez, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast] at h
  exact (hpu.pow k).mul_left_cancel h

open ArtinAllFields.EF in
theorem isWeightPoint_comp_of_isArc {K : PField p} [FiniteDimensional ℚ_[p] K] {C : Companions₂.CompleteFieldOverPadicComplex p} {A : Companions₂.FiniteBanachAlgebra C}
    {Λ : Type} [CommRing Λ] [IsCNL Λ] [Algebra (Z2 p) Λ]
    {j : ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p K →+* Λ} {ι : Λ →+* C⟦X⟧} (h : Companions₂.IsArc j ι) (q : C⟦X⟧ →ₐ[C] A) :
    Companions₂.IsCoefficientCompatiblePoint j (q.toRingHom.comp ι) := by
  have : Nontrivial A := NormOneClass.nontrivial
  have hC : ∀ c : C, q (PowerSeries.C c) = algebraMap C A c := q.commutes
  obtain ⟨m, hm⟩ := isNilpotent_X q
  obtain ⟨O, _, _, _, _, i, e, hie, fin⟩ := h.fin
  have hI : RingHom.ker (Companions₂.ctr ι) ≠ ⊤ := RingHom.ker_ne_top _
  have hker : RingHom.ker (Companions₂.ctr ι) ^ (m + 1) ≤ RingHom.ker (q.toRingHom.comp ι) := by
    intro a ha
    have h2 : ι a ∈ (Ideal.span {(PowerSeries.X : C⟦X⟧)}) ^ (m + 1) := by
      refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun b hb => ?_) (m + 1)
        (Ideal.map_pow (f := ι) _ _ ▸ Ideal.mem_map_of_mem ι ha)
      exact Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 hb)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    obtain ⟨d, hd⟩ := h2
    rw [RingHom.mem_ker]
    simp [hd, pow_succ, hm]
  have : Nontrivial (Λ ⧸ RingHom.ker (Companions₂.ctr ι)) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (Λ ⧸ RingHom.ker (Companions₂.ctr ι)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have := isLocalHom_of_finite fin
  have : IsLocalHom i := ⟨fun a u => isUnit_of_map_unit ((Ideal.Quotient.mk (RingHom.ker (Companions₂.ctr ι))).comp i) a (u.map (Ideal.Quotient.mk (RingHom.ker (Companions₂.ctr ι))))⟩
  have : Nontrivial (Λ ⧸ RingHom.ker (Companions₂.ctr ι) ^ (m + 1)) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top hI (Ideal.pow_le_self m.succ_ne_zero))
  have : IsLocalRing (Λ ⧸ RingHom.ker (Companions₂.ctr ι) ^ (m + 1)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (RingHom.ker (Companions₂.ctr ι) ^ (m + 1))) := .of_surjective _ Ideal.Quotient.mk_surjective
  have pe : IsPoint ((q.toRingHom.comp ι).comp i) := by
    obtain ⟨M, ρ, r0, r1, b⟩ := h.point.comp i
    refine ⟨M, ρ, r0, r1, fun k a ha => ?_⟩
    have e0 : ι (i a) = PowerSeries.C (e a) := RingHom.congr_fun hie a
    simpa [e0, hC, norm_algebraMap'] using b k a ha
  have pt : IsPoint (q.toRingHom.comp ι) := by
    have := (isPoint_of_finite (finite_quotient_pow fin (m + 1))
      (ι := Ideal.Quotient.lift _ (q.toRingHom.comp ι) fun a ha => hker ha) (by exact pe)).comp (Ideal.Quotient.mk _)
    simpa [Ideal.Quotient.lift_comp_mk] using this
  refine ⟨⟨pt, ?_⟩, fun a => ?_⟩
  · obtain ⟨M, hM⟩ := pt.bdd
    let g : Z2 p →+* A := (algebraMap ℂ_[p] A).comp ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (Z2 p).subtype)
    have gM : ∀ z, ‖g z‖ ≤ 1 := fun z => by
      simpa [g, norm_algebraMap'] using z.2.2
    refine RingHom.congr_fun (z2_ext ((q.toRingHom.comp ι).comp (algebraMap (Z2 p) Λ)) g (M + 1)
      (fun z => (norm_sub_le _ _).trans (add_le_add (hM _) (gM z))) fun z hz => ?_)
    have hn : p ^ 2 - 1 ≠ 0 := (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt)).ne'
    have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
    have hs := eq_C_of_pow_eq_one (s := ι (algebraMap (Z2 p) Λ z)) hn (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    have hz2 := h.z2 z
    simp only [Companions₂.ctr, RingHom.comp_apply] at hz2
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g]
    rw [hs, hC, hz2, ← IsScalarTower.algebraMap_apply]; rfl
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h.wi a, hC, ← IsScalarTower.algebraMap_apply]

end ArtinAllFieldsProofs.FormalArcTruncation
