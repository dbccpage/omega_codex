import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Points
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology Markings
open scoped unitInterval

namespace Limit
open AnabelianReciprocityLaw.Layers.Places
open scoped Pointwise

variable {U : Ultrafilter ℕ}

variable (U) in
def bounded : ValuationSubring (Germ (U : Filter ℕ) ℂ) where
  carrier := {x | ∃ M : ℝ, x.LiftPred (‖·‖ ≤ M)}
  zero_mem' := ⟨_, Eventually.of_forall fun _ => le_refl ‖(0 : ℂ)‖⟩
  one_mem' := ⟨_, Eventually.of_forall fun _ => le_refl ‖(1 : ℂ)‖⟩
  add_mem' {x y} := Germ.inductionOn₂ x y fun _ _ ⟨M, h⟩ ⟨N, h'⟩ =>
    ⟨M + N, (Eventually.and h h').mono fun _ h => norm_add_le_of_le h.1 h.2⟩
  mul_mem' {x y} := Germ.inductionOn₂ x y fun _ _ ⟨M, h⟩ ⟨N, h'⟩ =>
    ⟨M * N, (Eventually.and h h').mono fun _ h => norm_mul_le_of_le h.1 h.2⟩
  neg_mem' {x} := x.inductionOn fun _ ⟨M, h⟩ => ⟨M, Eventually.mono h fun _ => (norm_neg _).trans_le⟩
  mem_or_inv_mem' x := x.inductionOn fun f => (U.em (‖f ·‖ ≤ 1)).imp (⟨1, ·⟩) fun h =>
    ⟨1, h.mono fun _ h => (norm_inv _).trans_le (inv_le_one_of_one_le₀ (le_of_not_ge h))⟩

theorem valuation_bounded_lt_one (f : ℕ → ℂ) : (bounded U).valuation f < 1 ↔ Tendsto f U (𝓝 0) := by
  rw [valuation_lt_one_iff]
  constructor
  · rintro (h | h)
    · exact tendsto_const_nhds.congr' (Germ.coe_eq.1 h).symm
    · exact Metric.tendsto_nhds.2 fun ε hε => (U.em _).resolve_right fun h' => h ⟨ε⁻¹, h'.mono fun _ hn =>
        (norm_inv _).trans_le (inv_anti₀ hε (by simpa using hn))⟩
  · refine fun h => (U.em (f · = 0)).imp Germ.coe_eq.2 fun h₀ ⟨M, hM⟩ => ?_
    obtain ⟨n, h₁, h₂⟩ := (Eventually.and hM ((tendsto_norm_inv_nhdsNE_zero_atTop.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, h₀⟩)).eventually_gt_atTop M)).exists
    exact h₂.not_ge h₁

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] {j : k →+* ℂ} {z : Option k} {P : ℕ → Point k Ω}

variable (U j z P) in
structure Approaches : Prop where
  const : ∀ n, (P n).const = j
  tendsto : Tendsto (fun n => z.elim (P n).coord⁻¹ ((P n).coord - j ·)) U (𝓝[≠] 0)

theorem Approaches.ne_zero (h : Approaches U j z P) {d : k[X]} (hd : d ≠ 0) :
    ∀ᶠ n in U, (P n).hom (algebraMap _ _ d) ≠ 0 := by
  have : {y | (d.map j).eval y = 0}.Finite := finite_setOfPred_isRoot (map_ne_zero (f := j) hd)
  filter_upwards [h.tendsto (nhdsNE_le_cofinite 0 (this.image fun y => z.elim y⁻¹ (y - j ·)).compl_mem_cofinite)]
    with n hn h₀
  exact hn ⟨(P n).coord, by simpa [Point.hom_algebraMap, h.const, eval_map] using h₀, rfl⟩

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]

theorem isAlgebraic (x : Ω) : IsAlgebraic k[X] x :=
  (IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) Ω).2 (Algebra.IsAlgebraic.isAlgebraic x)

theorem Approaches.exists_place (h : Approaches U j z P) : ∃ V, LiesOver V z ∧
    ∀ (f : Ω) (u : integralClosure k[X] Ω) (d : k[X]), d ≠ 0 → algebraMap _ _ d * f = u →
      (∀ M, (∀ᶠ n in U, ‖(P n).hom u / (P n).hom (algebraMap _ _ d)‖ ≤ M) → f ∈ V) ∧
      ∀ y, V.valuation (f - algebraMap k[X] Ω (C y)) < 1 ↔
        Tendsto (fun n => (P n).hom u / (P n).hom (algebraMap _ _ d)) U (𝓝 (j y)) := by
  have : Algebra.IsAlgebraic k[X] Ω := ⟨isAlgebraic⟩
  have := integralClosure.isFractionRing_of_algebraic (A := k[X]) (L := Ω)
    fun _ => (map_eq_zero_iff _ Markings.algebraMap_injective).1
  let ψ := (Germ.coeRingHom (U : Filter ℕ)).comp (RingHom.pi fun n => (P n).hom)
  have hψ : Injective ψ := (RingHom.injective_iff_ker_eq_bot ψ).2 <| Ideal.eq_bot_of_under_eq_bot (R := k[X]) <|
    bot_unique fun d hd => by_contra fun h₀ => Ultrafilter.eventually_not.1 (h.ne_zero h₀) (Germ.coe_eq.1 hd)
  obtain ⟨φ, hφ⟩ : ∃ φ : Ω →+* Germ (U : Filter ℕ) ℂ, ∀ u : integralClosure k[X] Ω, φ u = ↑fun n => (P n).hom u :=
    ⟨IsFractionRing.lift hψ, IsFractionRing.lift_algebraMap hψ⟩
  have poly (d : k[X]) : φ (algebraMap _ _ d) = _ := hφ (algebraMap _ _ d)
  have const (y) : φ (algebraMap k[X] Ω (C y)) = ↑fun _ : ℕ => j y := by simp [poly, Point.hom_algebraMap, h.const]
  refine ⟨(bounded U).comap φ, ⟨fun y => ?_, ?_⟩, fun f u d hd hf => ?_⟩
  · rw [ValuationSubring.mem_comap, const]
    exact ⟨‖j y‖, Eventually.of_forall fun _ => le_rfl⟩
  · have := (valuation_bounded_lt_one _).2 (h.tendsto.mono_right nhdsWithin_le_nhds)
    rw [valuation_comap_lt_one_iff]
    cases z
    · rwa [coordinate, map_inv₀, poly]
    · rwa [coordinate, map_sub, map_sub, const, poly]
  have value : φ f = ↑fun n => (P n).hom u / (P n).hom (algebraMap _ _ d) := by
    rw [eq_div_of_mul_eq ((map_ne_zero_iff _ Markings.algebraMap_injective).2 hd) ((mul_comm ..).trans hf),
      map_div₀, hφ, poly]
    rfl
  simp only [ValuationSubring.mem_comap, valuation_comap_lt_one_iff, map_sub, value, const]
  exact ⟨fun M hM => ⟨M, hM⟩, fun y => (valuation_bounded_lt_one _).trans tendsto_sub_nhds_zero_iff⟩

variable [IsAlgClosed k] {V : ValuationSubring Ω}

theorem exists_residue (h : LiesOver V z) {x : Ω} (hx : x ∈ V) :
    ∃ y, V.valuation (x - algebraMap k[X] Ω (C y)) < 1 := by
  by_contra! H
  let ψ := eval₂RingHom ((algebraMap k[X] Ω).comp C) x
  have unit (p : k[X]) : p ≠ 0 → V.valuation (ψ p) = 1 := by
    refine Submonoid.closure_induction ?_ (by simp) (fun p q _ _ hp hq => by simp +contextual [hp, hq])
      (IsAlgClosed.splits p)
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩) hy
    · simpa [ψ] using h.valuation_constant (C_ne_zero.1 hy)
    · simpa [ψ] using ((V.valuation_le_one_iff _).2 (sub_mem hx (h.constants (-y)))).antisymm (H (-y))
  have hψ : Injective ψ := (injective_iff_map_eq_zero ψ).2 fun p hp => by simpa [hp] using unit p
  let F := (IsFractionRing.lift (K := RatFunc k) hψ).fieldRange
  have mem (p) : ψ p ∈ F := ⟨_, IsFractionRing.lift_algebraMap hψ p⟩
  have hF : ∀ y : F, y.1 ∈ V := by
    rintro ⟨_, f, rfl⟩
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective k[X] f
    by_cases hp : p = 0 <;> simp [← V.valuation_le_one_iff, unit, hp, nonZeroDivisors.ne_zero hq]
  have ht : algebraMap k[X] Ω X ∈ algebraicClosure F Ω := by
    obtain ⟨Q, hQ, root⟩ := isAlgebraic (k := k) x
    refine mem_algebraicClosure_iff.2 ⟨(Bivariate.swap Q).map (ψ.codRestrict F mem),
      (Polynomial.map_ne_zero_iff (f := ψ.codRestrict F mem) (.of_comp (f := Subtype.val) hψ)).2
        (EmbeddingLike.map_ne_zero_iff.2 hQ), ?_⟩
    have : (eval₂RingHom ψ (algebraMap k[X] Ω X)).comp (Bivariate.swap (R := k) : k[X][X] →+* k[X][X]) =
        eval₂RingHom (algebraMap k[X] Ω) x := by ext <;> simp [ψ, Bivariate.swap_C, Bivariate.swap_Y]
    exact (eval₂_map ..).trans (congr($this Q).trans root)
  refine (((valuation_lt_one_iff ..).1 h.vanishes).resolve_left (coordinate_ne_zero z))
    (mem_of_isAlgebraic hF (mem_algebraicClosure_iff.1 (inv_mem ?_)))
  cases z with
  | none => exact inv_mem ht
  | some y =>
    have : ψ (C y) ∈ algebraicClosure F Ω := (algebraicClosure F Ω).algebraMap_mem ⟨_, mem _⟩
    simpa [coordinate, ψ] using sub_mem ht this

variable [CharZero k]

theorem finite_residues (z : Option k) (f : Ω) :
    {y | ∃ V, LiesOver V z ∧ V.valuation (f - algebraMap k[X] Ω (C y)) < 1}.Finite := by
  obtain ⟨V, hV⟩ := exists_liesOver (Ω := Ω) z
  refine ((isLocallyConstant_apply (F := RatFunc k) f).range_finite.biUnion
    (t := fun x => {y | V.valuation (x - algebraMap k[X] Ω (C y)) < 1})
    fun x _ => Set.Subsingleton.finite fun y hy y' hy' => by_contra fun h => ?_).subset ?_
  · exact (V.valuation.map_sub_lt hy' hy).ne (by simpa using hV.valuation_constant (sub_ne_zero.2 h))
  · rintro y ⟨W, hW, hy⟩
    obtain ⟨δ, rfl⟩ := hV.exists_smul_eq hW
    exact Set.mem_biUnion ⟨δ.symm, rfl⟩ (by simpa [valuation_smul_lt_one_iff] using hy)

theorem tendsto_target {p q : ℕ → Point k Ω} (P : ∀ n, Path (p n) (q n))
    (h : ∀ s : ℕ → I, Approaches U j z fun n => P n (s n)) {f : Ω} {u : integralClosure k[X] Ω} {d : k[X]}
    (hd : d ≠ 0) (hf : algebraMap _ _ d * f = u)
    (hp : Tendsto (fun n => (p n).hom u / (p n).hom (algebraMap _ _ d)) U (𝓝 0)) :
    Tendsto (fun n => (q n).hom u / (q n).hom (algebraMap _ _ d)) U (𝓝 0) := by
  simp only [Metric.tendsto_nhds, dist_zero_right] at hp ⊢
  refine fun ε hε => (U.em _).resolve_right fun hq => ?_
  obtain ⟨R, hR, hres⟩ := (Set.Ioo_infinite hε).exists_notMem_finite ((finite_residues z f).image (‖j ·‖))
  have pole : ∀ᶠ n in U, ∀ s, (P n s).hom (algebraMap _ _ d) ≠ 0 := (U.em _).resolve_right fun H => by
    obtain ⟨s, hs⟩ := Filter.skolem.1 (H.mono fun _ => not_forall.1)
    exact Ultrafilter.eventually_not.1 hs ((h s).ne_zero hd)
  obtain ⟨s, hs⟩ := Filter.skolem.1 <|
    show ∀ᶠ n in U, ∃ s, ‖(P n s).hom u / (P n s).hom (algebraMap _ _ d)‖ = R by
      filter_upwards [pole, hp R hR.1, hq] with n pole hp hq
      exact intermediate_value_univ 0 1 (Continuous.div₀ (by fun_prop) (by fun_prop) pole).norm
        ⟨by simpa using hp.le, by simpa using hR.2.le.trans (not_lt.1 hq)⟩
  obtain ⟨V, hV, H⟩ := (h s).exists_place
  obtain ⟨y, hy⟩ := exists_residue hV ((H f u d hd hf).1 R (hs.mono fun _ => Eq.le))
  exact hres ⟨y, ⟨V, hV, hy⟩,
    tendsto_nhds_unique ((((H f u d hd hf).2 y).1 hy).norm.congr' hs) tendsto_const_nhds⟩

theorem exists_mem_inertiaAt {A : Set (Ω ≃ₐ[RatFunc k] Ω)} (hA : IsClosed A)
    (h : ∀ᶠ ε in 𝓝[>] 0, ∃ q : Point k Ω, ∃ γ ∈ A, Follows (fun _ => j) (cuspLoop (z.map j) ε) (γ • q) q) :
    ∃ V, LiesOver V z ∧ ∃ γ ∈ inertiaAt k V, γ ∈ A := by
  obtain ⟨ε, hε, h⟩ := exists_seq_forall_of_frequently h.frequently
  choose q γ hγ P hP using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨hε, pos⟩ := tendsto_nhdsWithin_iff.1 (hε.mono_left (Ultrafilter.of_le _))
  have approaches (s : ℕ → I) : Approaches U j z fun n => P n (s n) := by
    have : Tendsto (fun n => circleMap 0 (ε n) (2 * Real.pi * s n)) U (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using hε.abs), pos.mono fun _ h => circleMap_ne_center h.ne'⟩
    exact ⟨fun n => (hP ..).1, this.congr fun n => by cases z <;> simp [(hP ..).2, cuspLoop]⟩
  obtain ⟨δ, hδ, lim : Tendsto γ U _⟩ := hA.isCompact.ultrafilter_le_nhds' (U.map γ) (univ_mem' (f := U) hγ)
  obtain ⟨V, hV, H⟩ := (approaches fun _ => 0).exists_place
  have key (f : Ω) (hf : V.valuation f < 1) : V.valuation (δ f) < 1 := by
    obtain ⟨d, hd, hu⟩ := exists_integral_multiple (k := k) f
    obtain ⟨u, hu⟩ : ∃ u : integralClosure k[X] Ω, algebraMap _ _ d * f = u := ⟨⟨_, hu⟩, rfl⟩
    have h₀ := (H f u d hd hu).2 0
    have h₁ := (H (δ f) (δ • u) d hd (by simpa using congrArg δ hu)).2 0
    simp only [map_zero, sub_zero, Path.source] at h₀ h₁
    refine h₁.2 ((tendsto_target P approaches hd hu (h₀.1 hf)).congr' ?_)
    filter_upwards [lim.eventually ((isLocallyConstant_apply u.1).eventually_eq δ)] with n hn
    simp [show δ • u = γ n • u from Subtype.ext hn.symm]
  refine ⟨V, hV, δ, fun x hx => ?_, hδ⟩
  obtain ⟨y, hy⟩ := exists_residue hV hx
  simpa using V.valuation.map_sub_lt (key _ hy) hy

end Limit

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
