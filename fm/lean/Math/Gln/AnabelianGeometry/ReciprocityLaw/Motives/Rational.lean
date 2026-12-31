import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.MatrixCoefficients
import Gln.Results.Clauses.AbelianVarieties.Statements.Hypotheses

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open Filter Matrix CategoryTheory NumberField ProPGrothendieck.FW
open scoped MonObj

namespace Rational

theorem exists_projection (k L : Type*) [Field k] [Field L] [Algebra k L] :
    ∃ π : L →ₗ[k] k, ∀ c, π (algebraMap k L c) = c :=
  ((Algebra.linearMap k L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k L).injective)).imp fun _ => LinearMap.congr_fun

section traceForm
variable {k V G : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Monoid G]

theorem eq_zero_of_trace_mul (A : Subalgebra k (Module.End k V)) [IsSemisimpleModule A V] (x : A)
    (hx : ∀ y : A, LinearMap.trace k V (x.1 * y.1) = 0) : x = 0 := by
  have : IsArtinianRing A := .of_finite k A
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_iff_jacobson.2 <|
    eq_bot_iff.2 fun a ha => Subtype.ext <| LinearMap.ext <|
      Module.mem_annihilator.1 (IsSemisimpleModule.jacobson_le_annihilator A V ha)
  obtain ⟨e, he, hxe⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (hxe ▸ Ideal.mem_span_singleton_self e)
  rw [← Ideal.span_singleton_eq_bot, hxe, Ideal.span_singleton_eq_bot]
  exact Subtype.ext <| LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (he.map A.val)
    ((LinearMap.trace_mul_comm k y.1 x.1).trans (hx y))

theorem exists_commute_trace (ρ : Representation k G V)
    (hρ : ∀ W : Submodule k V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
      ∃ W' : Submodule k V, (∀ g, ∀ x ∈ W', ρ g x ∈ W') ∧ IsCompl W W')
    (φ : Module.Dual k (Module.End k V)) (hφ : ∀ g h, φ (ρ (g * h)) = φ (ρ (h * g))) :
    ∃ z, ∀ g, Commute z (ρ g) ∧ φ (ρ g) = LinearMap.trace k V (z * ρ g) := by
  let A := Algebra.adjoin k (Set.range ρ)
  let r (g : G) : A := ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩
  have hA (P : Submodule k (Module.End k V)) (hP : ∀ g, ρ g ∈ P) (a : A) : a.1 ∈ P := by
    refine (Algebra.adjoin_toSubmodule_le k).2 ?_ a.2
    rwa [← MonoidHom.coe_mrange, Submonoid.closure_eq, MonoidHom.coe_mrange, Set.range_subset_iff]
  have : IsSemisimpleModule A V := (isSemisimpleModule_iff A V).2 ⟨fun W => by
    obtain ⟨W', hW', h⟩ := hρ (W.restrictScalars k) fun g _ => W.smul_mem (r g)
    exact ⟨⟨W'.toAddSubmonoid, fun a x hx => hA (W'.comap (.applyₗ x)) (hW' · x hx) a⟩,
      (Submodule.isCompl_restrictScalars_iff k).1 h⟩⟩
  let B : LinearMap.BilinForm k A :=
    (LinearMap.mul k A).compr₂ (LinearMap.trace k V ∘ₗ A.val.toLinearMap)
  obtain ⟨z, hz⟩ := (B.toDual (.ofSeparatingLeft (eq_zero_of_trace_mul A))).surjective
    (φ ∘ₗ A.val.toLinearMap)
  replace hz (g) : φ (ρ g) = LinearMap.trace k V (z.1 * ρ g) := (LinearMap.congr_fun hz (r g)).symm
  refine ⟨z, fun g => ⟨?_, hz g⟩⟩
  refine congrArg Subtype.val <| sub_eq_zero.1 <| eq_zero_of_trace_mul A (z * r g - r g * z) <|
    hA (LinearMap.ker (LinearMap.trace k V ∘ₗ .mulLeft k (z.1 * ρ g - ρ g * z.1))) fun h => ?_
  change LinearMap.trace k V (_ * ρ h) = 0
  rw [sub_mul, map_sub, mul_assoc, ← map_mul, ← hz, hφ, hz, map_mul ρ, ← mul_assoc,
    LinearMap.trace_mul_cycle, sub_self]

end traceForm

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

section tate
variable {A : AbelianCuspForms.AbelianVariety K} (T : AbelianCuspForms.Tate ℓ A)

def tateRepresentation : Representation ℚ_[ℓ] (GaloisGroup K) (Fin T.N → ℚ_[ℓ]) where
  toFun σ := (T.ρ σ).val.toLin'
  map_one' := LinearMap.ext fun x => by simp
  map_mul' σ τ := LinearMap.ext fun x => by simp

def tateModule : AbelianCuspForms.TateModule A (tateRepresentation T) where
  point x := T.p (.ofAdd x)
  point_add _ _ := T.p.map_mul _ _
  range := T.range
  kernel := ⟨_, Pi.basisFun _ _, fun x => by simpa using T.ker x⟩
  galois σ x := Over.OverMorphism.ext (T.gal σ x)

theorem eq_of_points_eq {f g : Module.End ℚ_[ℓ] (Fin T.N → ℚ_[ℓ])}
    (h : ∀ x, T.p (.ofAdd (f x)) = T.p (.ofAdd (g x))) : f = g := by
  refine sub_eq_zero.1 <| LinearMap.ext fun x => funext fun i => by_contra fun hi => ?_
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
  have := (T.ker ((f - g) ((c / (f - g) x i) • x))).1
    (by rw [LinearMap.sub_apply, ofAdd_sub, map_div, h, div_self']) i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ c hi] at this
  exact hc.not_ge this

theorem commute_of_induces {f : A.X ⟶ A.X} {M : Module.End ℚ_[ℓ] (Fin T.N → ℚ_[ℓ])}
    (h : (tateModule T).Induces (tateModule T) f M) (σ : GaloisGroup K) :
    Commute M (tateRepresentation T σ) := eq_of_points_eq T fun x => by
  change (tateModule T).point (M (tateRepresentation T σ x)) =
    (tateModule T).point (tateRepresentation T σ (M x))
  rw [← h, (tateModule T).galois, (tateModule T).galois, ← h, Category.assoc]

end tate

variable [NumberField K] {k : Type} [Field k] (τ : AlgebraicClosure K ≃+* k)

theorem eventually_notMem : ∀ᶠ v : Place K in cofinite, (ℓ : 𝓞 K) ∉ v.asIdeal := by
  simpa using Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 K)})
    (by simpa using (Fact.out : ℓ.Prime).ne_zero)

variable (ℓ) in
def rationalTraces : Set (GaloisGroup K → ℚ_[ℓ]) :=
  {f | IsCorrespondenceTrace (fun σ : GaloisGroup K => τ.symm.trans (σ.toRingEquiv.trans τ)) f ∧
    ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ → ∃ t : ℚ, f σ = t}

theorem coefficient_mem_span (hJ : QuotientOfJacobian) (hF : Jacobians.Faltings K ℓ)
    (hW : AbelianCuspForms.Weil) {A : AbelianCuspForms.AbelianVariety K} (hA : A.Simple) (T : AbelianCuspForms.Tate ℓ A)
    (φ : Module.Dual ℚ_[ℓ] (Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]))
    (hφ : ∀ g h, φ (T.ρ (g * h)) = φ (T.ρ (h * g))) :
    (fun σ => φ (T.ρ σ)) ∈ Submodule.span ℚ_[ℓ] (rationalTraces ℓ τ) := by
  obtain ⟨J, U, q, C, b, hq, hqρ, hC, hb, hGa, hEnd⟩ := hJ K k τ A hA ℓ T
  obtain ⟨s, hs⟩ := mulVec_surjective_iff_exists_right_inverse.1 hq
  let ψ : Module.Dual ℚ_[ℓ] (Module.End ℚ_[ℓ] (Fin U.N → ℚ_[ℓ])) :=
    φ ∘ₗ mulRightLinearMap _ ℚ_[ℓ] s ∘ₗ mulLeftLinearMap _ ℚ_[ℓ] q ∘ₗ LinearMap.toMatrix'.toLinearMap
  have hψ (σ) : ψ (tateRepresentation U σ) = φ (T.ρ σ) := by
    change φ (q * (U.ρ σ).val.toLin'.toMatrix' * s) = _
    rw [LinearMap.toMatrix'_toLin', hqρ, Matrix.mul_assoc, hs, mul_one]
  obtain ⟨z, hz⟩ := exists_commute_trace (tateRepresentation U) (hF.semisimple J U) ψ
    fun g h => by rw [hψ, hψ, hφ]
  obtain ⟨Z, rfl⟩ := toLin'.surjective z
  let tr : Matrix (Fin U.N) (Fin U.N) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] GaloisGroup K → ℚ_[ℓ] := .pi fun σ =>
    LinearMap.trace _ _ ∘ₗ .mulRight ℚ_[ℓ] (tateRepresentation U σ) ∘ₗ toLin'.toLinearMap
  rw [show (fun σ => φ (T.ρ σ)) = tr Z from funext fun σ => (hψ σ).symm.trans (hz σ).2,
    ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (hF.hom J J U U Z fun σ => toLin'.injective ?_)
  · rintro M ⟨f, hf, hM⟩
    obtain ⟨n, c, hn, hc, hcM⟩ := hEnd f M hf hM
    replace hM : (tateModule U).Induces (tateModule U) f M.toLin' := fun x => (hM x).symm
    rw [SetLike.mem_coe, Submodule.mem_comap,
      ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hn : (n : ℚ_[ℓ]) ≠ 0)]
    refine Submodule.subset_span ⟨⟨C, _, b, c, _, hC, hb, hc, hcM, fun σ => ?_⟩, ?_⟩
    · obtain ⟨u, hu, huρ⟩ := hGa σ
      refine ⟨u, _, hu, huρ, (commute_of_induces U hM σ).smul_left _, ?_⟩
      rw [smul_mul_assoc, map_smul]
      rfl
    · filter_upwards [hW K J, eventually_notMem (ℓ := ℓ)] with v ⟨_, t, _, ht⟩ hv σ hσ
      refine ⟨n * t f 1, ?_⟩
      push_cast
      rw [← ((ht ℓ _ _ (tateModule U) hv).2 σ hσ).2 f _ 1 hf hM, pow_one]
      rfl
  · rw [toLin'_mul, toLin'_mul]
    exact (hz σ).1

theorem trace_mem_span (hJ : QuotientOfJacobian) (hF : Jacobians.Faltings K ℓ) (hW : AbelianCuspForms.Weil)
    {N : ℕ} {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]} (h : IsAbelian ρ) :
    (fun σ => (ρ σ).val.trace) ∈ Submodule.span ℚ_[ℓ] (rationalTraces ℓ τ) := by
  obtain ⟨r, P, n, d, s, hs, hρ⟩ := h
  obtain ⟨π, hπ⟩ := exists_projection ℚ_[ℓ] (PadicAlgCl ℓ)
  have hsum : (fun σ => (ρ σ).val.trace) = ∑ i, fun σ => π (s i σ).val.trace := funext fun σ => by
    rw [Finset.sum_apply, ← map_sum, ← hπ (ρ σ).val.trace, AddMonoidHom.map_trace, ← matrixOver]
    simp only [trace_eq_neg_charpoly_nextCoeff, hρ, Finset.sum_neg_distrib]
    rw [Polynomial.Monic.nextCoeff_prod _ _ fun i _ => charpoly_monic _]
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨T, B, hB⟩ := Galois.exists_trace_eq_of_constituent (hs i)
  let φ : Module.Dual ℚ_[ℓ] (Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]) :=
    π ∘ₗ traceLinearMap _ ℚ_[ℓ] _ ∘ₗ .mulLeft ℚ_[ℓ] B ∘ₗ (Algebra.linearMap _ _).mapMatrix
  have hφ (σ) : π (s i σ).val.trace = φ (T.ρ σ) := congrArg π (hB σ)
  rw [funext hφ]
  refine coefficient_mem_span τ hJ hF hW (P i).simple T φ fun g h => ?_
  rw [← hφ, ← hφ, map_mul, map_mul, Units.val_mul, Units.val_mul, trace_mul_comm]

end Rational

theorem rationalCombination (hJ : QuotientOfJacobian) (hF : Jacobians.FaltingsHolds)
    (hW : AbelianCuspForms.Weil) : RationalCombination := by
  intro K k _ _ _ τ ℓ N _ ρ hρ
  obtain ⟨n, c, f, hf⟩ := Submodule.mem_span_set'.1 (Rational.trace_mem_span τ hJ (hF K ℓ) hW hρ)
  obtain ⟨π, hπ⟩ := Rational.exists_projection ℚ ℚ_[ℓ]
  refine ⟨∑ i, π (c i) • (f i).1,
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (f i).2.1), ?_⟩
  filter_upwards [eventually_all.2 fun i => (f i).2.2] with v hv σ hσ t ht
  choose a ha using fun i => hv i σ hσ
  have h : algebraMap ℚ ℚ_[ℓ] t = ∑ i, a i • c i := by
    simpa [ha, ht, Rat.smul_def, mul_comm] using (congrFun hf σ).symm
  rw [← hπ t, h, map_sum]
  simp only [map_smul]
  simp [ha, Rat.smul_def, mul_comm]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
