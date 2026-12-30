import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.LocalCurveCohomology
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.LocalCurveFrobenius
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierStatements
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Composition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Module Reduction Layers.Homology

namespace LocalCurve
variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime]

section model
variable {Y : X.Level} {k : Type} [Field k] [Algebra Y.L k] (M : Y.toExtension.Model k)

theorem map_H1 :
    (Y.H1 p).map (LinearMap.funLeft _ _ (n := Y.proj.ker) (geometricMap M)) = cohomology M.C p := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Y.L k).injective
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨f, ⟨hc, ha, h0⟩, rfl⟩
    refine ⟨hc.comp (continuous_geometricMap M),
      fun x y => (congrArg f ((geometricMap M).map_mul x y)).trans (ha _ _), fun V hV x hx => ?_⟩
    obtain ⟨_, ⟨I, hI, rfl⟩, h⟩ | h := cuspidal_or_eq_one M hV hx
    · exact h0 _ ⟨I, hI, h⟩
    · exact (congrArg f (Subtype.ext h : geometricMap M x = 1)).trans
        (show f 1 = 0 by simpa using ha 1 1)
  · have : T1Space (Multiplicative ℚ_[p]) := inferInstanceAs (T1Space ℚ_[p])
    obtain ⟨g, hc, hg, h0⟩ :=
      exists_descent M (.mk' (fun x => Multiplicative.ofAdd (f x)) hf.2.1) hf.1 hf.2.2
    exact ⟨fun x => (g x).toAdd, ⟨hc, g.map_mul, fun x ⟨I, hI, h⟩ => h0 x ⟨_, ⟨I, hI, rfl⟩, h⟩⟩,
      funext hg⟩

theorem determinant_filled [NumberField K] (V : Y.Layer p) (s : M.C.Ω ≃ₐ[M.C.F] M.C.Ω) :
    determinant V.ρ (Y.toExtension.proj (M.f s)) ^ 2 = cyclotomic p s ^ V.N := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Y.L k).injective
  obtain ⟨b, hb⟩ := isHomology_of_model V M
  obtain ⟨T, det, hT⟩ := exists_pullback b (c := MulAut.conjNormal s)
    fun x => hb s _ (M.proj_apply s) x _ rfl
  rw [determinant_apply, ← det, det_complete hT, finrank_eq_card_basis b, Fintype.card_fin]

theorem determinant_open (V : (Y.withCusps ∅).Layer p) :
    ∃ m, m + finrank ℚ_[p] (Y.H1 p) = 2 * V.N ∧ ∀ s, KeepsCusps s →
      determinant V.ρ (Y.toExtension.proj (M.f s)) ^ 2 = cyclotomic p s ^ m := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Y.L k).injective
  let pull := LinearMap.funLeft ℚ_[p] ℚ_[p] (n := Y.proj.ker) (geometricMap M)
  have inj : Function.Injective pull := (geometricMap_surjective M).injective_comp_right
  let W := ((Y.withCusps ∅).H1 p).map pull
  let b : Basis _ _ W := V.basis.map (Submodule.equivMapOfInjective pull inj _)
  have := Module.Finite.of_basis b
  have le : cohomology M.C p ≤ W := (map_H1 M).ge.trans
    (Submodule.map_mono fun f hf => ⟨hf.1, hf.2.1, fun _ ⟨_, h, _⟩ => h.elim⟩)
  have rank : finrank ℚ_[p] W = V.N := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have filled := ((Submodule.equivMapOfInjective pull inj _).trans (.ofEq _ _ (map_H1 M))).finrank_eq
  refine ⟨2 * finrank ℚ_[p] W - finrank ℚ_[p] (cohomology M.C p),
    by have := Submodule.finrank_mono le; omega, fun s hs => ?_⟩
  have conj (x) : geometricMap M (MulAut.conjNormal s x) =
      MulAut.conjNormal (M.f s) (geometricMap M x) :=
    Subtype.ext (show M.f (s * x * s⁻¹) = M.f s * M.f x * (M.f s)⁻¹ by rw [map_mul, map_mul, map_inv])
  obtain ⟨T, det, hT⟩ := exists_pullback b (c := MulAut.conjNormal s)
    (A := (V.ρ (Y.toExtension.proj (M.f s))).val) fun x =>
      (congrArg (fun y i => (V.basis i).1 y) (conj x)).trans (V.conj (M.f s) (geometricMap M x))
  refine (congrArg (· ^ 2) det.symm).trans (det_open le ?_ hs hT)
  rintro _ ⟨f, ⟨hc, ha, -⟩, rfl⟩
  refine ⟨hc.comp (continuous_geometricMap M),
    fun x y => (congrArg f ((geometricMap M).map_mul x y)).trans (ha _ _), fun O hO cusp x hx => ?_⟩
  have : geometricMap M x = 1 :=
    Subtype.ext (M.ker.ge (Layers.Library.inertia_subset_kernel M.C hO cusp hx)).1
  exact (congrArg f this).trans (show f 1 = 0 by simpa using ha 1 1)

end model

variable [NumberField K]

theorem hasWeilWeight_of_sq {δ : GaloisGroup K →ₜ* ℚ_[p]} {w : Place K} {σ : GaloisGroup K} {m n : ℕ}
    (hp : (p : 𝓞 K) ∉ w.asIdeal) (hσ : IsFrobenius w σ) (hn : n ≠ 0)
    (h : δ (σ ^ n) ^ 2 = cyclotomic p (σ ^ n) ^ m) : HasWeilWeight δ m := by
  have norm : cyclotomic p σ = w.asIdeal.absNorm := congrArg Subtype.val <|
    Homology.cyclotomicCharacter_eq (θ := .id _) hp (s := σ.toRingEquiv) (fun _ => rfl) (.refl σ) hσ
  refine ⟨w, σ, hp, hσ, fun ι => (pow_left_inj₀ (by positivity) (by positivity) hn).1 ?_⟩
  have h := congrArg (fun x => ‖ι (algebraMap _ _ x)‖) h
  simp only [map_pow, norm_pow, norm, map_natCast, Complex.norm_natCast] at h
  rw [pow_right_comm, h, pow_right_comm]

end LocalCurve

open LocalCurve in
theorem curveDeterminants : CurveDeterminants where
  weilWeight K k _ _ v _ _ _ _ _ X _ M p _ Y _ hp := by
    obtain ⟨k', _, _, _, _, tower, ⟨M⟩⟩ := exists_level_model M Y
    have : CharZero k' := charZero_of_injective_algebraMap (algebraMap Y.L k').injective
    let _ := ((algebraMap k k').comp (algebraMap (v.adicCompletion K) k)).toAlgebra
    have : IsScalarTower (v.adicCompletion K) k k' := .of_algebraMap_eq' rfl
    have := FiniteDimensional.trans (v.adicCompletion K) k k'
    obtain ⟨w, σ, _, hσ, n, hn, s, hs⟩ := exists_frobenius_pow v M fun x =>
      (tower x).trans (congrArg _ (IsScalarTower.algebraMap_apply K (v.adicCompletion K) k x))
    rw [Ideal.mem_of_liesOver w.asIdeal v.asIdeal, map_natCast] at hp
    obtain ⟨d, hd, keeps⟩ := exists_pow_keepsCusps s
    have weight {δ : GaloisGroup Y.L →ₜ* ℚ_[p]} {m : ℕ}
        (h : δ (Y.toExtension.proj (M.f (s ^ d))) ^ 2 = cyclotomic p (s ^ d) ^ m) :
        HasWeilWeight δ m := by
      rw [cyclotomic_eq M.θ (M.proj_apply _), M.f.map_pow, Y.toExtension.proj.map_pow, hs,
        ← pow_mul] at h
      exact hasWeilWeight_of_sq hp hσ (mul_ne_zero hn hd) h
    exact ⟨fun V => weight (determinant_filled M V _),
      fun V => (determinant_open M V).imp fun _ h => ⟨h.1, weight (h.2 _ keeps)⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
