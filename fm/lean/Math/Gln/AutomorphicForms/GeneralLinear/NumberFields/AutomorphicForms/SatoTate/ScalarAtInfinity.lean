import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.CompactGroupLaw

open NumberField Filter Matrix ComplexConjugate MeasureTheory
open ModelCorollaries.Statement (HasMean Rep Corresponds mat mat_inv mat_apply)
open FiniteCoverTheory.Statement (satake HasExponents)
open GaussianFoundations.Statement (Hecke)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)

noncomputable section
namespace GeneralLinearForms.Link.ST

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K) (ι : QuaternionForms.WeilReal →ₜ* Z)

theorem st_inf (h : LanglandsGroupTheory.Equipped L) (a : LanglandsGroupTheory.IsAbsolute N) (i : FiniteCoverTheory.IsInfinite N ι) : St_inf Λ ι := fun d ρ α irr k => by
  rw [Spread, ← not_iff_not, Set.not_infinite]
  push Not
  constructor
  · intro fin g z
    obtain ⟨G, φ, compact, onto, same, law⟩ := CompactGroupLaw.exists_group Λ irr k
    borelize ↥G
    obtain ⟨μ, _, _⟩ := exists_haar G
    let F (x : ℂ) : ℝ := ∏ c ∈ fin.toFinset, ‖x - (c : ℂ) ^ 2‖
    have cF : Continuous F := by fun_prop
    have m := law μ (fun x => F x) (by fun_prop)
    have zero v : F ((‖(α v).sum‖ : ℂ) ^ 2) = 0 := Finset.prod_eq_zero (i := ‖(α v).sum‖) (by simp) (by simp)
    simp only [zero, HasMean, Complex.ofReal_zero, finsum_zero, zero_div, tendsto_const_nhds_iff, integral_complex_ofReal] at m
    have van := eq_zero_of_integral μ (F := fun g => F (traceNormSq (g.1 ()))) (cF.comp (continuous_traceNormSq.comp ((continuous_apply ()).comp continuous_subtype_val)))
      (fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) (by exact_mod_cast m.symm)
    have mem u : traceNormSq (ρ u) ∈ (fun c : ℝ => (c : ℂ) ^ 2) '' Set.range fun v => ‖(α v).sum‖ := by
      obtain ⟨c, m, e⟩ := Finset.prod_eq_zero_iff.1 (van (φ u))
      exact ⟨c, fin.mem_toFinset.1 m, by rw [← same]; exact (sub_eq_zero.1 (norm_eq_zero.1 e)).symm⟩
    have c : Continuous FiniteCoverTheory.Forms.unitExp := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
    have := isPreconnected_univ.constant_of_mapsTo (fin.image _).isDiscrete (f := fun z => traceNormSq (ρ (FiniteCoverTheory.Forms.atCoset Λ ι g (FiniteCoverTheory.Forms.unitExp z))))
      (continuous_traceNormSq.comp (ρ.continuous.comp ((FiniteCoverTheory.Forms.atCoset Λ ι g).continuous.comp c))).continuousOn (fun _ _ => mem _) (Set.mem_univ z) (Set.mem_univ 0)
    have one : FiniteCoverTheory.Forms.unitExp 0 = 1 := Units.ext Complex.exp_zero
    rw [one, map_one, map_one] at this
    rw [scalar_iff_traceNormSq_eq]
    exact this.trans ((scalar_iff_traceNormSq_eq 1).1 ⟨1, by simp⟩)
  · intro s
    obtain ⟨R, trace⟩ := exists_rep (isChar_traceNormSq ρ)
    have fin := FiniteCoverTheory.Main.no_legs h a i Λ.group _ R Λ.isOpen fun g u x e => by
      obtain ⟨z, rfl⟩ := FiniteCoverTheory.Forms.unitExp_surjective u
      obtain rfl : x = FiniteCoverTheory.Forms.atCoset Λ ι g⁻¹ (FiniteCoverTheory.Forms.unitExp z) := Subtype.ext (e.trans (by rw [← congrArg (· * _ * g⁻¹) (inv_inv g)]; rfl))
      exact eq_one_of_trace _ (by rw [trace, (scalar_iff_traceNormSq_eq _).1 (s _ _)]; push_cast; ring)
    refine (((eventually_cofinite.1 k).image fun v => ‖(α v).sum‖).union (fin.image fun U => √‖U.1.trace‖)).subset ?_
    rintro _ ⟨v, rfl⟩
    by_cases good : (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = α v
    · obtain ⟨⟨u, fr⟩, e⟩ := good
      exact .inr ⟨_, ⟨u, rfl⟩, by simp [trace, eq_roots, e u fr]⟩
    · exact .inl ⟨v, good, rfl⟩

end GeneralLinearForms.Link.ST
