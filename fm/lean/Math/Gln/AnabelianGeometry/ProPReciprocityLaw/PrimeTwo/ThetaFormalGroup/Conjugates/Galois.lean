import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Conjugates
open Matrix ProP.Family ProP.Family.Varieties Filter Topology
open ProP.Count (Mat IsLocal)
open Reduction.Fock (toReal toReal_apply)
open Forms.Siegel.Galois (exists_common_denominator exists_automorphism countable_closure)

variable {ι : ℂ ≃+* ℂ_[2]} {d g : ℕ} {Ω Ω' : Mat g ℂ}

theorem eq_of_eq_on_rationals {f h : (Fin d → ℂ) → ℂ} (hf : ∀ x, AnalyticAt ℂ f x) (hh : ∀ x, AnalyticAt ℂ h x)
    (e : ∀ x, f (toComplex x) = h (toComplex x)) : f = h := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have ch : Continuous h := continuous_iff_continuousAt.2 fun x => (hh x).continuousAt
  have real (x : Fin d → ℝ) : f (fun i => x i) = h fun i => x i :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) e
  funext z
  let L (t : ℂ) (i) : ℂ := (z i).re + (z i).im * t
  have hL (t) : AnalyticAt ℂ L t := .pi fun i => by fun_prop
  have near : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ => Complex.ofReal_ne_zero.2
  have : f ∘ L = h ∘ L := AnalyticOnNhd.eq_of_frequently_eq (fun t _ => (hf _).comp (hL t))
    (fun t _ => (hh _).comp (hL t))
    (near.frequently (.of_forall fun t => by simpa [L] using real fun i => (z i).re + (z i).im * t))
  simpa [L] using congrFun this Complex.I

theorem mem_closure_of_fixed {X : Set ℂ} (hX : X.Countable) {t : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ X, σ x = x) → σ t = t) : t ∈ Subfield.closure X := by
  have hF := countable_closure hX
  have le := Subfield.subset_closure (s := X)
  generalize Subfield.closure X = F at hF le
  have alg : IsAlgebraic F t := (SiegelZilberPink.F.complexAutOfAlgIndependent_of SiegelZilberPink.F.complexAutExtension_holds F hF).2.1 _ <| (Set.countable_singleton t).mono <| by
    rintro _ ⟨σ, hσ, rfl⟩
    exact h σ fun x hx => hσ x (le hx)
  have irr := Fact.mk (minpoly.irreducible alg.isIntegral)
  by_contra ht
  obtain ⟨y, ne, hy⟩ := (notMem_iff_exists_ne_and_isConjRoot (K := F) (x := t) irr.out.separable
    (IsAlgClosed.splits _)).1 fun ⟨a, ha⟩ => ht (ha ▸ a.2)
  have : Countable (Polynomial F) := Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  have := (AdjoinRoot.mk_surjective (g := minpoly F t)).countable
  obtain ⟨σ, hσ⟩ := exists_automorphism (AdjoinRoot.lift (algebraMap F ℂ) t (minpoly.aeval F t))
    (AdjoinRoot.lift (algebraMap F ℂ) y hy.aeval_eq_zero)
  refine ne ((h σ fun x hx => ?_).symm.trans ?_)
  · exact (congrArg σ (AdjoinRoot.lift_of _)).symm.trans ((hσ (.of _ ⟨x, le hx⟩)).trans (AdjoinRoot.lift_of _))
  · exact (congrArg σ (AdjoinRoot.lift_root _)).symm.trans ((hσ (.root _)).trans (AdjoinRoot.lift_root _))

structure Conjugation (σ : ℂ ≃+* ℂ) (Ω Ω' : Mat g ℂ) where
  factor : ℂ
  source : IsPeriodMatrix Ω
  target : IsPeriodMatrix Ω'
  roots : ∀ ζ : ℂ, ζ ^ 32 = 1 → σ ζ = ζ
  map_null : σ ∘ null Ω = factor • null Ω'

namespace Conjugation
variable {σ : ℂ ≃+* ℂ} (K : Conjugation σ Ω Ω')

def of (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω') : Conjugation σ Ω Ω' :=
  ⟨k.2.choose, h, h', k.1, k.2.choose_spec⟩

theorem factor_ne_zero : K.factor ≠ 0 := ne_zero_of_comp_eq_smul (null_ne_zero K.source) K.map_null

theorem symm_comp_eq_iff {u v : Quarter g → ℂ} : σ.symm ∘ v = σ.symm K.factor⁻¹ • u ↔ σ ∘ u = K.factor • v := by
  simp only [funext_iff, Function.comp_apply, Pi.smul_apply, smul_eq_mul, σ.symm_apply_eq, map_mul,
    σ.apply_symm_apply, eq_inv_mul_iff_mul_eq₀ K.factor_ne_zero]
  exact forall_congr' fun _ => eq_comm

def symm : Conjugation σ.symm Ω' Ω :=
  ⟨_, K.target, K.source, fun ζ hζ => σ.symm_apply_eq.2 (K.roots ζ hζ).symm, K.symm_comp_eq_iff.2 K.map_null⟩

def form (s : Quarter g → ℂ) (β : Quarter g) : ℂ := σ (s β) * K.factor

theorem form_surjective : K.form.Surjective := fun s =>
  ⟨fun β => σ.symm (s β / K.factor), funext fun β => by simp [form, K.factor_ne_zero]⟩

theorem form_eq_iff {s s'} : K.form s = s' ↔ ∀ β β', σ (s β * null Ω β') = s' β * null Ω' β' := by
  have e (β) : σ (null Ω β) = K.factor * null Ω' β := congrFun K.map_null β
  obtain ⟨β', h⟩ := Function.ne_iff.1 (null_ne_zero K.target)
  simp only [map_mul, e, ← mul_assoc]
  exact ⟨fun h _ _ => h ▸ rfl, fun H => funext fun β => mul_right_cancel₀ h (H β β')⟩

theorem map_thetaForm {x x' c} (h : σ ∘ coord Ω (toReal x) = (c : ℂ) • coord Ω' (toReal x')) (s) :
    σ (thetaForm Ω s (toComplex x)) = c / K.factor * thetaForm Ω' (K.form s) (toComplex x') := by
  have e (β) : σ (coord Ω (toReal x) β) = c * coord Ω' (toReal x') β := congrFun h β
  have := K.factor_ne_zero
  simp only [thetaForm_toComplex, dotProduct, map_sum, map_mul, Finset.mul_sum, e, form]
  exact Finset.sum_congr rfl fun β _ => by field_simp

def Moves (x x' : Fin (g + g) → ℚ) : Prop :=
  ∀ k : ℤ, σ ∘ coord Ω (toReal (k • x)) = K.factor • coord Ω' (toReal (k • x'))

theorem exists_moves (x) : ∃ x', K.Moves x x' := by
  obtain ⟨c, H⟩ := exists_matrix_level K.source K.target ⟨K.roots, _, K.map_null⟩
  obtain ⟨N, m, hN, rfl⟩ := exists_common_denominator x
  obtain ⟨U, hU, -⟩ := H N hN.ne'
  obtain rfl : K.factor = c := smul_left_injective ℂ (null_ne_zero K.target) <| K.map_null.symm.trans <| by
    simpa [null, ← Pi.zero_def] using hU 0
  have e (k : ℤ) (m : Fin (g + g) → ℤ) : toReal (k • fun i => (m i / N : ℚ)) = fun i => ((k • m) i / N : ℝ) := by
    ext
    simp [toReal_apply, mul_div_assoc]
  exact ⟨fun i => (U *ᵥ m) i / N, fun k => by rw [e, e, hU, mulVec_smul]⟩

theorem exists_preimage_moves (x') : ∃ x, K.Moves x x' :=
  (K.symm.exists_moves x').imp fun _ h k => K.symm_comp_eq_iff.1 (h k)

structure Takes (f f' : (Fin (g + g) → ℂ) → ℂ) : Prop where
  left : ∀ x, AnalyticAt ℂ f x
  right : ∀ x, AnalyticAt ℂ f' x
  eq : ∀ x x', K.Moves x x' → σ (f (toComplex x)) = f' (toComplex x')

theorem takes_const (c : ℂ) : K.Takes (fun _ => c) fun _ => σ c :=
  ⟨fun _ => analyticAt_const, fun _ => analyticAt_const, fun _ _ _ => rfl⟩

theorem takes_form (s) : K.Takes (thetaForm Ω s) (thetaForm Ω' (K.form s)) :=
  ⟨(thetaForm_mem K.source _).1, (thetaForm_mem K.target _).1, fun _ _ h => by
    simpa [K.factor_ne_zero] using K.map_thetaForm (h 1) s⟩

namespace Takes
variable {K} {f f' h h' : (Fin (g + g) → ℂ) → ℂ} (a : K.Takes f f')
include a

theorem origin : σ (f 0) = f' 0 := by
  simpa using a.eq 0 0 fun k => by simpa only [smul_zero, map_zero, null] using K.map_null

theorem unique (b : K.Takes f h') : f' = h' := eq_of_eq_on_rationals a.right b.right fun x' =>
  (K.exists_preimage_moves x').elim fun _ m => (a.eq _ _ m).symm.trans (b.eq _ _ m)

theorem add (b : K.Takes h h') : K.Takes (f + h) (f' + h') :=
  ⟨fun x => (a.1 x).add (b.1 x), fun x => (a.2 x).add (b.2 x), fun _ _ m => by simp [a.eq _ _ m, b.eq _ _ m]⟩

theorem mul (b : K.Takes h h') : K.Takes (f * h) (f' * h') :=
  ⟨fun x => (a.1 x).mul (b.1 x), fun x => (a.2 x).mul (b.2 x), fun _ _ m => by simp [a.eq _ _ m, b.eq _ _ m]⟩

theorem smul (c : ℂ) : K.Takes (c • f) (σ c • f') := (K.takes_const c).mul a

theorem comp_smul (k : ℤ) : K.Takes (fun x => f ((k : ℂ) • x)) fun x => f' ((k : ℂ) • x) :=
  ⟨fun _ => (a.1 _).comp (by fun_prop), fun _ => (a.2 _).comp (by fun_prop), fun x x' m => by
    simpa only [map_zsmul, Int.cast_smul_eq_zsmul] using
      a.eq (k • x) (k • x') fun j => by simpa only [mul_smul] using m (j * k)⟩

theorem even (e : f.Even) : f'.Even :=
  congrFun (a.unique (h' := fun x => f' (-x)) (by simpa [e _] using a.comp_smul (-1))).symm

theorem supLE_iff (hσ : IsLocal ι σ) {C} : SupLE ι C f' ↔ SupLE ι C f :=
  ⟨fun H x => (K.exists_moves x).elim fun x' m => by rw [← hσ, a.eq _ _ m]; exact H x',
    fun H x' => (K.exists_preimage_moves x').elim fun x m => by rw [← a.eq _ _ m, hσ]; exact H x⟩

end Takes

theorem norm_div_factor (hσ : IsLocal ι σ) (H : HasCoordinates ι Ω) (H' : HasCoordinates ι Ω') {x x' c}
    (h : σ ∘ coord Ω (toReal x) = (c : ℂ) • coord Ω' (toReal x')) : ‖ι (c / K.factor)‖ = 1 := by
  have e (s) := (hσ _).symm.trans (congrArg (‖ι ·‖) (K.map_thetaForm h s))
  obtain ⟨s, hs, one⟩ := H.unit x
  obtain ⟨t, ht, one'⟩ := K.form_surjective.exists.1 (H'.unit x')
  refine le_antisymm ?_ ?_
  · simpa only [e, one', mul_one] using ((K.takes_form t).supLE_iff hσ).1 ht x
  · specialize e s
    rw [one, map_one, norm_one, map_mul, norm_mul] at e
    exact e.trans_le (mul_le_of_le_one_right (norm_nonneg _) (((K.takes_form s).supLE_iff hσ).2 hs x'))

end Conjugation
end MainClauses.AnabelianReciprocity.ProP.Two.Model.Conjugates
