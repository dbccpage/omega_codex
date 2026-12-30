import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Amice
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Measure

noncomputable section
namespace ArtinSoluble.C.Mix.Zero
open Z Amice PowerSeries

variable {p : ℕ} [hp : Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {χ : K.toSubgroup →* (𝕌 p)ˣ}
  {l : Dir p (Cl K.toSubgroup T)}

theorem admissible (h : IsCh T χ) (hl : l ∈ V t K T) {n : ℕ} (hn : χ ^ n = 1) {φ : ℤ_[p] → 𝕌 p} (c : Continuous φ) :
    IsLimFn T (fun g => χ g * φ (l (toCl _ T g)).toAdd) ∧ t.Cond n fun g => χ g * φ (l (toCl _ T g)).toAdd :=
  ⟨⟨⟨fun g a b => by simp only [map_mul, mul_comm], fun w hw g i hi => by simp [h.unr w hw i hi, toCl_inertia hw hi]⟩,
    (h.isLocallyConstant.comp Units.val).continuous.mul (c.comp (l.comp (toCl _ T)).continuous)⟩, fun w hw g i hi => by
      simp only [map_mul, map_pow, show χ i ^ n = 1 from DFunLike.congr_fun hn i, hl w hw i (w.I_le_D hi), one_pow, mul_one]⟩

theorem isMellinTransform_thetaZeroSeries (z : t.IsZero K T (t.zero K T)) (hT : IsLevel K T) (hl : l ∈ V t K T) {f : K.toSubgroup → 𝕌 p} {n}
    (hf : IsLimFn T f ∧ t.Cond (p ^ n) f) : IsMellinTransform (t.thetaZeroSeries K T f l) fun ν => t.zero K T fun g => f g * ν (l (toCl _ T g)) := by
  obtain ⟨C, hC⟩ := z.bound (p ^ n) (NeZero.pos _)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.1.cont.continuousOn
  refine mellin_of_bounded_measure (M := C * M) (ofZp p) continuous_ofPadicInt
    (t.zero K T ∘ₗ LinearMap.mulLeft _ f ∘ₗ LinearMap.funLeft _ _ fun g => (l (toCl _ T g)).toAdd) fun φ c r b => ?_
  have a := admissible (.one hT) hl (one_pow (p ^ n)) c
  simp only [MonoidHom.one_apply, Units.val_one, one_mul] at a
  rw [mul_assoc]
  exact hC _ (hf.1.comp₂ a.1 (· * ·) continuous_mul) (fun w hw g i hi => congrArg₂ (· * ·) (hf.2 w hw g i hi) (a.2 w hw g i hi)) _
    fun g => norm_mul_le_of_le (hM g trivial) (b _)

theorem mellin_thetaZeroGerms (z : t.IsZero K T (t.zero K T)) (h : IsCh T χ) (hl : l ∈ V t K T) :
    IsMellinTransform (thetaZeroGerms t K T χ l) fun ν => t.zero K T fun g => χ g * ν (l (toCl _ T g)) :=
  h.pow_eq.elim fun n hn => isMellinTransform_thetaZeroSeries (n := n) z h.level hl (by simpa only [mul_one] using admissible h hl hn (continuous_const (y := 1)))

theorem exists_coords (G : Type) [CommGroup G] [TopologicalSpace G] [h : IsFiniteZpModule p G] :
    ∃ s : Finset G, ∀ g, ∃ a : s → ℤ_[p], ∀ l : Dir p G, (l g).toAdd = ∑ i, a i * (l i).toAdd := by
  refine h.fg.imp fun s hs g => ?_
  let e : G →* Multiplicative (Dir p G → ℤ_[p]) := .mk' (fun g => .ofAdd fun l => (l g).toAdd) fun a b => funext fun l => map_mul l a b
  let M := Submodule.span ℤ_[p] (Set.range fun (i : s) (l : Dir p G) => (l i).toAdd)
  have c : IsClosed (M.toAddSubgroup.toSubgroup.comap e : Set G) :=
    (Submodule.isCompact_of_fg (N := M) (Submodule.fg_span (Set.finite_range _))).isClosed.preimage
      (continuous_pi fun l : Dir p G => continuous_toAdd.comp l.continuous)
  have m : (fun l : Dir p G => (l g).toAdd) ∈ M :=
    closure_minimal ((Subgroup.closure_le (M.toAddSubgroup.toSubgroup.comap e)).2 fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩) c (hs g)
  exact ((Submodule.mem_span_range_iff_exists_fun _).1 m).imp fun a e l => by simpa using (congrFun e l).symm

theorem poly (hT : IsLevel K T) (f n) : (fun l => coeff n (t.thetaZeroSeries K T f l)) ∈ PolyFn.sub (𝕌 p) (Dir p (Cl K.toSubgroup T)) := by
  have := System.zpFinite hT
  choose s a ha using exists_coords (Cl K.toSubgroup T)
  simp only [Typ.thetaZeroSeries, coeff_mk, map_choose_eq_eval]
  generalize t.zero K T = Θ
  induction cb (𝕌 p) n using Polynomial.induction_on generalizing f with
  | C c => simp only [Polynomial.eval_C]; exact Subalgebra.algebraMap_mem _ (Θ fun g => f g * c)
  | add P Q h k =>
    refine Set.mem_of_eq_of_mem (funext fun l => ?_) (add_mem (h f) (k f))
    simp only [Polynomial.eval_add, mul_add]; exact map_add Θ _ _
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C c * Polynomial.X ^ n = P at ih
    have lin (i : s) : (fun l : Dir p _ => ofZp p (l i.1).toAdd) ∈ PolyFn.sub (𝕌 p) _ := Algebra.subset_adjoin fun _ _ => map_add (ofZp p) _ _
    refine Set.mem_of_eq_of_mem (funext fun l => ?_)
      (sum_mem (t := .univ) fun (i : s) _ => mul_mem (lin i) (ih fun g => f g * ofZp p (a (toCl _ T g) i)))
    simp only [Finset.sum_apply, Pi.mul_apply, ← smul_eq_mul _ (Θ _), ← map_smul, ← map_sum]
    refine congrArg Θ (funext fun g => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul_X]
    generalize P.eval _ = y
    rw [ha, map_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem lead_iff {R : Type} [CommRing R] {n} {F : R⟦X⟧} {c} : Expansion.Lead n F c ↔ (∀ i < n, coeff i F = 0) ∧ coeff n F = c := by
  rw [← X_pow_dvd_iff, dvd_def, ← exists_and_right]
  exact exists_congr fun b => and_congr_right fun e => by simp [e, coeff_X_pow_mul']

theorem double {f n c} (h : Expansion.Lead n (t.thetaZeroSeries K T f l) c) : Expansion.Lead n (t.thetaZeroSeries K T f (l * l)) (2 ^ n * c) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Polynomial (𝕌 p) →ₗ[𝕌 p] 𝕌 p, ∀ P, μ P = t.zero K T fun g => f g * P.eval (ofZp p (l (toCl _ T g)).toAdd) :=
    ⟨t.zero K T ∘ₗ .pi fun g => f g • Polynomial.leval (ofZp p (l (toCl _ T g)).toAdd), fun _ => rfl⟩
  have e (i) : coeff i (t.thetaZeroSeries K T f (l * l)) = μ ((cb _ i).comp (.C 2 * .X)) := by
    simp only [Typ.thetaZeroSeries, coeff_mk, map_choose_eq_eval, hμ, Polynomial.eval_comp, Polynomial.eval_C_mul, Polynomial.eval_X, two_mul, ← map_add]; rfl
  simp only [lead_iff, Typ.thetaZeroSeries, coeff_mk, map_choose_eq_eval, ← hμ] at h
  exact lead_iff.2 ⟨fun i hi => by rw [e, homogeneous μ h.1 hi.le, h.1 i hi, mul_zero], by rw [e, homogeneous μ h.1 le_rfl, h.2]⟩

theorem translate (φ : K.toSubgroup) (n) : (t.zero K T fun g => χ (φ * g) * ofZp p (Ring.choose (l (toCl _ T (φ * g))).toAdd n)) =
    coeff n (PowerSeries.C (χ φ : 𝕌 p) * map (ofZp p) (binomialSeries ℤ_[p] (l (toCl _ T φ)).toAdd) * thetaZeroGerms t K T χ l) := by
  rw [coeff_mul]
  simp only [thetaZeroGerms, Typ.thetaZeroSeries, coeff_mk, ← smul_eq_mul _ (t.zero K T _), ← map_smul, ← map_sum]
  refine congrArg _ (funext fun g => ?_)
  simp only [map_mul, toAdd_mul, Ring.add_choose_eq _ (Commute.all (S := ℤ_[p]) _ _), map_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

end ArtinSoluble.C.Mix.Zero
