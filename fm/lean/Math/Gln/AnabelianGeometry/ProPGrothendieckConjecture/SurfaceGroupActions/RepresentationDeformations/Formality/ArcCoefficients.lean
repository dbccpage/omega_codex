import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def gcP (f : X.F) (t : GeneratorFreeAlgebra X) : ℂ_[p] := (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) t).coeff.sum fun q c => c • f q
theorem gc_sub (f : X.F) (t u : GeneratorFreeAlgebra X) : gcP f (t - u) = gcP f t - gcP f u := by
  rw [gcP, map_sub]
  exact Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _
section
variable {S : Type} [Ring S] [Algebra ℚ_[p] S] {x : S} (hx : ∀ s, Commute x s)
include hx
theorem gc_hom (y : X.I → S) {j : ℕ} {t : GeneratorFreeAlgebra X} (h : t ∈ HomogeneousFreeAlgebraPart X j) : FreeAlgebra.lift ℚ_[p] (fun k => x * y k) t = x ^ j * FreeAlgebra.lift ℚ_[p] y t := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add u v i _ _ a b => simp [a, b, mul_add]
  | mem_mul m o i u _ a =>
    rw [map_mul, map_mul, a, show FreeAlgebra.lift ℚ_[p] (fun k => x * y k) m = x * FreeAlgebra.lift ℚ_[p] y m by
      induction o using Submodule.span_induction with
      | mem _ e => obtain ⟨k, rfl⟩ := e; simp
      | zero => simp
      | add _ _ _ _ a b => simp [a, b, mul_add]
      | smul _ _ _ a => simp [a], pow_succ', mul_assoc, mul_assoc, ((hx _).pow_left i).left_comm]
theorem gc_arc (ψ : X.Q →* S) (y : X.Q → S) (e : ∀ q, ψ q = 1 + x * y q) (Λ : S →ₗ[ℚ_[p]] ℂ_[p]) :
    (∀ c, (Continuous fun q => Λ (ψ q)) → (∀ s, Λ (x ^ c * s) = 0) → IsKilledByAugmentationPower ⊤ c fun q => Λ (ψ q)) ∧
    ∀ j, ∀ t ∈ HomogeneousFreeAlgebraPart X j, gcP (fun q => Λ (ψ q)) t = Λ (x ^ j * FreeAlgebra.lift ℚ_[p] (y ∘ X.z) t) := by
  have d : ∀ l : List X.Q, ∃ s, ∀ q, IteratedDifference₂ l (fun q => Λ (ψ q)) q = Λ (x ^ l.length * s * ψ q) := fun l => by
    induction l with
    | nil => exact ⟨1, fun q => by simp [IteratedDifference₂]⟩
    | cons u l i =>
      obtain ⟨s, i⟩ := i
      refine ⟨s * y u, fun q => ?_⟩
      show IteratedDifference₂ l _ (u * q) - IteratedDifference₂ l _ q = _
      rw [i, i, ← map_sub, map_mul, e u, List.length_cons, pow_succ, mul_assoc _ x, (hx s).left_comm]
      congr 1; noncomm_ring
  refine ⟨fun c k o => ⟨k, fun l u _ => funext fun q => ?_⟩, fun j t h => ?_⟩
  · obtain ⟨s, i⟩ := d l
    rw [i, u, mul_assoc, o]; rfl
  rw [← gc_hom hx _ h, show FreeAlgebra.lift ℚ_[p] (fun k => x * (y ∘ X.z) k) = (MonoidAlgebra.lift ℚ_[p] S X.Q ψ).comp
    (FreeAlgebra.lift ℚ_[p] fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) by ext k; simp [e], AlgHom.comp_apply, MonoidAlgebra.lift_apply, map_finsuppSum]
  simp only [map_smul]; rfl
end
variable {n : Type} [Fintype n] [DecidableEq n]
def gcC (k l : n) (j : ℕ) : Matrix n n (PowerSeries ℂ_[p]) →ₗ[ℚ_[p]] ℂ_[p] := ⟨⟨fun a => (a k l).coeff j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def matrixConstantCoeff : Matrix n n (PowerSeries ℂ_[p]) →ₐ[ℚ_[p]] Matrix n n ℂ_[p] := AlgHom.mapMatrix ⟨PowerSeries.constantCoeff, fun _ => rfl⟩
omit [Fintype n] [DecidableEq n] in
theorem gc_c (k l : n) (j c : ℕ) (a : Matrix n n (PowerSeries ℂ_[p])) : gcC k l j ((PowerSeries.X : PowerSeries ℂ_[p]) ^ c • a) = if c ≤ j then gcC k l (j - c) a else 0 :=
  PowerSeries.coeff_X_pow_mul' _ _ _
theorem gc_0 (k l : n) (a : Matrix n n (PowerSeries ℂ_[p])) : gcC k l 0 a = matrixConstantCoeff a k l := PowerSeries.coeff_zero_eq_constantCoeff_apply _
theorem gc_div (α : X.Q →* Matrix n n (PS p Unit)) (h : ∀ q k l, (α q - 1) k l 0 = 0) : ∃ a : X.Q → Matrix n n (PowerSeries ℂ_[p]), ∀ q,
    α q = 1 + (PowerSeries.X : PowerSeries ℂ_[p]) • a q ∧ matrixConstantCoeff (a q) = of fun l m => α q l m (.single () 1) := by
  choose a e using fun q k l => PowerSeries.X_dvd_iff.2 (h q k l)
  have e : ∀ q, α q = 1 + (PowerSeries.X : PowerSeries ℂ_[p]) • of (a q) := fun q => sub_eq_iff_eq_add'.1 (Matrix.ext (e q))
  refine ⟨fun q => of (a q), fun q => ⟨e q, Matrix.ext fun k l => .symm (show gcC k l 1 (α q) = _ from ?_)⟩⟩
  rw [e, map_add, ← pow_one PowerSeries.X, gc_c, ← gc_0, show gcC k l 1 1 = 0 from show PowerSeries.coeff 1 ((1 : Matrix n n (PowerSeries ℂ_[p])) k l) = 0 by
    rw [one_apply]; split_ifs <;> simp [PowerSeries.coeff_one]]
  simp
theorem gc_fam (α : X.Q →* Matrix n n (PS p Unit)) (f : ∀ k l I, Continuous fun q => α q k l I) (h : ∀ q k l, (α q - 1) k l 0 = 0) (k l : n) (c : ℕ) :
    (IsKilledByAugmentationPower ⊤ (c + 1) fun q => α q k l (.single () c)) ∧ ∀ j ≥ c, ∀ t ∈ HomogeneousFreeAlgebraPart X j, gcP (fun q => α q k l (.single () c)) t =
      if j = c then FreeAlgebra.lift ℚ_[p] (fun i => (of fun l m => α (X.z i) l m (.single () 1) : Matrix n n ℂ_[p])) t k l else 0 := by
  obtain ⟨a, e⟩ := gc_div α h
  obtain ⟨u, v⟩ := gc_arc (S := Matrix n n (PowerSeries ℂ_[p])) (x := algebraMap (PowerSeries ℂ_[p]) _ PowerSeries.X) (fun s => Algebra.commutes _ s) α a
    (fun q => by rw [← Algebra.smul_def]; exact (e q).1) (gcC k l c)
  refine ⟨u _ (f k l _) fun s => by rw [← map_pow, ← Algebra.smul_def, gc_c, if_neg (by omega)], fun j o t m => (v j t m).trans ?_⟩
  rw [← map_pow, ← Algebra.smul_def, gc_c]
  refine ite_congr (by simp; omega) (fun w => ?_) fun _ => rfl
  rw [w, Nat.sub_self, gc_0, ← AlgHom.comp_apply]
  exact congrArg (fun φ : GeneratorFreeAlgebra X →ₐ[ℚ_[p]] Matrix n n ℂ_[p] => φ t k l) (FreeAlgebra.hom_ext (funext fun i => by simp [(e _).2]))
end ProPGrothendieck.SurfaceGroupOuterActions.A
