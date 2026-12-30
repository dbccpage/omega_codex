import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.TrivialFormValues
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam
open Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {K : LimitField p} [B.Over K.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel K.toSubgroup S)] {𝒞 𝒞' : Coef p} {ν : Ch K} {V : Values B .one} {π : ℕ → Z.Form}

namespace OneVal
open ArtinSoluble.C.Mix (IsAlgSeq fixedGrp)

end OneVal

theorem Values.IsStd.exists_val (hV : V.IsStd) (hK : CharacterCase.Ground B K) (hπ : IsLim B .one K π (pPlaces p) 𝒞) (one : ∀ m, (π m).IsPadicAvatar B.ι 1)
    (X : Xi₁ B K S 𝒞' ν) (t : Bool) : ∃ δ : Chars (Cl K.toSubgroup S) ℂ_[p], ∀ η, IsOfFinOrder (η / δ) → ∃ (χ ψ : Z.Twist K) (S' ψ' : _),
      CharacterCase.Crit B S t χ ((CharacterCase.half B t).indicator 1) ∧ (∀ g, (η (toCl _ S g) : ℂ_[p]) = (χ g : PadicAlgCl p)) ∧
      (∀ g, (ψ g : PadicAlgCl p) = (X.ω g : ℤ_[p]) • (χ g : PadicAlgCl p)) ∧ C.Mix.IsAlgSeq B.toZ S ψ ((CharacterCase.half B t).indicator 1) S' ψ' ∧
      (∀ (v : B.PrimesAboveP K) (σ : Emb p v.K), wt (B.comp v.emb (η.comp (toCl _ S))) σ = if side σ = t then 1 else 0) ∧
      ∀ n a, V.IsVal π t S n (tw ν η) a →
        Ultra.HasLim (fun m => (CharacterCase.halfSystemType B t).val (C.Mix.fixedGrp K) (S' m) ∅ (ψ' m)) (V.scal t 1 n (η.comp (toCl _ S)) • a) := by
  have hS : IsLevel K.toSubgroup S := Fact.out
  obtain ⟨χ₀, c⟩ := CharacterCase.exists_crit t hK hS
  obtain ⟨F, hF⟩ := C.Mix.PointsOnArcs.descend c.toIsPt
  have nm : ∀ x : PadicAlgCl p, ‖P.toPadicComplex₂ x‖ = ‖x‖ := norm_algebraMap' ℂ_[p]
  refine ⟨Chars.map _ nm F, fun η fin => ?_⟩
  obtain ⟨θ, fθ, q⟩ := Chars.exists_map_eq_of_finOrder _ nm fin
  obtain ⟨χ, pt, f, hχ⟩ := C.Mix.PointsOnArcs.exists_twist c.toIsPt (.id _) θ fθ
  have e : ∀ g, (η (toCl _ S g)).1 = P.toPadicComplex₂ (χ g).1 := fun g => by rw [← eq_div_iff_mul_eq''.1 q, ← map_mul, hχ, ← hF]; rfl
  obtain ⟨S', _, a⟩ := c.alg
  obtain ⟨_, b⟩ := C.Mix.AlgebraicSequences₂.of_fin B.toZ hK.fixed a.level (fun w n g m => mul_inv_eq_one.2 ((pt.unr w n g m).trans (c.unr w n g m).symm)) f
  replace a := C.Mix.AlgebraicSequences₂.mul a b
  rw [mul_div_cancel, add_zero] at a
  obtain ⟨ω, hω⟩ : ∃ ω : Z.Twist K, ∀ g, (ω g).1 = algebraMap ℤ_[p] _ (X.ω g) :=
    ⟨.comp ⟨_, Continuous.units_map (algebraMap ℤ_[p] (PadicAlgCl p)).toMonoidHom
      ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val)⟩ X.ω, fun _ => rfl⟩
  obtain ⟨_, b⟩ := C.Mix.AlgebraicSequences₂.of_fin (χ := ω) B.toZ hK.fixed a.level (fun w n g m => Units.ext (by simp [hω, X.unr w n g m]))
    (C.Mix.PointsOnArcs.fin_iff.2 ⟨2, two_pos, fun g => Units.ext (by rw [← map_pow, hω, map_pow, X.branch.sq]; simp)⟩)
  replace b := C.Mix.AlgebraicSequences₂.mul b a
  rw [zero_add] at b
  have ty : type B t = CharacterCase.half B t := Set.ext fun g => (CharacterCase.mem_half (g := ofAbsGaloisRat p g)).symm.trans (by simp)
  refine ⟨χ, ω * χ, S', _, ⟨pt, c.crit, _, _, a⟩, e, fun g => by rw [Algebra.smul_def, ← hω]; rfl, b, fun v σ => ?_, fun n x val => ?_⟩
  · obtain ⟨s, rfl, q⟩ := Scal.glob_spec v σ
    rw [(OneVal.isLift (χ := η.comp (toCl _ S)) hK.fixed a e).wt_comp, ← q, ← ty]
    simp [Set.indicator, Scal.glob_mem]
  have l := OneVal.isLift (χ := tw ν η) hK.fixed b fun g => by
    rw [Scal.tw_apply, ContinuousMonoidHom.mul_apply, Units.val_mul, Units.val_mul, map_mul, e, hω, X.ν_eq, X.ω_eq, map_intCast, map_intCast]
  replace val := val ⟨_, _, l, fun g m => by rw [ty] at m; simp [m, Basic.one, Basic.top], fun g m => by rw [ty] at m; simp [m, Basic.one, Basic.top]⟩ _ _ _ l a.level
  have loc : ∀ g, B.comp g (tw ν η) = B.comp g (η.comp (toCl _ S)) := fun g => ContinuousMonoidHom.ext fun u => by
    rw [B.comp_apply, B.comp_apply, Scal.tw_apply]
    have := (X.ω_eq _).symm.trans (congrArg Units.val (X.branch.triv _ (B.place_mem g) (B.loc K g (art _ u)) (B.mem_D.2 ⟨_, rfl⟩)))
    exact mul_eq_right.2 (Units.ext (by rw [X.ν_eq, Int.cast_eq_one.1 this]; simp))
  simp only [Values.scal, loc, OneVal.cen_eq_one hπ one] at val ⊢
  refine val.congr ?_
  filter_upwards [hπ.basic, l.alg _ hπ.field, (C.Mix.MixedFunctionalEquation.fieldSeq hK.fixed).unique hπ.field] with m bas w q
  have u := Aut.isTwist w
  obtain ⟨N, wt⟩ := Aut.of_isTwist bas.le_E w u
  have av := C.Mix.AlgebraicSequences₂.isPadicAvatar_of_isTwist (B := B.toZ) (one m) u N
  rw [one_mul] at av
  rw [← q, ← u.field, C.Typ.val_eq av]
  exact OneVal.lval hV (u.field.trans_le (le_inf bas.le_E bas.le_E₀)) (fun g => by rw [wt, bas.wt, show Basic.one.weights = {0} by decide]; simp) _

end ArtinSoluble.L.Fam
