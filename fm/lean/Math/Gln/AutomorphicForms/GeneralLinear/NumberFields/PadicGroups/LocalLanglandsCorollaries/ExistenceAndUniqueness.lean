import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.OperationsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.IntegralsDetermineFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.AdditiveCharacterPairs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericityCriterion
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.LinkedSegments
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.DiscreteSeriesSupports
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.ParameterParts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.FactorsWithoutMonodromy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.ParameterFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Weight
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SlopePolygon
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace DeterminedLc
open BoundedParameterInverseRoots DataLc
variable {n : ℕ} {π : Irr v n} {l l' : List (Piece v)} {ψ : AddChar (kv v) ℂ}
omit [AdeleTopologyProperties K] in
theorem alike_iff (B : IsBijection par) {ρ ρ' : Σ d, Irr v d} : Alike ρ ρ' ↔ par ρ.2 = par ρ'.2 := by
  obtain ⟨d, ρ⟩ := ρ
  obtain ⟨d', ρ'⟩ := ρ'
  refine ⟨?_, fun e => ?_⟩
  · rintro ⟨rfl : d = d', i⟩
    exact (B.injective _ _).2 i
  · obtain rfl : d = d' := Nat.cast_injective (R := ℂ) ((ParameterSlopeDecomposition.param_one (B.parameter ρ)).symm.trans ((congrFun e 1).trans (ParameterSlopeDecomposition.param_one (B.parameter ρ'))))
    exact ⟨rfl, (B.injective _ _).1 e⟩
omit [AdeleTopologyProperties K] in
theorem sorted {w} (h : π.LanglandsData w l) : l.Pairwise (·.x < ·.x) := by
  induction h with
  | one => simp
  | cons _ _ _ _ _ _ _ _ c _ _ _ j => exact .cons c j
theorem data (L : Pairs.Place v) (z : l ≠ []) (h : ∀ d ∈ l, d.τ.Tempered) (s : l.Pairwise (·.x < ·.x)) : ∃ π : Irr v (l.map (·.n)).sum, π.LanglandsData False l := by
  induction s with
  | nil => exact (z rfl).elim
  | @cons d l c _ i =>
    rw [List.forall_mem_cons] at h
    obtain ⟨σ, b⟩ := d.τ.exists_twist d.x
    obtain rfl | e := eq_or_ne l []
    · exact ⟨σ, .one σ d.τ d.x h.1 b⟩
    · obtain ⟨π', k⟩ := i e h.2
      exact (LanglandsClassification.ex rfl σ π' L).imp fun π j => .cons rfl π σ π' d l (.one σ d.τ d.x h.1 b) k c j False.elim
theorem lists (H : Ctx L R a ε par) (h : ∀ d ∈ l, d.τ.Tempered) (h' : ∀ d ∈ l', d.τ.Tempered) (s : l.Pairwise (·.x < ·.x)) (s' : l'.Pairwise (·.x < ·.x)) :
    (l.map fun d => nu d.x * par d.τ).sum = (l'.map fun d => nu d.x * par d.τ).sum ↔ List.Forall₂ (fun d e => d.x = e.x ∧ par d.τ = par e.τ) l l' := by
  refine ⟨fun e => ?_, fun e => congrArg _ (List.forall₂_eq_eq_eq ▸ List.rel_map (fun _ _ b => by rw [b.1, b.2]) e)⟩
  induction s generalizing l' with
  | nil => simpa [List.eq_nil_iff_forall_not_mem] using (slopes_iff H h' ∅).1 (e ▸ ParameterSlopeDecomposition.slopes_zero)
  | @cons d l c _ i =>
    cases s' with
    | nil => exact ((slopes_iff H h ∅).1 (e ▸ ParameterSlopeDecomposition.slopes_zero) d (by simp)).elim
    | @cons d' l' c' s' =>
      rw [List.forall_mem_cons] at h h'
      have z (d : Piece v) (h : d.τ.Tempered) : nu d.x * par d.τ ≠ 0 := fun e => H.built.byLimits.ne_zero h (by rw [← nu_neg_mul d.x (par _), e, mul_zero])
      obtain ⟨x, y, w⟩ := ParameterBijection.split_unique (s_slopes H.set.place) (ParameterSlopeDecomposition.slopes_single rfl (H.built.byLimits.eff h.1)) ((slopes_iff H h.2 _).2 c)
        (ParameterSlopeDecomposition.slopes_single rfl (H.built.byLimits.eff h'.1)) ((slopes_iff H h'.2 _).2 c') (z d h.1) (z d' h'.1) e
      exact .cons ⟨x, by rw [← nu_neg_mul d.x (par _), y, x, nu_neg_mul]⟩ (i h.2 h'.2 s' w)
omit [AdeleTopologyProperties K] in
theorem cuspidal {S} (h : π.Support S) : ∀ ρ ∈ S, ρ.2.Supercuspidal := by
  induction h with
  | cusp ρ c => simpa using c
  | step _ _ _ _ _ _ _ _ _ i j => exact fun ρ b => (Multiset.mem_add.1 b).elim (i ρ) (j ρ)
theorem support (H : Ctx L R a ε par) {S S' : Multiset (Σ d, Irr v d)} (h : ∀ ρ ∈ S, ρ.2.Supercuspidal) (h' : ∀ ρ ∈ S', ρ.2.Supercuspidal)
    (e : (S.map fun ρ => par ρ.2).sum = (S'.map fun ρ => par ρ.2).sum) : Multiset.Rel Alike S S' := by
  have B := H.built.bijection
  choose! x hx using fun (ρ : Σ d, Irr v d) c => ((B.supercuspidal ρ.2).1 c).2
  have := LinkedLc.total_inj H.set.place (u := S.map fun ρ => (nu (x ρ) * par ρ.2, -x ρ)) (u' := S'.map fun ρ => (nu (x ρ) * par ρ.2, -x ρ))
    (Multiset.forall_mem_map_iff.2 fun ρ b => hx ρ (h ρ b)) (Multiset.forall_mem_map_iff.2 fun ρ b => hx ρ (h' ρ b)) (by simpa [LinkedLc.total, nu_neg_mul] using e)
  refine (Multiset.rel_map.1 (Multiset.rel_eq.2 this)).mono fun ρ _ ρ' _ b => (alike_iff B).2 ?_
  simpa [nu_neg_mul] using congrArg (fun y => nu y.2 * y.1) b
theorem segment (H : Ctx L R a ε par) (C : Corollaries a ε par) {d} (ρ : Irr v d) (k : ℕ) (s : ρ.Supercuspidal) :
    (∃ π : Irr v ((k + 1) * d), ρ.Segment k π) ∧ ∀ n (π : Irr v n), ρ.Segment k π → ∃ (π₀ : Irr v n) (x : ℝ), π₀.Discrete ∧ π₀.Twist π (absPow x) := by
  have B := H.built.bijection
  refine ⟨(B.surjective _ (Nat.mul_pos k.succ_pos ρ.pos) (C.closed _ _ _ _ (ParameterSlopeDecomposition.param_of_isChar (PartsLc.isChar_sym k)) (ParameterSlopeDecomposition.param_twist (k / 2) (B.parameter ρ))).2).imp
    fun π e => ((C.segments _ π).1 d ρ k s).2 (e.trans (mul_comm _ _)), fun n π h => ?_⟩
  obtain ⟨u, x, i⟩ := (B.supercuspidal ρ).1 s
  obtain ⟨π₀, b⟩ := π.exists_twist (-(k / 2 - x : ℝ))
  refine ⟨π₀, k / 2 - x, (B.discrete _).2 ?_, by simpa only [neg_neg] using b.absPow_neg⟩
  rw [B.twist _ _ _ b, show par π = _ from ((C.segments _ π).1 d ρ k s).1 h, ← mul_assoc, ← mul_assoc, ← nu_add]
  simpa using PartsLc.irred_mul i (PartsLc.noMonodromy_nu _ u) k
omit [AdeleTopologyProperties K] in
theorem generic_shift (c : (kv v)ˣ) (h : π.Generic ψ) : π.Generic (ψ.mulShift c.val) := have ⟨W, b, d⟩ := h
  ⟨_, CharacterLc.model_shift π c 1 b, fun e => d (funext fun g => by simpa using congrFun e ((Pairs.torus n c)⁻¹ * g))⟩
theorem line (J : St_induce v) (Y : WhittakerHeredity L) (π : Irr v n) (c : (kv v)ˣ) : ∃ Λ, ∀ Λ', Pairs.Models.Functional π.ρ (L.ψ.mulShift c.val) Λ' ↔ ∃ b : ℂ, Λ' = b • Λ := by
  obtain ⟨S, s⟩ := SegmentsLc.exists_support L π
  obtain ⟨I, b, f, i⟩ := J.support n π S s
  obtain ⟨Λ, one⟩ := Y.one n I S b
  refine ⟨(Λ ∘ₗ f.toLinearMap) ∘ₗ π.ρ (Pairs.torus n c), fun Λ' => ⟨fun h => ?_, ?_⟩⟩
  · have := h.shift c⁻¹
    rw [AddChar.mulShift_mulShift, c.mul_inv, AddChar.mulShift_one, show Pairs.torus n c⁻¹ = (Pairs.torus n c)⁻¹ by rw [Pairs.torus, Pairs.torus, Pairs.diagonal_units_inv₂]; congr 1] at this
    obtain ⟨_, w, e⟩ := Y.extend n I π.toAdm f _ i this
    obtain ⟨z, rfl⟩ := (one _).1 w
    exact ⟨z, LinearMap.ext fun x => by simpa using (e (π.ρ (Pairs.torus n c) x)).symm⟩
  · rintro ⟨z, rfl⟩
    exact Pairs.Models.Functional.shift (GenericLc.pull f ((one _).2 ⟨z, rfl⟩)) c
end DeterminedLc

open DeterminedLc in
theorem c_determined [Footing] (H : Ctx L R a ε par) (C : Corollaries a ε par) (J : St_induce v) (Y : WhittakerHeredity L) (A : KeepsAllSupports par) (G : GenericCriterion ε par) : Determined a := by
  have B := H.built.bijection
  have P := c_parts H.set.place
  have W := c_weight H.set.place P
  refine ⟨(((Deligne.endClassOf.2 K).1 p t v H.set.place).2 a H.loc.artin).1.comp fun w => ⟨⟨(w.1, 1), w.2⟩, rfl⟩, fun _ => H.built.global.discrete, fun _ => data L, fun n π π' l l' h h' => ?_,
    fun _ => segment H C, fun n π S S' h h' => ?_, fun n π μ ψ δ s => ⟨fun l h => ?_, ?_⟩, fun μ ψ c s => s.2.elim fun _ h => ⟨_, _, measure h c⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ => standard, fun _ _ _ _ _ _ _ _ _ _ _ _ => rankin⟩
  · simp only [alike_iff B]
    rw [← B.injective, DataLc.par_eq H h, DataLc.par_eq H h', lists H (DataLc.tempered h) (DataLc.tempered h') (sorted h) (sorted h')]
  · obtain ⟨σ, b⟩ := (P.parts n _ (B.parameter π)).exists
    exact support H (cuspidal h) (cuspidal h') (((A n π σ b).1 S h).trans ((A n π σ b).1 S' h').symm)
  · obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro (CharacterLc.exists_shift L.self s) (CharacterLc.exists_shift s L.self)
    obtain ⟨σ, b⟩ := (P.parts n _ (B.parameter π)).exists
    obtain ⟨⟨β, E⟩, f⟩ := (C.factors _ _ (C.closed _ _ _ _ (B.parameter π) (C.closed _ _ _ _ (B.parameter π) (B.parameter π)).1).2).exists
    have g := G n π _ _ H.set.std
    exact ⟨fun i => GenericLc.whole H P (c_polygon H J) W A h σ b ((c_linked H (c_factors H) P (c_flat H (c_factors H) P) W _ σ β E b f).1 ((g.2 β E f).1 (e' ▸ generic_shift c' i))),
      fun i => e ▸ generic_shift c (g.1.2 ⟨l, i⟩)⟩
  · obtain ⟨c, rfl⟩ := CharacterLc.exists_shift L.self s
    exact line J Y π c

end GeneralLinearForms.LocalBijection
