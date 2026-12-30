import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionFromComponents

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.NodalCurveReduction
open scoped Classical
theorem existsUnique_eq_of_trace_eq_sum {F L G : Type} [Field F] [CharZero F] [Field L] [Algebra F L] [FiniteDimensional F L] [Fintype G] (τ : G → L →ₐ[F] L)
    (h : ∀ y, algebraMap F L (Algebra.trace F L y) = ∑ g, τ g y) (s : L →ₐ[F] L) : ∃! g, τ g = s := by
  let ι := IsScalarTower.toAlgHom F L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have := Fintype.linearIndependent_iff.1 (linearIndependent_toLinearMap F L (AlgebraicClosure L)) (fun σ => ((Finset.univ.filter fun g => ι.comp (τ g) = σ).card : AlgebraicClosure L) - 1)
    (LinearMap.ext fun y => by
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
      rw [← trace_eq_sum_embeddings, ← ι.commutes, h, map_sum, ← Finset.sum_fiberwise _ (fun g => ι.comp (τ g)), sub_eq_zero]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun g m => by rw [← (Finset.mem_filter.1 m).2]; rfl) (ι.comp s)
  rw [sub_eq_zero, Nat.cast_eq_one, Finset.card_eq_one_iff_existsUnique] at this
  refine (existsUnique_congr fun g => ?_).1 this
  rw [Finset.mem_filter_univ]
  exact ⟨fun e => AlgHom.ext fun y => ι.injective (AlgHom.congr_fun e y), congrArg _⟩
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {M : CoordinatisedFunctionField K}
theorem gaussExtension_shift_center {c : K} (m : c ∈ O) {R} (h : IsGaussValuation₂ O M 0 1 R) : IsGaussValuation₂ O M c 1 R := ⟨h.1, fun a n => by
  have := h.2 _ (add_mem m n)
  rwa [map_one, div_one, map_zero, sub_zero, map_add, ← sub_sub, ← div_one (M.x - _), ← map_one M.κ] at this⟩
variable [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] (rs : IsResidueMap₂ O π)
include rs
theorem gaussExtension_unique_of_etale {B : Finset K} (et : M.IsEtaleOutside B) (h : ∀ b ∈ B, b ∈ O ∧ ∀ b' ∈ B, O.valuation (b - b') < 1 → b = b') {c} (m : c ∈ B) {R R'} (a : IsGaussValuation₂ O M 0 1 R) (a' : IsGaussValuation₂ O M 0 1 R') : R = R' := by
  let T : DiscTree₂ K := { I := Unit, c := fun _ => c, ρ := fun _ => 1, o := (), pa := id }
  have o : ∀ b ∈ B, (b - c) / 1 ∈ O := fun b n => by rw [div_one]; exact sub_mem (h b n).1 (h c m).1
  have q : ∀ b ∈ B, cl O π c 1 (some b) = some (π ((b - c) / 1)) := fun b n => if_pos (o b n)
  have tk : IsTreeOfFinset O π T B := ⟨fun _ => ⟨one_ne_zero, m⟩, fun _ n => (n rfl).elim, fun _ _ _ => rfl, fun b n _ e => by
    rw [rd, if_pos rfl] at e
    exact Option.some_ne_none _ ((q b n).symm.trans e), by
    rintro (_ | w) b n b' n' e e'
    · exact (Option.some_ne_none _ ((q b n).symm.trans e)).elim
    · have := (rs.eq_iff (o b n) (o b' n')).1 (Option.some.inj (((q b n).symm.trans e.1).trans (e'.1.symm.trans (q b' n'))))
      exact (h b n).2 b' n' (by simpa using this)⟩
  obtain ⟨Φ⟩ := gaussFamilyFirstStatement_holds K k O π rs M T.I T.c T.ρ fun _ => one_ne_zero
  obtain ⟨v, ⟨-, rfl⟩, -⟩ := Φ.all () R (gaussExtension_shift_center (h c m).1 a)
  obtain ⟨w, ⟨-, rfl⟩, -⟩ := Φ.all () R' (gaussExtension_shift_center (h c m).1 a')
  refine congrArg Φ.R (connectednessStatement_holds K k O π rs T B M Φ tk et (v = ·) (fun δ ε e => ?_) v w rfl)
  rw [(reductionCountFormula_holds K k O π rs T B M Φ tk et).1 δ ε (Prod.ext rfl ?_) e]
  · exact id
  have := e.1
  simp only [Fa.dw, Fa.en] at this ⊢
  generalize CoordinatisedFunctionField.xp δ.2 = x, CoordinatisedFunctionField.xp ε.2 = y at this
  rcases x with _ | x <;> rcases y with _ | y <;> simp_all [rd]
  exacts [this.1 rfl, this.1 rfl]
omit rs
theorem r1p_holds : ProPGrothendieck.HyperbolicCurves.R1' := by
  intro K _ _ _ k _ _ _ O π rs M B et h
  have uq : ∀ R R', IsGaussValuation₂ O M 0 1 R → IsGaussValuation₂ O M 0 1 R' → R = R' := fun R R' => by
    rcases B.eq_empty_or_nonempty with rfl | ⟨c, m⟩
    · exact gaussExtension_unique_of_etale rs (B := {0}) (fun P o => et P ⟨o.1, by simp⟩) (by simp) (Finset.mem_singleton_self _)
    · exact gaussExtension_unique_of_etale rs et h m
  obtain ⟨Φ⟩ := gaussFamilyFirstStatement_holds K k O π rs M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
  obtain ⟨su, -, -, g1⟩ := gaussValueGroupApproximation_holds K k O π rs M _ _ _ Φ fun _ => one_ne_zero
  obtain ⟨v, -⟩ := su ()
  have ga : IsGaussValuation₂ O M 0 1 (Φ.R v) := Φ.ga v
  have al : ∀ w, w = v := fun w => (Φ.all () _ ga).unique ⟨rfl, uq _ _ (Φ.ga w) ga⟩ ⟨rfl, rfl⟩
  have x1 : (M.x - M.κ 0) / M.κ 1 = M.x := by simp
  have xm : M.x ∈ Φ.R v := ((Φ.R v).valuation_le_one_iff _).1 (by simpa using (ga.2 0 O.zero_mem).le)
  have red : ∀ θ : M.F ≃+* M.F, θ M.x = M.x → (∀ a, ∃ b, θ (M.κ a) = M.κ b ∧ (a ∈ O ↔ b ∈ O) ∧ (a ∈ O → O.valuation (b - a) < 1)) →
      (∀ f, θ f ∈ Φ.R v ↔ f ∈ Φ.R v) ∧ ∃ τ : (Φ.F v).F →ₐ[RatFunc k] (Φ.F v).F, ∀ f ∈ Φ.R v, τ (Φ.r v f) = Φ.r v (θ f) := fun θ a b => by
    have e : ∀ f, θ f ∈ Φ.R v ↔ f ∈ (Φ.R v).comap θ.toRingHom := fun _ => Iff.rfl
    rw [uq ((Φ.R v).comap θ.toRingHom) _ ⟨fun c => by
      obtain ⟨d, b1, b2, -⟩ := b c
      rw [← e, b1, b2, ga.1], fun c n => by
      obtain ⟨d, b1, b2, -⟩ := b c
      have := valuation_ringEquiv_eq_one θ.symm (ringEquiv_symm_mem_valuationSubring_iff θ e) _ (ga.2 d (b2.1 n))
      rwa [x1, ← b1, ← a, ← map_sub, θ.symm_apply_apply, ← x1] at this⟩ ga] at e
    obtain ⟨τ, t⟩ := exists_residueField_equiv_of_mem_iff θ (Φ.rs v) (Φ.rs v) e
    refine ⟨e, ⟨τ.toRingHom, map_algebraMap_of_isSemilinearCoordEquiv_refl ⟨fun y => ?_, ?_⟩⟩, t⟩
    · obtain ⟨c, n, rfl⟩ := rs.sur y
      obtain ⟨d, b1, b2, b3⟩ := b c
      rw [← Φ.cs v c n, t _ ((ga.1 c).2 n), b1, Φ.cs v d (b2.1 n), (rs.eq_iff (b2.1 n) n).2 (b3 n)]
      rfl
    · have := Φ.tx v
      rw [x1] at this
      rw [← this, t _ xm, a]
  refine ⟨Φ.R v, fun R => ⟨fun a => uq _ _ a ga, fun a => a ▸ ga⟩, fun θ a b gal => ?_⟩
  obtain ⟨e, s, hs⟩ := red θ a b
  choose e' τ t using fun γ : M.F ≃ₐ[RatFunc K] M.F => red γ.toRingEquiv (γ.commutes _) fun c => ⟨c, (γ.restrictScalars K).commutes c, .rfl, fun _ => by simp⟩
  refine (existsUnique_congr fun γ => ⟨fun q f m => ?_, fun q => AlgHom.ext fun y => ?_⟩).1 (existsUnique_eq_of_trace_eq_sum τ (fun y => ?_) s)
  · exact ((Φ.rs v).eq_iff ((e f).2 m) ((e' γ f).2 m)).1 (by rw [← hs f m, ← q, t γ f m])
  · obtain ⟨f, m, rfl⟩ := (Φ.rs v).sur y
    rw [hs f m, t γ f m]
    exact (((Φ.rs v).eq_iff ((e f).2 m) ((e' γ f).2 m)).2 (q f m)).symm
  obtain ⟨f, m, rfl⟩ := (Φ.rs v).sur y
  have := ((gaussValuationsDefectless_holds K k O π rs M _ _ _ Φ (fun _ => one_ne_zero) ()).2.2.2 f fun w _ => al w ▸ m).2
  rw [Finset.sum_eq_single_of_mem v (by simp) fun w _ n => (n (al w)).elim] at this
  rw [← ((g1 v _ _).1 this).2, trace_eq_sum_automorphisms]
  exact ((Φ.rs v).sum _ _ fun γ _ => (e' γ f).2 m).trans (Finset.sum_congr rfl fun γ _ => (t γ f m).symm)
end ProPGrothendieck.HyperbolicCurves
