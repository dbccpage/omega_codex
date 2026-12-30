import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.RelatorDerivativeStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.HomogeneousEigenvectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.AdditiveMapOnBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix AbsoluteGrothendieck.SecondMomentDistributions Finset PowerSeries
open ProPGrothendieck.SO.F (mv mu_eq_dotProduct)
open scoped Classical MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Nat
variable {p : ℕ} [hp : Fact p.Prime]
theorem padic_eq_one_of_pow_prime_pow_eq_one (p2 : p ≠ 2) {a : ℚ_[p]} (d : ℕ) (h : a ^ p ^ d = 1) : a = 1 := by
  have k : ∀ a : ℚ_[p], a ^ p = 1 → a = 1 := fun a h => by_contra fun n => by
    let b : ℤ_[p] := ⟨a, ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rw [← norm_pow, h, norm_one])).le⟩
    have hb : b ^ p = 1 := Subtype.ext (by simpa using h)
    obtain ⟨c, hc⟩ : (p : ℤ_[p]) ∣ b - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, ← ZMod.pow_card (PadicInt.toZMod b), ← map_pow, hb, sub_self]
    have := odd_sq_dvd_geom_sum₂_sub (R := ℤ_[p]) (a := 1) (b := c) (hp.out.odd_of_ne_two p2)
    simp only [one_pow, mul_one, ← eq_add_of_sub_eq' hc] at this
    rw [(mul_eq_zero.1 ((mul_geom_sum b p).trans (by rw [hb, sub_self]))).resolve_left fun e => n (congrArg Subtype.val (show b = 1 from sub_eq_zero.1 e)), zero_sub, dvd_neg, sq] at this
    exact PadicInt.prime_p.not_dvd_one ((mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero).1 (by rwa [mul_one]))
  induction d with
  | zero => simpa using h
  | succ d i => exact i (k _ (by rw [← pow_mul, ← pow_succ, h]))
theorem sum_powerset_factorial_coeff_rescaledExpSeries {I : Type} (S : Finset I) (γ : ℂ_[p]) (f : ℂ_[p]⟦X⟧) : ∑ J ∈ S.powerset, (∏ _j ∈ S \ J, γ) * ((#J)! * coeff #J f) = (#S)! * coeff #S (rescaledExpSeries γ * f) := by
  rw [sum_congr rfl fun J m => show _ = (fun j => γ ^ (#S - j) * (j ! * coeff j f)) #J by rw [prod_const, card_sdiff_of_subset (mem_powerset.1 m)], sum_powerset_apply_card (fun j => γ ^ (#S - j) * (j ! * coeff j f)), mul_comm (rescaledExpSeries γ), coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun j m => ?_
  have : ((#S - j)! : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [coeff_rescaledExpSeries, ← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (mem_range.1 m)), nsmul_eq_mul]
  push_cast
  field_simp
theorem constantCoeff_rescaledExpSeries (a : ℂ_[p]) : constantCoeff (rescaledExpSeries a) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaledExpSeries]; simp
theorem rescaledExpSeries_zero : rescaledExpSeries (0 : ℂ_[p]) = 1 := PowerSeries.ext fun n => by rw [coeff_rescaledExpSeries, coeff_one]; cases n <;> simp
theorem mu_single_sub_single_eq_zero {R : Type} [CommRing R] {h : ℕ} (ξ : Fin h ⊕ Fin h → R) (i b) : SurfaceGroupOuterActions.mu ξ (Pi.single b (mv ξ i) - Pi.single i (mv ξ b)) = 0 := by
  rw [mu_eq_dotProduct, dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self]
theorem continuous_powerSeries_of_coeff {T : Type} [TopologicalSpace T] {g : T → ℂ_[p]⟦X⟧} (a : ∀ n, Continuous fun t => coeff n (g t)) : Continuous g :=
  continuous_iff_continuousAt.2 fun t => (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 fun n => (a n).tendsto t
theorem mem_cocycles_one_iff_continuous_additive {V : Type} [Group V] [TopologicalSpace V] {c : V → ℂ_[p]} : c ∈ ContinuousTwistedCocycles (1 : Pt p V) ↔ Continuous c ∧ ∀ a b, c (a * b) = c a + c b := by simp [mem_Zc_iff_continuous_cocycle]
theorem seriesAction_c1 {V I : Type} [Group V] [TopologicalSpace V] {x : I → V} {χ} (u : IsUniversalCharacterBasis (p := p) x χ) {β : V → ℂ_[p]⟦X⟧} {γ c : V → ℂ_[p]} (ct : ∀ n, Continuous fun a => coeff n (β a))
    (co : ∀ a b, β (a * b) = β a + rescaledExpSeries (γ a) * β b) (m : c ∈ ContinuousTwistedCocycles (1 : Pt p V)) (h0 : ∀ j, coeff 0 (β (x j)) = 0) (h1 : ∀ j, coeff 1 (β (x j)) = c (x j)) : (∀ a, coeff 0 (β a) = 0) ∧ ∀ a, coeff 1 (β a) = c a := by
  have dn : ∀ {c c' : V → ℂ_[p]}, c ∈ ContinuousTwistedCocycles (1 : Pt p V) → c' ∈ ContinuousTwistedCocycles (1 : Pt p V) → (∀ j, c (x j) = c' (x j)) → ∀ a, c a = c' a := fun {c c'} m m' e =>
    mem_closed_subgroup_of_generators_mem₄ u (MonoidHom.eqLocus (MonoidHom.mk' (fun a => Multiplicative.ofAdd (c a)) (mem_cocycles_one_iff_continuous_additive.1 m).2) (MonoidHom.mk' (fun a => Multiplicative.ofAdd (c' a)) (mem_cocycles_one_iff_continuous_additive.1 m').2)) (show IsClosed {a | c a = c' a} from isClosed_eq (mem_cocycles_one_iff_continuous_additive.1 m).1 (mem_cocycles_one_iff_continuous_additive.1 m').1) e
  have c0 := dn (mem_cocycles_one_iff_continuous_additive.2 ⟨ct 0, fun a b => by rw [co]; simp [constantCoeff_rescaledExpSeries]⟩) (zero_mem _) h0
  exact ⟨c0, dn (mem_cocycles_one_iff_continuous_additive.2 ⟨ct 1, fun a b => by rw [co, map_add, coeff_one_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, c0, coeff_rescaledExpSeries _ 0]; simp⟩) m h1⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {K : Type} (D : Finset K) (κ υ : K → O) (y : K → ℂ_[p]) {N : ℕ} (N0 : N ≠ 0) {γ : O → ℂ_[p]} (hγ : γ ∈ ContinuousTwistedCocycles (1 : Pt p O))
  (st : ∀ β : O → ℂ_[p]⟦X⟧, Continuous β → (∀ a b, β (a * b) = β a + rescaledExpSeries (γ a) * β b) → ∑ j ∈ D, y j • (rescaledExpSeries ((N : ℂ_[p])⁻¹ * γ (υ j)) * β (κ j)) = 0)
include p2 hQ u N0 hγ st
omit N0 hγ st in
theorem exists_cocycle_comp_eq_single_sub_single (i b) : ∃ c : O → SurfacePowerSeriesRing p h, Continuous c ∧ (∀ a b, c (a * b) = c a + χ (a ^ N) * c b) ∧
      c ∘ x = Pi.single b (mv (fun l => χ (x l ^ N) - 1) i) - Pi.single i (mv (fun l => χ (x l ^ N) - 1) b) := by
    have ub := ub_of_uv hQ u
    obtain ⟨ρ, cρ, eρ⟩ := exists_continuous_eval_mvPowerSeries (fun i : Fin h ⊕ Fin h => (1 + MvPowerSeries.X i : SurfacePowerSeriesRing p h) ^ N - 1) fun i => by simp
    have eω : ρ.toMonoidHom.comp χ = (powMonoidHom N).comp χ := MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ ub ((ρ.toMonoidHom.comp χ).eqLocus ((powMonoidHom N).comp χ))
      (show IsClosed {a | ρ (χ a) = χ a ^ N} from isClosed_eq (cρ.comp u.2.2.1) (u.2.2.1.pow N)) fun i => show ρ (χ (x i)) = χ (x i) ^ N by rw [u.2.2.2, map_add, map_one, eρ, add_sub_cancel])
    have := fun w => (mu_eq_zero_iff_exists_cocycle p2 hQ u cρ w).1
    rw [eω, show (powMonoidHom N).comp χ ∘ x - 1 = fun l => χ (x l ^ N) - 1 from funext fun l => congrArg (· - 1) (map_pow χ _ N).symm] at this
    obtain ⟨c, mc, xc⟩ := this _ (mu_single_sub_single_eq_zero _ i b)
    exact ⟨c, (mem_Zc_iff_continuous_cocycle.1 mc).1, fun a b => by rw [map_pow]; exact (mem_Zc_iff_continuous_cocycle.1 mc).2 a b, xc⟩
omit p2 st in
theorem linearCombination_formArraySum_eq_zero_transfer {γ' : O → ℂ_[p]} (h1 : γ' ∈ ContinuousTwistedCocycles (1 : Pt p O)) (h2 : ∀ a, γ a = 0 → γ' a = 0) : ∃ E : (O → ℂ_[p]) → SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧, (∀ δ ∈ ContinuousTwistedCocycles (1 : Pt p O), (∀ n, Continuous fun f => coeff n (E δ f)) ∧ ∀ a, E δ (χ a) = rescaledExpSeries ((N : ℂ_[p])⁻¹ * δ a)) ∧
      ∀ f : SurfacePowerSeriesRing p h →₀ ℂ_[p], Finsupp.linearCombination ℂ_[p] (E γ) f = 0 → Finsupp.linearCombination ℂ_[p] (E γ') f = 0 := by
    obtain ⟨e, he⟩ := expSeries_relation_of_ker_le (ub_of_uv hQ u)
    have Z := fun {δ} (m : δ ∈ ContinuousTwistedCocycles (1 : Pt p O)) => he _ (Submodule.smul_mem _ (N : ℂ_[p])⁻¹ m)
    exact ⟨fun δ => e ((N : ℂ_[p])⁻¹ • δ), fun δ m => ⟨(Z m).1, (Z m).2.1⟩, (Z hγ).2.2 _ (Submodule.smul_mem _ (N : ℂ_[p])⁻¹ h1) fun a o => by
      rw [Pi.smul_apply, h2 a ((mul_eq_zero.1 (show (N : ℂ_[p])⁻¹ * γ a = 0 from o)).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 N0))), smul_zero]⟩
theorem sum_mul_cocycle_eq_zero_of_single_sub {γ' c' : O → ℂ_[p]} (h1 : γ' ∈ ContinuousTwistedCocycles (1 : Pt p O)) (h2 : ∀ a, γ a = 0 → γ' a = 0) (h3 : c' ∈ ContinuousTwistedCocycles (1 : Pt p O)) (i b) (h4 : c' ∘ x = Pi.single b (mv (γ' ∘ x) i) - Pi.single i (mv (γ' ∘ x) b)) :
    ∑ j ∈ D, y j * c' (κ j) = 0 := by
  have ub := ub_of_uv hQ u
  obtain ⟨E, E1, E2⟩ := linearCombination_formArraySum_eq_zero_transfer hQ u N0 hγ h1 h2
  obtain ⟨c, cc, hc, xc⟩ := exists_cocycle_comp_eq_single_sub_single p2 hQ u (N := N) i b
  have pw : ∀ {δ}, δ ∈ ContinuousTwistedCocycles (1 : Pt p O) → ∀ a, E δ (χ (a ^ N)) = rescaledExpSeries (δ a) := fun {δ} m a => by
    have : ∀ n : ℕ, δ (a ^ n) = n * δ a := fun n => by
      induction n with
      | zero => simpa using (mem_cocycles_one_iff_continuous_additive.1 m).2 1 1
      | succ n i => rw [pow_succ, (mem_cocycles_one_iff_continuous_additive.1 m).2, i]; push_cast; ring
    rw [(E1 _ m).2, this, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N0)]
  have co : ∀ {δ}, δ ∈ ContinuousTwistedCocycles (1 : Pt p O) → ∀ a b, E δ (c (a * b)) = E δ (c a) + rescaledExpSeries (δ a) * E δ (c b) := fun m a b => by rw [hc, map_add, map_mul, pw m]
  have ct : ∀ {δ}, δ ∈ ContinuousTwistedCocycles (1 : Pt p O) → ∀ n, Continuous fun a => coeff n (E δ (c a)) := fun m n => Continuous.comp (g := fun f => coeff n (E _ f)) ((E1 _ m).1 n) cc
  have ls : ∀ {δ}, δ ∈ ContinuousTwistedCocycles (1 : Pt p O) → Finsupp.linearCombination ℂ_[p] (E δ) (∑ j ∈ D, Finsupp.single (χ (υ j) * c (κ j)) (y j)) = ∑ j ∈ D, y j • (rescaledExpSeries ((N : ℂ_[p])⁻¹ * δ (υ j)) * E δ (c (κ j))) := fun m => by
    rw [map_sum]
    exact sum_congr rfl fun j _ => by rw [Finsupp.linearCombination_single, map_mul, (E1 _ m).2]
  have := E2 _ ((ls hγ).trans (st (fun a => E γ (c a)) (continuous_powerSeries_of_coeff (ct hγ)) (co hγ)))
  rw [ls h1] at this
  have vx : ∀ n j, coeff n (E γ' (c (x j))) = (Pi.single b (mv (fun l => coeff n (rescaledExpSeries (γ' (x l)) - 1)) i) - Pi.single i (mv (fun l => coeff n (rescaledExpSeries (γ' (x l)) - 1)) b) : _ → ℂ_[p]) j := fun n j => by
    have : ∀ l, coeff n (E γ' (mv (fun l => χ (x l ^ N) - 1) l)) = mv (fun l => coeff n (rescaledExpSeries (γ' (x l)) - 1)) l := fun l => by
      cases l <;> simp only [mv, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Function.comp_apply, map_neg, map_sub (E γ'), map_one, pw h1]
    rw [show c (x j) = _ from congrFun xc j]
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, map_sub]
    simp only [Pi.single_apply, apply_ite (E γ'), apply_ite (coeff (R := ℂ_[p]) n), map_zero, this]
  obtain ⟨c0, c1⟩ := seriesAction_c1 ub (β := fun a => E γ' (c a)) (ct h1) (co h1) h3 (fun j => (vx 0 j).trans (by
      rw [show (fun l => coeff 0 (rescaledExpSeries (γ' (x l)) - 1)) = 0 from funext fun l => by simp [constantCoeff_rescaledExpSeries]]
      rw [show ∀ l, mv (0 : Fin h ⊕ Fin h → ℂ_[p]) l = 0 from fun l => by cases l <;> simp [mv], show ∀ l, mv (0 : Fin h ⊕ Fin h → ℂ_[p]) l = 0 from fun l => by cases l <;> simp [mv]]
      simp)) fun j => (vx 1 j).trans (by
      rw [show (fun l => coeff 1 (rescaledExpSeries (γ' (x l)) - 1)) = γ' ∘ x from funext fun l => by simp [coeff_one]]
      exact (congrFun h4 j).symm)
  have := congrArg (coeff 1) this
  rw [map_sum, map_zero] at this
  rw [← this]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, coeff_one_mul, constantCoeff_rescaledExpSeries, ← coeff_zero_eq_constantCoeff_apply, c0, c1, mul_zero, zero_add, mul_one, smul_eq_mul]
theorem sum_cocycle_eq_zero_or_mem_padic_line (n0 : γ ≠ 0) : (∀ c ∈ ContinuousTwistedCocycles (1 : Pt p O), ∑ j ∈ D, y j * c (κ j) = 0) ∨ ∃ z : ℂ_[p], ∀ a, γ a ∈ ℚ_[p] ∙ z := by
  choose α f1 f2 using exists_foxVector p2 hQ u
  let ev : SurfacePowerSeriesRing p h →+* ℂ_[p] := (zC p).comp MvPowerSeries.constantCoeff
  have cv : Continuous ev := SurfaceActionWeightCriterion.continuous_zC.comp (MvPowerSeries.WithPiTopology.continuous_constantCoeff _)
  have e1 : ev.toMonoidHom.comp χ = 1 := MonoidHom.ext fun a => sub_eq_zero.1 (show ev (χ a) - 1 = 0 by simpa [ev] using congrArg ev (f2 a).symm)
  have fx : ∀ c ∈ ContinuousTwistedCocycles (1 : Pt p O), ∀ a, c a = ∑ i, ((MvPowerSeries.constantCoeff (α a i) : ℤ_[p]) : ℚ_[p]) • c (x i) := fun c m a => by
    rw [f1 a _ ev cv c (by rwa [e1])]
    exact sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
  have ex : ∀ w, ∃ c ∈ ContinuousTwistedCocycles (1 : Pt p O), c ∘ x = w := fun w => by
    have := mu_eq_zero_iff_exists_cocycle p2 hQ u cv w
    rw [e1] at this
    exact this.1 (by simp [SurfaceGroupOuterActions.mu])
  let l : Fin h ⊕ Fin h → ℂ_[p] := fun i => ∑ j ∈ D, y j * ((MvPowerSeries.constantCoeff (α (κ j) i) : ℤ_[p]) : ℚ_[p]) • (1 : ℂ_[p])
  have hl : ∀ c ∈ ContinuousTwistedCocycles (1 : Pt p O), ∑ j ∈ D, y j * c (κ j) = l ⬝ᵥ (c ∘ x) := fun c m => by
    simp only [fx c m (κ _), l, dotProduct, mul_sum, sum_mul]
    rw [sum_comm]
    simp
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨i, li⟩ : ∃ i, l i ≠ 0 := by
    by_contra! a
    exact n fun c m => by rw [hl c m, show l = 0 from funext a, zero_dotProduct]
  have ko : ∀ γ' ∈ ContinuousTwistedCocycles (1 : Pt p O), (∀ a, γ a = 0 → γ' a = 0) → ∀ b, l b * mv (γ' ∘ x) i = l i * mv (γ' ∘ x) b := fun γ' m k b => by
    obtain ⟨c, mc, xc⟩ := ex (Pi.single b (mv (γ' ∘ x) i) - Pi.single i (mv (γ' ∘ x) b))
    have := sum_mul_cocycle_eq_zero_of_single_sub p2 hQ u D κ υ y N0 hγ st m k mc i b xc
    rwa [hl c mc, xc, dotProduct_sub, dotProduct_single, dotProduct_single, sub_eq_zero] at this
  have sp : ∀ z : ℂ_[p], (∀ b, mv (γ ∘ x) b ∈ ℚ_[p] ∙ z) → ∀ a, γ a ∈ ℚ_[p] ∙ z := fun z H a => by
    rw [fx γ hγ a]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have := H j.swap
    cases j <;> simpa [mv] using this
  have m0 : mv (γ ∘ x) i ≠ 0 := fun o => n0 (funext fun a => by
    simpa using sp 0 (fun b => by have := ko γ hγ (fun _ => id) b; rw [o, mul_zero, eq_comm, mul_eq_zero] at this; simp [this.resolve_left li]) a)
  obtain ⟨σ, hσ⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] m0
  obtain ⟨γ', m', x'⟩ := ex fun j => algebraMap _ _ (σ (γ (x j)))
  have e' : ∀ b, mv (γ' ∘ x) b = algebraMap _ _ (σ (mv (γ ∘ x) b)) := fun b => by rw [x']; cases b <;> simp [mv]
  refine ⟨_, sp (mv (γ ∘ x) i) fun b => Submodule.mem_span_singleton.2 ⟨σ (mv (γ ∘ x) b), mul_left_cancel₀ li ?_⟩⟩
  have k1 := ko γ' m' (fun a o => by
    have := congrArg (fun t => algebraMap ℚ_[p] ℂ_[p] (σ t)) (fx γ hγ a)
    simp only [o, map_zero, map_sum, map_smul, smul_eq_mul, map_mul] at this
    rw [fx γ' m' a, this]
    exact sum_congr rfl fun j _ => by rw [Algebra.smul_def, show γ' (x j) = _ from congrFun x' j]) b
  rw [e', e', hσ, map_one, mul_one] at k1
  rw [← ko γ hγ (fun _ => id) b, k1, Algebra.smul_def, mul_assoc]
end ProPGrothendieck.SO.X
