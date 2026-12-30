import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.PartitionsAndJets
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.Defs
import Gln.GaussianModel.FiniteCovers.CostFunction.FlagApproximation

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Filter Topology MeasureTheory Set Real Probes Probes.Layers

variable {L : Lin} [World L] {Z : Flow} {ι : Type} [Fintype ι] {R δ η h ξ ℓ s : ℝ} {n w : ℕ} {b : Bool} {X : L.Sub Unit}

theorem exists_flag {K₁ K : L.Sub Unit} {y : GaussianFoundations.Flag (Jets K₁)} (τ : GaussianFoundations.Flag (Jets K)) (ne : 0 < cork K) (p : 0 < n) (near : NearBoundedHeightFlag R (δ / n) y)
    (Good : ℕ → L.Sub Unit → Prop) (bot : Good 1 K) (sup : ∀ m n X Y, Good m X → Good n Y → Good (m + n) (X ⊔ Y))
    (step : ∀ t, NearBoundedHeightSubbundle R (cork K₁ * δ) (y t).1 → ∃ X, Good 1 X ∧ dist (τ t).1 X ≤ cork K * η) :
    ∃ τ', dist τ τ' ≤ (2 * ‖τ‖ ^ 2 + 2) / n + 4 * n ^ 3 * η ∧ ∀ t, τ' t = ⊤ ∨ ∃ m : ℕ, (m : ℝ) ≤ 3 * n ^ 2 ∧ Good m (τ' t).1 := by
  obtain ⟨y', d, k⟩ := near
  have i := integrates_dist y y'
  choose! X x using fun t (l : dist (y t) (y' t) ≤ δ) =>
    step t ⟨_, (k t).1, (k t).2, Jets.corank_mul_dist (y t) (y' t) ▸ mul_le_mul_of_nonneg_left l (jetCorank_nonneg _)⟩
  obtain ⟨τ', d, S, card, mem, e⟩ := exists_near_steps (ε := δ) (η := η) (Jets.rk_top (corank_pos_iff_ne_top.1 ne)) τ (fun t => jet K (X t)) p
    (fun t => dist_nonneg (x := y t) (y := y' t)) i.integrable.integrableOn
    ((setIntegral_le_integral i.integrable (.of_forall fun _ => dist_nonneg)).trans (i.eq.trans_le d)) fun t _ l => by
      rw [Jets.dist_def, div_le_iff₀' ne, val_jet]
      simpa [(τ t).ge] using (dist_sup_sup (τ t).1 K (X t) K).trans (add_le_add (x t l).2 le_rfl)
  have good (T : Finset ℝ) (l : T ⊆ S) : Good (1 + T.card) (T.sup fun t => jet K (X t)).1 := by
    induction T using Finset.cons_induction with
    | empty => exact bot
    | cons t T _ ih =>
      rw [Finset.cons_subset] at l
      rw [Finset.sup_cons, Finset.card_cons, Jets.val_sup, val_jet, sup_assoc, sup_eq_right.2 (Jets.ge _), sup_comm]
      exact sup (1 + T.card) 1 _ _ (ih l.2) (x t (mem t l.1).2).1
  refine ⟨τ', d, fun t => ?_⟩
  rw [e]; split_ifs
  · exact .inl rfl
  · exact .inr ⟨_, by norm_cast; linarith [S.card_filter_le (t ≤ ·), Nat.one_le_pow 2 n p], good _ (S.filter_subset _)⟩

theorem exists_tiling {α : Type} {f : Z → α} (n : Stepwise f) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set Z) (c : ι → Z), IsPartition 1 .univ U ∧ ∀ i, ∀ z ∈ U i, f z = f (c i) := by
  refine ⟨range f, n.finite.fintype, (cellOf f ·), rangeSplitting f, ⟨fun _ => isOpen_cellOf _ _, fun i _ j _ ne => disjoint_left.2 fun z a b => ?_,
    n.ae.mono fun z e _ => ⟨⟨f z, z, rfl⟩, by simp, mem_interior_iff_mem_nhds.2 e⟩⟩, fun i z m => ?_⟩
  exacts [ne (Subtype.ext ((eq_of_mem_cellOf a).symm.trans (eq_of_mem_cellOf b))), (eq_of_mem_cellOf m).trans (apply_rangeSplitting ..).symm]

theorem stepwise_of_steps {y τ : Z → L.SubspaceFlag} (n : Stepwise y) (F : L.Sub Unit → L.Sub Unit) (e : ∀ z t, τ z t = F (y z t)) : Stepwise τ := by
  have k z : τ (Function.invFun y (y z)) = τ z := GaussianFoundations.Flag.ext fun t => by rw [e, e, Function.invFun_eq (f := y) ⟨z, rfl⟩]
  simpa only [k] using n.comp fun v => τ (Function.invFun y v)

theorem comass_strip (l : 0 ≤ ℓ) : comass (strip h ξ ℓ : Z → ℝ) = (exp (ξ + ℓ) - exp ξ) * h := by
  have := integral_map (μ := volume) Z.measurable_pos.aemeasurable (f := (Ioo ξ (ξ + ℓ)).indicator (exp · * h))
    (AEStronglyMeasurable.indicator (by fun_prop) measurableSet_Ioo)
  rw [Z.measurePreserving_pos.map_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, integral_mul_const,
    ← intervalIntegral.integral_of_le (by linarith), integral_exp] at this
  rw [this, comass]; congr with z; simp [strip_apply, indicator, Flow.exp]

variable [Sheaves L] [Places L] {P : Plane L Z}

theorem value_of_sloped (a : P.Sloped (1 / 2) X) : Value P true (1 / 2) X := ⟨a.rat, a.off, a.bdl, by norm_num, fun _ => by
  have : h0 ⊥ X (1 / 2) - (deg 0 X - deg 0 (⊥ : L.Sub Unit) + 1 / 2 * (rk X - rk (⊥ : L.Sub Unit))) = 0 := a.h1
  simp only [deg, Pi.zero_def, Degrees.vol_zero, ht_bot, rk_bot] at this; linarith⟩

theorem sloped_of_const (a : P.ConstW X) (p : 0 ≤ s) : P.Sloped s X := by
  obtain ⟨b, e⟩ := P.neutral_of_const a.1
  refine ⟨P.rat_of_const a.1, a.2, b, ?_⟩
  change h0 ⊥ X s - (deg 0 X - deg 0 (⊥ : L.Sub Unit) + s * (rk X - rk (⊥ : L.Sub Unit))) = 0
  simp only [deg, Pi.zero_def, Degrees.vol_zero, ht_bot, rk_bot]; linarith [h0_bot_le' X p, le_h0_bot b le_rfl s]

variable {ψ : Z → ℝ} {y τ : Z → L.SubspaceFlag} {F : L.Sub Unit → L.Sub Unit} (o : IsOpenProfile ψ) (m : mass ψ < w) (l : mass ψ + s ≤ w) (st : Stepwise y)
  (val : ∀ z t, Value P b s (F (y z t))) (e : ∀ z t, τ z t = lift P b w (F (y z t)))
include o m l st val e

theorem val_eq_cellwiseSubspace {U : ι → Set Z} {A : ι → L.SubspaceFlag} (c : IsPartition 1 .univ U) (a : ∀ i, ∀ z ∈ U i, y z = A i) (t) :
    (cellFlag (P.K w) ψ τ t).1 = cellwiseSubspace P b w U (fun i => F (A i t)) ψ := by
  have f := P.fibred o m
  have st := stepwise_of_steps st (fun X => lift P b w (F X)) e
  have sh z t : ∃ r, HasShare (P.K w) ψ (τ z t) r := ⟨rk (F (y z t)), fun V v => by
    have p := (open_cell o v).profile
    rw [(f.restrict v).jetCorank_eq_mass_div₂, e, ← mul_right_inj' f.pos.ne', (val z t).mul_exc_lift_eq (Nat.cast_pos.1 f.pos) p
      (by linarith [mass_mono p o.profile (indicator_le_self' fun z _ => o.nonneg z)])]
    have := f.pos; field_simp⟩
  rw [f.val_cellFlag' st sh]
  exact f.cellwise_eq_glue' (st.comp (· t)) (sh · t) (part c ψ) fun i _ z m _ => by rw [e, a i z m]

theorem norm_le (pos : 0 < mass ψ) (off : ∀ z t, Value P false 0 (y z t)) (r : ∀ X, rk (F X) = rk X) (k : ∀ z, ‖y z‖ ≤ R) :
    ‖cellFlag (P.K w) ψ τ‖ ≤ R := by
  have f := P.fibred o m
  obtain ⟨ι, _, U, pt, c, a⟩ := exists_tiling st
  have law : (cellFlag (P.K w) ψ τ).law = (cellFlag (P.K w) ψ y).law := GaussianFoundations.Flag.law_eq _ fun t => by
    have p := mul_corank_tiled_eq_deficit c o m (fun i => val (pt i) t) l
    have q := mul_corank_tiled_eq_deficit c o m (fun i => off (pt i) t) (by linarith)
    simp only [deficit, r] at p q
    have := sub_right_inj.1 (mul_left_cancel₀ f.pos.ne' (q.trans p.symm))
    rw [law_Ici, Jets.rk_def, Jets.rk_def, sh, sh, excess_of_ge₂ (Jets.ge _), excess_of_ge₂ (Jets.ge _), val_eq_cellwiseSubspace o m l st val e c a,
      val_eq_cellwiseSubspace (F := fun X => X) (τ := y) o m (by linarith) st off (fun _ _ => rfl) c a, this]
  rw [show ‖cellFlag (P.K w) ψ τ‖ = ‖cellFlag (P.K w) ψ y‖ from congr(√(∫ x, x ^ 2 ∂$law))]
  refine le_of_sq_le_sq ?_ ((sqrt_nonneg _).trans (k 1))
  rw [f.norm_cellFlag ⟨st, fun z t => (off z t).off⟩]
  exact meanOver_le o pos (st.comp (‖·‖ ^ 2)) (.of_forall fun z _ => pow_le_pow_left₀ (sqrt_nonneg _) (k z) 2)

end FiniteCoverTheory.Cost.Exchange
