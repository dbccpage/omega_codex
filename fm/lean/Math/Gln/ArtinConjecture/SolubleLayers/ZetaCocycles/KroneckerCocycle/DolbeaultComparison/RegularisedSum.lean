import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.BoundedSymbols
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.DifferentialOperator
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.KoszulAlgebra

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Bornology Matrix

variable {J T M M' : Type} [Fintype J] [DecidableEq J] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {α β : Frac J} {f F G : SmoothFunctionRing (J → ℂ)} {ν : (J → ℂ) →₀ ℂ} {n : ℕ} {t : (J → ℂ) → Module.End ℂ M} {t' : (J → ℂ) → Module.End ℂ M'}

theorem mu_mem (S : Submodule ℂ (M × M')) (k : ∀ a ∈ ν.support, ∀ x y, (x, y) ∈ S → (t a x, t' a y) ∈ S) (n) {x y} (h : (x, y) ∈ S) :
    (mu t ν n x, mu t' ν n y) ∈ S := by
  have pw : ∀ {T : Module.End ℂ M} {T' : Module.End ℂ M'}, (∀ x y, (x, y) ∈ S → (T x, T' y) ∈ S) →
      ∀ {x y}, (x, y) ∈ S → ((T ^ n) x, (T' ^ n) y) ∈ S := fun k _ _ h => by
    induction n with
    | zero => exact h
    | succ n ih => simpa [pow_succ'] using k _ _ ih
  refine pw (fun x y h => S.sub_mem h (pw (T := cv t ν) (T' := cv t' ν) (fun x y h => ?_) h)) h
  simp only [cv, LinearMap.sum_apply, prod_mk_sum]
  exact sum_mem fun a ha => S.smul_mem (ν a) (k a ha x y h)

theorem IsRel.mu {R : M → M' → Prop} (h : IsRel R) (k : ∀ a x y, R x y → R (t a x) (t' a y)) (ν n) {x y} (r : R x y) :
    R (mu t ν n x) (mu t' ν n y) := mu_mem ⟨⟨⟨{x | R x.1 x.2}, h.add⟩, (h.zero _).2 rfl⟩, fun c _ => h.smul c⟩ (fun a _ => k a) n r

theorem IsRel.unique {R : M → M' → Prop} (h : IsRel R) {x y y'} (a : R x y) (b : R x y') : y = y' := by
  simpa [h.zero, sub_eq_zero] using h.sub a b

theorem ops_mu {E} (h : E ∈ ops (J → ℂ)) (ν n f) : mu tr ν n (E f) = E (mu tr ν n f) :=
  (isRel_map E).mu (fun a x _ e => e ▸ (h.2 a x).symm) ν n rfl

theorem mu_fix {x} (h : x ∈ nil (cv t ν)) : ∀ᶠ n in atTop, mu t ν n x = x :=
  let ⟨r, e⟩ := mem_nil.1 h; (eventually_ge_atTop r).mono fun n l => by
    rw [mu, Module.End.pow_apply]; exact Function.iterate_fixed (by simp [Module.End.pow_map_zero_of_le l e]) n

def tame (Λ : Submodule ℤ (J → ℂ)) : Submodule ℂ (Frac J) :=
  .span ℂ {α | ∃ (ψ Q : (J → ℂ) → ℂ) (C : ℝ) (k : ℕ), Poly Q ∧ (∀ l ∉ Λ, ψ l = 0) ∧ (∀ l, ‖ψ l‖ ≤ C * ‖l‖ ^ k) ∧ α = fun l => ψ l • Q}

variable {Λ : Submodule ℤ (J → ℂ)}

theorem tame_poly (h : α ∈ tame Λ) (l) : Poly (α l) := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨ψ, Q, _, _, h, -, -, rfl⟩ := h; exact h.smul _
  | zero => exact .zero
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.smul c

def Sums (α : Frac J) (f F : SmoothFunctionRing (J → ℂ)) : Prop := ∀ z, HasSum (fun l => op (α l) f (z - l)) (F z)

theorem sums_left (f : SmoothFunctionRing (J → ℂ)) : IsRel (Sums · f) :=
  ⟨fun F => by simp [Sums, summable_zero.hasSum_iff, SmoothFunctionRing.ext_iff, eq_comm], fun a b z => by simpa using (a z).add (b z),
    fun c _ _ a z => by simpa using (a z).mul_left c⟩

theorem sums_right (α : Frac J) : IsRel (Sums α) :=
  ⟨fun F => by simp [Sums, summable_zero.hasSum_iff, SmoothFunctionRing.ext_iff, eq_comm], fun a b z => by simpa using (a z).add (b z),
    fun c _ _ a z => by simpa using (a z).mul_left c⟩

theorem Sums.sh (h : Sums α f F) (a) : Sums (sh a α) f (tr a F) := fun z =>
  (Equiv.addLeft a).hasSum_iff.1 (by simpa [Function.comp_def, sub_sub] using h (z - a))

theorem Sums.absorb (h : Sums α f F) (hα : α ∈ tame Λ) (e : mu DolbeaultComparison.sh ν n α = α) : Sums α (mu tr ν n f) F := by
  have := (sums_left f).mu (fun a _ _ h => h.sh a) ν n h
  rw [e] at this
  rw [(sums_right α).unique h this]
  exact (sums_right α).mu (fun a f F h z => by simpa [(tame_poly hα _).ops.2, sub_right_comm _ a] using h (z - a)) ν n h

variable [DiscreteTopology Λ]

theorem tendsto_lat : Tendsto (fun l : Λ => l.1) cofinite (cobounded _) := by
  rw [cobounded_eq_cocompact]; exact Λ.toAddSubgroup.tendsto_coe_cofinite_of_discrete ⟨‹_›⟩

theorem tame_bound (h : α ∈ tame Λ) : ∀ᶠ k in atBot, ∀ f ∈ sym (T := T) k, ∀ r : ℝ, ∃ u, Summable u ∧
    ∀ᶠ l in cofinite, ∀ t z, ‖z‖ ≤ r → ‖op (α l) (f t) (z - l)‖ ≤ u l := by
  induction h using Submodule.span_induction with
  | zero => exact .of_forall fun _ _ _ _ => ⟨_, summable_zero, by simp⟩
  | add _ _ _ _ a b =>
    filter_upwards [a, b] with k a b f hf r
    obtain ⟨u, s, a⟩ := a f hf r
    obtain ⟨v, s', b⟩ := b f hf r
    exact ⟨_, s.add s', (a.and b).mono fun l h t z hz => by simpa using norm_add_le_of_le (h.1 t z hz) (h.2 t z hz)⟩
  | smul c _ _ a =>
    filter_upwards [a] with k a f hf r
    obtain ⟨u, s, a⟩ := a f hf r
    exact ⟨_, s.mul_left ‖c‖, a.mono fun l h t z hz => by grw [← h t z hz]; simp⟩
  | mem _ h =>
    obtain ⟨ψ, Q, C, j, hQ, h0, bd, rfl⟩ := h
    filter_upwards [eventually_lt_atBot (-(Module.finrank ℤ Λ : ℤ) - j)] with k lt f hf r
    obtain ⟨B, hB⟩ := (sym_iff.1 (hQ.mem (fun v _ h => sym_wd h _ v) hf)).1.near r
    refine ⟨_, (summable_subtype_iff_indicator (s := Λ) (f := fun l : J → ℂ => C * B * ‖l‖ ^ (j + k))).1
      ((ZLattice.summable_norm_zpow Λ (j + k) (by omega)).mul_left _), ?_⟩
    have := (tendsto_lat (Λ := Λ)).eventually (tendsto_neg_cobounded.eventually hB)
    rw [← Subtype.val_injective.comap_cofinite_eq, eventually_comap] at this
    filter_upwards [this] with l h t z hz
    by_cases m : l ∈ Λ
    · rw [indicator_of_mem m, zpow_add' (.inr (.inl (by omega))), mul_mul_mul_comm]
      simpa using norm_mul_le_of_le (bd l) (h ⟨l, m⟩ rfl t (z - l) (by simpa [dist_eq_norm]))
    · simp [m, h0]

theorem tame_sums (h : α ∈ tame Λ) : ∃ k, ∀ f, (fun _ : Unit => f) ∈ sym k → ∃ F, Sums α f F ∧ ∀ v, Sums α (db v f) (db v F) := by
  obtain ⟨k, hk⟩ := (tame_bound (T := Unit) h).exists
  refine ⟨k, fun f hf => ?_⟩
  obtain ⟨F, hF⟩ := exists_sum (fun g => ∃ f, (fun _ : Unit => f) ∈ sym k ∧ ∀ l, g l = tr l (op (α l) f))
    (fun g ⟨f, a, e⟩ v => ⟨_, partialDeriv_mem_symbols a v, fun l => by simp only [e, (tame_poly h l).ops.1, translate_partialDeriv]⟩)
    (fun g ⟨f, a, e⟩ r => (hk _ a r).imp fun u h => ⟨h.1, h.2.mono fun l h => by rw [e]; exact h ()⟩) ⟨f, hf, fun _ => rfl⟩
  have d : ∀ v, Sums α (pd v f) (pd v F) := fun v z => by simpa [(tame_poly h _).ops.1, ← translate_partialDeriv] using (hF z).2 v
  have R := sums_right α
  exact ⟨F, fun z => (hF z).1, fun v => by rw [wd_eq, wd_eq]; exact R.smul _ (R.add (d _) (R.smul _ (d _)))⟩

def Reg (P : Per (J → ℂ)) (α : Frac J) (f F : SmoothFunctionRing (J → ℂ)) : Prop :=
  ∀ ν ∈ P.kill, (ν.sum fun _ c => c) = 1 → ∀ᶠ n in atTop, Sums α (mu tr ν n f) F

variable {P : Per (J → ℂ)}

theorem Reg.db (h : Reg P α f F) (hα : α ∈ tame Λ) (hf : (fun _ => f) ∈ symb _ Unit) (v) : Reg P α (db v f) (db v F) := fun ν a b => by
  obtain ⟨k, hk⟩ := tame_sums hα
  filter_upwards [h ν a b, sym_mu hf b k] with n h s
  obtain ⟨G, g, d⟩ := hk _ s
  rw [(sums_right α).unique h g, ops_mu (wd_ops _ _)]; exact d v

def act (γ : GL J ℂ) : SmoothFunctionRing (J → ℂ) →ₐ[ℂ] SmoothFunctionRing (J → ℂ) := lin γ⁻¹.val.mulVecLin.toContinuousLinearMap

theorem act_apply (γ : GL J ℂ) (z) : act γ f z = f (γ⁻¹.val *ᵥ z) := rfl
theorem inv_mulVec (γ : GL J ℂ) (z) : γ⁻¹.val *ᵥ γ.val *ᵥ z = z := by simp
theorem act_dbar (γ : GL J ℂ) (v f) : act γ (db v f) = db (γ.val *ᵥ v) (act γ f) := by simp [act, wd_lin]
theorem act_tr (γ : GL J ℂ) (a f) : tr a (act γ f) = act γ (tr (γ⁻¹.val *ᵥ a) f) := by ext; simp [act_apply, mulVec_sub]

theorem Reg.push (h : Reg P α f F) (hα : α ∈ tame Λ) (γ : GL J ℂ) (hk : ∀ ν ∈ P.kill, ν.mapDomain (γ⁻¹.val *ᵥ ·) ∈ P.kill) :
    Reg P (push γ α) (γ.val.det⁻¹ • act γ f) (act γ F) := fun ν a b => by
  filter_upwards [h _ (hk ν a) (by rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl])] with n h z
  rw [mu, show cv tr (ν.mapDomain _) = cv (fun a => tr (γ⁻¹.val *ᵥ a)) ν from Finsupp.linearCombination_mapDomain ℂ (v' := tr) _ ν, ← mu] at h
  have e : mu tr ν n (act γ f) = act γ (mu (fun a => tr (γ⁻¹.val *ᵥ a)) ν n f) :=
    (isRel_map (act γ).toLinearMap).mu (fun a x _ e => e ▸ act_tr γ a x) ν n rfl
  refine (Equiv.mk (γ.val *ᵥ ·) _ (inv_mulVec γ) (inv_mulVec γ⁻¹)).hasSum_iff.1 ((h (γ⁻¹.val *ᵥ z)).congr_fun fun l => ?_)
  rw [Function.comp_apply, Equiv.coe_fn_mk, show K.push γ α (γ.val *ᵥ l) = γ.val.det • fun u => α l (u ᵥ* γ.val) by ext; simp [K.push]]
  simp only [_root_.map_smul, LinearMap.smul_apply, e]
  rw [act, ((tame_poly hα l).lin γ.val _ (by simp)).2]
  simp [mulVec_sub, γ.det_ne_zero]

variable (one : ∃ ν ∈ P.kill, (ν.sum fun _ c => c) = 1)
include one

theorem reg_right (α) : IsRel (Reg P α) where
  zero F := by simp only [Reg, map_zero, (sums_right α).zero, eventually_const]; tauto
  add h k ν a b := ((h ν a b).and (k ν a b)).mono fun n h => by rw [map_add]; exact (sums_right α).add h.1 h.2
  smul c _ _ h ν a b := (h ν a b).mono fun n h => by rw [_root_.map_smul]; exact (sums_right α).smul c h

theorem Reg.good (h : Reg P α f F) (g : α ∈ good P sh) : F ∈ good P tr :=
  let ⟨ν, a, b⟩ := one; (sums_left _).good (fun a _ _ _ h => h.sh a) (h ν a b).exists.choose_spec g

theorem Reg.sums (h : Reg P α f F) (hα : α ∈ tame Λ) (g : α ∈ DolbeaultComparison.good P sh) {δ} (hf : f ∈ van (closedBall 0 δ)ᶜ) : Sums α f F := by
  obtain ⟨k, hk⟩ := tame_sums hα
  obtain ⟨G, s, -⟩ := hk f (sym_van (eventually_of_mem isBounded_closedBall fun z h _ => hf z h))
  rwa [(reg_right one α).unique h fun ν a _ => (mu_fix (g.2 ν a)).mono fun _ => s.absorb hα]

theorem exists_reg (hf : (fun _ => f) ∈ symb _ Unit) : ∃ S : Frac J →ₗ[ℂ] SmoothFunctionRing (J → ℂ), ∀ α ∈ tame Λ ⊓ good P sh, Reg P α f (S α) := by
  refine choice _ (Reg P · f) (fun _ _ _ _ h k ν a b => ((h ν a b).and (k ν a b)).mono fun n h => (sums_left _).add h.1 h.2)
    (fun c _ _ h ν a b => (h ν a b).mono fun n => (sums_left _).smul c) fun α ⟨hα, g⟩ => ?_
  obtain ⟨k, hk⟩ := tame_sums hα
  obtain ⟨ν, a, b⟩ := one
  obtain ⟨n, s, e⟩ := ((sym_mu hf b k).and (mu_fix (g.2 ν a))).exists
  obtain ⟨F, h, -⟩ := hk _ s
  refine ⟨F, fun ν' a b => ?_⟩
  filter_upwards [sym_mu hf b k, mu_fix (g.2 ν' a)] with n' s e'
  obtain ⟨F', h', -⟩ := hk _ s
  have := h'.absorb hα e
  rw [ops_mu (mu_ops _ _)] at this
  rwa [(sums_right α).unique (h.absorb hα e') this]

end ArtinSoluble.Z.K.DolbeaultComparison
