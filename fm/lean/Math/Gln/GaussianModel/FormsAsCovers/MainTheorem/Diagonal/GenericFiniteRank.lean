import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RuleProducts

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Pairing

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {S : Pairing X} {C : S.Contacts} {D w : P → ℝ} {T : Set Site} {t₀ : ℝ} {p : S.Rule}

theorem Rule.GeneratesSectionsModulo.mem {b} (h : p.GeneratesSectionsModulo D w b) {V : AddSubmonoid S.U} (k : ∀ f ∈ b ∪ p.B, ∀ u ∈ S.lat w, f • u ∈ V) : ∀ u ∈ S.lat D, p.den.1 • u ∈ V :=
  Set.forall_mem_image2.2 fun s m u a => mul_smul p.den.1 _ u ▸ AddSubmonoid.closure_induction (motive := fun f _ => f • u ∈ V)
    (Set.forall_mem_image2.2 fun f x c n => mul_smul f _ u ▸ k f x _ ⟨c, n, u, a, rfl⟩) (by simp) (fun f g _ _ a b => add_smul f g u ▸ add_mem a b) (h s m)

variable (C) in
structure Contacts.Halves (t₀ : ℝ) : Prop where
  pos : 0 < t₀
  trades : ∀ t ≥ t₀, C.TransfersDegree (t • X.first) ((4⁻¹ * t) • X.first)
  far : C.EventuallyExchanges majorant 1

theorem Contacts.Halves.induction (h : C.Halves t₀) {Q : ℝ → Prop} (base : ∀ t ≥ 0, t ≤ t₀ → Q t)
    (step : ∀ t ≥ 0, C.TransfersDegree (t • X.first) ((4⁻¹ * t) • X.first) → Q (4⁻¹ * t + 4⁻¹ * t) → Q t) {t} (z : 0 ≤ t) : Q t := by
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (t / t₀) one_lt_two
  rw [div_lt_iff₀ h.pos] at l
  induction n generalizing t with
  | zero => exact base t z (by linarith)
  | succ n i => exact (le_total t t₀).elim (base t z) fun k => step t z (h.trades t k) (i (by positivity) (by rw [pow_succ] at l; linarith))

variable (C) in
def Contacts.Lowers (t₀ : ℝ) (D : P → ℝ) : Prop := ∀ ⦃T : Set Site⦄ ⦃ε⦄, T.Countable → 0 < ε → ∃ q : S.Rule, q.RuleLiesOnSites (.range odd \ T) ∧ C.Slight ε q.B ∧
  ∀ p : S.Rule, p.RuleLiesOnSites T → Rk (S.gen D) (q * p).ker ≤ Rk (S.gen (t₀ • X.first)) p.ker

theorem Contacts.Lowers.mono (h : C.Lowers t₀ w) (l : D ≤ w) : C.Lowers t₀ D := fun _ _ c z =>
  (h c z).imp fun _ k => ⟨k.1, k.2.1, fun p o => (Rk.mono_left (gen_mono l)).trans (k.2.2 p o)⟩

theorem Contacts.Lowers.step (h : C.Lowers t₀ (w + w)) (free : S.IsFree) (t : C.TransfersDegree D w) (cv : IsConvex w) : C.Lowers t₀ D := fun T ε c z => by
  obtain ⟨r, o, s, l⟩ := h c (half_pos z)
  obtain ⟨⟨U, cU, on⟩, k, t⟩ := And.intro r.exists_on (t.exists_odd (half_pos z))
  obtain ⟨q, ⟨a, u, b, -, m, t⟩, s'⟩ := t 1 one_pos (c.union cU)
  refine ⟨q * r, (a.mono (by grind)).mul o, add_halves ε ▸ C.union s' s, fun p k => le_trans ?_ (l p k)⟩
  grw [mul_assoc, Rule.Rk_mul_le free a ((on.mono (by grind)).mul (k.mono (by grind))), Rk.triangle _ (S.ideal q.B ⊔ S.gen (w + w)),
    Rk_map_gen (t.mem (V := (S.ideal q.B ⊔ S.gen (w + w)).toAddSubmonoid) ?_), Rk.sup_sup]
  · simp
  rintro f (⟨j, rfl⟩ | a) v x
  · exact Submodule.mem_sup_right (free.y_mem u _ ⟨_, free.terms_gen (m j) (lat_subset x), (mul_smul ..).symm⟩)
  · exact Submodule.mem_sup_left (le_image a ⟨v, gen_le_all cv (lat_subset x), rfl⟩)

theorem Contacts.Halves.exists_lowers (h : C.Halves t₀) (free : S.IsFree) (t : ℝ) : C.Lowers t₀ (t • majorant) := by
  obtain ⟨r, trades, l, z⟩ := (Eventually.and h.far ((eventually_ge_atTop t).and (eventually_ge_atTop 0))).exists
  refine .mono (.step ?_ free trades (convex_first X (by positivity))) (smul_le_smul_of_nonneg_right l (majorant_pos · |>.le))
  rw [← add_smul]
  exact h.induction (Q := fun t => C.Lowers t₀ (t • X.first))
    (fun t _ l => .mono (fun _ _ _ z => ⟨1, .one, C.mono z.le le_rfl C.empty, by simp⟩) (first_mono X l))
    (fun t _ k i => .step (by rwa [← add_smul]) free k (convex_first X (by positivity))) (by positivity)

end FormsAsCovers.Summit.Diagonal.Pairing
