import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.FlandersDefects
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.SkodaMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ThinDiagonals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HodgeVolumes

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open Grand.Variety (emb ev od commute_evenEmbedding_oddEmbedding)
open Robustness.Bridge (span₀)
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Q Q' D Z : P → ℝ} {𝓜 𝓜' : Set X.F} {ε : ℝ}

structure Monomials (Q : P → ℝ) (𝓜 : Set X.F) : Prop where
  convex : IsConvex Q
  out {ε : ℝ} {D} : 0 < ε → IsConvex D → ∀ s ∈ X.self.secs (Q + D), s ∈ AddSubmonoid.closure (X.self.embed '' 𝓜 * (X.self.secs (ε • Q + D) : Set X.self.Fn))

theorem Monomials.mono (h : Monomials Q 𝓜) (l : 𝓜 ⊆ 𝓜') : Monomials Q 𝓜' :=
  ⟨h.1, fun p c s m => AddSubmonoid.closure_mono (mul_subset_mul_right (image_mono l)) (h.out p c s m)⟩

theorem Monomials.add (h : Monomials Q 𝓜) (k : Monomials Q' 𝓜') : Monomials (Q + Q') (𝓜 * 𝓜') := ⟨Divisors.add_mem h.1 k.1, fun {ε D} p c s m => by
  refine AddSubmonoid.closure_le.2 (mul_subset_iff.2 (forall_mem_image.2 fun a i t m => ?_)) (h.out p (Divisors.add_mem k.1 c) s (add_assoc Q Q' D ▸ m))
  refine (AddSubmonoid.closure_le (S := (AddSubmonoid.closure (X.self.embed '' (𝓜 * 𝓜') * (X.self.secs (ε • (Q + Q') + D) : Set X.self.Fn))).comap
    (AddMonoidHom.mulLeft (X.self.embed a)))).2 (mul_subset_iff.2 (forall_mem_image.2 fun b j r m => ?_))
    (k.out p (Divisors.add_mem (Divisors.smul_mem p.le h.1) c) t (add_left_comm _ Q' D ▸ m))
  exact AddSubmonoid.subset_closure ⟨_, ⟨_, mul_mem_mul i j, rfl⟩, r, Robustness.Compare.mem_sections_of_le₂ (le_of_eq (by module)) m, by simp [mul_assoc]⟩⟩

theorem mem_closure_mul {K F : Type} [OpField K] [OpField F] [Grand.Variety.Consts K F] {A : Set F} {S : Submodule Kᵐᵒᵖ F} {r}
    (m : r ∈ ⨆ a ∈ A, S.map (Grand.Variety.lmul K a)) : r ∈ AddSubmonoid.closure (A * (S : Set F)) := by
  rw [iSup_subtype'] at m
  exact Submodule.iSup_induction _ (motive := (· ∈ AddSubmonoid.closure (A * (S : Set F)))) m (fun a _ ⟨t, i, e⟩ => AddSubmonoid.subset_closure ⟨a, a.2, t, i, e⟩)
    (zero_mem _) fun _ _ => add_mem

theorem monomials_span {E : Type} [AddCommGroup E] [Module ℚ E] (x : AddChar E X.F) (v : E →+ P → ℝ) (cv : ∀ ψ, IsConvex (v ψ))
    (mem : ∀ ψ, X.self.embed (x ψ) ∈ X.self.secs (v ψ)) (s : Finset E) {a : ℚ} (z : 0 ≤ a) {C : Set E} (hull : Convex ℚ C) (sub : insert 0 ↑s ⊆ C) :
    Monomials ((a : ℝ) • span₀ v s) (x '' (a • C)) := ⟨Divisors.smul_mem (by positivity) (by
      classical
      induction s using Finset.induction_on with
      | empty => exact IsConvex.zero
      | insert ψ s n ih => rw [span₀, Finset.fold_insert n]; exact Divisors.sup_mem (cv ψ) (ih (.trans (by grind) sub))), fun {ε D} p c r m => by
  obtain ⟨k, skoda⟩ := Robustness.Bridge.exists_monomials (Y := X.self) v cv s
  obtain ⟨n, n0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).eventually_le_const p)).exists
  let A := (fun ψ => X.self.embed (x ((a / n) • ψ))) '' C
  have inv (ψ) : X.self.embed (x ψ) * X.self.embed (x (-ψ)) = 1 := by simp [← map_mul, ← x.map_add_eq_mul]
  have pow (j : ℕ) : A ^ j ⊆ X.self.embed '' (x '' ((j * (a / n)) • C)) := by
    induction j with
    | zero => exact one_subset.2 ⟨_, ⟨_, ⟨0, sub (.inl rfl), rfl⟩, rfl⟩, by simp⟩
    | succ j ih =>
      rintro _ ⟨_, i, _, ⟨ψ, o, rfl⟩, rfl⟩
      obtain ⟨_, ⟨φ, low, rfl⟩, rfl⟩ := ih i
      exact ⟨_, ⟨φ + (a / n) • ψ, by rw [Nat.cast_succ, add_one_mul, hull.add_smul (by positivity) (by positivity)]; exact Set.add_mem_add low (smul_mem_smul_set o), rfl⟩,
        by simp [x.map_add_eq_mul]⟩
  have := skoda (a / n : ℚ) (by positivity) A ⟨_, ⟨0, sub (.inl rfl), rfl⟩, _, by simpa using mem 0, inv _⟩
    (fun ψ i => ⟨_, ⟨ψ, sub (.inr i), rfl⟩, _, by simpa only [map_neg, map_rat_smul v, Rat.cast_smul_eq_qsmul] using mem (-((a / n) • ψ)), inv _⟩) n D c
  rw [Rat.cast_div, Rat.cast_natCast, mul_div_cancel₀ _ (by positivity)] at this
  have nonneg : 0 ≤ span₀ v s := s.cons_induction (motive := (0 ≤ span₀ v ·)) le_rfl fun _ _ n l => (le_sup_of_le_right l).trans (Finset.fold_cons n).ge
  have le : (k * (a / n) : ℝ) • span₀ v s ≤ ε • (a : ℝ) • span₀ v s := by
    rw [smul_smul]; exact smul_le_smul_of_nonneg_right (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right small (by positivity))) nonneg
  specialize pow n
  rw [mul_div_cancel₀ a (Nat.cast_ne_zero.2 n0.ne')] at pow
  exact AddSubmonoid.closure_mono (mul_subset_mul pow fun _ => Robustness.Compare.mem_sections_of_le₂ (add_le_add le le_rfl)) (mem_closure_mul (this m))⟩

theorem exists_odd_unit {w} (h : X.Effective w) : ∃ t : X.self.Fn, IsUnit t ∧ ∀ ⦃R D⦄, IsConvex D → R + w ≤ D → ∀ s ∈ X.self.secs R, s * od t ∈ X.self.secs D := by
  obtain ⟨t, unit, broad⟩ := h X.self
  obtain ⟨g, e : od (X.self.fn t) = _⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.odd (X.self.fn t)
  refine ⟨_, unit.map X.self.fn, fun R D c l s m => ?_⟩
  obtain ⟨r, m, same : X.self.fn r = _⟩ := Over.smul_mem_sections_of_mem g⁻¹ m
  simpa [e, same, smul_mul'] using Over.smul_mem_sections_of_mem g (show X.self.fn (r * t) ∈ X.self.secs D from ⟨_, broad.mem c l m, rfl⟩)

theorem exists_sequences {s} (m : s ∈ AddSubmonoid.closure (X.self.embed '' 𝓜 * (X.self.secs D : Set X.self.Fn))) : ∃ (z : ℕ × ℕ → X.F) (A : Set (ℕ × ℕ → X.F)),
    mk₂ z = s ∧ A.Finite ∧ (∀ a ∈ A, mk₂ a ∈ X.self.secs D) ∧ ∀ p, z p ∈ span X.kᵐᵒᵖ (𝓜 * (· p) '' A) := by
  induction m using AddSubmonoid.closure_induction with
  | mem _ m =>
    obtain ⟨_, ⟨a, i, rfl⟩, r, m, rfl⟩ := m
    obtain ⟨z, rfl⟩ := mk₂_surjective r
    exact ⟨(fun _ => a) * z, {z}, map_mul .., finite_singleton _, by simpa, fun _ => subset_span (mul_mem_mul i ⟨z, rfl, rfl⟩)⟩
  | zero => exact ⟨0, ∅, map_zero _, finite_empty, nofun, fun _ => zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨y, A, rfl, f, m, k⟩, z, B, rfl, g, n, l⟩ := And.intro a b
    exact ⟨y + z, A ∪ B, map_add .., f.union g, fun a => Or.rec (m a) (n a), fun p => by
      rw [image_union, mul_union, Submodule.span_union]; exact Submodule.add_mem_sup (k p) (l p)⟩

set_option maxHeartbeats 800000 in
theorem eventually_monomials [NeZero d] {κ : Type} {l : Filter κ} {D : κ → P → ℝ} (cv : ∀ k, IsConvex (D k)) (gen : Monomials Q 𝓜) (base : ∀ n : ℕ, Monomials ((n : ℝ) • Z) 𝓜')
    (low : X.ExcessTendstoZero Z l D fun _ => Q) {U} (narrow : U ∈ X.systems 0)
    (pos : 0 < ε) : ∀ᶠ k in l, ∀ᶠ c in (X.self.nearby (D k)).comap X.self.embed,
      ∃ N ∈ U, ∃ σ ∈ span X.kᵐᵒᵖ (𝓜' * N), ∃ β ∈ span X.kᵐᵒᵖ (𝓜 * 𝓜' * N), 1 - ε ≤ ‖σ‖ ∧ ‖σ * ev c - β‖ ≤ ε := by
  obtain ⟨θ, z, sub⟩ := (hasBasis_systems 0).mem_iff.1 narrow
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt (lt_min z pos) 4
  rw [lt_min_iff] at small
  have big := X.isBig_first.smul p
  filter_upwards [low big] with k low
  specialize cv k
  generalize D k = D at cv low
  filter_upwards [tendsto_systems.1 ((tendsto_singleton (X := X) cv).2 (tendsto_comap (f := X.self.embed))) η p] with c ⟨_, τ, den, y, large, share, clears⟩
  obtain ⟨b, num, r, eq⟩ := True.mem_sup_ideal.1 (clears _ ⟨c, rfl, rfl⟩)
  obtain ⟨n, siu_theorem⟩ := (tendsto_natCast_atTop_atTop.eventually low).exists
  obtain ⟨t, u, first⟩ := exists_odd_unit siu_theorem
  have all := gen.add (base n)
  obtain ⟨ξ, siu_theorem, ξ0⟩ := ((big.eventually_smul (Divisors.sup_mem all.1 (base n).1)).and self_mem_nhdsWithin).exists
  obtain ⟨t', u', second⟩ := exists_odd_unit siu_theorem
  have two := Divisors.add_mem big.1 big.1
  have key {R R' 𝓜 s} (h : Monomials (X := X) R' 𝓜) (m : s ∈ X.self.secs R) (l : R + (η • X.first + (n : ℝ) • Z - (D - Q)⁺) ≤ R' + (η • X.first + η • X.first))
      (top : R' ≤ (Q + (n : ℝ) • Z) ⊔ (n : ℝ) • Z) := exists_sequences (𝓜 := 𝓜) (s := s * od t * od t') <|
    (AddSubmonoid.closure_le (S := (AddSubmonoid.closure (X.self.embed '' 𝓜 * (X.self.secs (η • X.first + η • X.first + η • X.first) : Set X.self.Fn))).comap
      (AddMonoidHom.mulRight (od t')))).2 (mul_subset_iff.2 fun a i r m => AddSubmonoid.subset_closure
      ⟨a, i, _, second (Divisors.add_mem two big.1) (by grw [smul_le_smul_of_nonneg_left top (le_of_lt ξ0)]; exact le_of_eq (by module)) r m, (mul_assoc ..).symm⟩)
        (h.out ξ0 two _ (first (Divisors.add_mem h.1 two) l s m))
  obtain ⟨σ, A, eσ, fA, mA, sA⟩ := key (s := od τ) (base n) (Over.move_mem_sections_of_mem _ den) (sub_nonneg.1 ((posPart_nonneg (D - Q)).trans_eq (by abel))) le_sup_right
  obtain ⟨β, B, eβ, fB, mB, sB⟩ := key all num (sub_nonneg.1 ((sub_nonneg.2 (le_posPart (D - Q))).trans_eq (by abel))) le_sup_left
  have near : ‖mk₂ (σ * (fun _ => ev c) - β)‖ < ε := by
    rw [map_sub, map_mul, eσ, eβ, show mk₂ (fun _ => ev c) = ev (X.self.embed c) from PartialClassEmbedding.op_move X.self.embed _ c,
      ← (((commute_evenEmbedding_oddEmbedding ..).mul_right (commute_evenEmbedding_oddEmbedding ..)).mul_right (commute_evenEmbedding_oddEmbedding ..)).eq, ← mul_assoc, ← mul_assoc, ← sub_mul, ← sub_mul, eq, mul_assoc, mul_assoc]
    exact ((rank_mul_le_left ..).trans share).trans_lt (by linarith)
  have rank : 1 - ε < ‖mk₂ σ‖ := by
    obtain ⟨v, e⟩ := ((u.map od).mul (u'.map od)).exists_right_inv
    exact lt_of_lt_of_le (by linarith) (large.trans (le_of_eq_of_le (by rw [eσ, mul_assoc (od τ), mul_assoc, e, mul_one]; simp) (rank_mul_le_left _ v)))
  obtain ⟨q, system, x, y⟩ := ((tendsto_systems.1 (tendsto_terms (Divisors.add_mem two big.1) (fA.union fB) fun a m =>
    (m.elim (mA a) (mB a) : mk₂ a ∈ X.self.secs _).elim fun _ k => k.2 ▸ PartialClassEmbedding.fn_mem k.1) η p).and
    (((tendsto_mk₂ σ).eventually_const_le rank).and ((tendsto_mk₂ _).eventually_le_const near))).exists
  have le {a b : ℝ} (l : a ≤ b) := smul_le_smul_of_nonneg_right l X.first_nonneg
  exact ⟨_, sub ⟨system.1, system.2.weaken (by linarith) (le (by linarith)) (le_of_eq_of_le (by module) ((le small.1.le).trans (zero_add _).ge))⟩, _,
    span_mono (mul_subset_mul_left (image_mono subset_union_left)) (sA q), _, span_mono (mul_subset_mul_left (image_mono subset_union_right)) (sB q), x, y⟩

end FormsAsCovers.Summit.Far.Halves.Kept
