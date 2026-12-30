import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ScalarShifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LimitGeneration

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open Submodule (span subset_span)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D D' W : P → ℝ} {γ θ η w : ℝ} {k n : ℕ}

local notation "𝔽" => X.self.Fn

theorem Seeds.mem_all {s : 𝔽} : s ∈ secs X D → s ∈ allDegreeSections X := by
  rintro (z | ⟨E, c, -, w⟩)
  exacts [(map_eq_zero_iff _ (termwise X).injective).1 z ▸ zero_mem _, ⟨E, c, .inr ⟨E, c, le_rfl, w⟩⟩]

namespace Pairing

variable (S : Pairing X)

abbrev sums (U V : Set 𝔽) : AddSubgroup S.E := .closure (image2 (S.x · * S.y ·) U V)

theorem exists_rule {σ τ : 𝔽ˣ} {N : Set S.E} (a : σ.1 ∈ allDegreeSections X) (b : τ.1 ∈ allDegreeSections X) (f : N.Finite) (sub : N ⊆ S.sums (allDegreeSections X) (allDegreeSections X)) :
    ∃ p : S.Rule, p.den.1 = S.x σ * S.y τ ∧ p.B = N := by
  have late {s} : s ∈ allDegreeSections X → ∀ᶠ n : ℕ in atTop, s ∈ secs X ((n : ℝ) • majorant) := fun ⟨_, c, m⟩ => (eventually_le_majorant c).mono fun _ l => sections_mono₂ l m
  have term {a b} (m : a ∈ allDegreeSections X) (n : b ∈ allDegreeSections X) : ∀ᶠ n : ℕ in atTop, S.x a * S.y b ∈ S.poly ((n : ℝ) • majorant) ((n : ℝ) • majorant) :=
    ((late m).and (late n)).mono fun _ h => AddSubmonoid.subset_closure ⟨a, h.1, b, h.2, rfl⟩
  have this (f) (m : f ∈ N) : ∀ᶠ n : ℕ in atTop, f ∈ S.poly ((n : ℝ) • majorant) ((n : ℝ) • majorant) :=
    AddSubgroup.closure_induction'' (forall_mem_image2.2 fun _ m _ => term m) (forall_mem_image2.2 fun _ m _ n => by simpa only [map_neg, neg_mul] using term (neg_mem m) n)
      (.of_forall fun _ => zero_mem _) (fun _ _ _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2) (sub m)
  obtain ⟨n, h⟩ := ((late a).and ((late b).and (f.eventually_all.2 this))).exists
  exact ⟨⟨σ, τ, N, f, _, convex_majorant n, h⟩, rfl, rfl⟩

variable {S}

theorem Rule.generatesSectionsModulo_of_spans {p : S.Rule} {g : 𝔽} {Z : Set 𝔽} {f : S.E} {b} (spans : Spans (secs X) g Z D W) (e : p.den.1 = f * S.x g)
    (h : ∀ z ∈ Z, f * S.x z ∈ AddSubgroup.closure (b ∪ p.B)) : p.GeneratesSectionsModulo D W b := fun s m => by
  rw [e, mul_assoc, ← map_mul]
  refine AddSubmonoid.closure_induction (forall_mem_image2.2 fun z i t k => ?_) (by simp) (fun _ _ _ _ a b => by simpa only [map_add, mul_add] using add_mem a b)
    (spans convex_zero s (by rwa [add_zero]))
  rw [add_zero] at k
  rw [map_mul, ← mul_assoc]
  exact AddSubgroup.closure_induction'' (fun f m => AddSubmonoid.subset_closure ⟨f, m, t, k, rfl⟩) (fun f m => AddSubmonoid.subset_closure ⟨f, m, -t, neg_mem k, by simp⟩)
    (by simp) (fun _ _ _ _ a b => by simpa only [add_mul] using add_mem a b) (h z i)

theorem Contacts.tradesBase (C : S.Contacts) {E : Base X} (h : ∀ D ∈ E.cone, ∀ w > (0 : ℝ), ∃ g ∈ secs X (w • X.first), IsUnit g ∧
    Spans (secs X) g {z ∈ E.secs D | S.x z = S.y z} D (w • X.first)) : C.ExchangesWithinBase E := by
  refine ⟨0, fun D c D' m w p ε z => ?_⟩
  obtain ⟨_, i, ⟨g, rfl⟩, spans⟩ := h D' m w p
  obtain ⟨q, den, null⟩ := S.exists_rule (τ := 1) (mem_all i) (one_mem _) finite_empty (empty_subset _)
  simp only [add_comm D]
  exact ⟨q, ⟨null, g, i, by simp [den]⟩, C.mono z.le null.le C.empty, Rule.generatesSectionsModulo_of_spans (f := 1) (spans.add c) (by simp [den]) fun z m =>
    AddSubgroup.subset_closure (.inl ⟨1, one_mem_secs_of_nonneg (X.isBig_first.smul p).2, z, by simpa using m.1, by simp [m.2]⟩)⟩

end Pairing

theorem Seeds.Spans.weaken {g : 𝔽} {Z W'} (h : Spans (secs X) g Z D W) (l : W ≤ W') : Spans (secs X) g Z D W' :=
  fun _ c s m => AddSubmonoid.closure_mono (mul_subset_mul_left (sections_mono₂ (add_le_add l le_rfl))) (h c s m)

namespace Fibration

variable {B : Fibration X} (Z : B.Seed) {S : B.Square} {C : S.Slight} {A U V : Set X.F} {σ τ : X.F}

open Square.Slight

theorem Square.Slight.Shifts.exists_exact (h : C.Shifts γ A U V σ τ) {s u σ' τ' : 𝔽} {α β : X.F → 𝔽} (fU : U.Finite) (fV : V.Finite)
    (a : ∀ a ∈ U, ‖s * X.self.embed a - α a‖ ≤ θ) (b : ∀ b ∈ V, ‖X.self.embed b * u - β b‖ ≤ θ) (nσ : ‖s * X.self.embed σ - σ'‖ ≤ θ) (nτ : ‖X.self.embed τ * u - τ'‖ ≤ θ)
    {z} (m : z ∈ A) : ∃ f ∈ (Z.pairing S).sums (α '' U) (β '' V),
      C.Exact (γ + (θ + θ) + (U ×ˢ V).ncard * (θ + θ)) {twice S.x σ' * twice S.y τ' * twice S.x (X.self.embed z) - f} := by
  obtain ⟨fix, f, m, slight⟩ := h z m
  obtain ⟨φ, eq⟩ : ∃ φ : S.G →+ S.E, ∀ f, φ f = twice S.x s * S.embed f * twice S.y u :=
    ⟨.mk' (fun f => twice S.x s * S.embed f * twice S.y u) fun _ _ => by rw [map_add, mul_add, add_mul], fun _ => rfl⟩
  have term (a b) : φ (S.x a * S.y b) = twice S.x (s * X.self.embed a) * twice S.y (X.self.embed b * u) := by simp only [eq, map_mul, S.embed_x, S.embed_y, mul_assoc]
  let e (p : X.F × X.F) := φ (S.x p.1 * S.y p.2) - twice S.x (α p.1) * twice S.y (β p.2)
  obtain ⟨g, i, k⟩ : ∃ g ∈ (Z.pairing S).sums (α '' U) (β '' V), φ f - g ∈ span 𝔽ᵐᵒᵖ (e '' U ×ˢ V) :=
    AddSubgroup.closure_induction (forall_mem_image2.2 fun a i b j => ⟨_, AddSubgroup.subset_closure (mem_image2_of_mem ⟨a, i, rfl⟩ ⟨b, j, rfl⟩), subset_span ⟨(a, b), ⟨i, j⟩, rfl⟩⟩)
      ⟨0, zero_mem _, by simp⟩ (fun _ _ _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, by simpa only [map_add, add_sub_add_comm] using add_mem b d⟩)
      (fun _ _ ⟨_, a, b⟩ => ⟨_, neg_mem a, by simpa only [map_neg, neg_sub'] using neg_mem b⟩) m
  have first : C.Exact γ {φ (S.x (z * σ) * S.y τ - f)} := ((Exact.embed slight (finite_singleton _)).mul s).of_span (finite_singleton _)
    (singleton_subset_iff.2 (mem_of_eq_of_mem (eq _) (Submodule.smul_mem _ (op u) (subset_span ⟨_, ⟨_, rfl, rfl⟩, rfl⟩))))
  have last : C.Exact ((U ×ˢ V).ncard * (θ + θ)) (e '' U ×ˢ V) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card, Finite.mem_toFinset, image_eq_iUnion] using
      Exact.biUnion (C := C) (A := ({e ·})) (δ := fun _ => θ + θ) (fU.prod fV).toFinset fun p m => by
        rw [Finite.mem_toFinset] at m; simpa only [e, term] using Exact.near C (a _ m.1) (b _ m.2)
  refine ⟨g, i, ((first.add (.near C (a := σ' * X.self.embed z) (a' := s * X.self.embed (z * σ)) ?_ ((norm_sub_rev ..).trans_le nτ))).add
    (last.of_span (finite_singleton _) (singleton_subset_iff.2 k))).mono le_rfl (singleton_subset_singleton.2 ?_)⟩
  · grw [(Apart.of_fixed fix).commute.eq, map_mul, ← mul_assoc, ← sub_mul, rank_mul_le_left, norm_sub_rev, nσ]
  · rw [map_sub, term, ← ((twice S.x).apart (X.self.embed.apart (.of_fixed fix))).commute.right_comm, ← map_mul]; abel

theorem Square.Slight.Shifts.exists_rule (h : C.Shifts γ A U V σ τ) {g : 𝔽ˣ} {E : P → ℝ} (spans : Spans (secs X) g (X.self.embed '' A) D W) (mg : g.1 ∈ secs X W) (cW : IsConvex W)
    (narrow : E + (2 * θ) • X.first ≤ W)
    (c : IsConvex D) (c' : IsConvex D') (e : IsConvex E) (p : 0 < θ) (le : D' + (2 * θ) • X.first ≤ W) (small : 5 * θ ≤ η) (pos : 0 ≤ W)
    (left : U.ncard ≤ k ∧ X.IsSystem θ D' U ∧ X.IsSystem θ E {σ} ∧ 1 - θ ≤ ‖σ‖) (right : V.ncard ≤ k ∧ X.IsSystem θ (D + D') V ∧ X.IsSystem θ E {τ} ∧ 1 - θ ≤ ‖τ‖)
    (f : A.Finite) (mem : ∀ z ∈ A, X.self.embed z ∈ allDegreeSections X) :
    ∃ (q : (Z.pairing S).Rule) (u : 𝔽ˣ) (b : Fin (k * k + 1) → S.E),
      (u.1 ∈ allDegreeSections X ∧ ∃ a ∈ secs X (W + W), ∃ s, IsSlow X η W s ∧ q.den.1 = twice S.y u * (twice S.x a * twice S.y s)) ∧ (∀ j, b j ∈ (Z.pairing S).terms (k * k + 1) η W (D + W)) ∧
      q.GeneratesSectionsModulo D W (range (twice S.y u * b ·)) ∧ C.Exact (A.ncard * (γ + (k * k + 1) * (10 * θ))) q.B ∧ ∀ j, twice S.y u * b j ∈ (Z.pairing S).poly W (D + W + W) := by
  obtain ⟨⟨cU, sU, sσ, nσ⟩, cV, sV, sτ, nτ⟩ := And.intro left right
  have zero {D U} (h : X.IsSystem θ D U) := h.of_span (h.1.insert 0) (insert_subset (zero_mem _) subset_span)
  obtain ⟨s, σ', -, -, ⟨iσ, wσ⟩, dσ, hs⟩ := (zero sU).exists_clear sσ c' e p nσ countable_empty
  choose! α mα dα using hs
  obtain ⟨T, t, lies⟩ := exists_lies_all (((zero sU).1.image α).union (((zero sV).1.insert τ).image X.self.embed)).countable
  obtain ⟨T₀, t₀, first⟩ := exists_lies σ'.1
  obtain ⟨u, τ', mu, away, ⟨iτ, wτ⟩, dτ, hu⟩ := (zero sV).exists_clear sτ (Divisors.add_mem c c') e p nτ (t.union t₀)
  have off : Lies Tᶜ u.1 := away.mono (by simp)
  choose! β mβ dβ using hu
  replace mα (a m) := sections_mono₂ le (mα a m)
  replace mβ (b m) := sections_mono₂ ((add_assoc ..).trans_le (add_le_add le_rfl le)) (mβ b m)
  have comm {b} (m) := commute_of_lies (lies _ (.inr ⟨b, m, rfl⟩)) off
  choose! r mr slight using fun z (m : z ∈ A) => h.exists_exact Z sU.1 sV.1 (fun a m => dα a (.inr m)) (fun b m => (comm (.inr (.inr m))).eq ▸ dβ b (.inr m)) dσ
    ((comm (.inl rfl)).eq ▸ dτ) m
  obtain ⟨T', t', on⟩ := exists_lies τ'.1
  obtain ⟨T₁, t₁, last⟩ := exists_lies u.1
  obtain ⟨π, apart⟩ := exists_copy_off g.1 (t'.union t₁)
  have fresh : Lies T'ᶜ (π • g.1) := apart.mono (by simp)
  obtain ⟨q, den, rel⟩ := (Z.pairing S).exists_rule (σ := σ' * .map (MulDistribMulAction.toMonoidHom _ π) g) (mul_mem iσ (copy_mem_allDegreeSections π ⟨_, cW, mg⟩)) iτ
    (f.image fun z => twice S.x σ' * twice S.y τ' * twice S.x (X.self.embed z) - r z) <| by
    rintro _ ⟨z, m, rfl⟩
    refine sub_mem (AddSubgroup.subset_closure ⟨_, mul_mem iσ (mem z m), _, iτ, (congrArg (· * _) (map_mul ..)).trans
      (((twice S.x).apart (X.self.embed.apart (.of_fixed (h z m).1))).commute.right_comm _)⟩) (AddSubgroup.closure_mono ?_ (mr z m))
    exact image2_subset (image_subset_iff.2 fun a m => mem_all (mα a (.inr m))) (image_subset_iff.2 fun b m => mem_all (mβ b (.inr m)))
  have := ((sU.1.prod sV.1).insert 0).to_subtype
  obtain ⟨x, onto⟩ : ∃ x : Fin (k * k + 1) → ↥(insert 0 (U ×ˢ V)), Function.Surjective x := ⟨_, Function.invFun_surjective
    ((Fin.castLE_injective ((ncard_insert_le ..).trans (by grw [ncard_prod, cU, cV]))).comp (Finite.equivFin _).injective)⟩
  have inside (j) : (x j).1.1 ∈ insert 0 U ∧ (x j).1.2 ∈ insert 0 V := (x j).2.elim (by simp [·]) (.imp .inr .inr)
  have cancel (j) : twice S.y u * (twice S.x (α (x j).1.1) * twice S.y (u⁻¹.1 * β (x j).1.2)) = twice S.x (α (x j).1.1) * twice S.y (β (x j).1.2) := by
    rw [← (commute_of_lies ((twice S.x).lies_iff.2 (lies _ (.inl ⟨_, (inside j).1, rfl⟩))) ((twice S.y).lies_iff.2 off)).left_comm, ← map_mul, u.mul_inv_cancel_left]
  have slow : IsSlow X η W (u⁻¹.1 * τ') := by
    refine ⟨⟨τ, ?_, (sτ.isNearly rfl).mono (by linarith) ((le_add_of_nonneg_right (smul_nonneg (by positivity) X.first_nonneg)).trans narrow)⟩, u,
      sections_mono₂ (first_mono X (by linarith)) mu, u.isUnit, ?_⟩
    · grw [← rank_unit_mul u.isUnit, mul_sub, u.mul_inv_cancel_left, norm_sub_rev, dτ, small]
    · rw [u.mul_inv_cancel_left]; exact sections_mono₂ ((sup_le narrow pos).trans (le_add_of_nonneg_right (smul_nonneg (by linarith) X.first_nonneg))) wτ
  have factors : q.den.1 = twice S.y u * (twice S.x (σ' * π • g.1) * twice S.y (u⁻¹.1 * τ')) := by
    have c := (commute_of_lies ((twice S.x).lies_iff.2 first) ((twice S.y).lies_iff.2 (away.mono (by simp)))).mul_left
      (commute_of_lies ((twice S.y).lies_iff.2 last) ((twice S.x).lies_iff.2 (apart.mono (by simp)))).symm
    rw [← map_mul] at c
    rw [← c.left_comm, ← map_mul, u.mul_inv_cancel_left]; exact den
  refine ⟨q, u, fun j => twice S.x (α (x j).1.1) * twice S.y (u⁻¹.1 * β (x j).1.2),
    ⟨mem_all mu, _, mul_mem_sections₂ (sections_mono₂ (sup_le narrow pos) wσ) (smul_mem_sections₃ π mg), _, slow, factors⟩,
    fun j => ⟨Pi.single 0 (α (x j).1.1), fun _ => u⁻¹.1 * β (x j).1.2, fun l => ⟨?_, ⟨(x j).1.2, ?_, ?_⟩, u, sections_mono₂ (first_mono X (by linarith)) mu, u.isUnit, ?_⟩, ?_⟩,
    q.generatesSectionsModulo_of_spans (f := twice S.x σ' * twice S.y τ') (spans.copy (fun π _ _ => smul_mem_sections₃ π) (forall_mem_image.2 fun z m π => by rw [← map_smul, (h z m).1]) π) ?_
      (forall_mem_image.2 fun z m => ?_), ?_, fun j => ?_⟩
  · rw [Pi.single_apply]; split; exacts [mα _ (inside j).1, zero_mem _]
  · grw [← rank_unit_mul u.isUnit, mul_sub, u.mul_inv_cancel_left, norm_sub_rev, dβ _ (inside j).2, small]
  · exact ((zero sV).isNearly (inside j).2).mono (by linarith) (add_le_add le_rfl ((le_add_of_nonneg_right (smul_nonneg (by positivity) X.first_nonneg)).trans le))
  · rw [u.mul_inv_cancel_left]; exact sections_mono₂ (le_add_of_nonneg_right (smul_nonneg (by linarith) X.first_nonneg)) (mβ _ (inside j).2)
  · rw [Fintype.sum_eq_single 0 (by simp +contextual), Pi.single_eq_same]
  · exact den.trans ((congrArg (· * _) (map_mul ..)).trans ((commute_of_lies ((twice S.y).lies_iff.2 on) ((twice S.x).lies_iff.2 fresh)).symm.right_comm _))
  · rw [← sub_add_cancel (_ * _) (r z)]
    refine add_mem (AddSubgroup.subset_closure (.inr (rel.ge ⟨z, m, rfl⟩))) (AddSubgroup.closure_mono ?_ (mr z m))
    rintro _ ⟨_, ⟨a, i, rfl⟩, _, ⟨b, j, rfl⟩, rfl⟩
    obtain ⟨l, e⟩ := onto ⟨(a, b), .inr ⟨i, j⟩⟩
    exact .inl ⟨l, (cancel l).trans (by rw [e])⟩
  · refine (Exact.biUnion f.toFinset fun z m => slight z (f.mem_toFinset.1 m)).mono ?_ (by simp only [rel, Finite.mem_toFinset, image_eq_iUnion, subset_rfl])
    grw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ f, ncard_prod, cU, cV]; exact le_of_eq (by push_cast; ring)
  · exact AddSubmonoid.subset_closure ⟨_, mα _ (inside j).1, _, sections_mono₂ (le_add_of_nonneg_right pos) (mβ _ (inside j).2), (cancel j).symm⟩

end Fibration

end FormsAsCovers.Summit.Diagonal
