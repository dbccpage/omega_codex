import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.TightMatricesCertificate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ContinuousExtension

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration.Square

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {P ι K : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (S : B.Square) {ε : ℝ} {T : Set Site} {a b : X.self.Fn}

local notation "𝔽" => X.self.Fn
local notation "Φ" => UltraPower X.F tripleUltrafilter

def polys (T : Set Site := univ) : AddSubmonoid S.E := letI A := {a : 𝔽 | IsTight a ∧ Lies T a}; .closure (image2 (twice S.x · * twice S.y ·) A A)

variable {S} {f g : S.E}

theorem term_mem (s : IsTight a) (t : IsTight b) : twice S.x a * twice S.y b ∈ S.polys := AddSubmonoid.subset_closure ⟨a, ⟨s, Nominal.lies a⟩, b, ⟨t, Nominal.lies b⟩, rfl⟩

theorem x_mem (s : IsTight a) : twice S.x a ∈ S.polys := by simpa only [map_one, mul_one] using term_mem (S := S) s (.of_mem (one_mem _))

theorem y_mem (s : IsTight a) : twice S.y a ∈ S.polys := by simpa only [map_one, one_mul] using term_mem (S := S) (.of_mem (one_mem _)) s

theorem exists_sites (m : f ∈ S.polys) : ∃ A : Set 𝔽, A.Finite ∧ ∀ (γ : 𝔖) T, (∀ a ∈ A, Lies T (γ • a)) → γ • f ∈ S.polys T := by
  refine AddSubmonoid.closure_induction (forall_mem_image2.2 fun a s b t => ⟨{a, b}, toFinite _, fun γ T h => ?_⟩) ⟨∅, by simp⟩
    (fun f g _ _ ⟨A, a, h⟩ ⟨B, b, k⟩ => ⟨A ∪ B, a.union b, fun γ T l => smul_add γ f g ▸ add_mem (h γ T (l · <| .inl ·)) (k γ T (l · <| .inr ·))⟩) m
  exact AddSubmonoid.subset_closure ⟨_, ⟨s.1.copy γ, h a (.inl rfl)⟩, _, ⟨t.1.copy γ, h b (.inr rfl)⟩, by simp only [smul_mul', map_smul]⟩

theorem polys_off (m : f ∈ S.polys) (c : T.Countable) (l : Lies Tᶜ f) : f ∈ S.polys Tᶜ := by
  obtain ⟨A, fin, h⟩ := exists_sites m
  have := fin.to_subtype
  obtain ⟨γ, fix, off⟩ := l.exists_copy c (Nominal.lies (Subtype.val : A → 𝔽))
  exact fix ▸ h γ _ fun a m => off.apply ⟨a, m⟩

theorem move_mem (m : f ∈ S.polys) (J) : move J f ∈ S.polys :=
  let ⟨γ, e⟩ := exists_move_eq J f; let ⟨_, _, h⟩ := exists_sites m; e ▸ h γ _ fun _ _ => Nominal.lies _

structure Slight.Action (C : S.Slight) where
  M : Type
  [group : AddCommGroup M]
  [module : Module Φᵐᵒᵖ M]
  [lat : IsLat Φ M]
  x : 𝔽 → Module.End Φᵐᵒᵖ M
  y : Φ →+* Module.End Φᵐᵒᵖ M
  acts : C.Acts {a | IsTight a} x y

namespace Slight.Action

attribute [instance] group module lat

variable {C : S.Slight} (H : C.Action) {N N' : Set S.E}

def val (f : S.E) : Module.End Φᵐᵒᵖ H.M := Classical.epsilon fun T => (f, T) ∈ S.graph {a | IsTight a} H.x H.y

theorem val_eq {T} (m : (f, T) ∈ S.graph {a | IsTight a} H.x H.y) : H.val f = T := eq_of_rank 1 fun ε p => by
  have neg {p} (m : p ∈ S.graph {a | IsTight a} H.x H.y) : -p ∈ S.graph {a | IsTight a} H.x H.y := AddSubmonoid.closure_induction
    (forall_mem_image2.2 fun a s b t => AddSubmonoid.subset_closure ⟨a, s, _, IsTight.mul t (.of_mem (neg_mem (one_mem _))), by simp⟩) (by simp)
    (fun a b _ _ h k => neg_add a b ▸ add_mem h k) m
  obtain ⟨δ, z, h⟩ := H.acts.single p
  rw [one_mul, sub_eq_add_neg]
  exact h _ (add_mem (Classical.epsilon_spec (p := fun T => (f, T) ∈ _) ⟨T, m⟩) (neg m)) ((Exact.empty.of_span (finite_singleton 0) (by simp)).mono z.le (by simp))

theorem mem_graph (m : f ∈ S.polys T) : (f, H.val f) ∈ S.graph {a | IsTight a} H.x H.y := Classical.epsilon_spec (p := fun T => (f, T) ∈ _) <|
  AddSubmonoid.closure_induction (forall_mem_image2.2 fun a s b t => ⟨_, AddSubmonoid.subset_closure ⟨a, s.1, b, t.1, rfl⟩⟩) ⟨0, zero_mem _⟩
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, add_mem h k⟩) m

theorem val_term (s : IsTight a) (t : IsTight b) : H.val (twice S.x a * twice S.y b) = H.x a * H.y (raise b) := H.val_eq (AddSubmonoid.subset_closure ⟨a, s, b, t, rfl⟩)

theorem x_one : H.x 1 = 1 := (H.acts.unit (σ := 1) (one_mem _)).mul_left_cancel (by simpa using (H.acts.mul (IsTight.of_mem (one_mem _)) (IsTight.of_mem (one_mem _))).symm)

theorem val_x (s : IsTight a) : H.val (twice S.x a) = H.x a := by simpa only [map_one, mul_one] using H.val_term s (.of_mem (one_mem _))

theorem val_y (s : IsTight a) : H.val (twice S.y a) = H.y (raise a) := by simpa only [map_one, x_one, one_mul] using H.val_term (.of_mem (one_mem _)) s

@[simp] theorem val_zero : H.val 0 = 0 := H.val_eq (zero_mem _)

theorem val_add (m : f ∈ S.polys T) (n : g ∈ S.polys T) : H.val (f + g) = H.val f + H.val g := H.val_eq (add_mem (H.mem_graph m) (H.mem_graph n))

theorem val_both (s : IsTight a) (t : IsTight b) (m : f ∈ S.polys) :
    twice S.x a * f * twice S.y b ∈ S.polys ∧ H.val (twice S.x a * f * twice S.y b) = H.x a * H.val f * H.y (raise b) := by
  refine AddSubmonoid.closure_induction (forall_mem_image2.2 fun u i v j => ?_) (by simp) (fun f g m n h k => ?_) m
  · rw [← mul_assoc, ← map_mul, mul_assoc, ← map_mul, H.val_term (s.mul i.1) (j.1.mul t), H.val_term i.1 j.1, H.acts.mul s i.1]
    exact ⟨term_mem (s.mul i.1) (j.1.mul t), by simp only [map_mul, mul_assoc]⟩
  · simp only [mul_add, add_mul, H.val_add m n, H.val_add h.1 k.1, h.2, k.2, add_mem h.1 k.1, and_self]

theorem val_mul_y (t : IsTight b) (m : f ∈ S.polys) : f * twice S.y b ∈ S.polys ∧ H.val (f * twice S.y b) = H.val f * H.y (raise b) := by
  simpa only [map_one, x_one, one_mul] using H.val_both (.of_mem (one_mem _)) t m

theorem val_sub (m : f ∈ S.polys) (n : g ∈ S.polys) : f - g ∈ S.polys ∧ H.val (f - g) = H.val f - H.val g := by
  have := H.val_mul_y (.of_mem (neg_mem (one_mem _))) n
  simp only [map_neg, map_one, mul_neg, mul_one] at this
  simp only [sub_eq_add_neg, add_mem m this.1, H.val_add m this.1, this.2, and_self]

theorem commute {U} (m : f ∈ S.polys) (c : T.Countable) (l : Lies Tᶜ f) (h : ∀ a, IsTight a → Lies Tᶜ a → Commute (H.x a) U ∧ Commute (H.y (raise a)) U) : Commute (H.val f) U :=
  AddSubmonoid.closure_induction (forall_mem_image2.2 fun a s b t => H.val_term s.1 t.1 ▸ (h a s.1 s.2).1.mul_left (h b t.1 t.2).2) (by simp)
    (fun _ _ m n h k => H.val_add m n ▸ h.add_left k) (polys_off m c l)

theorem commute_y {φ : Φ} (m : f ∈ S.polys) (ap : f ⫫ φ) : Commute (H.val f) (H.y φ) := let ⟨T, c, l, k⟩ := ap.exists_countable
  H.commute m c l fun _ t o => ⟨H.acts.comm t (.symm ⟨T, k, o⟩), (commute_of_lies k (raise.lies_iff.2 o)).symm.map _⟩

theorem commute_x (m : f ∈ S.polys) (s : IsTight a) (ap : f ⫫ a) : Commute (H.val f) (H.x a) := let ⟨T, c, l, k⟩ := ap.exists_countable
  H.commute m c l fun _ t o => ⟨by rw [Commute, SemiconjBy, ← H.acts.mul t s, ← H.acts.mul s t, (commute_of_lies k o).eq], (H.acts.comm s ⟨T, k, raise.lies_iff.2 o⟩).symm⟩

theorem val_mul (m : f ∈ S.polys) (n : g ∈ S.polys) (ap : f ⫫ g) : f * g ∈ S.polys ∧ H.val (f * g) = H.val f * H.val g := by
  obtain ⟨T, c, l, k⟩ := ap.symm.exists_countable
  refine AddSubmonoid.closure_induction (forall_mem_image2.2 fun a s b t => ?_) (by simp) (fun _ _ m n h k => ?_) (polys_off n c l)
  · rw [H.val_term s.1 t.1, ← mul_assoc, ← mul_assoc, (commute_of_lies k ((twice S.x).lies_iff.2 s.2)).eq, (H.commute_x m s.1 ⟨T, k, s.2⟩).eq]; exact H.val_both s.1 t.1 m
  · simp only [mul_add, H.val_add m n, H.val_add h.1 k.1, h.2, k.2, add_mem h.1 k.1, and_self]

theorem modulus (p : 0 < ε) : ∃ δ > 0, ∀ ⦃N : Set S.E⦄, N ⊆ S.polys → C.Exact δ N → Rk (⨆ f ∈ N, (H.val f).range) ⊥ ≤ .ofReal ε := (H.acts.modulus p).imp fun _ h =>
  ⟨h.1, fun N sub e => by
    simpa only [iSup_image] using h.2 ((fun f => (f, H.val f)) '' N) (image_subset_iff.2 fun _ m => H.mem_graph (sub m)) (e.finite.image _) (by rwa [image_image, image_id'])⟩

def at' (J : Site ↪ Site) (f : S.G) : Module.End Φᵐᵒᵖ H.M := H.val (S.embed (move J f))

def row (J : Site ↪ Site) (N : Set S.G) (Y : Submodule Φᵐᵒᵖ H.M) : Submodule Φᵐᵒᵖ H.M := ⨆ f ∈ N, Y.map (H.at' J f)

variable [OpField K] [Consts K S.G] {j : K →ₒ X.F} {F₀ : Set X.F} (core : S.IsCore j F₀) {J : Site ↪ Site} {u v : S.G} {U V : Set S.G}

theorem _root_.FormsAsCovers.Summit.Diagonal.Seeds.hom_move {F G : Type} [OpField F] [OpField G] (φ : F →ₒ G) (J) (a : F) : φ (move J a) = move J (φ a) := map_move _ φ (by simp) a

include core

theorem _root_.FormsAsCovers.Summit.Diagonal.Fibration.Square.IsCore.move {a} (m : a ∈ range j) (J) : IsTight (X.self.embed (move J a)) :=
  let ⟨c, e⟩ := m; hom_move X.self.embed J a ▸ e ▸ (core.tight c).move J

theorem embed_smul (c : Kᵐᵒᵖ) (u : S.G) : S.embed (move J (c • u)) = S.embed (move J u) * twice S.y (X.self.embed (move J (j c.unop))) := by
  rw [smul_eq, core.emb_eq, ← S.embed_y, hom_move S.y, ← map_mul]; exact congrArg _ (map_mul (moveHom J) ..)

include H in
theorem fixed_mem (m : u ∈ span Kᵐᵒᵖ (S.x '' range j)) (J) : S.embed (move J u) ∈ S.polys :=
  Submodule.span_induction (forall_mem_image.2 fun a m => by rw [← hom_move, S.embed_x]; exact x_mem (core.move m J))
    (mem_of_eq_of_mem (map_zero (S.embed.toRingHom.comp (moveHom J))) (zero_mem _))
    (fun a b _ _ h k => mem_of_eq_of_mem (map_add (S.embed.toRingHom.comp (moveHom J)) a b) (add_mem h k))
    (fun c u _ h => embed_smul core c u ▸ (H.val_mul_y (core.move ⟨_, rfl⟩ J) h).1) m

theorem at_add (m : u ∈ span Kᵐᵒᵖ (S.x '' range j)) (n : v ∈ span Kᵐᵒᵖ (S.x '' range j)) : H.at' J (u + v) = H.at' J u + H.at' J v :=
  (congrArg _ (map_add (S.embed.toRingHom.comp (moveHom J)) u v)).trans (H.val_add (H.fixed_mem core m J) (H.fixed_mem core n J))

theorem at_smul (m : u ∈ span Kᵐᵒᵖ (S.x '' range j)) (c : Kᵐᵒᵖ) : H.at' J (c • u) = H.at' J u * H.y (raise (X.self.embed (move J (j c.unop)))) :=
  (congrArg _ (embed_smul core c u)).trans (H.val_mul_y (core.move ⟨_, rfl⟩ J) (H.fixed_mem core m J)).2

theorem Rk_row_le {Y : Submodule Φᵐᵒᵖ H.M} (keep : ∀ φ, Y.map (H.y φ) ≤ Y) (f : U.Finite) (a : U ⊆ span Kᵐᵒᵖ (S.x '' range j)) (b : V ⊆ span Kᵐᵒᵖ (S.x '' range j)) :
    Rk (H.row J U Y) (H.row J V Y) ≤ Rk (span Kᵐᵒᵖ U) (span Kᵐᵒᵖ V) * Rk Y ⊥ := by
  induction U, f using Finite.induction_on generalizing V with
  | empty => simp [row]
  | @insert u U _ _ ih =>
    obtain ⟨m, a⟩ := insert_subset_iff.1 a
    rw [row, iSup_insert, Submodule.span_insert, Rk.sup_left, Rk.sup_left, add_mul]
    refine add_le_add ?_ (by simpa only [row, iSup_insert, Submodule.span_insert] using ih a (insert_subset m b))
    have : Nonempty {a : K // u - op a • u ∈ span Kᵐᵒᵖ V} := ⟨1, by simp⟩
    rw [Rk_span_eq, ENNReal.iInf_mul fun e => (Rk.ne_top _ _ e).elim]
    refine le_iInf fun ⟨c, i⟩ => ?_
    have inside {v} (i : v ∈ span Kᵐᵒᵖ V) : Y.map (H.at' J v) ≤ H.row J V Y := by
      refine Submodule.span_induction (fun v m => le_iSup₂_of_le v m le_rfl) (by simp [at', show move J (0 : S.G) = 0 from map_zero (moveHom J)])
        (fun _ _ m n h k => ?_) (fun c _ m h => ?_) i
      · rw [H.at_add core (span_le.2 b m) (span_le.2 b n)]; exact (Submodule.map_add_le ..).trans (sup_le h k)
      · rw [H.at_smul core (span_le.2 b m), Module.End.mul_eq_comp, Submodule.map_comp]; exact (Submodule.map_mono (keep _)).trans h
    conv_lhs => rw [← add_sub_cancel (op c • u) u]
    grw [H.at_add core (Submodule.smul_mem _ _ m) (span_le.2 b i), Submodule.map_add_le, inside i, Rk.sup_self, Rk.anti_right bot_le, H.at_smul core m,
      Module.End.mul_eq_comp, Submodule.map_comp]
    exact (gauge_smul_le Rk (H.at' J u) _).trans ((Rk_map_hom_le H.y keep _).trans_eq (by rw [OpHom.rank_map, OpHom.rank_map, ← j.rank_map c]; congr 2; exact norm_hom (moveHom J) _))

end Slight.Action

end FormsAsCovers.Summit.Diagonal.Fibration.Square
