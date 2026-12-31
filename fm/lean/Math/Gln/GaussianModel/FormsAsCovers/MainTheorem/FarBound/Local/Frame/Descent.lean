import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.LatticeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Main

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Diagonal Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {P K Ψ V : Type} [Divisors P] {d : ℕ} {X : Model P d} [OpField K] [OpField Ψ] [Consts K Ψ] {D : P → ℝ}

theorem exists_dense {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {L : Set N} (fin : G (span R L) ⊥ ≠ ∞) :
    ∃ t ⊆ L, t.Countable ∧ G (span R L) (span R t) = 0 := by
  have this (n : ℕ) : ∃ t : Finset N, ↑t ⊆ L ∧ G (span R L) (span R t) ≤ (n : ℝ≥0∞)⁻¹ := by
    obtain ⟨_, l, ⟨s, rfl⟩, h⟩ := G.exists_fg_near fin (ε := (n : ℝ≥0∞)⁻¹) (by simp)
    obtain ⟨t, sub, k⟩ := Submodule.subset_span_finite_of_subset_span (span_le.1 l)
    exact ⟨t, sub, (G.anti_right (sup_le (span_le.2 k) bot_le)).trans h.le⟩
  choose t sub h using this
  exact ⟨⋃ n, t n, iUnion_subset sub, countable_iUnion fun _ => Finset.countable_toSet _, nonpos_iff_eq_zero.1 <|
    ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n => (G.anti_right (Submodule.span_mono (subset_iUnion (fun n => (t n : Set N)) n))).trans (h n)⟩

theorem emb_mem_sections_zero (a) : emb X.self.C X.self.Fn a ∈ secs X 0 := by
  obtain ⟨a, rfl⟩ := mk₂_surjective a
  rw [emb_mk₂, mk_mem_secs_iff_tendsto (Divisors.unit_mem (zero_mem _)), Model.tendsto_systems]
  exact fun ε p => .of_forall fun i => by simpa using (X.isSystem_one p).const (a i)

structure Descent (S : Pairing X) (B : Degrees K Ψ) where
  j : Ψ →ₒ S.Φ
  saturated : Saturated (⊥ : Submodule S.Φᵐᵒᵖ S.U)
  sites : S.U → Set Site
  countable (ξ) : (sites ξ).Countable
  copy {g : 𝔖} {ξ η : S.U} {f f' : S.E} {φ : S.Φ} :
    (∀ t ∈ sites ξ, g t = t) → (∀ t ∈ sites η, g t = t) → g • ev (ev f) = ev (ev f') → op φ • η = f • ξ → op (g • φ) • η = f' • ξ
  y_smul {J : Site ↪ Site} {ξ : S.U} (s : X.self.Fn) : (∀ t, even (even (J t)) ∉ sites ξ) → S.y (moveHom J s) • ξ = op (ev (ev (moveHom J (S.ι s)))) • ξ
  const (a : K) {ξ : S.U} : ξ ∈ S.seed → op (j (emb K Ψ a)) • ξ ∈ S.seed
  consts (a : K) : j (emb K Ψ a) ∈ S.consts
  agree (a : X.self.C) : S.x (emb _ _ a) = S.y (emb _ _ a)
  finite {D : P → ℝ} : IsConvex D → Rk (S.gen D) ⊥ ≠ ∞
  bases {D : P → ℝ} {ε : ℝ} : IsConvex D → 0 < ε → ∃ c, ∀ t ⊆ (AddSubgroup.closure (S.lat D) : Set S.U), t.Countable → ∃ (n : ℕ) (u : Fin n → S.U) (e : Fin n → K),
    .ofReal (∑ i, ‖e i‖) ≤ Rk (span S.Φᵐᵒᵖ t) ⊥ + .ofReal ε ∧ ∀ ξ ∈ t, ∃ x : Fin n → Ψ, (∀ i, x i ∈ B.sec c) ∧ ξ = ∑ i, op (j (emb K Ψ (e i) * x i)) • u i

namespace Descent

variable {S : Pairing X} {B : Degrees K Ψ} (δ : Descent S B)

def U (_ : Descent S B) : Type := S.U

instance : AddCommGroup δ.U := S.group
instance : Module Ψᵐᵒᵖ δ.U := .compHom S.U δ.j.toRingHom.op
instance : Module X.self.Fn δ.U := .compHom S.U S.x.toRingHom
instance : SMulCommClass X.self.Fn Ψᵐᵒᵖ δ.U := ⟨fun s a (ξ : S.U) => smul_comm (S.x s) (op (δ.j a.unop)) ξ⟩

def val : δ.U ≃+ S.U := .refl _

@[simp] theorem val_op (a : Ψ) (ξ : δ.U) : δ.val (op a • ξ) = op (δ.j a) • δ.val ξ := rfl

@[simp] theorem val_smul (s : X.self.Fn) (ξ : δ.U) : δ.val (s • ξ) = S.x s • δ.val ξ := rfl

def lat (D : P → ℝ) : AddSubgroup δ.U := AddSubgroup.closure (S.lat D)

theorem map_lat {E} (f : S.U →+ S.U) (h : ∀ s ∈ secs X D, ∀ ξ ∈ S.seed, f (S.x s • ξ) ∈ S.lat E) {ξ} (m : ξ ∈ δ.lat D) : f ξ ∈ AddSubgroup.closure (S.lat E) :=
  (AddSubgroup.closure_le ((AddSubgroup.closure (S.lat E)).comap f)).2 (image2_subset_iff.2 fun s m ξ k => AddSubgroup.subset_closure (h s m ξ k)) m

theorem Rk_le (t : Set δ.U) : Rk (span S.Φᵐᵒᵖ (M := S.U) t) ⊥ ≤ Rk (span Ψᵐᵒᵖ t) ⊥ :=
  (Rk_image_le (Y := ⊥) (Y' := ⊥) δ.j.toRingHom δ.val.toAddMonoidHom δ.val_op t fun _ => id).trans' (Rk.mono_left (Submodule.span_mono fun ξ m => ⟨ξ, m, rfl⟩))

theorem Rk_span_le {n} (u : Fin n → δ.U) (e : Fin n → K) : Rk (⨆ i, Ψᵐᵒᵖ ∙ op (emb K Ψ (e i)) • u i) ⊥ ≤ .ofReal (∑ i, ‖e i‖) := by
  grw [Rk.iSup_le_sum, ENNReal.ofReal_sum_of_nonneg (by simp)]
  exact Finset.sum_le_sum fun i _ => (emb K Ψ).rank_map _ ▸ Rk_smul_le ..

theorem exists_fg (c : IsConvex D) {ε : ℝ} (p : 0 < ε) {t : Set δ.U} (sub : t ⊆ δ.lat D) (k : t.Countable) :
    ∃ Y ≥ span Ψᵐᵒᵖ t, Y.FG ∧ Rk Y ⊥ ≤ Rk (S.gen D) ⊥ + .ofReal ε := by
  obtain ⟨_, h⟩ := δ.bases c p
  obtain ⟨n, u, e, l, h⟩ := h t sub k
  refine ⟨_, span_le.2 fun ξ m => ?_, Submodule.fg_iSup _ fun _ => Submodule.fg_span_singleton _, (δ.Rk_span_le u e).trans (l.trans (add_le_add_left (Rk.mono_left ?_) _))⟩
  · obtain ⟨x, -, rfl⟩ := h ξ m
    exact Submodule.sum_mem_iSup fun i => Submodule.mem_span_singleton.2 ⟨op (x i), (mul_smul ..).symm⟩
  · exact span_le.2 (Subset.trans sub ((AddSubgroup.closure_le (S.gen D).toAddSubgroup).2 (subset_span.trans (Rk.le_closure _))))

theorem Rk_lat (c : IsConvex D) : Rk (span Ψᵐᵒᵖ (δ.lat D : Set δ.U)) ⊥ = Rk (S.gen D) ⊥ := by
  refine le_antisymm ?_ ((Rk.closure_left ..).trans_le ((Rk.mono_left (Submodule.span_mono AddSubgroup.subset_closure)).trans (δ.Rk_le _)))
  rw [Submodule.span_eq_iSup_of_singleton_spans]
  refine gauge_biSup_le Rk fun t sub f => ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_
  obtain ⟨Y, l, -, h⟩ := δ.exists_fg c (ε := ε) p sub f.countable
  grw [← Submodule.span_eq_iSup_of_singleton_spans, Rk.mono_left l, h, ENNReal.ofReal_coe_nnreal]

theorem saturated_bot : Saturated (⊥ : Submodule Ψᵐᵒᵖ δ.U) := fun Y e _ m =>
  δ.saturated (nonpos_iff_eq_zero.1 ((δ.Rk_le Y).trans (by rw [Submodule.span_eq, e]))) (subset_span m)

def lattices {deg : V → P → ℝ} (c : ∀ v, IsConvex (deg v + D)) : Lattices X.self.C δ.U B fun v w => secs X (deg w - deg v) where
  const_mem v a := sub_self (deg v) ▸ emb_mem_sections_zero a
  copy_mem g _ _ _ := smul_mem_sections₃ g
  saturated := δ.saturated_bot
  sites := δ.sites
  countable := δ.countable
  copy {g ξ η s s' x} a b e h := (congrArg (op · • δ.val η) (map_smul δ.j g x)).trans (δ.copy (f := S.x s) (f' := S.x s') a b (by simpa [map_smul] using congr(S.x $e)) h)
  lat v := δ.lat (deg v + D)
  const a _ _ := δ.map_lat (DistribSMul.toAddMonoidHom S.U (op (δ.j (emb K Ψ a)))) fun s m _ k => ⟨s, m, _, δ.const a k, smul_comm ..⟩
  smul {v w s} _ i := δ.map_lat (DistribSMul.toAddMonoidHom S.U (S.x s)) fun t m ξ k => ⟨_, sections_mono₂ (le_of_eq (by abel)) (mul_mem_sections₂ i m), ξ, k, by simp [mul_smul]⟩
  isSharp v ε p := by
    obtain ⟨r, -, z, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
    refine (δ.bases (c v) (ENNReal.ofReal_pos.1 z)).imp fun _ h t sub f => ?_
    obtain ⟨n, u, e, l, h⟩ := h t sub f.countable
    exact ⟨n, u, e, l.trans (add_le_add (δ.Rk_le t) lt.le), h⟩
  fg v := by
    obtain ⟨t, sub, k, null⟩ := exists_dense Rk ((δ.Rk_lat (c v)).trans_ne (δ.finite (c v)))
    obtain ⟨Y, l, fg, -⟩ := δ.exists_fg (c v) one_pos sub k
    replace l := δ.saturated_bot.sup_of_field fg ((Rk.closure_left ..).trans (Rk.zero_trans null (Rk.eq_zero (le_sup_of_le_left l))))
    obtain ⟨n, f, rfl⟩ := (Submodule.fg_iff_exists_fin_linearMap ..).1 fg
    have : IsLat Ψ Ψᵐᵒᵖ := {}
    exact Submodule.map_comap_eq_self (l.trans (sup_bot_eq _).le) ▸ (saturated_iff_fg.1 ((Rk.closed_closure _).comap f)).map f

theorem rank_lattices {deg : V → P → ℝ} (c : ∀ v, IsConvex (deg v + D)) (v) : (δ.lattices c).rank v = Rk.real (S.gen (deg v + D)) ⊥ :=
  congrArg ENNReal.toReal ((Rk.closure_left ..).trans (δ.Rk_lat (c v)))

theorem smul_scalar {y : X.self.Fn} {x} (fix : ∀ γ : 𝔖, γ • y = y) (e : S.x y = S.y y) (k : S.ι y = δ.j x) (J) (ξ : δ.U) : ∃ a : Ψ, moveHom J y • ξ = op a • ξ := by
  obtain ⟨J', off⟩ := exists_avoid ((δ.countable (δ.val ξ)).preimage (even.trans even).injective)
  have h := δ.y_smul (J := J') (ξ := δ.val ξ) y fun t => off ⟨t, rfl⟩
  refine ⟨ev (ev (moveHom J' x)), δ.val.injective ?_⟩
  rw [show ∀ J, moveHom J y = y from fun _ => fix _] at h ⊢
  simp only [val_op, val_smul, map_ev, moveHom_apply] at h ⊢
  rwa [map_move _ _ (map_smul δ.j), e, ← k]

theorem smul_basis [Fintype V] {deg : V → P → ℝ} {c : ∀ v, IsConvex (deg v + D)} (b : (δ.lattices c).Basis) {y x} (e : S.x y = S.y y) (k : S.ι y = δ.j x) (p) :
    moveHom b.J y • b.β p = op (ev (ev (moveHom b.J x))) • b.β p := δ.val.injective <| by
  have h := δ.y_smul (ξ := δ.val (b.β p)) y (b.avoid p)
  simp only [val_op, val_smul, map_ev, moveHom_apply] at h ⊢
  rwa [map_move _ _ (map_smul S.x), map_move _ _ (map_smul δ.j), e, ← k, ← map_move _ _ (map_smul S.y)]

end Descent

variable {P₀ : Type} [Divisors P₀] {d₀ : ℕ} {X₀ : Model P₀ d₀}

structure Link (X₀ : Model P₀ d₀) (X : Model P d) where
  fst : P → P₀
  j : X₀.k →ₒ X.k
  old : X₀.F →ₒ X.F
  const (a : X₀.k) : old (emb _ _ a) = emb _ _ (j a)
  onto : Function.Surjective j
  convex {D : P₀ → ℝ} : IsConvex D → IsConvex (D ∘ fst)
  systems {D : P₀ → ℝ} : IsConvex D → Tendsto (old '' ·) (X₀.systems D) (X.systems (D ∘ fst))

namespace Link

variable (X) in
abbrev refl : Link X X := ⟨id, .id _, .id _, fun _ => rfl, fun a => ⟨a, rfl⟩, id, fun _ => tendsto_id.congr fun N => (image_id N).symm⟩

variable (ℓ : Link X₀ X)

abbrev fn : X₀.self.Fn →ₒ X.self.Fn := twice ℓ.old

theorem fn_emb : ∀ a, ℓ.fn (emb X₀.self.C _ a) = emb X.self.C _ (twice ℓ.j a) := mk₂_surjective.forall.2 fun _ => by simp only [emb_mk₂, twice_mk, ℓ.const]

theorem bijective : Function.Bijective (twice ℓ.j) :=
  ⟨OpHom.injective _, mk₂_surjective.forall.2 (ℓ.onto.comp_left.forall.2 fun a => ⟨mk₂ a, twice_mk ..⟩)⟩

theorem mem {D s} (m : s ∈ secs X₀ D) : ℓ.fn s ∈ secs X (D ∘ ℓ.fst) := by
  obtain e | ⟨E, c, l, h⟩ := m
  · simp [(map_eq_zero_iff _ (termwise X₀).injective).1 e]
  obtain ⟨z, rfl⟩ := mk₂_surjective s
  rw [twice_mk]
  exact sections_mono₂ (fun _ => l _) ((mk_mem_secs_iff_tendsto (ℓ.convex c)).2 (((ℓ.systems c).comp ((mk_mem_secs_iff_tendsto c).1 (.inr ⟨E, c, le_rfl, h⟩))).congr fun _ => image_singleton))

theorem span_le {Ω : Type} [OpField Ω] [Consts X₀.k Ω] (φ : Ω →ₒ X.F) (h : ∀ a, φ (emb _ _ a) = emb _ _ (ℓ.j a)) {N z} (m : z ∈ span X.kᵐᵒᵖ (φ '' N)) :
    ∃ x ∈ span X₀.kᵐᵒᵖ N, φ x = z :=
  Submodule.span_induction (forall_mem_image.2 fun x m => ⟨x, subset_span m, rfl⟩) ⟨0, by simp⟩ (fun _ _ _ _ ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, add_mem a b, by simp [e, f]⟩)
    (fun c _ _ ⟨_, m, e⟩ => let ⟨a, f⟩ := ℓ.onto c.unop; ⟨_, Submodule.smul_mem _ (op a) m, by simp [h, e, f]⟩) m

abbrev under (S : Pairing X) : Pairing X₀ := { S with x := S.x.comp ℓ.fn, y := S.y.comp ℓ.fn, ι := S.ι.comp ℓ.fn, wide D := S.wide (D ∘ ℓ.fst) }

theorem gen_le (S : Pairing X) (D) : (ℓ.under S).gen D ≤ S.gen (D ∘ ℓ.fst) :=
  Rk.closure_mono (Submodule.span_mono (image2_subset_iff.2 fun _ m ξ k => ⟨_, ℓ.mem m, ξ, k, rfl⟩))

structure Lowering (S : Pairing X) (B : Degrees K Ψ) extends Descent (ℓ.under S) B where
  y_all {J : Site ↪ Site} {ξ : S.U} (s : X.self.Fn) : (∀ t, even (even (J t)) ∉ sites ξ) → S.y (moveHom J s) • ξ = op (ev (ev (moveHom J (S.ι s)))) • ξ

end Link

end FormsAsCovers.Summit.Far
