import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.ApproximateLatticeBasis

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {K Ψ C F U V ι : Type} [OpField K] [OpField Ψ] [OpField C] [OpField F] [Consts K Ψ] [Consts C F] [AddCommGroup U] [Module Ψᵐᵒᵖ U] [Module F U]
  [SMulCommClass F Ψᵐᵒᵖ U] {B : Degrees K Ψ} {sec : V → V → AddSubgroup F} {u v w : V} {s t : F}

theorem exists_regrouping (J : Site ↪ Site) : ∃ g : 𝔖, ∀ t, g (J (even t)) = even t := by
  classical
  obtain ⟨e⟩ := Function.Embedding.antisymm (β := ↥(range (even.trans J))ᶜ)
    ((odd.trans J).codRestrict _ fun t ⟨s, e⟩ => disjoint_left.1 disjoint_halves ⟨s, J.injective e⟩ ⟨t, rfl⟩) (.subtype _)
  exact ⟨(((Equiv.ofInjective _ (even.trans J).injective).sumCongr e).trans (Equiv.Set.sumCompl _)).symm.trans TestsBoundedBy.halves,
    fun t => congrArg TestsBoundedBy.halves ((Equiv.symm_apply_eq _).2 rfl)⟩

variable (Ψ U) in
abbrev left : F →+* Module.End Ψᵐᵒᵖ U := Module.toModuleEnd _ _

def Degrees.Frame.graph [Fintype V] (A : B.Frame sec) (u v w : V) (a y : F) : Submodule Ψᵐᵒᵖ (Ψ × Ψ) :=
  span _ {p | ∃ α ∈ sec u v, ∃ β ∈ sec u w, y ∣ a * α - β ∧ (A.act u v α, A.act u w β) = p}

variable (C U B sec) in
structure Lattices where
  const_mem (v a) : emb C F a ∈ sec v v
  copy_mem (g : 𝔖) {v w s} : s ∈ sec v w → g • s ∈ sec v w
  saturated : Saturated (⊥ : Submodule Ψᵐᵒᵖ U)
  sites : U → Set Site
  countable (ξ) : (sites ξ).Countable
  copy {g : 𝔖} {ξ η : U} {s s' : F} {x : Ψ} : (∀ t ∈ sites ξ, g t = t) → (∀ t ∈ sites η, g t = t) → g • ev (ev s) = ev (ev s') → op x • η = s • ξ → op (g • x) • η = s' • ξ
  lat : V → AddSubgroup U
  const (a : K) {v : V} {ξ : U} : ξ ∈ lat v → op (emb K Ψ a) • ξ ∈ lat v
  smul {v w : V} {s : F} {ξ : U} : s ∈ sec v w → ξ ∈ lat v → s • ξ ∈ lat w
  isSharp (v : V) : B.IsSharp (lat v : Set U)
  fg (v : V) : (Rk.closure (span Ψᵐᵒᵖ (lat v : Set U))).FG

namespace Lattices

variable (Λ : Lattices C U B sec)

abbrev gen (v : V) : Submodule Ψᵐᵒᵖ U := Rk.closure (span Ψᵐᵒᵖ (Λ.lat v))

abbrev rank (v : V) : ℝ := Rk.real (Λ.gen v) ⊥

abbrev row (e : C) (v : V) : Submodule Ψᵐᵒᵖ U := (Λ.gen v).map (left Ψ U (emb C F e))

theorem smul_gen (m : s ∈ sec v w) {ξ} (k : ξ ∈ Λ.gen v) : s • ξ ∈ Λ.gen w :=
  closure_le_comap (f := left Ψ U s) (Rk.eq_zero ((Submodule.map_span_le ..).2 fun _ i => subset_span (Λ.smul m i))) k

theorem Rk_row (e v) : Rk (Λ.row e v) ⊥ = .ofReal (Λ.rank v * ‖e‖) := by
  rw [← IsFull.rank_const (φ := left Ψ U (F := F)) (fun a _ _ => Λ.smul_gen (Λ.const_mem v a)) (Rk_ne_top (Λ.fg v) _)]
  exact (ENNReal.ofReal_toReal (Rk_ne_top ((Λ.fg v).map _) _)).symm

omit [SMulCommClass F Ψᵐᵒᵖ U] in
include Λ in
theorem move_mem (J) (m : s ∈ sec v w) : moveHom J s ∈ sec v w := Λ.copy_mem _ m

variable [Fintype V]

structure Basis where
  n : ℕ
  e : C
  J : Site ↪ Site
  g : 𝔖
  β : V × Fin n → U
  π : (V × Fin n → U) →ₗ[Ψᵐᵒᵖ] Ψ
  idem : e * e = e
  rank : n * ‖e‖ = (∑ v, Λ.rank v)⁻¹
  sum : ∑ p : V × Fin n, Rk (Λ.row e p.1) ⊥ = 1
  off : Lies (range J)ᶜ e
  regroup (t : Site) : g (even (even (J t))) = even t
  avoid (p) (t : Site) : even (even (J t)) ∉ Λ.sites (β p)
  one : π β = 1
  span : Ψᵐᵒᵖ ∙ β = .pi univ (Λ.row e ·.1)
  near : ∀ ε > 0, ∃ a, ‖1 - a‖ ≤ ε ∧ ∀ p, op (emb K Ψ a) • β p ∈ Λ.lat p.1

theorem nonempty_basis [Serves K Ψ] (pos : 0 < ∑ v, Λ.rank v) : Nonempty Λ.Basis := by
  obtain ⟨n, l⟩ := exists_nat_gt (∑ v, Λ.rank v)⁻¹
  have p := (inv_pos.2 pos).trans l
  obtain ⟨e, idem, r⟩ := Laurent.exists_idempotent C (by positivity) ((div_le_one p).2 l.le)
  have sum : ∑ p : V × Fin n, Rk (Λ.row e p.1) ⊥ = 1 := by
    simp only [Rk_row]
    rw [← ENNReal.ofReal_sum_of_nonneg (by exact fun _ _ => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg e)), ENNReal.ofReal_eq_one, Fintype.sum_prod_type_right]
    simp only [← Finset.sum_mul, r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  obtain ⟨β, π, one, span, near⟩ := exists_basis (K := K) Λ.saturated (fun p : V × Fin n => Λ.row e p.1) (fun _ => (Λ.fg _).map _) sum
    (fun p => (Λ.lat p.1).map (left Ψ U (emb C F e)).toAddMonoidHom)
    (fun _ a _ ⟨ξ, m, e⟩ => ⟨_, Λ.const a m, (smul_comm (_ : F) _ ξ).trans (congrArg _ e)⟩) (fun _ _ ⟨ξ, m, e⟩ => ⟨ξ, Rk.le_closure _ (subset_span m), e⟩)
    fun _ => by rw [AddSubgroup.coe_map, LinearMap.toAddMonoidHom_coe, ← Submodule.map_span]; exact nonpos_iff_eq_zero.1 ((Rk.map_le ..).trans (Rk.closure_self _).le)
  obtain ⟨T, c, on⟩ := exists_lies e
  obtain ⟨J, off⟩ := exists_avoid (c.union ((countable_iUnion fun p => Λ.countable (β p)).preimage (even.trans even).injective))
  obtain ⟨g, k⟩ := exists_regrouping (J.trans (even.trans even))
  refine ⟨n, e, even.trans J, g, β, π, idem, by rw [r]; field_simp, sum, on.mono fun _ m ⟨t, e⟩ => off ⟨_, e⟩ (.inl m), k,
    fun p t m => off ⟨even t, rfl⟩ (.inr (mem_iUnion_of_mem p m)), one, span, fun ε p => (near ε p).imp fun a h => ⟨h.1, fun p => ?_⟩⟩
  exact let ⟨ξ, m, k⟩ := h.2 p; k ▸ Λ.smul (Λ.const_mem _ e) m

open Classical in
variable (Ψ) in
def entry (v w : V) (s : F) : Module.End Ψᵐᵒᵖ (V × ι → U) := .pi fun p => left Ψ U (if p.1 = w then s else 0) ∘ₗ .proj (v, p.2)

omit [Fintype V] in
theorem entry_apply [DecidableEq V] (ξ : V × ι → U) (p) : entry Ψ v w s ξ p = (if p.1 = w then s else 0) • ξ (v, p.2) := by
  by_cases h : p.1 = w <;> simp [entry, h]

omit [Fintype V] in
theorem entry_entry (ξ : V × ι → U) : entry Ψ v w t (entry Ψ u v s ξ) = entry Ψ u w (t * s) ξ := by classical ext; simp [entry_apply, mul_smul]

namespace Basis

variable {Λ} (b : Λ.Basis) {x : Ψ}

def vec : Ψ →+ V × Fin b.n → U := .mk' (fun x => op (b.g⁻¹ • x) • b.β) (by simp [add_smul])

theorem vec_apply (x) : b.vec x = op (b.g⁻¹ • x) • b.β := rfl

theorem vec_one : b.vec 1 = b.β := by simp [vec_apply]

theorem vec_mul (x y) : b.vec (x * y) = op (b.g⁻¹ • y) • b.vec x := by simp only [vec_apply, smul_mul', MulOpposite.op_mul, mul_smul]

theorem coord_vec (x) : b.g • b.π (b.vec x) = x := by rw [vec_apply, map_smul, b.one, op_smul_eq_mul, one_mul, smul_inv_smul]

theorem vec_injective : Function.Injective b.vec := Function.LeftInverse.injective (g := (b.g • b.π ·)) b.coord_vec

theorem vec_mem (x p) : b.vec x p ∈ Λ.row b.e p.1 := b.span.le (Submodule.mem_span_singleton.2 ⟨_, rfl⟩) p trivial

theorem exists_vec {ξ : V × Fin b.n → U} (m : ∀ p, ξ p ∈ Λ.row b.e p.1) : ∃ x, b.vec x = ξ :=
  let ⟨x, e⟩ := Submodule.mem_span_singleton.1 (b.span.ge fun p _ => m p); ⟨b.g • x.unop, by rwa [vec_apply, inv_smul_smul]⟩

theorem Rk_vec (x) : Rk (Ψᵐᵒᵖ ∙ b.vec x) ⊥ = .ofReal ‖x‖ := by
  refine le_antisymm (rank_smul b.g⁻¹ x ▸ Rk_smul_le ..) ?_
  grw [← Rk.map_le b.π, Submodule.map_span, image_singleton, Submodule.map_bot]
  exact ((Rk_img _).trans (by rw [rkOf_field, ← rank_smul b.g, coord_vec])).ge

def act (v w : V) : F →+ Ψ := .mk' (fun s => b.g • (b.π (entry Ψ w w (1 : F) b.β) * b.π (entry Ψ v w (moveHom b.J s) b.β))) fun s t => by
  classical
  rw [← smul_add, ← mul_add, ← map_add b.π]; congr 3; ext p
  simp only [entry_apply, Pi.add_apply, ← add_smul, map_add, ite_add_zero]

theorem act_apply (v w s x) : b.act v w s * x = b.g • (b.π (entry Ψ w w (1 : F) b.β) * b.π (entry Ψ v w (moveHom b.J s) (b.vec x))) := by
  rw [vec_apply, map_smul, map_smul, op_smul_eq_mul, ← mul_assoc, smul_mul', smul_inv_smul]; rfl

theorem act_eq {y} (e : b.vec y = entry Ψ v w (moveHom b.J s) (b.vec x)) : b.act v w s * x = y := by
  rw [act_apply, ← e, eq_inv_smul_iff.2 (b.coord_vec y), ← op_smul_eq_mul, ← LinearMap.map_smul, ← LinearMap.map_smul, ← vec_apply, e, entry_entry, one_mul, ← e, coord_vec]

theorem vec_act_of (m : ∀ ξ ∈ Λ.gen v, moveHom b.J s • ξ ∈ Λ.gen w) (x) : b.vec (b.act v w s * x) = entry Ψ v w (moveHom b.J s) (b.vec x) := by
  classical
  obtain ⟨y, e⟩ := b.exists_vec (ξ := entry Ψ v w (moveHom b.J s) (b.vec x)) fun p => by
    obtain ⟨ξ, k, e⟩ := b.vec_mem x (v, p.2)
    rw [entry_apply, ← e]
    split_ifs with h
    · refine ⟨_, h ▸ m _ k, ?_⟩
      simpa [mul_smul] using congr($((((emb C F).lies_iff.2 b.off).apart (lies_move b.J (Nominal.lies s)) (by simp [disjoint_compl_left])).commute.eq) • ξ)
    · simp
  rw [b.act_eq e, e]

theorem vec_act (m : s ∈ sec v w) (x) : b.vec (b.act v w s * x) = entry Ψ v w (moveHom b.J s) (b.vec x) := b.vec_act_of (fun _ => Λ.smul_gen (Λ.move_mem b.J m)) x

omit [Fintype V] [SMulCommClass F Ψᵐᵒᵖ U] in
variable (Λ) in
include Λ in
theorem _root_.FormsAsCovers.Summit.Far.Lattices.one_mem (v) : 1 ∈ sec v v := by simpa using Λ.const_mem v 1

theorem vec_row (v x) : b.vec (b.act v v 1 * x) = entry Ψ v v (1 : F) (b.vec x) := by rw [b.vec_act (Λ.one_mem v), map_one]

theorem act_mul (w t) (m : s ∈ sec u v) : b.act v w t * b.act u v s = b.act u w (t * s) := by
  rw [← mul_one (b.act u v s), ← mul_one (b.act u w _), act_apply, b.vec_act m, entry_entry, act_apply, map_mul]

def S : Set Site := b.g '' ⋃ p, Λ.sites (b.β p)

theorem countable : b.S.Countable := (countable_iUnion fun _ => Λ.countable _).image _

theorem smul_ev {R : Type} [OpField R] (s : R) : b.g⁻¹ • ev s = ev (ev (moveHom b.J s)) := by
  simp only [ev, moveHom_apply, move_move', inv_smul_eq_iff]; exact (smul_move b.regroup s).symm

theorem act_copy {h : 𝔖} (fix : ∀ t ∈ b.S, h t = t) (m : s ∈ sec v w) (e : h • ev s = ev t) : b.act v w t = h • b.act v w s := by
  classical
  have keep (p) : ∀ t ∈ Λ.sites (b.β p), (b.g⁻¹ * h * b.g) t = t := fun t m => by simp [fix _ ⟨t, mem_iUnion_of_mem p m, rfl⟩]
  refine (mul_one _).symm.trans (b.act_eq (funext fun p => ?_))
  have := congrFun (b.vec_act m 1) p
  rw [vec_one, entry_apply] at this ⊢
  convert Λ.copy (keep _) (keep p) ?_ this using 1
  · simp only [mul_one, mul_smul, smul_inv_smul]; rfl
  split_ifs
  · simp only [← smul_ev, mul_smul, smul_inv_smul, e]
  · simp

theorem lies {T} (m : s ∈ sec v w) (l : Lies T s) : Lies (b.S ∪ even '' T) (b.act v w s) :=
  let ⟨Q, sub, c, k⟩ := lies_move even l
  ⟨b.S ∪ Q, union_subset_union_right _ sub, b.countable.union c, fun g f => (b.act_copy (fun t i => f t (.inl i)) m (k g fun t i => f t (.inr i))).symm⟩

theorem subset : b.S ⊆ range odd := image_subset_iff.2 <| iUnion_subset fun p t m =>
  (Degrees.even_or_odd _).resolve_left fun ⟨s, e⟩ => b.avoid p s (b.g.injective ((b.regroup s).trans e) ▸ m)

theorem act_smul (g : 𝔖) (m : s ∈ sec v w) : b.act v w (g • s) = onEven g • b.act v w s :=
  b.act_copy (fun t i => by obtain ⟨t, rfl⟩ := b.subset i; simp) m (move_smul even (by simp) s).symm

def letters : Subring Ψ := .closure {x | ∃ v w, ∃ s ∈ sec v w, b.act v w s = x}

theorem letters_mem (m : x ∈ b.letters) {y} (h : ∀ p, b.vec y p ∈ Λ.lat p.1) : ∀ p, b.vec (x * y) p ∈ Λ.lat p.1 := by
  classical
  induction m using Subring.closure_induction generalizing y with
  | mem x m =>
    obtain ⟨v, w, s, m, rfl⟩ := m
    intro p; rw [b.vec_act m, entry_apply]
    split_ifs with e
    exacts [e ▸ Λ.smul (Λ.move_mem _ m) (h (v, _)), by simp]
  | zero => simp
  | one => rwa [one_mul]
  | add _ _ _ _ i j => rw [add_mul, map_add]; exact fun p => add_mem (i h p) (j h p)
  | neg _ _ i => rw [neg_mul, map_neg]; exact fun p => neg_mem (i h p)
  | mul _ _ _ _ i j => rw [mul_assoc]; exact i (j h)

theorem isRing : B.IsRing b.S b.letters where
  countable := b.countable
  subset := b.subset
  lies := (Subring.closure_le (t := lying Ψ _)).2 fun _ ⟨_, _, s, m, e⟩ => by simpa [e] using b.lies m (Nominal.lies s)
  copy g := (Subring.closure_le (t := b.letters.comap (MulSemiringAction.toRingHom 𝔖 Ψ (onEven g)))).2 fun _ ⟨v, w, _, m, e⟩ =>
    Subring.subset_closure ⟨v, w, _, Λ.copy_mem g m, e ▸ b.act_smul g m⟩
  tame := by
    have sum : ∑ p : V × Fin b.n, Rk (Submodule.span Ψᵐᵒᵖ ((Λ.lat p.1 : Set U) ∩ Λ.row b.e p.1)) ⊥ ≤ 1 := by
      rw [← b.sum]; gcongr; exact span_le.2 inter_subset_right
    refine (Degrees.isTame_of_sharp (fun p : V × Fin b.n => (Λ.isSharp p.1).mono inter_subset_left) sum b.π).of_copy b.g fun x m ε p => ?_
    obtain ⟨a, l, k⟩ := b.near ε p
    refine ⟨a, l, b.vec (x * b.g • emb K Ψ a), fun p _ => ⟨b.letters_mem m (by rwa [vec_apply, inv_smul_smul]) p, b.vec_mem ..⟩, ?_⟩
    rw [eq_inv_smul_iff.2 (b.coord_vec _), smul_mul', inv_smul_smul]

variable (B) in
theorem _root_.FormsAsCovers.Summit.Far.Degrees.isRing_consts : B.IsRing ∅ (ev.comp (emb K Ψ).toRingHom).range where
  countable := countable_empty
  subset := empty_subset _
  lies := fun _ ⟨_, e⟩ => e ▸ (lies_ev _).mono subset_union_right
  copy g := fun _ ⟨a, e⟩ => ⟨g • a, e ▸ (congrArg ev (map_smul (emb K Ψ) g a)).trans (move_smul even (by simp) _)⟩
  tame _ p := ⟨0, fun _ _ _ _ _ G _ _ => (G.mono_left (times_mono (range_subset_iff.2 fun a => by simpa using B.const 0 (ev a)) le_rfl)).trans (le_mul_of_one_le_left' p.le)⟩

def frame [Serves K Ψ] : B.Frame sec where
  S := b.S
  ring := b.letters ⊔ (ev.comp (emb K Ψ).toRingHom).range
  isRing := union_empty b.S ▸ b.isRing.sup B.isRing_consts (disjoint_empty _)
  const a := le_sup_right (a := b.letters) ⟨a, rfl⟩
  act := b.act
  mem m := le_sup_left (a := b.letters) (Subring.subset_closure ⟨_, _, _, m, rfl⟩)
  mul := b.act_mul
  orth {v v'} u w s t n := by
    classical
    have : b.act u v' s = b.act v' v' 1 * 1 * b.g • b.π (entry Ψ u v' (moveHom b.J s) b.β) := by
      rw [← b.coord_vec (b.act v' v' 1 * 1), vec_row, vec_one, ← smul_mul']; rfl
    rw [this, mul_assoc]
    exact b.act_eq (by ext; simp [vec_row, entry_apply, n])
  sum_one := b.vec_injective <| by classical rw [← mul_one (∑ _, _), Finset.sum_mul, map_sum]; simp only [vec_row]; ext; simp [entry_apply]
  copy g _ _ _ := b.act_smul g

theorem norm_one (v) : ‖b.act v v 1‖ = Λ.rank v / ∑ w, Λ.rank w := by
  classical
  have span : Ψᵐᵒᵖ ∙ b.vec (b.act v v 1) = .pi univ fun p => if p.1 = v then Λ.row b.e v else ⊥ := by
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem ..).2 fun p _ => ?_) fun ξ m => ?_
    · rw [← mul_one (b.act v v 1), vec_row, entry_apply]
      by_cases e : p.1 = v
      exacts [by simpa only [e, ite_true, one_smul] using! b.vec_mem 1 (v, p.2), by simp [e]]
    obtain ⟨x, rfl⟩ := b.exists_vec fun p => (show (if p.1 = v then Λ.row b.e v else ⊥) ≤ _ by split_ifs with e <;> simp [e]) (m p trivial)
    refine Submodule.mem_span_singleton.2 ⟨_, (b.vec_mul _ x).symm.trans ((b.vec_row ..).trans (funext fun p => ?_))⟩
    obtain rfl | e := eq_or_ne p.1 v
    exacts [by simp [entry_apply], .symm (by simpa [entry_apply, e] using m p trivial)]
  have := b.Rk_vec (b.act v v 1)
  rw [span, ← Submodule.pi_univ_bot, Rk.pi, Fintype.sum_prod_type, Fintype.sum_eq_single v (by simp +contextual)] at this
  replace := congr(ENNReal.toReal $this)
  simp only [ite_true, Rk_row, Finset.sum_const, ENNReal.toReal_nsmul] at this
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (by exact mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))] at this
  rw [← this, div_eq_mul_inv, ← b.rank]; simp [mul_left_comm]

theorem act_base {y : F} (h : ∀ p, moveHom b.J y • b.β p = op (ev (ev (moveHom b.J x))) • b.β p) :
    b.act v w (s * y) = b.act v w s * ev x ∧ (s ∈ sec v w → b.act v w (y * s) = ev x * b.act v w s) := by
  classical
  have e (z) : b.vec (ev x * z) = moveHom b.J y • b.vec z := by rw [vec_mul, vec_apply, vec_apply, smul_ev, smul_comm (moveHom b.J y)]; exact congrArg _ (funext h).symm
  refine ⟨?_, fun m => ?_⟩
  · rw [← mul_one (b.act v w (s * y)), ← mul_one (ev x), act_apply, act_apply, e, map_mul]
    congr 3; ext; simp [entry_apply, mul_smul]
  · rw [← mul_one (b.act v w (y * s)), ← mul_one (b.act v w s)]
    exact b.act_eq (by rw [e, b.vec_act m, map_mul]; ext; simp [entry_apply, mul_smul])

variable [Serves C F]

theorem norm_le (q : F) (h : ∀ i, moveHom b.J q • b.vec x (v, i) = 0) : ‖b.act v v 1 * x‖ ≤ ‖b.act v v 1‖ * (1 - ‖q‖) := by
  classical
  have mem (x) : b.vec (b.act v v 1 * x) ∈ Ψᵐᵒᵖ ∙ b.vec (b.act v v 1) := Submodule.mem_span_singleton.2 ⟨_, (b.vec_mul ..).symm⟩
  have full : IsFull C ((left Ψ (V × Fin b.n → U) (F := F)).comp (moveHom b.J)) ∅ (Ψᵐᵒᵖ ∙ b.vec (b.act v v 1)) := fun a _ => by
    refine (Submodule.span_singleton_le_iff_mem _ (Submodule.comap (left Ψ (V × Fin b.n → U) (moveHom b.J (emb C F a))) (Ψᵐᵒᵖ ∙ b.vec (b.act v v 1)))).2 (Submodule.mem_comap.2 ?_)
    convert mem (b.act v v (emb C F a) * 1) using 1
    rw [vec_row, b.vec_act (Λ.const_mem v a), ← mul_one (b.act v v 1), vec_row]; ext; simp [entry_apply]
  have := full.ker_le (G := Rk) (by simp [Rk_vec]) q
  rw [Gauge.real, Gauge.real, Rk_vec, ENNReal.toReal_ofReal (norm_nonneg _)] at this
  refine le_trans ((ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top (by simp [Rk_vec]) (Rk.mono_left inf_le_left))).1 ?_) this
  refine b.Rk_vec _ ▸ Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 ⟨mem x, funext fun p => ?_⟩)
  simpa [vec_row, entry_apply] using fun _ => h p.2

theorem le_norm_of (m : ∀ ξ ∈ Λ.gen v, moveHom b.J s • ξ ∈ Λ.gen w) : ‖s‖ * ‖b.act v v 1‖ ≤ ‖b.act v w s‖ := by
  classical
  obtain ⟨k, ann⟩ := exists_ker (b.act v w s)
  linarith [ann.norm, rank_sylvester (b.act v v 1) k, b.norm_le (x := k) (v := v) s fun i => by simpa [ann.zero, entry_apply] using (congrFun (b.vec_act_of m k) (w, i)).symm]

theorem le_norm (m : s ∈ sec v w) : ‖s‖ * ‖b.act v v 1‖ ≤ ‖b.act v w s‖ := b.le_norm_of fun _ => Λ.smul_gen (Λ.move_mem b.J m)

theorem norm_le_base [Serves K Ψ] {t y} {c : Ψ} (h : ∀ p, moveHom b.J y • b.β p = op c • b.β p) (m : s ∈ sec v w) (k : t ∈ sec v w) :
    ‖b.act v w (s - t * y)‖ ≤ ‖s - t * y‖ * ‖b.act w w 1‖ := by
  classical
  have one : b.vec 1 = b.β := by simp [vec]
  have vec {s} (m : s ∈ sec v w) : b.vec (b.act v w s) = entry Ψ v w (moveHom b.J s) b.β := by simpa only [mul_one, one] using b.vec_act m 1
  have e : b.vec (b.act v w s - b.act v w t * b.g • c) = entry Ψ v w (moveHom b.J (s - t * y)) (b.vec 1) := funext fun p => by
    simp only [map_sub, vec_mul, inv_smul_smul, vec m, vec k, one, Pi.sub_apply, Pi.smul_apply, entry_apply, map_mul, sub_smul, mul_smul, h, smul_comm (moveHom b.J t) (op c)]
    split_ifs <;> simp [-moveHom_apply, sub_smul (M := U), mul_smul, h, smul_comm (moveHom b.J t) (op c)]
  obtain ⟨q, ann⟩ := exists_ann (s - t * y)
  have := b.norm_le (x := b.act v w s - b.act v w t * b.g • c) (v := w) q fun i => by simp only [e, entry_apply, ite_true, smul_smul, ← map_mul, ann.zero, map_zero, zero_smul]
  rw [mul_sub, ← mul_assoc, b.act_mul w 1 m, b.act_mul w 1 k, one_mul, one_mul, ← b.act_eq e, mul_one, ← ann.norm] at this
  linarith

theorem norm_le_of_mem_graph [Serves K Ψ] {a y} (m : (0, x) ∈ b.frame.graph u v w a y) : ‖x‖ ≤ ‖y‖ * ‖b.act w w 1‖ := by
  classical
  obtain ⟨q, ann⟩ := exists_ann y
  have : ∀ p ∈ b.frame.graph u v w a y, b.act w w 1 * p.2 = p.2 ∧ ∀ i, moveHom b.J q • b.vec p.2 (w, i) = moveHom b.J (q * a) • b.vec p.1 (v, i) := fun p m => by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨α, k, β, m, d, rfl⟩ := m
      refine ⟨(b.act_mul w 1 m).trans (by rw [one_mul]; rfl), fun i => ?_⟩
      show _ • b.vec (b.act u w β) _ = _ • b.vec (b.act u v α) _
      rw [← mul_one (b.act u w β), ← mul_one (b.act u v α), b.vec_act m, b.vec_act k]
      simp only [entry_apply, ite_true, smul_smul, ← map_mul, mul_assoc, sub_eq_zero.1 ((mul_sub ..).symm.trans (ann.iff.2 d))]
    | zero => simp
    | add _ _ _ _ h k => simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add, Pi.add_apply, smul_add, h.1, h.2, k.1, k.2, implies_true, and_self]
    | smul c p _ h =>
      simp only [Prod.smul_fst, Prod.smul_snd, MulOpposite.smul_eq_mul_unop, ← mul_assoc, h.1, vec_mul, Pi.smul_apply, smul_comm (moveHom b.J (_ : F)) (op (_ : Ψ)), h.2,
        implies_true, and_self]
  obtain ⟨e, h⟩ := this _ m
  have := b.norm_le (x := x) (v := w) q (by simpa using h)
  rw [show _ * x = x from e, ← ann.norm] at this
  linarith

end Basis

end Lattices

end FormsAsCovers.Summit.Far
