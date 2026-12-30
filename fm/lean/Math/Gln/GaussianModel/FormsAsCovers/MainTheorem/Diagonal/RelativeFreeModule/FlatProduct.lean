import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ProportionalCut
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RuleProducts

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Pairing

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Seeds
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le mem_iSup_of_mem)
open scoped Pointwise ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (S : Pairing X) (K : Type) [OpField K] [Consts K S.Φ] {D : P → ℝ} {ε : ℝ} {T : Set Site}

local notation "𝔽" => X.self.Fn

abbrev onSeed : 𝔽 →+* S.Φ := ev.comp (ev.comp S.ι.toRingHom)

structure IsPlain (V : Set S.U) : Prop where
  consts : S.consts = (emb K S.Φ).toRingHom.range
  seed : S.seed = image2 (op · • ·) (S.consts : Set S.Φ) V
  y_smul (s) : ∀ v ∈ V, S.y s • v = op (S.onSeed s) • v
  agree (c) : S.x (emb X.self.C 𝔽 c) = S.y (emb _ _ c)
  const (c) : S.ι (emb X.self.C 𝔽 c) ∈ S.consts
  wide (c) {φ E} : φ ∈ S.wide E → emb K S.Φ c * φ ∈ S.wide E
  turn (γ : 𝔖) : ∃ τ : S.U →+ S.U, (∀ (f : S.E) u, τ (f • u) = (γ • f) • τ u) ∧ (∀ (φ : S.Φ) u, τ (op φ • u) = op (TestsBoundedBy.spare (TestsBoundedBy.spare γ) • φ) • τ u) ∧ ∀ v ∈ V, τ v = v

def HasBases (W : Set S.Φ) (D : P → ℝ) (ε : ℝ) : Prop := ∀ L ⊆ S.lat D, L.Finite → ∃ (n : ℕ) (u : Fin n → S.U) (e : Fin n → K),
  .ofReal (∑ j, ‖e j‖) ≤ Rk (span S.Φᵐᵒᵖ L) ⊥ + .ofReal ε ∧ ∀ v ∈ L, ∃ c : Fin n → S.Φ, (∀ j, c j ∈ W) ∧ v = ∑ j, op (emb K S.Φ (e j) * c j) • u j

abbrev part (A : Set 𝔽) (V : Set S.U) : Set S.U := image2 (S.x · • ·) A V

def _root_.FormsAsCovers.Summit.Diagonal.Seeds.Roomy {F : Type} [OpField F] (B : Set F) : Prop := ∀ A : Set F, A.Finite → ∃ γ : 𝔖, ∀ a ∈ A, γ • a ∈ B

theorem _root_.FormsAsCovers.Summit.Diagonal.Seeds.roomy_off {F : Type} [OpField F] (c : T.Countable) : Roomy {a : F | Lies Tᶜ a} := fun A f =>
  have := f.to_subtype; (exists_copy_off (Subtype.val : A → F) c).imp fun _ h a m => h.apply ⟨a, m⟩

theorem _root_.FormsAsCovers.Summit.Diagonal.Seeds.exists_swap {F : Type} [OpField F] [Consts K F] [Serves K F] (γ : 𝔖) {A : Set F} (a : A.Countable) (c : T.Countable)
    (fix : ∀ t ∈ T, γ t = t) : ∃ θ κ : K, Lies Tᶜ θ ∧ ∀ s ∈ A, s = emb K F κ * (γ • s * emb K F θ) := by
  obtain ⟨u, onto⟩ := countable_iff_exists_subset_range.1 a
  obtain ⟨_, ⟨θ, rfl⟩, off, h⟩ := Serves.out (K := K) γ T u c fix
  exact ⟨θ, θ⁻¹.1, off, fun s m => let ⟨n, e⟩ := onto m; by rw [← e, ← show emb K F θ * u n = γ • u n * emb K F θ from h n, ← mul_assoc, ← map_mul]; simp⟩

variable {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R)

variable (R N) in
def product [Module S.Φ N] [SMulCommClass S.Φ R N] : S.Product R N :=
  letI : SMul S.E ((S.U →ₗ[S.Φᵐᵒᵖ] S.Φ) →+ N) := ⟨fun f a => a.comp (.mk' (· ∘ₗ S.act f) fun _ _ => rfl)⟩
  letI : Module S.E ((S.U →ₗ[S.Φᵐᵒᵖ] S.Φ) →+ N) := .ofMinimalAxioms (fun _ _ _ => rfl)
    (fun _ _ a => AddMonoidHom.ext fun _ => .trans (congrArg a (by ext; simp [add_smul])) (map_add a ..))
    (fun _ _ a => AddMonoidHom.ext fun _ => congrArg a (by ext; simp [mul_smul])) fun a => AddMonoidHom.ext fun _ => congrArg a (by ext; simp)
  { A := (S.U →ₗ[S.Φᵐᵒᵖ] S.Φ) →+ N
    comm := ⟨fun _ _ _ => rfl⟩
    mul := .mk' (fun u => ⟨⟨fun ξ => .mk' (· u • ξ) fun _ _ => add_smul .., fun _ _ => by ext; simp⟩, fun r _ => by ext; simp [smul_comm _ r]⟩)
      fun _ _ => by ext; simp [add_smul]
    smul_mul _ _ _ := rfl
    mul_smul _ _ _ := by ext; simp [mul_smul] }

theorem product_inf_le [Module S.Φ N] [SMulCommClass S.Φ R N] (W W' : Submodule S.Φᵐᵒᵖ S.U) :
    (S.product R N).prod W ⊤ ⊓ (S.product R N).prod W' ⊤ ≤ (S.product R N).prod (Rk.closure W ⊓ Rk.closure W') ⊤ := by
  classical
  rintro a ⟨m, k⟩
  rw [SetLike.mem_coe, Product.prod, iSup_subtype'] at m
  obtain ⟨s, m⟩ := Submodule.exists_finset_of_mem_iSup _ m
  obtain ⟨x, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ a).1 m
  choose ξ _ e using fun j => (x j).2
  simp only [← e, ← s.sum_coe_sort] at k ⊢
  let f := Free.comb (C := S.Φ) fun j : s => j.1.1
  obtain ⟨p, idem, img⟩ : ∃ p : Matrix s s S.Φ, p * p = p ∧ (Rk.closure W').comap f = Mx.img p := Mx.saturated_iff_img.1 ((Rk.closed_closure W').comap f)
  have key (i : s) : ∑ j, p i j • ξ j = ξ i := by
    obtain ⟨π, h⟩ := Global.Charts.exists_through (X := ⊤) ((Rk.closure W').mkQ ∘ₗ f) (.proj i ∘ₗ Mx.lin (p - 1)) fun x _ z => by
      obtain ⟨x, rfl⟩ := img.le (show f x ∈ _ from (Submodule.Quotient.mk_eq_zero (Rk.closure W')).1 z)
      simp [sub_mul, idem]
    let φ : (S.product R N).A →ₗ[R] N := ⟨⟨fun a : _ →+ N => a (π ∘ₗ (Rk.closure W').mkQ), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have val (u ξ) : φ ((S.product R N).mul u ξ) = π (Submodule.Quotient.mk u) • ξ := rfl
    have null : (S.product R N).prod W' ⊤ ≤ φ.ker := iSup₂_le fun u m => Submodule.map_le_iff_le_comap.2 fun ξ _ => by
      simp [val, (Submodule.Quotient.mk_eq_zero _).2 (Rk.le_closure W' m)]
    have entry (j : s) : π (Submodule.Quotient.mk j.1.1) = (p - 1) i j := by simpa [f, Pi.single_apply] using h (Pi.single j 1) trivial
    simpa [val, entry, sub_smul, Matrix.one_apply, sub_eq_zero] using null k
  refine mem_of_eq_of_mem ?_ (Submodule.sum_mem _ (t := .univ) fun (j : s) _ => mem_iSup_of_mem (f (p · j)) (mem_iSup_of_mem
    ⟨Rk.le_closure W (W.sum_mem fun i _ => W.smul_mem _ i.1.2), img.ge ⟨Pi.single j 1, by simp; rfl⟩⟩ ⟨ξ j, trivial, rfl⟩))
  simp only [f, Free.comb_apply, map_sum, LinearMap.sum_apply, Product.mul_smul]
  rw [Finset.sum_comm]; simp only [← map_sum, key]

namespace IsPlain

variable {S K} {V : Set S.U} (h : S.IsPlain K V) {A B : Set X.self.Fn}
include h

theorem emb_mem (c) : emb K S.Φ c ∈ S.consts := h.consts.ge ⟨c, rfl⟩

theorem onSeed_mem (c) : S.onSeed (emb X.self.C 𝔽 c) ∈ S.consts :=
  let ⟨a, (e : emb K _ a = _)⟩ := h.consts.le (h.const c); by simpa [e] using h.emb_mem (ev (ev a))

theorem subset_seed : V ⊆ S.seed := fun v m => h.seed.ge ⟨1, one_mem _, v, m, one_smul ..⟩

theorem mem_part {u} : u ∈ S.part A S.seed → ∃ c ∈ S.consts, ∃ v ∈ S.part A V, op c • v = u := by
  rw [h.seed]; rintro ⟨a, i, _, ⟨c, j, v, k, rfl⟩, rfl⟩; exact ⟨c, j, _, ⟨a, i, v, k, rfl⟩, (smul_comm ..).symm⟩

theorem y_apart {s a : 𝔽} (ap : s ⫫ a) {v} (m : v ∈ V) : S.y s • S.x a • v = op (S.onSeed s) • S.x a • v := by
  rw [smul_smul, (S.y.apart (S.x.apart ap.symm).symm).commute.eq, mul_smul, h.y_smul s v m, smul_comm]

theorem exists_fresh (room : Roomy B) {L} (sub : L ⊆ S.lat D) (f : L.Finite) : ∃ f : S.E, L ⊆ f • S.part (secs X D ∩ B) S.seed := by
  choose! a m v i e using fun u (m : u ∈ L) => mem_image2.1 (sub m)
  obtain ⟨γ, mem⟩ := room _ (f.image a)
  obtain ⟨θ, κ, -, k⟩ := exists_swap X.self.C γ (f.image a).countable countable_empty (by simp)
  refine ⟨S.x (emb _ _ κ), fun u j => ?_⟩
  obtain ⟨c, mc, w, mw, eq⟩ := h.seed.le (i u j)
  refine ⟨_, ⟨_, ⟨smul_mem_sections₃ γ (m u j), mem _ ⟨u, j, rfl⟩⟩, _, h.seed.ge ⟨_, mul_mem (h.onSeed_mem θ) mc, w, mw, rfl⟩, rfl⟩, .trans ?_ (e u j)⟩
  conv_rhs => rw [k _ ⟨u, j, rfl⟩, ← eq]
  simp only [map_mul, MulOpposite.op_mul, mul_smul, ← h.y_smul _ w mw, h.agree θ, smul_comm (S.y _) (op c)]

theorem gauge_le [Module S.E N] [SMulCommClass S.E R N] (room : Roomy B) (φ : S.U → Submodule R N) (k : ∀ (f : S.E) u, φ (f • u) ≤ f • φ u) :
    G (⨆ u ∈ S.lat D, φ u) ⊥ ≤ G (⨆ u ∈ S.part (secs X D ∩ B) S.seed, φ u) ⊥ := gauge_biSup_le G fun _ sub f => let ⟨f, l⟩ := h.exists_fresh room sub f
  le_trans (G.mono_left (iSup₂_le fun _ m => let ⟨u, i, e⟩ := l m; e ▸ (k f u).trans (Submodule.map_mono (le_biSup φ i)))) (gauge_smul_le G f _)

theorem fresh (room : Roomy B) (fin : Rk (S.gen D) ⊥ ≠ ∞) : Rk (S.gen D) (span _ (S.part (secs X D ∩ B) V)) = 0 := by
  rw [Rk_gen] at fin ⊢
  have := h.gauge_le (D := D) Rk room (S.Φᵐᵒᵖ ∙ ·) fun f u => span_le.2 (singleton_subset_iff.2 ⟨u, subset_span rfl, rfl⟩)
  simp only [← Submodule.span_eq_iSup_of_singleton_spans] at this
  exact Rk.zero_trans (Rk_eq_zero_of_le (Submodule.span_mono (image2_subset_right inter_subset_left)) fin this)
    (Rk.eq_zero (sup_le (span_le.2 fun _ m => let ⟨_, _, _, i, e⟩ := h.mem_part m; e ▸ Submodule.smul_mem _ _ (subset_span i)) bot_le))

theorem exists_turn (γ : 𝔖) : ∃ τ : S.U → S.U, (∀ (f : S.E) (φ : S.Φ), ∀ v ∈ V, τ (op φ • f • v) = op (TestsBoundedBy.spare (TestsBoundedBy.spare γ) • φ) • (γ • f) • v) ∧
    (∀ D, τ '' S.lat D = S.lat D) ∧ ∀ L N, Rk (span S.Φᵐᵒᵖ (τ '' L)) (S.ideal ((γ • ·) '' N)) ≤ Rk (span _ L) (S.ideal N) := by
  obtain ⟨τ, left, right, fix⟩ := h.turn γ
  let ψ := MulSemiringAction.toRingHom 𝔖 S.Φ (TestsBoundedBy.spare (TestsBoundedBy.spare γ))
  let φ : S.U →ₛₗ[ψ.op] S.U := ⟨τ, fun a => right a.unop⟩
  have const (θ : 𝔖) {c} (m : c ∈ S.consts) : θ • c ∈ S.consts := let ⟨a, e⟩ := h.consts.le m; e ▸ map_smul (emb K S.Φ) θ a ▸ h.emb_mem _
  have lat (D) : τ '' S.lat D = S.lat D := by
    rw [lat, h.seed]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨a, i, _, ⟨c, j, v, k, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, smul_mem_sections₃ γ i, _, ⟨_, const (TestsBoundedBy.spare (TestsBoundedBy.spare γ)) j, v, k, rfl⟩, by simp only [left, right, fix v k, map_smul S.x]⟩
    · rintro _ ⟨a, i, _, ⟨c, j, v, k, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, smul_mem_sections₃ γ⁻¹ i, _, ⟨_, const (TestsBoundedBy.spare (TestsBoundedBy.spare γ))⁻¹ j, v, k, rfl⟩, rfl⟩, by simp only [left, right, fix v k, map_smul S.x, smul_inv_smul]⟩
  have close {Y Y' : Submodule S.Φᵐᵒᵖ S.U} (l : Y ≤ Y'.comap φ) : Rk.closure Y ≤ (Rk.closure Y').comap φ := fun u m =>
    Global.Charts.mem_cl.2 (by simpa [Global.Charts.mem_cl.1 m] using! Rk_image_le ψ τ right {u} (Y' := Y') l)
  have all : S.all ≤ S.all.comap φ := close (iSup₂_le fun D c => le_trans (close (Y' := span _ (S.lat D)) (span_le.2 fun u m => subset_span ((lat D).le ⟨u, m, rfl⟩)))
    (Submodule.comap_mono (le_iSup₂_of_le D c le_rfl)))
  refine ⟨τ, fun f φ v m => by rw [right, left, fix v m], lat, fun L N => ?_⟩
  exact Rk_image_le ψ τ right _ (show S.ideal N ≤ (S.ideal _).comap φ from iSup₂_le fun f m => Submodule.map_le_iff_le_comap.2 fun u i =>
    mem_iSup_of_mem (γ • f) (mem_iSup_of_mem ⟨f, m, rfl⟩ ⟨_, all i, (left f u).symm⟩))

theorem Rk_copy_le (γ : 𝔖) (D N) : Rk (S.gen D) (S.ideal ((γ • ·) '' N)) ≤ Rk (S.gen D) (S.ideal N) := by
  obtain ⟨τ, -, lat, l⟩ := h.exists_turn γ
  simpa only [Rk_gen, lat] using l (S.lat D) N

theorem isFree (fin : ∀ {D}, IsConvex D → Rk (S.gen D) ⊥ ≠ ∞) : S.IsFree := by
  refine ⟨fin, fun s D => Rk.closed_closure _ (Rk_map_gen ?_), fun γ D N => (h.Rk_copy_le γ D N).antisymm (by simpa [image_image] using h.Rk_copy_le γ⁻¹ D ((γ • ·) '' N))⟩
  rintro _ ⟨a, z | ⟨E, c, l, w⟩, v, m, rfl⟩
  · simp [(map_eq_zero_iff _ (termwise X).injective).1 z]
  obtain ⟨T, count, lies⟩ := exists_lies s
  refine Global.Charts.map_mem_cl (Rk.le_closure_iff.2 (h.fresh (roomy_off count) (fin c)) (lat_subset ⟨a, .inr ⟨E, c, le_rfl, w⟩, v, m, rfl⟩)) (S.act _)
    (span_le (p := (S.gen D).comap (S.act _)).2 (image2_subset_iff.2 fun a i v m => ?_))
  exact mem_of_eq_of_mem (s := (S.gen D : Set S.U)) (h.y_apart ⟨T, lies, i.2⟩ m) (Submodule.smul_mem _ _ (lat_subset ⟨a, sections_mono₂ l i.1, v, h.subset_seed m, rfl⟩))

variable [Serves K S.Φ] [Module S.Φ N] [SMulCommClass S.Φ R N] {Z Z' : Submodule R N}

omit [Serves K S.Φ] in
theorem smul_le (full : S.IsFull Z) (c) : emb K S.Φ c • Z ≤ Z := Submodule.map_le_iff_le_comap.2 (full _ (h.emb_mem c))

theorem positive (L : Set S.U) (W : Submodule S.Φᵐᵒᵖ S.U) (full : S.IsFull Z) :
    Rk (span S.Φᵐᵒᵖ L) W * G Z ⊥ ≤ G ((S.product R N).prod L Z) ((S.product R N).prod W ⊤) := by
  suffices ∀ L : Set S.U, L.Finite → Rk (span S.Φᵐᵒᵖ L) W * G Z ⊥ ≤ G ((S.product R N).prod L Z) ((S.product R N).prod W ⊤) by
    refine ENNReal.mul_le_of_forall_lt fun x l y u => ?_
    rw [Submodule.span_eq_iSup_of_singleton_spans] at l
    obtain ⟨A, sub, f, l⟩ : ∃ A ⊆ L, A.Finite ∧ x < Rk (⨆ u ∈ A, S.Φᵐᵒᵖ ∙ u) W := by contrapose! l; exact gauge_biSup_le _ l
    rw [← Submodule.span_eq_iSup_of_singleton_spans] at l
    exact (mul_le_mul' l.le u.le).trans ((this A f).trans (G.mono_left (biSup_mono sub)))
  intro L f
  induction L, f using Finite.induction_on with
  | empty => simp
  | @insert v L _ _ ih =>
    obtain ⟨π, ker, l⟩ := exists_functional v (span S.Φᵐᵒᵖ L ⊔ W)
    let φ : (S.product R N).A →ₗ[R] N := ⟨⟨fun a : _ →+ N => a π, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have null {L : Set S.U} (k : L ⊆ π.ker) (Z) : (S.product R N).prod L Z ≤ φ.ker :=
      iSup₂_le fun u m => Submodule.map_le_iff_le_comap.2 fun ξ _ => show π u • ξ = 0 by rw [show π u = 0 from k m, zero_smul]
    rw [Submodule.span_insert, sup_comm, Rk.sup_left, add_mul, Product.prod, iSup_insert, sup_comm (Z.map _), G.sup_left]
    refine add_le_add ih ((mul_le_mul_left l _).trans ((le_gauge_smul G (h.smul_le full) _).trans (le_trans (le_of_eq ?_)
      (G.anti_right (sup_le (null (fun _ m => ker (Submodule.mem_sup_left (subset_span m))) _) (null (fun _ m => ker (Submodule.mem_sup_right m)) _))))))
    rw [← G.map_bot, ← Submodule.map_comp]; rfl

variable (M : S.Product R N)

omit [Serves K S.Φ] in
theorem prod_le (c : T.Countable) (full : S.IsFull Z) : G (M.prod (S.lat D) Z) ⊥ ≤ G (M.prod (S.part (secs X D ∩ {a | Lies Tᶜ a}) V) Z) ⊥ := by
  refine (h.gauge_le G (roomy_off c) (Z.map <| M.mul ·) fun f u => Submodule.map_le_iff_le_comap.2 fun ξ m => ⟨_, ⟨ξ, m, rfl⟩, (M.smul_mul f u ξ).symm⟩).trans
    (G.mono_left (iSup₂_le fun _ m => Submodule.map_le_iff_le_comap.2 fun ξ j => ?_))
  obtain ⟨c, k, v, i, rfl⟩ := h.mem_part m
  exact mem_iSup_of_mem v (mem_iSup_of_mem i ⟨_, full c k ξ j, (M.mul_smul ..).symm⟩)

omit [Serves K S.Φ] in
theorem prod_fresh (c : T.Countable) (full : S.IsFull Z) (fin : G (M.prod (S.lat D) Z) ⊥ ≠ ∞) (f : S.E) :
    G ((M.prod (S.lat D) Z).map (M.act f)) ((M.prod (S.part (secs X D ∩ {a | Lies Tᶜ a}) V) Z).map (M.act f)) = 0 := le_zero_iff.1 <| (G.map_le ..).trans <| by
  simpa only [sup_bot_eq, le_zero_iff] using! Rk_eq_zero_of_le (biSup_mono (image2_subset inter_subset_left h.subset_seed)) fin (h.prod_le G M c full)

omit [Serves K S.Φ] in
theorem full_spread (E) (Z : Submodule R N) (c) : emb K S.Φ c • S.spread E Z ≤ S.spread E Z := Submodule.map_le_iff_le_comap.2 <| iSup₂_le fun φ m =>
  Submodule.map_le_iff_le_comap.2 fun ξ i => mem_iSup_of_mem _ (mem_iSup_of_mem (h.wide c m) ⟨ξ, i, mul_smul _ φ ξ⟩)

omit h in
theorem exists_conj (a : A.Countable) : ∃ θ κ : K, ∀ s ∈ A, S.onSeed s = emb K S.Φ κ * (S.ι s * emb K S.Φ θ) := by
  obtain ⟨γ, e⟩ := exists_move_on (even.trans even) (a.image S.ι)
  obtain ⟨θ, κ, -, k⟩ := exists_swap K γ⁻¹ (a.image S.onSeed) countable_empty (by simp)
  exact ⟨θ, κ, fun s m => (k _ ⟨s, m, rfl⟩).trans (by rw [show S.onSeed s = _ from (move_move' ..).trans (e _ ⟨s, m, rfl⟩), inv_smul_smul]; rfl)⟩

theorem slopes_fresh {E} (b : S.HasBases K (S.wide E) D ε) (p : 0 < ε) (s : Finset (𝔽 × Submodule R N)) (full : ∀ p ∈ s, S.IsFull p.2) (lies : ∀ p ∈ s, Lies T p.1) :
    G (⨆ p ∈ s, (M.prod (S.part (secs X D ∩ {a | Lies Tᶜ a}) V) p.2).map (M.act (S.y p.1))) ⊥ ≤
      (Rk (S.gen D) ⊥ + .ofReal (ε + ε)) * G (⨆ p ∈ s, S.times {p.1} (S.spread E p.2)) ⊥ := by
  simp only [Product.prod, Submodule.map_iSup]
  rw [iSup₂_comm]
  refine gauge_biSup_le G fun L sub f => ?_
  have inside : L ⊆ S.lat D := sub.trans (image2_subset inter_subset_left h.subset_seed)
  obtain ⟨n, u, e, sum, k⟩ := b L inside f
  choose! c wide eq using k
  choose! a ma v mv ea using sub
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt p n
  choose C fC cut using fun j => exists_smul_le S.Φ N G (e j) z
  have := f.to_subtype
  obtain ⟨T₁, off, c₁, l₁⟩ := (lies_pi.2 fun x : L => (ma x.2).2).exists_countable
  obtain ⟨T₂, c₂, l₂⟩ := exists_lies_all (((((finite_iUnion fC).union (finite_range e)).image (emb K S.Φ)).union (f.image2 c finite_univ)).countable)
  obtain ⟨J, avoid⟩ := exists_avoid (c₁.union (c₂.preimage (even.trans even).injective))
  obtain ⟨γ, fix, moved⟩ := Free.exists_into c₁ (lies_pi.2 fun p : s => lies _ p.2) J
  replace moved {p} (m : p ∈ s) : Lies _ (γ • p.1) := (moved.apply ⟨p, m⟩).mono (union_subset (fun _ m => (off m.1 m.2).elim) avoid)
  have comm {p} (m : p ∈ s) {φ} (i) : Commute φ (S.onSeed (γ • p.1)) := commute_of_lies (l₂ φ i) <| (congrArg (Lies T₂ᶜ) (move_move' even even (S.ι (γ • p.1)))).mpr <|
    (lies_move _ (S.ι.lies_iff.2 (moved m))).mono (image_subset_iff.2 fun _ no m => no (.inr m))
  obtain ⟨θ, κ, lθ, swap⟩ := exists_swap X.self.C γ (s.countable_toSet.image Prod.fst) c₁ fix
  obtain ⟨θ', κ', conj⟩ := exists_conj (S := S) (K := K) (s.countable_toSet.image (γ • ·.1))
  obtain ⟨θ'', κ'', -, back⟩ := exists_swap K γ⁻¹ (s.countable_toSet.image (S.ι <| γ • ·.1)) countable_empty (by simp)
  let Y := ⨆ p ∈ s, S.onSeed (γ • p.1) • S.spread E p.2
  have size : G Y ⊥ ≤ G (⨆ p ∈ s, S.times {p.1} (S.spread E p.2)) ⊥ := le_trans (G.mono_left (iSup₂_le fun p m => by
    rw [conj (γ • p.1) ⟨p, m, rfl⟩, back (S.ι (γ • p.1)) ⟨p, m, rfl⟩]
    simp only [mul_smul, map_smul S.ι, inv_smul_smul, times, iSup_singleton]
    exact Submodule.map_mono (Submodule.map_mono (le_iSup₂_of_le p m (Submodule.map_mono ((Submodule.map_mono (h.full_spread ..)).trans (h.full_spread ..)))))))
    (gauge_smul_le G (emb K S.Φ κ' * emb K S.Φ κ'') _)
  refine le_trans (G.mono_left ?_) ((gauge_smul_le G (S.y (emb _ _ κ)) (⨆ j, (emb K S.Φ (e j) • Y).map (M.mul (u j)))).trans ((G.iSup_le_sum ..).trans
    ((Finset.sum_le_sum fun j _ => ((G.anti_right (Submodule.map_bot _).le).trans (G.map_le ..)).trans (cut j Y fun x i => ?_)).trans ?_)))
  · refine iSup₂_le fun x i => iSup₂_le fun p m => ?_
    rintro _ ⟨_, ⟨ξ, k, rfl⟩, rfl⟩
    refine ⟨_, Submodule.sum_mem_iSup fun j => ⟨_, ⟨_, mem_iSup_of_mem p (mem_iSup_of_mem m ⟨_, mem_iSup_of_mem _ (mem_iSup_of_mem (wide x i j)
      ⟨_, full p m _ (h.onSeed_mem θ) ξ k, rfl⟩), rfl⟩), rfl⟩, rfl⟩, ?_⟩
    have := h.y_apart (s := γ • p.1 * emb _ _ θ) (.symm ⟨T₁, l₁.apply ⟨x, i⟩, (lying 𝔽 _).mul_mem ((moved m).mono fun _ no m => no (.inl m)) ((emb ..).lies_iff.2 lθ)⟩) (mv i)
    rw [show S.x _ • _ = x from ea i] at this
    simp only [DistribSMul.toLinearMap_apply]
    conv_rhs => rw [swap _ ⟨p, m, rfl⟩, map_mul, mul_smul, ← M.smul_mul, this, M.mul_smul, eq x i, map_sum, LinearMap.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp only [M.mul_smul, smul_smul, map_mul S.onSeed, mul_assoc, (comm m (.inr ⟨x, i, j, trivial, rfl⟩)).left_comm]
  · simp only [Y, Submodule.smul_iSup']
    exact iSup₂_mono fun p m => by rw [smul_smul, (comm m (.inl ⟨x, .inl (mem_iUnion_of_mem j i), rfl⟩)).eq, mul_smul]; exact Submodule.map_mono (h.full_spread ..)
  · grw [← Finset.sum_mul, size, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_add_distrib, ENNReal.ofReal_add_le, sum,
      span_le.2 (inside.trans lat_subset), Fin.sum_const, nsmul_eq_mul, small, ENNReal.ofReal_add p.le p.le, add_assoc]

theorem isFlat (fin : ∀ {D}, IsConvex D → Rk (S.gen D) ⊥ ≠ ∞) (B : Base X) {c : (P → ℝ) → ℝ → B.cone}
    (b : ∀ {D ε}, IsConvex D → 0 < ε → S.HasBases K (S.wide (c D ε)) D (ε / 2)) : (S.product R N).IsFlat G B c := by
  refine ⟨fun L W _ => h.positive G L W, fun {s} D Z Z' full full' le fin => ?_, S.product_inf_le,
    fun f e => ⟨⟨⟨f.toAddMonoidHom.comp, AddMonoidHom.comp_add _⟩, fun r _ => AddMonoidHom.ext fun _ => f.map_smul r _⟩, fun _ _ => AddMonoidHom.ext fun _ => e ..⟩,
    fun {D ε} s cv p k => ?_⟩
  · obtain ⟨⟨T, count, lies⟩, θ, κ, conj⟩ := And.intro (exists_lies s) (exists_conj (S := S) (K := K) (countable_singleton s))
    refine G.zero_trans (h.prod_fresh G _ count full fin _) (G.eq_zero (Submodule.map_le_iff_le_comap.2 (iSup₂_le (forall_mem_image2.2 fun a i v m =>
      Submodule.map_le_iff_le_comap.2 fun ξ j => mem_iSup_of_mem _ (mem_iSup_of_mem (mem_image2_of_mem i.1 (h.subset_seed m)) ⟨S.onSeed s • ξ, ?_, ?_⟩)))))
    · rw [conj s rfl, mul_smul, mul_smul]; exact full' _ (h.emb_mem _) _ (le (mem_iSup_of_mem s (mem_iSup_of_mem rfl ⟨_, full _ (h.emb_mem _) ξ j, rfl⟩)))
    · rw [← Product.mul_smul, ← h.y_apart ⟨T, lies, i.2⟩ m, Product.smul_mul]; rfl
  obtain ⟨T, count, lies⟩ := exists_lies_all (s.countable_toSet.image Prod.fst)
  refine (G.triangle ..).trans ((add_le_add (le_of_eq ?_) (h.slopes_fresh G (S.product R N) (b cv p) (half_pos p) s (k · · |>.1) (forall_mem_image.1 lies))).trans
    (by rw [zero_add, add_halves]))
  simp only [G.iSup_eq_zero]
  refine fun x m => G.zero_trans (h.prod_fresh G _ count (k x m).1 ?_ _) (G.eq_zero (le_iSup₂_of_le x m le_rfl))
  have := h.slopes_fresh (T := T) G (S.product R N) (b cv p) (half_pos p) {(1, x.2)} (by simpa using (k x m).1) (by simpa using! (lying 𝔽 T).one_mem)
  simp only [Finset.iSup_singleton, times, iSup_singleton, map_one] at this
  change G ((1 : S.E) • _) ⊥ ≤ _ * G ((1 : S.Φ) • _) ⊥ at this
  rw [one_smul, one_smul] at this
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simpa using fin cv) (k x m).2) ((h.prod_le G _ count (k x m).1).trans this)

end IsPlain

end FormsAsCovers.Summit.Diagonal.Pairing
