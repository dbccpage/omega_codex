import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Modules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FlatProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.QuotientAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.MatrixBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Summit.Weak
open Submodule (span subset_span span_le)

variable {C F M N J : Type} [OpField C] [OpField F] [Consts C F] [Serves C F] [AddCommGroup M] [Module Fᵐᵒᵖ M] [AddCommGroup N] [Module Fᵐᵒᵖ N] [Fintype J]

@[local simp] theorem spare_fixes (g : 𝔖) (x : F) : spare g • od x = od x := (lies_range_odd_oddEmbedding x).fixed (by simp)

theorem exists_through_pi {n : ℕ} (f : N →ₗ[Fᵐᵒᵖ] M) (g : N →ₗ[Fᵐᵒᵖ] Fin n → F) (h : ∀ ξ, f ξ = 0 → g ξ = 0) : ∃ ι : M →ₗ[Fᵐᵒᵖ] Fin n → F, ∀ ξ, ι (f ξ) = g ξ := 
  (FormsAsCovers.Summit.Diagonal.Seeds.exists_through' (A := ⊤) f g fun ξ _ => h ξ).imp fun _ e ξ => e ξ trivial

section
variable (T : 𝔖 → AddSubgroup (M × M))

variable (F) in
def odds : AddSubgroup M := .ofSub {v | ∀ g (k : F), (op k • v, op (spare g • k) • v) ∈ T g} ⟨0, by simp [Prod.mk_zero_zero]⟩
  fun _ a _ b g k => by simpa [sub_eq_add_neg] using sub_mem (a g k) (b g k)

instance : SMul Fᵐᵒᵖ (odds F T) := ⟨fun k v => ⟨op (od k.unop) • v.1, fun g c => by simpa only [smul_mul', spare_fixes, op_mul, mul_smul] using v.2 g (od k.unop * c)⟩⟩

instance : Module Fᵐᵒᵖ (odds F T) := 
  @Function.Injective.module Fᵐᵒᵖ M _ _ _ (.compHom M (RingHom.op (od : F →+* F))) _ _ (odds F T).subtype Subtype.val_injective fun _ _ => rfl

@[simp] theorem coe_smul (k : F) (v : odds F T) : (op k • v).1 = op (od k) • v.1 := rfl

variable {T} (closed : Saturated (⊥ : Submodule Fᵐᵒᵖ M)) (single : ∀ g y, (0, y) ∈ T g → y = 0)
include closed single

theorem exists_relations (v : J → odds F T) : ∃ Q : Matrix J J F, Mx.img (Q.map od) = (Free.comb (C := F) (v · |>.1)).ker :=
  exists_odd_img (closed.comap _) fun g ξ (m : _ = _) => single g _ <| by
  simpa only [← m, Free.comb_apply, Pi.smul_apply, prod_mk_sum] using sum_mem fun l _ => (v l).2 g (ξ l)

theorem ker_le_of_odd (v : J → odds F T) {w : J → N} (h : ∀ η : J → F, Free.comb (C := F) v η = 0 → Free.comb (C := F) w (od <| η ·) = 0) :
    (Free.comb (C := F) (v · |>.1)).ker ≤ (Free.comb (C := F) w).ker := by
  classical
  obtain ⟨Q, e⟩ := exists_relations closed single v
  rw [← e]
  rintro _ ⟨ξ, rfl⟩
  refine mem_of_eq_of_mem (mulVec_eq_sum ξ _) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h (Q · j) (Subtype.ext ?_)))
  simpa [Free.comb_apply] using! e.le ⟨Pi.single j 1, mulVec_single_one ..⟩

theorem exists_even {n : ℕ} (fin : Rk (⊤ : Submodule Fᵐᵒᵖ M) ⊥ ≤ n) (dense : Rk ⊤ (span Fᵐᵒᵖ (odds F T : Set M)) = 0) :
    ∃ ι : M →ₗ[Fᵐᵒᵖ] Fin n → F, Rk ι.ker ⊥ = 0 ∧ ∀ v ∈ odds F T, ∃ w : Fin n → F, ι v = od ∘ w := by
  classical
  obtain ⟨f, null⟩ := exists_embedding (K := F) (M := odds F T) (n := n) <| by
    refine (Rk.mono_left fun v _ => Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem (mem_univ v) (Submodule.mem_span_singleton_self v))).trans
      (Diagonal.Seeds.gauge_biSup_le Rk fun L _ f => ?_)
    have := f.fintype
    obtain ⟨Q, e⟩ := exists_relations closed single (J := L) (·.1)
    have this (A : Matrix L L F) : Rk (⊤ : Submodule Fᵐᵒᵖ (L → F)) ⊥ = .ofReal (Mx.rk A) + Rk ⊤ (Mx.img A) := by
      simpa only [sup_top_eq, sup_bot_eq, Mx.Rk_img] using Rk.sup_left (Mx.img A) ⊤ ⊥
    replace this := (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 ((this Q).symm.trans (Mx.rk_map (φ := od) (norm_hom _) Q ▸ this (Q.map od)))
    refine (Rk.mono_left (X' := (⊤ : Submodule Fᵐᵒᵖ (L → F)).map (Free.comb (C := F) fun v : L => v.1)) (iSup₂_le fun v m =>
      (Submodule.span_singleton_le_iff_mem ..).2 ⟨Pi.single ⟨v, m⟩ 1, trivial, by simp [Free.comb_apply, Pi.single_apply, apply_ite op]⟩)).trans ((Rk.map_bot ..).trans_le
      ((Rk.anti_right ?_).trans (this.trans_le (e ▸ (Rk.map_bot ..).ge.trans ((Rk.mono_left le_top).trans fin)))))
    rintro _ ⟨ξ, rfl⟩
    exact Subtype.ext (by simpa [Free.comb_apply] using! e.le (x := (od <| (Q *ᵥ ξ) ·)) ⟨od ∘ ξ, funext (RingHom.map_mulVec od Q ξ · |>.symm)⟩)
  have inj {v} (e : f v = 0) : v = 0 := Subtype.ext <| (closed · (Submodule.mem_span_singleton_self v.1)) <| bot_unique <|
    (congrArg (fun A => Rk (span Fᵐᵒᵖ A) ⊥) (image_singleton (f := (odds F T).subtype))).ge.trans <|
    (Rk_image_le (od : F →+* F) (odds F T).subtype (fun _ _ => rfl) {v} (Y := ⊥) (Y' := ⊥) (by simp)).trans ((Rk.mono_left ((Submodule.span_singleton_le_iff_mem _ f.ker).2 e)).trans null.le)
  let w (v : odds F T) : odds F fun g => (DistribSMul.toAddMonoidHom (Fin n → F) (spare g)).graph := ⟨(od <| f v ·), fun _ _ => funext (by simp [smul_mul'])⟩
  have same (ξ : odds F T →₀ Fᵐᵒᵖ) : Finsupp.linearCombination Fᵐᵒᵖ (·.1) ξ = 0 ↔ Finsupp.linearCombination Fᵐᵒᵖ (w · |>.1) ξ = 0 := by
    have sum {N} [AddCommGroup N] [Module Fᵐᵒᵖ N] (u : odds F T → N) : Finsupp.linearCombination Fᵐᵒᵖ u ξ = Free.comb (C := F) (fun v : ξ.support => u v) (ξ · |>.unop) :=
      (Finset.sum_coe_sort ..).symm.trans (by simp [Free.comb_apply])
    have val (η) : Free.comb (C := F) (fun v : ξ.support => (w v).1) (od <| η ·) = (od <| f (Free.comb (C := F) (fun v : ξ.support => v.1) η) ·) := by
      ext; simp [Free.comb_apply, w]
    rw [sum, sum]
    refine ⟨fun m => ker_le_of_odd closed single (J := ξ.support) (·.1) (fun η e => by rw [val, e]; simp; rfl) m,
      fun m => ker_le_of_odd (fun _ null => eq_zero_of_null (f := .id) null le_rfl) (fun g y (e : spare g • 0 = y) => e ▸ smul_zero _) (J := ξ.support) (w ·) (fun η e => ?_) m⟩
    replace e := (val η).symm.trans (show _ = 0 by simpa [Free.comb_apply] using! congrArg Subtype.val e)
    simpa [Free.comb_apply] using! congrArg Subtype.val (inj (v := Free.comb (C := F) (fun v : ξ.support => v.1) η) (funext fun i =>
      norm_eq_zero.1 ((norm_hom od _).symm.trans (norm_eq_zero.2 (congrFun e i)))))
  obtain ⟨ι, e⟩ := exists_through_pi (Finsupp.linearCombination Fᵐᵒᵖ fun v : odds F T => v.1) (Finsupp.linearCombination Fᵐᵒᵖ (w · |>.1)) (same · |>.1)
  have val (v : odds F T) : ι v = w v := by simpa using e (.single v 1)
  refine ⟨ι, bot_unique ((Rk.anti_right (Y' := ι.ker ⊓ span Fᵐᵒᵖ (odds F T : Set M)) ?_).trans ((Gauge.inf_right ..).trans_le
    (by rw [Rk.eq_zero le_rfl, zero_add]; exact (Rk.mono_left le_top).trans dense.le))), fun v m => ⟨_, val ⟨v, m⟩⟩⟩
  · rintro v ⟨z, m⟩
    obtain ⟨ξ, rfl⟩ := (Finsupp.mem_span_iff_linearCombination ..).1 m
    exact (same ξ).2 ((e ξ).symm.trans z)

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex}

theorem exists_weak [Consts Y.C F] {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Fᵐᵒᵖ)} {G : Degrees H} {n : Deg H → ℕ} {ι : ∀ a, M.obj a →ₗ[Fᵐᵒᵖ] Fin (n a) → F}
    (h : ∀ a, G a → Weak.Embeds M (ι a)) (proj : ∀ a, G a → ∃ Q : Matrix _ _ F, Shows (ι a) (Q.map od)) : ∃ R : Rows F G n Y.all.sec, R.IsRowMatrixModel M ι ∧ ∀ a, (∃ Q : Matrix _ _ F, Q.map od = R.act a a 1) ∧
    ∀ c, R.act a a (Y.const c) = ev (emb Y.C F (UltraPower.mk late c)) • R.act a a 1 := by
  choose! Q k using fun a g => proj a g
  have eq {a b} {x y : Matrix (Fin (n b)) (Fin (n a)) F} (g : G a) (p : x * (Q a).map od = x) (q : y * (Q a).map od = y) (e : ∀ v, x *ᵥ ι a v = y *ᵥ ι a v) : x = y :=
    p.symm.trans (((k a g).ext e).trans q)
  obtain ⟨R, spec⟩ := Rows.exists_of (G := G) (K := F) (n := n) Y.all.one_mem_sub (fun a b s x => x * (Q a).map od = x ∧ ∀ v, x *ᵥ ι a v = ι b (M.act a b (Y.all.of (b - a) s) v))
    (fun {a b s} g _ _ => (k a g).exists_matrix (ι b ∘ₗ (M.act a b (Y.all.of (b - a) s)).hom))
    (fun g _ m l p q r => eq g r.1 (by rw [Matrix.add_mul, p.1, q.1]) (by simp [add_mulVec, p.2, q.2, r.2, Tests.Filtration.of_add m l]))
    fun g _ _ m l p q => ⟨Y.all.mul_mem_sub m l, fun _ r => eq g (by rw [Matrix.mul_assoc, p.1]) r.1 (by simp [← mulVec_mulVec, p.2, q.2, r.2, ← Tests.Filtration.act_of M m l])⟩
  have one {a} (g : G a) : R.act a a 1 = (Q a).map od := have p := spec g g (R.one a); eq g p.1 (k a g).idem (by simp [p.2, (k a g).fix, Tests.Filtration.of_one, M.act_one])
  refine ⟨R, ⟨fun g => one g ▸ k _ g, fun p q m => (spec p q m).2⟩, fun a => ?_⟩
  by_cases g : G a; swap; exact ⟨⟨0, by simp [R.off _ (g ·.1)]⟩, fun _ => by rw [R.off _ (g ·.1), R.off _ (g ·.1), smul_zero]⟩
  exact one g ▸ ⟨⟨_, rfl⟩, fun c => have p := spec g g (const_mem_sub c a)
    eq g p.1 (by rw [Matrix.smul_mul, (k a g).idem]) fun v => by rw [p.2, (h a g).const, smul_mulVec, (k a g).fix]⟩

theorem smul_mul_odd {α β : Type} (c : F) (A : Matrix α J F) (Q : Matrix J β F) : op (ev c) • A * Q.map od = op (ev c) • (A * Q.map od) := by
  ext; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc, (commute_evenEmbedding_oddEmbedding ..).eq]

variable (C) in
include C in
theorem rk_smul_odd (c : F) (Q : Matrix J J F) : Mx.rk (op (ev c) • Q.map od) ≤ ‖c‖ * Mx.rk (Q.map od) := by
  let _ : Consts F F := ⟨.id F⟩
  have : Serves F F := ⟨fun g T x a b => let ⟨θ, u, l, e⟩ := Serves.out (K := C) g T x a b; ⟨_, u.map (emb C F), (OpHom.lies_iff _).2 l, e⟩⟩
  have same (c : F) (v) : ev c • Q.map od *ᵥ v = Q.map od *ᵥ (ev c • v) := by ext; simp [mulVec, dotProduct, Finset.mul_sum, (commute_evenEmbedding_oddEmbedding c _).left_comm]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (Mx.rk_nonneg _)), ENNReal.ofReal_mul (norm_nonneg _), ← Mx.Rk_img, ← Mx.Rk_img]
  refine (Rk.mono_left ?_).trans ((Robustness.Bridge.HasRoom.corner (k := F) (T := ∅) Rk ⟨.refl _, by simp⟩ ((Module.toModuleEnd Fᵐᵒᵖ (S := F) (J → F)).comp ev)
    (Z := Mx.img (Q.map od)) (by rintro c - _ ⟨v, rfl⟩; exact ⟨_, (same c v).symm⟩)).1 c (by simpa using Nominal.lies c))
  rintro _ ⟨v, rfl⟩
  exact ⟨_, ⟨v, rfl⟩, (same c v).trans (funext fun _ => Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm)⟩

variable (𝕋 : Near.EvenSiteBaseChange Y)

local notation "𝕂" => 𝕋.base.C

theorem exists_large {s : J → Y.Fn} {Z : Submodule 𝕂ᵐᵒᵖ (J → 𝕂)} {Λ ρ : ℝ} (pos : 0 < Λ) (h : Rk ⊤ Z < .ofReal (Λ * ρ)) :
    ∃ c ∈ Z, excess Y.C Λ (range s) ∅ - ρ ≤ ‖∑ i, 𝕋.change.hom (s i) * emb 𝕂 _ (c i)‖ := by
  classical
  let f := Free.comb (C := 𝕂) (𝕋.change.hom <| s ·)
  obtain ⟨_, sub, ⟨u, rfl⟩, near⟩ := Rk.exists_fg_near (X := Z.map f) (ne_top_of_le_ne_top (QuaternionForms.Rk_ne_top (Module.Finite.fg_top.map f) ⊥)
    (Rk.mono_left (Submodule.map_mono le_top))) (tsub_pos_of_lt h).ne'
  obtain ⟨x, m, sample⟩ := exists_sample 𝕂 u.finite_toSet
  obtain ⟨c, m, e⟩ := sub m
  refine ⟨c, m, sub_le_iff_le_add.2 ?_⟩
  rw [← 𝕋.change.excess _ (finite_range s) Λ pos, ← range_comp, show ∑ i, 𝕋.change.hom (s i) * emb 𝕂 _ (c i) = x from (Free.comb_apply ..).symm.trans e]
  refine le_of_le_of_eq (excess_le (y := x) (pos_of_mul_pos_right (ENNReal.ofReal_pos.1 h.pos) pos.le).le ?_) (by ring)
  refine (Rk.triangle _ (Z.map f) _).trans (le_of_le_of_eq ?_ (add_tsub_cancel_of_le h.le))
  exact add_le_add ((Rk.mono_left (X' := .map f ⊤) (span_le.2 (range_subset_iff.2 fun i => ⟨Pi.single i 1, trivial, by simp [f, Free.comb_apply, Pi.single_apply, apply_ite op]⟩))).trans
    (Rk.map_le f ⊤ Z)) ((Rk.anti_right (le_sup_of_le_right (span_le (p := ideal 𝕂 x) |>.2 sample))).trans (sup_bot_eq (span 𝕂ᵐᵒᵖ (u : Set 𝕋.base.Fn)) ▸ near.le))

variable (big : 0 ≤ H.1) (M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (O : ∀ a, Set (M.obj a)) (closed : ∀ a, Saturated (⊥ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)))
  (fin : ∀ a, Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) ⊥ ≠ ⊤) (dense : ∀ a, Rk ⊤ (span 𝕋.base.Cᵐᵒᵖ (O a)) = 0)
  (const : ∀ a c, ∀ v ∈ O a, M.act a a (Y.all.of (a - a) (Y.const c)) v = op (ev (𝕋.change.j (.mk late c))) • v)
  (T : ∀ b, 𝔖 → AddSubgroup (M.obj b × M.obj b)) (single : ∀ b g y, (0, y) ∈ T b g → y = 0)
  (turn : ∀ {a b : Deg H} {s}, s ∈ Y.all.sec ↑(b - a) → ∀ v ∈ O a, ∀ g (k : 𝕋.base.C),
    (op k • M.act a b (Y.all.of (b - a) s) v, op (spare g • k) • M.act a b (Y.all.of (b - a) (g • s)) v) ∈ T b g)
  (injects : ∀ ⦃a b : Deg H⦄ ⦃ι J : Type⦄ [Fintype ι] [Fintype J] ⦃s : ι → Y.Ring⦄ ⦃c : ι → 𝕋.base.C⦄ (v : J → O a) (ξ : J → 𝕋.base.Cᵐᵒᵖ), (∀ i, s i ∈ Y.all.sec ↑(b - a)) →
    IsUnit (∑ i, 𝕋.change.hom (Y.fn (s i)) * emb 𝕋.base.C _ (c i)) → ∑ l, ξ l • ∑ i, op (ev (c i)) • M.act a b (Y.all.of (b - a) (s i)) (v l) = 0 → ∑ l, ξ l • (v l).1 = 0)
include big closed fin dense const single turn injects

open Robustness.Values in
set_option maxHeartbeats 1600000 in
theorem exists_hall_of_free_odd_vectors : ∃ (Γ : Bed H 𝕋) (ι : ∀ a, M.obj a →ₗ[𝕂ᵐᵒᵖ] Fin (Γ.n a) → 𝕂), (∀ a, ∀ v ∈ O a, ∀ c : 𝕂, op (ev c) • ι a v = ev c • ι a v) ∧
    Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel M ι ∧ ∀ a v ω, 0 ≤ v.1 ∨ IsConvex v.1 → 0 ≤ ω → Hall Γ.R a v ω := by
  let _ : Consts Y.C 𝕂 := ⟨𝕋.change.j⟩
  let _ : Consts 𝕂 𝕂 := ⟨.id _⟩
  have : Serves 𝕂 𝕂 := ⟨fun g T x a b => (Serves.out (K := 𝕂) g T (emb 𝕂 𝕋.base.Fn <| x ·) a b).imp fun θ => .imp_right <| .imp_right fun e n =>
    (emb 𝕂 𝕋.base.Fn).injective (by simpa using! e n)⟩
  choose n l using (ENNReal.exists_nat_gt <| fin ·)
  have sub (a) : O a ⊆ odds 𝕂 (T a) := fun v m g k => by simpa [Tests.Filtration.of_one] using turn (Y.all.one_mem_sub a) v m g k
  choose ι null lies using fun a => exists_even (closed a) (single a) (l a).le (bot_unique ((Rk.anti_right (Submodule.span_mono (sub a))).trans (dense a).le))
  have commutes {a v} (m : v ∈ O a) (c : 𝕂) : op (ev c) • ι a v = ev c • ι a v := let ⟨_, e⟩ := lies a v (sub a m); e ▸ funext fun _ => (commute_evenEmbedding_oddEmbedding ..).eq.symm
  have ext {a r} {f g : M.obj a →ₗ[𝕂ᵐᵒᵖ] Fin r → 𝕂} (h : ∀ v ∈ O a, f v = g v) (v) : f v = g v :=
    sub_eq_zero.1 (eq_zero_of_null (f := f - g) (dense a) (span_le.2 fun v m => sub_eq_zero.2 (h v m)) trivial)
  have embeds (a) : Weak.Embeds M (ι a) := ⟨null a, fun c => ext (f := ι a ∘ₗ (M.act a a (Y.all.of (a - a) (Y.const c))).hom) (g := ev (emb Y.C 𝕂 (.mk late c)) • ι a)
    fun v m => (congrArg (ι a) (const a c v m)).trans ((map_smul ..).trans (commutes m _))⟩
  obtain ⟨R, of, k⟩ := exists_weak (G := ⊤) (fun a _ => embeds a) fun a _ => by
    obtain ⟨E, s⟩ := exists_shows (null a)
    obtain ⟨Q, left, right⟩ := Weak.exists_odd 𝕂 (E := E) fun c => by
      simpa only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul] using! s.ext (A := E * ev c • (1 : Matrix (Fin (n a)) _ 𝕂)) (B := ev c • 1) fun v => by
        rw [← mulVec_mulVec, smul_mulVec, one_mulVec]
        exact ext (f := Mx.lin E ∘ₗ (ev c • ι a)) (g := ev c • ι a) (fun v m => show E *ᵥ (ev c • ι a v) = ev c • ι a v by rw [← commutes m, ← map_smul, s.fix]) v
    exact ⟨Q, null a, fun v => by rw [← s.fix, mulVec_mulVec, left], le_zero_iff.1 ((Rk.mono_left (right ▸ Mx.img_mul_le ..)).trans_eq s.dense)⟩
  have smul {a b : Deg H} {s} (g : 𝔖) (m : s ∈ Y.all.sec ↑(b - a)) : R.act a b (g • s) = spare g • R.act a b s := by
    let S : Submodule 𝕂ᵐᵒᵖ (M.obj b × (Fin (n b) → 𝕂)) :=
      { carrier := {x | ∃ y, (∀ k : 𝕂, (op k • x.1, op (spare g • k) • y) ∈ T b g) ∧ ι b y = spare g • x.2}
        zero_mem' := ⟨0, by simp [Prod.mk_zero_zero], by simp⟩
        add_mem' := fun ⟨y, h, e⟩ ⟨z, k, f⟩ => ⟨y + z, fun c => by simpa using add_mem (h c) (k c), by simp [e, f]⟩
        smul_mem' c _ := fun ⟨y, h, e⟩ => ⟨op (spare g • c.unop) • y, fun k => by simpa only [smul_mul', op_mul, mul_smul] using! h (c.unop * k),
          by rw [map_smul, e]; exact funext fun _ => (smul_mul' ..).symm⟩ }
    obtain ⟨f, e⟩ := exists_through_pi (.fst .. ∘ₗ S.subtype) (.snd .. ∘ₗ S.subtype) <| by
      rintro ⟨x, y, h, e⟩ (z : x.1 = 0)
      exact (smul_eq_zero_iff_eq (spare g)).1 (e.symm.trans (by rw [single b g y (by simpa [z] using h 1), map_zero]))
    have same := ext (f := f) (g := ι b) fun v i => e ⟨(v, ι b v), v, sub b i g, let ⟨_, e⟩ := lies b v (sub b i); e ▸ funext (by simp)⟩
    obtain ⟨Q, q⟩ := (k a).1
    have fix (w : Fin (n a) → 𝕂) : (spare g • R.act a b s) *ᵥ od ∘ w = spare g • R.act a b s *ᵥ od ∘ w := by ext; simp [mulVec, dotProduct, Finset.smul_sum, smul_mul']
    refine (R.mul_one (Y.hasSwaps.copy g m)).symm.trans (((of.shows trivial).ext (B := spare g • R.act a b s)
      (ext (f := Mx.lin _ ∘ₗ ι a) (g := Mx.lin _ ∘ₗ ι a) fun v i => ?_)).trans (.trans ?_ (congrArg (spare g • ·) (R.mul_one m))))
    · obtain ⟨w, o⟩ := lies a v (sub a i)
      change _ *ᵥ ι a v = _ *ᵥ ι a v
      rw [of.comm trivial trivial (Y.hasSwaps.copy g m), o, fix, ← o, of.comm trivial trivial m, ← inv_smul_eq_iff]
      exact (e ⟨(_, _), _, turn m v i g, (smul_inv_smul ..).symm⟩).symm.trans (same _)
    · rw [← q]; ext; simp [Matrix.mul_apply, Finset.smul_sum, smul_mul']
  have key {a v : Deg H} {J} [Fintype J] {s : J → Y.Ring} {c : J → 𝕂} (m : ∀ i, s i ∈ Y.all.sec v) (u : IsUnit (∑ i, 𝕋.change.hom (Y.fn (s i)) * emb 𝕂 _ (c i))) :
      ∃ B, B * ∑ i, op (ev (c i)) • R.act a (a + v) (s i) = R.act a a 1 := by
    replace m (i) := mem_step (m i) a
    let S := ∑ i, op (ev (c i)) • R.act a (a + v) (s i)
    obtain ⟨g, e⟩ := exists_through_pi ((Mx.lin S ∘ₗ ι a).domRestrict (span 𝕂ᵐᵒᵖ (O a))) ((ι a).domRestrict _) fun ⟨w, i⟩ e => by
      obtain ⟨r, ξ, x, rfl⟩ := Submodule.mem_span_set'.1 i
      refine (congrArg (ι a) (injects x ξ m u (closed _ (embeds _).1 (Eq.trans ?_ e)))).trans (map_zero _)
      change ι _ _ = Mx.lin S (ι a (∑ l, ξ l • (x l).1))
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
      change _ = S *ᵥ _
      rw [sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← of.comm trivial trivial (m i)]
      exact (Near.EvenSiteBaseChange.op_smul_mulVec _ fun j => (congrFun (commutes (x l).2 _) j).symm).symm
    obtain ⟨B, lin⟩ := exists_lin g
    refine ⟨B, .trans ?_ (((of.shows trivial).ext (A := B * S) (B := 1) fun w => ?_).trans (Matrix.one_mul _))⟩
    · obtain ⟨Q, q⟩ := (k a).1
      rw [Matrix.mul_assoc, Matrix.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [← q, smul_mul_odd, q, R.mul_one (m i)])
    rw [← mulVec_mulVec, lin, one_mulVec]
    exact sub_eq_zero.1 (eq_zero_of_null (f := g ∘ₗ Mx.lin S ∘ₗ ι a - ι a) (dense a) (fun w i => sub_eq_zero.2 (e ⟨w, i⟩)) trivial)
  suffices hall : ∀ a v ω, 0 ≤ v.1 ∨ IsConvex v.1 → 0 ≤ ω → Hall R a v ω from
    ⟨⟨R, smul, (k · |>.2), fun a _ ω p => ⟨1, one_pos, fun _ _ θ m => hall _ _ _ (.inl (smul_nonneg m.1.le big)) p.le⟩, by intros; trivial⟩, ι, fun _ _ => commutes, rfl, of, hall⟩
  refine fun a v ω z p => ⟨fun s m u => ?_, .of_forall fun _ J _ s _ Ξ Z Λ ρ m pos few => ?_⟩
  · obtain ⟨B, e⟩ := key (a := a) (J := Unit) (c := 1) (fun _ => m) (by simpa using (u.map Y.fn).map 𝕋.change.hom)
    exact le_add_of_le_of_nonneg ((congrArg Mx.rk e).ge.trans ((Mx.rk_mul_le_right ..).trans (by simp))) p
  obtain ⟨c, i, large⟩ := exists_large 𝕋 (s := (Y.fn <| s ·)) pos few
  set x := ∑ i, 𝕋.change.hom (Y.fn (s i)) * emb 𝕂 _ (c i) with hx
  obtain ⟨y, -, rank⟩ := exists_idempotent 𝕂 (sub_nonneg.2 (rank_le_one x)) (sub_le_self _ (norm_nonneg _))
  obtain ⟨t, full, mem⟩ : ∃ t, IsUnit t ∧ t ∈ Y.all.sec v := z.elim (⟨1, isUnit_one, Y.all.one ·⟩) fun cv =>
    (Effective.of_convex cv Y).imp fun t => .imp_right fun b => one_mul t ▸ b.mem cv (zero_add _).le (Y.all.one le_rfl)
  obtain ⟨u, hu⟩ := (full.map Y.fn).map 𝕋.change.hom
  have same : ‖u⁻¹.1 * x‖ = ‖x‖ := (Laurent.rank_mul_le_right ..).antisymm (by simpa using Laurent.rank_mul_le_right u.1 (u⁻¹.1 * x))
  obtain ⟨α, β, unit⟩ := exists_add 𝕂 (x := u⁻¹.1 * x) (y := emb 𝕂 _ y) (by simp [rank, same])
  replace unit : IsUnit (u⁻¹.1 * x + emb 𝕂 _ (α * y * β)) := isUnit_iff_rank.2 (by simpa [rank, same] using unit)
  obtain ⟨B, e⟩ := key (a := a) (J := Option J) (s := (·.elim t s)) (c := (·.elim (α * y * β) c)) (Option.rec mem m) (by
    simpa only [Fintype.sum_option, Option.elim, ← hx, add_comm x, ← hu, mul_add, Units.mul_inv_cancel_left] using u.isUnit.mul unit)
  obtain ⟨Q, q⟩ := (k a).1
  have := (congrArg Mx.rk ((Matrix.mul_assoc ..).symm.trans (congrArg (· * Ξ.map od) e))).ge.trans (Mx.rk_mul_le_right ..)
  have small : Mx.rk (op (ev (α * y * β)) • R.act a (a + v) t * Ξ.map od) ≤ (1 - ‖x‖) * Mx.rk (R.act a a 1 * Ξ.map od) := by
    rw [smul_mul_odd, ← R.mul_one (mem_step mem a), Matrix.mul_assoc, ← Matrix.mul_smul, ← q, ← Matrix.map_mul]
    exact (Mx.rk_mul_le_right ..).trans ((rk_smul_odd 𝕂 ..).trans (mul_le_mul_of_nonneg_right ((rank_mul_le_mid ..).trans rank.le) (Mx.rk_nonneg _)))
  rw [Fintype.sum_option, Matrix.add_mul] at this
  replace this := this.trans ((Mx.rk_add_le ..).trans (add_le_add small le_rfl))
  exact ⟨c, i, by dsimp only [Option.elim] at this; nlinarith [Mx.rk_nonneg (R.act a a 1 * Ξ.map od)]⟩

open Robustness.Values in
theorem exists_hall_of_odd_vectors : ∃ (Γ : Bed H 𝕋) (ι : ∀ a, M.obj a →ₗ[𝕂ᵐᵒᵖ] Fin (Γ.n a) → 𝕂), (∀ a, ∀ v ∈ O a, ∀ c : 𝕂, op (ev c) • ι a v = ev c • ι a v) ∧
    Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel M ι ∧ ∀ a v ω, 0 ≤ v.1 → 0 ≤ ω → Hall Γ.R a v ω :=
  let ⟨Γ, ι, x, y, z, h⟩ := exists_hall_of_free_odd_vectors 𝕋 big M O closed fin dense const T single turn injects; ⟨Γ, ι, x, y, z, fun a v ω k => h a v ω (.inl k)⟩

open Robustness.Values in
theorem exists_freeCoverSubspace_hall_of_odd_span : ∃ (Γ : Bed H 𝕋) (ι : _), Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel M ι ∧ ∀ a v ω, 0 ≤ v.1 → 0 ≤ ω → Hall Γ.R a v ω :=
  (exists_hall_of_odd_vectors 𝕋 big M O closed fin dense const T single turn injects).imp fun _ => .imp fun _ => And.right

end FormsAsCovers.Summit.Far.Halves
