import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.OddVectorSpan
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RowModule

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Loom

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Diagonal Diagonal.Seeds Model Robustness.Values
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span subset_span span_le)

theorem smul_moveHom {F : Type} [OpField F] {γ g : 𝔖} {J J' : Site ↪ Site} (h : ∀ t, γ (J t) = J' (g t)) (x : F) : γ • moveHom J x = moveHom J' (g • x) := by
  have this (g : 𝔖) (x : F) : g • x = move g.toEmbedding x := (move_eq _ (Nominal.lies x) fun _ _ => rfl).symm
  rw [this, this]
  exact (move_move' ..).trans ((congrArg (move · x) (DFunLike.ext _ _ h)).trans (move_move' ..).symm)

theorem exists_exchange (K : Type) {F ι : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Finite ι] {γ g : 𝔖} {J : Site ↪ Site} (room : Robustness.Bridge.HasRoom (range J))
    (h : ∀ t, γ (J t) = J (g t)) (fix : ∀ t ∉ range J, γ t = t) (x : ι → F) (k : ι → K) :
    ∃ θ : K, IsUnit θ ∧ ∀ i, emb K F (moveHom J θ) * x i = γ • x i * emb K F (moveHom J θ) ∧ ev θ * k i = spare g • k i * ev θ := by
  obtain ⟨J', rest⟩ := room.exists_range
  let e := Equiv.ofBijective (Sum.elim J J') ⟨J.injective.sumElim J'.injective fun a b e => rest.le ⟨b, rfl⟩ ⟨a, e⟩, range_eq_univ.1 (by simp [rest])⟩
  obtain ⟨κ, a, b⟩ : ∃ κ : 𝔖, (∀ t, κ (J t) = even t) ∧ ∀ t, κ (J' t) = odd t :=
    ⟨e.symm.trans TestsBoundedBy.halves, fun t => congrArg TestsBoundedBy.halves (e.symm_apply_apply (.inl t)), fun t => congrArg TestsBoundedBy.halves (e.symm_apply_apply (.inr t))⟩
  have conj : κ * γ = spare g * κ := Equiv.ext (e.surjective.forall.2 (by
    rintro (t | t)
    exacts [show κ (γ (J t)) = spare g (κ (J t)) by simp [h, a], show κ (γ (J' t)) = spare g (κ (J' t)) by simp [fix _ (rest.le ⟨t, rfl⟩), b]]))
  obtain ⟨θ, unit, swap⟩ := Weak.exists_swap K g ((countable_range (κ • x ·)).union (countable_range (emb K F <| k ·)))
  refine ⟨θ, unit, fun i => ⟨MulAction.injective κ ?_, (emb K F).injective (by simpa using swap _ (.inr ⟨i, rfl⟩))⟩⟩
  have same : κ • emb K F (moveHom J θ) = ev (emb K F θ) := by rw [← map_smul, smul_moveHom (g := 1) a, one_smul]; exact map_ev ..
  simpa only [smul_mul', same, smul_smul, conj] using swap _ (.inl ⟨i, rfl⟩)

variable {P K Ψ R N A β : Type} [Divisors P] {d : ℕ} {X : Model P d} (S : Loom X) [OpField K] [OpField Ψ] [Consts K Ψ] [Ring R] [AddCommGroup N] [AddCommGroup A]

local notation "𝚽" => UltraPower X.F tripleUltrafilter
local notation "𝕂" => UltraPower X.k tripleUltrafilter

section
variable [Module R N] [Module R A] (y : UltraPower X.F tripleUltrafilter → Module.End R N) (mul : S.U →+ N →ₗ[R] A) (act : X.self.Fn → Module.End R A)

structure IsProduct : Prop where
  left (s u ξ) : mul (S.x s • u) ξ = act s (mul u ξ)
  right (φ : 𝚽) (u ξ) : mul (op φ • u) ξ = mul u (y φ ξ)
  exact : ∃ val : (S.U →ₗ[𝚽ᵐᵒᵖ] 𝚽) → A →ₗ[R] N, (∀ ψ u ξ, val ψ (mul u ξ) = y (ψ u) ξ) ∧ ∀ a, (∀ ψ, val ψ a = 0) → a = 0

theorem isProduct [Module 𝚽 N] [SMulCommClass 𝚽 R N] {y : 𝚽 → Module.End R N} (same : ∀ φ ξ, y φ ξ = φ • ξ) {act}
    (left : ∀ s u ξ, (S.product R N).mul (S.x s • u) ξ = (act s : Module.End R (S.product R N).A) ((S.product R N).mul u ξ)) : S.IsProduct y (S.product R N).mul act :=
  ⟨left, fun φ _ ξ => (same φ ξ).symm ▸ (S.product R N).mul_smul .., fun ψ => ⟨⟨fun x : _ →+ N => x ψ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => (same ..).symm,
    fun _ e => AddMonoidHom.ext e⟩

variable (K) in
def Injects (j : 𝚽 →ₒ Ψ) (ρ : Ψ →+* Module.End R N) : Prop := ∀ ⦃ι J : Type⦄ [Fintype ι] [Fintype J] ⦃D⦄ ⦃s : ι → X.self.Fn⦄ ⦃c : ι → K⦄ ⦃a : J → X.self.Fn⦄
  (u : J → S.gens) (ξ : J → N), IsConvex D → (∀ i, s i ∈ X.self.secs D) → IsUnit (∑ i, j (raise (s i)) * emb K Ψ (c i)) →
    ∑ l, ∑ i, mul (S.x (od (ev (s i))) • S.x (od (od (a l))) • (u l).1) (ρ (emb K Ψ (ev (ev (od (ev (c i)))))) (ξ l)) = 0 →
    ∑ l, mul (S.x (od (od (a l))) • (u l).1) (ξ l) = 0

variable {S y mul act}

theorem IsPure.isInjects [NeZero d] (h : S.IsPure) {Y : X.Over} {j : 𝚽 →ₒ Y.flat.Fn} (terms : ∀ z, j (.mk tripleUltrafilter z) = mk₃ (Y.embed <| Y.change.hom <| z ·))
    {ρ : Y.flat.Fn →+* Module.End R N} (k : S.IsProduct (ρ <| j ·) mul act) : S.Injects Y.flat.C mul j ρ := fun _ _ _ _ D _ _ _ u _ cv mem unit =>
  h.injects ⟨terms, ⟨D, cv, mem⟩, unit⟩ (fun l => ⟨_, _, (u l).2, rfl⟩) k.right fun ψ => let ⟨_, e, _⟩ := k.exact; ⟨_, e ψ⟩

variable (h : S.IsProduct y mul act)
include h

theorem IsProduct.pi {Ω : Type} {m : S.U →+ (Ω → N) →ₗ[R] Ω → A} (e : ∀ u ξ i, m u ξ i = mul u (ξ i)) : S.IsProduct (y · |>.compLeft Ω) m (act · |>.compLeft Ω) :=
  let ⟨val, same, zero⟩ := h.exact
  ⟨fun _ _ _ => funext (by simp [e, h.left]), fun _ _ _ => funext (by simp [e, h.right]), (val · |>.compLeft Ω), fun _ _ _ => funext (by simp [e, same]),
    fun _ k => funext fun i => zero _ fun ψ => congrFun (k ψ) i⟩

theorem IsProduct.const (s c) {u} (m : u ∈ S.gens) (ξ : N) : mul (S.x (s * emb X.self.C _ c) • u) ξ = mul (S.x s • u) (y (ev (ev (raise (emb X.self.C X.self.Fn c)))) ξ) := by
  rw [map_mul, mul_smul, S.agree, S.on _ _ m, smul_comm, h.right]

theorem IsProduct.gauge_off (G : Gauge R) {W : β → Submodule R N} (full : ∀ b c, ∀ ξ ∈ W b, y (emb 𝕂 𝚽 c) ξ ∈ W b) (D : β → P → ℝ) : G (⨆ b, S.off mul ∅ (W b) (D b)) ⊥ ≤
    G (⨆ b, ⨆ a ∈ X.self.secs (D b), ⨆ u ∈ S.gens, (W b).map (mul (S.x (od (od a)) • u))) ⊥ := by
  refine (G.mono_left (iSup_le fun b => span_le.2 ?_)).trans (gauge_biSup_le G (X := fun p : β × X.self.Fn => ⨆ u ∈ S.gens, (W p.1).map (mul (S.x p.2 • u)))
    (L := {p | p.2 ∈ X.self.secs (D p.1)}) fun L sub f => ?_)
  · rintro _ ⟨s, m, -, u, i, ξ, j, rfl⟩
    exact Submodule.mem_iSup_of_mem (b, s) (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem i ⟨ξ, j, rfl⟩)))
  obtain ⟨⟨g, move⟩, x, all⟩ := And.intro (exists_move_on (odd.trans odd) (f.image Prod.snd).countable) (countable_iff_exists_subset_range.1 (f.image Prod.snd).countable)
  obtain ⟨_, ⟨θ, rfl⟩, -, swap⟩ := Serves.out (K := X.self.C) g ∅ x countable_empty (by simp)
  obtain ⟨c, e⟩ := S.isPlain.5 θ.1
  refine le_trans (G.mono (iSup₂_le fun p m => iSup₂_le fun u i => ?_) (Submodule.map_bot _).le) (G.map_le (act (emb X.self.C _ θ⁻¹.1)) ..)
  rintro _ ⟨ξ, j, rfl⟩
  obtain ⟨n, same⟩ := all ⟨p, m, rfl⟩
  refine ⟨_, Submodule.mem_iSup_of_mem p.1 (Submodule.mem_iSup_of_mem p.2 (Submodule.mem_iSup_of_mem (sub m) (Submodule.mem_iSup_of_mem u
    (Submodule.mem_iSup_of_mem i ⟨_, full _ (ev (ev c)) ξ j, rfl⟩)))), .trans ?_ (congrArg (fun s => mul (S.x s • u) ξ)
      (show emb X.self.C _ θ⁻¹.1 * (od (od p.2) * emb X.self.C _ θ.1) = p.2 by
        rw [show od (od p.2) = _ from (move_move' ..).trans (move _ ⟨p, m, rfl⟩), ← same]
        exact (congrArg _ (swap n).symm).trans ((mul_assoc ..).symm.trans (by simp [← map_mul]))))⟩
  rw [map_mul S.x, mul_smul, h.left (emb X.self.C _ θ⁻¹.1), h.const _ _ i, ← show _ = raise _ from e]
  simp only [map_ev]; rfl

end

theorem IsProduct.turn [Serves K Ψ] [Module Kᵐᵒᵖ N] [Module Kᵐᵒᵖ A] {S : Loom X} {j : 𝚽 →ₒ Ψ} {ρ : Ψ →+* Module.End Kᵐᵒᵖ N} {mul : S.U →+ N →ₗ[Kᵐᵒᵖ] A} {act}
    (h : S.IsProduct (ρ <| j ·) mul act) (g : 𝔖) {J : Type} [Fintype J] {s a : J → X.self.Fn} {u : J → S.gens} {k : J → K} {ξ : J → N}
    (o : ∀ l c, ρ (emb K Ψ (ev (ev (od (ev c))))) (ξ l) = op (ev c) • ξ l) (zero : ∑ l, op (k l) • mul (S.x (od (ev (s l))) • S.x (od (od (a l))) • (u l).1) (ξ l) = 0) :
    ∑ l, op (spare g • k l) • mul (S.x (od (ev (g • s l))) • S.x (od (od (a l))) • (u l).1) (ξ l) = 0 := by
  obtain ⟨val, same, null⟩ := h.exact
  obtain ⟨γ, on, off⟩ : ∃ γ : 𝔖, (∀ t, γ (odd (even t)) = odd (even (g t))) ∧ ∀ t ∉ range (even.trans odd), γ t = t :=
    ⟨_, g.viaEmbedding_apply (even.trans odd), g.viaEmbedding_apply_of_notMem _⟩
  obtain ⟨τ, left, right, fix⟩ := S.turn γ
  have two (J J') (x : X.self.Fn) : moveHom (J.trans J') x = moveHom J' (moveHom J x) := (move_move' ..).symm
  have turn (l) : τ (S.x (od (ev (s l))) • S.x (od (od (a l))) • (u l).1) = S.x (od (ev (g • s l))) • S.x (od (od (a l))) • (u l).1 := by
    have x := smul_moveHom (J := even.trans odd) (J' := even.trans odd) on (s l)
    have y := smul_moveHom (g := 1) (J := odd.trans odd) (J' := odd.trans odd) (fun _ => off _ (by simp)) (a l)
    simp only [two, one_smul] at x y
    rw [left, left, fix _ (u l).2, ← map_smul S.x, ← map_smul S.x]
    exact congr(S.x $x • S.x $y • _)
  refine null _ fun ψ => ?_
  obtain ⟨χ, e⟩ : ∃ χ : S.U →ₗ[𝚽ᵐᵒᵖ] 𝚽, ∀ u, ψ (τ u) = spare (spare γ) • χ u := ⟨⟨⟨fun u => (spare (spare γ))⁻¹ • ψ (τ u), by simp⟩,
    fun c u => by simpa [smul_mul'] using congr((spare (spare γ))⁻¹ • ψ $(right c.unop u))⟩, fun _ => (smul_inv_smul ..).symm⟩
  obtain ⟨θ, unit, swap⟩ := exists_exchange K (γ := spare (spare γ)) (g := g) (J := ((even.trans odd).trans even).trans even) ⟨odd, by simp⟩ (by simp [on]) (fun t no => by
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
    · obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
      exacts [by simp [off t (by simpa using no)], by simp]
    · simp) (fun l => j (χ (S.x (od (ev (s l))) • S.x (od (od (a l))) • (u l).1))) k
  rw [show moveHom _ θ = ev (ev (od (ev θ))) by change _ = move _ (move _ (move _ (move _ θ))); simp only [move_move']; rfl] at swap
  refine (unit.map ev).op.smul_eq_zero.1 (.trans ?_ (congr(ρ (emb K Ψ (ev (ev (od (ev θ))))) (val χ $zero)).trans (by simp)))
  simp only [map_sum, LinearMap.map_smul, Finset.smul_sum, same, ← turn, e]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Module.End.mul_apply, ← map_mul, (swap l).1, map_mul, Module.End.mul_apply, o, LinearMap.map_smul, map_smul j, smul_smul (op _), smul_smul (op _),
    ← MulOpposite.op_mul, ← MulOpposite.op_mul, (swap l).2]

variable {S} {H : (convex P).Convex} (𝕋 : Near.EvenSiteBaseChange X.self) [Module 𝕋.base.Cᵐᵒᵖ N] [Module 𝕋.base.Cᵐᵒᵖ A]

set_option maxHeartbeats 1600000 in
theorem IsProduct.exists_hall_product_free_lattice {j : 𝚽 →ₒ 𝕋.base.Fn} {ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ N} {mul : S.U →+ N →ₗ[𝕋.base.Cᵐᵒᵖ] A} {act} (h : S.IsProduct (ρ <| j ·) mul act)
    (big : 0 ≤ H.1) (closed : Saturated (⊥ : Submodule 𝕋.base.Cᵐᵒᵖ N)) (injects : S.Injects 𝕋.base.C mul j ρ) (same : ∀ s, j (raise s) = 𝕋.change.hom s)
    {W : β → Submodule 𝕋.base.Cᵐᵒᵖ N} (full : ∀ b c, ∀ ξ ∈ W b, ρ (j (emb 𝕂 𝚽 c)) ξ ∈ W b)
    (spans : ∀ b, Rk (W b) (span _ {ξ ∈ W b | ∀ c : 𝕋.base.C, ρ (emb _ _ (ev (ev (od (ev c))))) ξ = op (ev c) • ξ}) = 0) {D : Deg H → β → P → ℝ}
    (bounded : ∀ g : Deg H, ∃ A, IsConvex A ∧ g.1 ≤ A) (M : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (val : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] A)
    (inj : ∀ a, Function.Injective (val a)) (rows : ∀ a, (val a).range = ⨆ b, S.off mul ∅ (W b) (D a b)) (fin : ∀ a, Rk (val a).range ⊥ ≠ ⊤)
    (comm : ∀ {a b : Deg H} {s}, s ∈ X.self.all.sec ↑(b - a) → ∀ v, val b (M.act a b (X.self.all.of (b - a) s) v) = act (od (ev (X.self.fn s))) (val a v)) :
    ∃ (Γ : Bed H 𝕋) (ι : _), Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel M ι ∧ ∀ a v ω, 0 ≤ v.1 ∨ IsConvex v.1 → 0 ≤ ω → Hall Γ.R a v ω := by
  let V := {ξ | ∀ c : 𝕋.base.C, ρ (emb _ _ (ev (ev (od (ev c))))) ξ = op (ev c) • ξ}
  let O (a) := {v | ∃ (s : _) (u : S.gens), ∃ ξ ∈ V, val a v = mul (S.x (od (od s)) • u.1) ξ}
  let pairs (g : 𝔖) : Set (A × A) := {p | ∃ (s a : _) (u : S.gens) (k : 𝕋.base.C), ∃ ξ ∈ V,
    p = (op k • mul (S.x (od (ev s)) • S.x (od (od a)) • u.1) ξ, op (spare g • k) • mul (S.x (od (ev (g • s))) • S.x (od (od a)) • u.1) ξ)}
  obtain ⟨eval, -, faithful⟩ := h.exact
  refine Exists.imp (fun _ => .imp fun _ => And.right) <| Halves.exists_hall_of_free_odd_vectors 𝕋 big M O (fun a _ null v m => inj a ((faithful _ fun ψ =>
    closed.comap (eval ψ ∘ₗ val a) (bot_unique ((Rk.anti_right bot_le).trans null.le)) m).trans (map_zero _).symm))
    (fun a => by simpa only [← Rk.map_eq (inj a), Submodule.map_top, Submodule.map_bot] using fin a) (fun a => ?_) (fun a c v ⟨s, u, ξ, o, e⟩ => inj a ?_)
    (fun b g => (span ℤ (pairs g)).toAddSubgroup.comap ((val b).prodMap (val b)).toAddMonoidHom) (fun b g y m => inj b ?_)
    (fun {a b s} m v ⟨t, u, ξ, o, e⟩ g k => subset_span ⟨X.self.fn s, t, u, k, ξ, o, ?_⟩) fun a b ι J _ _ s c v k m unit zero => inj a ?_
  · have le : (span _ (O a)).map (val a) ≤ (val a).range := LinearMap.map_le_range
    rw [← Rk.map_eq (inj a), Submodule.map_top, ← nonpos_iff_eq_zero, ← ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top (fin a) (Rk.mono_left le))]
    refine le_of_eq_of_le (by simpa [le] using (Rk.sup_left ((span _ (O a)).map (val a)) (val a).range ⊥).symm : _ = Rk (val a).range ⊥) ?_
    rw [rows, add_comm]
    refine (h.gauge_off Rk full _).trans ((Rk.triangle ..).trans (add_le_add (le_of_eq ?_) le_rfl))
    simp only [Rk.iSup_eq_zero]
    refine fun b s m u i => bot_unique ((Rk.anti_right (Submodule.map_span_le .. |>.2 fun ξ j => ?_)).trans ((Rk.map_le ..).trans (spans b).le))
    obtain ⟨v, e⟩ := (rows a).ge (Submodule.mem_iSup_of_mem b (subset_span ⟨od (od s), Over.move_mem_sections_of_mem _ (Over.move_mem_sections_of_mem _ m), by simpa using Nominal.lies _, u, i, ξ, j.1, rfl⟩))
    exact ⟨v, subset_span ⟨s, ⟨u, i⟩, ξ, j.2, e⟩, e⟩
  · rw [comm (s := X.self.const c) (by simpa using Free.const_mem X.self c), map_smul, e, ← h.left, smul_smul, ← map_mul, ← map_mul, (commute_evenEmbedding_oddEmbedding ..).eq, map_mul od,
      Over.fn_const, ← map_ev, ← map_oddEmbedding (emb X.self.C _), h.const _ _ u.2, ← map_smul, ← o]
    simp only [map_ev, map_oddEmbedding, same, 𝕋.change.const]
  · obtain ⟨n, z, p, sum⟩ := Submodule.mem_span_set'.1 m
    choose s a u k ξ o e using (p · |>.2)
    simp only [e, Prod.smul_mk, ← prod_mk_sum] at sum
    obtain ⟨zero, sum⟩ := Prod.mk.inj (show _ = (val b 0, val b y) from sum)
    refine sum.symm.trans (.trans ?_ ((h.turn g (s := s) (a := a) (u := u) (k := k) (ξ := fun l => z l • ξ l) (fun l c => by rw [map_zsmul, o l c, smul_comm])
      (.trans ?_ (zero.trans (map_zero (val b))))).trans (map_zero _).symm)) <;> exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul, smul_comm (z _)]
  · refine (LinearMap.prodMap_apply (val b) (val b) _).trans ?_
    dsimp only
    rw [LinearMap.map_smul, LinearMap.map_smul, comm m, comm (X.self.hasSwaps.copy g m), e, ← h.left, ← h.left,
      show g • X.self.fn s = X.self.fn (g • s) from UltraPower.smul_mk ..]
  choose t u ξ o e using (v · |>.2)
  obtain ⟨B, cv, le⟩ := bounded (b - a)
  replace zero := congrArg (val b) zero
  simp only [map_sum, map_smul, map_zero, comm (m _), e] at zero ⊢
  simpa only [map_smul] using injects (a := t) (c := c) u (fun l => k l • ξ l) cv (fun i => Over.IsCleared.sections_le_of_le le ⟨_, m i, rfl⟩) (by simpa only [same] using! unit)
    (.trans (Finset.sum_congr rfl fun l _ => .trans (Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.map_smul, o l, LinearMap.map_smul, LinearMap.map_smul, h.left]; rfl) Finset.smul_sum.symm) zero)

end FormsAsCovers.Summit.Far.Halves.Loom
