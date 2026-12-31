import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.GenericFlag
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ProductFreeLattice

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Seeds PartialClassEmbedding Robustness.Values
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (spare)
open Submodule (span subset_span)
open scoped ENNReal

theorem gauge_is_Rk {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (U W : Submodule Kᵐᵒᵖ V) : ParametrisedFamilies.gauge Kᵐᵒᵖ U W = Rk U W :=
  (Rk.top_bot_subtype (U.map W.mkQ)).trans (by rw [Rk.map_bot, Submodule.ker_mkQ])

def eachTerm {K F K' F' : Type} [OpField K] [OpField F] [Consts K F] [OpField K'] [OpField F'] [Consts K' F'] (c : Change K F K' F') :
    Change (UltraPower K late) (UltraPower F late) (UltraPower K' late) (UltraPower F' late) where
  j := UltraPower.map late c.j
  hom := UltraPower.map late c.hom
  const := (UltraPower.mk_surjective late).forall.2 fun a => by simp only [emb_mk, UltraPower.map_mk, c.const]
  shadow := (UltraPower.mk_surjective late).forall.2 fun a s ε p => by
    classical
    choose z e using fun x : UltraPower F late => UltraPower.mk_surjective late x
    choose b large small using fun i => c.shadow (a i) (s.image (z · i)) ε p
    refine ⟨.mk late b, le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) ((UltraPower.tendsto_rank ..).add_const ε) large, fun x m => ?_⟩
    rw [← e x, emb_mk, emb_mk, UltraPower.map_mk, ← map_mul, ← map_mul]
    exact le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) ((UltraPower.tendsto_rank ..).add_const ε) fun i => small i _ (Finset.mem_image_of_mem (z · i) m)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d}

abbrev flatGroundFieldEmbedding (Y : X.Over) : Near.EvenSiteBaseChange X.self := letI c : Change X.self.C X.self.Fn Y.flat.C Y.flat.Fn := eachTerm (eachTerm Y.flat.change)
  ⟨Y.flat, c, fun s => twice_mk Y.flat.change.hom fun _ => s, c.j.toRingHom, map_ev c.j, c.j.lies_iff.2⟩

variable (X) in
structure TrueValuedModule where
  Y : X.Over
  N : Type
  [group : AddCommGroup N]
  [module : Module Y.flat.Cᵐᵒᵖ N]
  closed : Saturated (⊥ : Submodule Y.flat.Cᵐᵒᵖ N)
  y : UltraPower X.F tripleUltrafilter →+* Module.End Y.flat.Cᵐᵒᵖ N
  ρ : Y.flat.Fn →+* Module.End Y.flat.Cᵐᵒᵖ N
  j : UltraPower X.F tripleUltrafilter →ₒ Y.flat.Fn
  terms (z) : j (.mk tripleUltrafilter z) = mk₃ (Y.embed <| Y.change.hom <| z ·)
  same : ρ.comp j.toRingHom = y

namespace TrueValuedModule
variable (A : TrueValuedModule X) {h : (convex P).Convex}

attribute [instance] group module

abbrev host : MatrixSequenceModule X := ⟨_, A.N, A.y⟩

structure Odd (wide : ℕ → Set (UltraPower X.F tripleUltrafilter)) (U : Submodule A.Y.flat.Cᵐᵒᵖ A.N) : Prop where
  full : A.host.Full U
  finite (n) : ParametrisedFamilies.gauge _ (⨆ s ∈ wide n, U.map (A.y s)) ⊥ ≠ ∞
  spans : Rk U (span _ {ξ ∈ U | ∀ c, A.ρ (emb A.Y.flat.C _ (ev (ev (ev c)))) ξ = op (ev c) • ξ}) = 0

theorem j_raise (s) : A.j (raise s) = (flatGroundFieldEmbedding A.Y).change.hom s := by
  obtain ⟨z, rfl⟩ := mk₂_surjective s
  rw [raise_mk, A.terms]; exact (twice_mk A.Y.flat.change.hom z).symm

variable {A} (F : A.host.Cover h)

instance : Module A.Y.flat.Cᵐᵒᵖ F.V := F.module

theorem keeps (U) (e : Deg h) : Keeps (X.self.all.deg h) ((IsAction.of F.u).exact h 1).hom fun D => F.of U (D + e) :=
  (IsAction.keeps _).2 fun _ _ _ m => F.lattice _ _ (by simpa using! fn_mem m)

def turned (g : 𝔖) : AddSubgroup (F.V × F.V) where
  carrier := {v | ∀ p q : F.V →ₗ[A.Y.flat.Cᵐᵒᵖ] A.N, (∀ f ∈ F.odd, ∀ s, ∃ a, p ∘ₗ F.u s ∘ₗ f = A.y a ∧ q ∘ₗ F.u (g • s) ∘ₗ f = A.y (spare (spare (spare g)) • a)) →
    ∀ᶠ L : Finset (A.Y.flat.Fn × A.Y.flat.C) in Filter.atTop, ∀ θ, letI Θ := emb A.Y.flat.C A.Y.flat.Fn (ev (ev (ev θ)))
      (∀ x ∈ L, Θ * x.1 = spare (spare (spare g)) • x.1 * Θ ∧ ev θ * x.2 = spare g • x.2 * ev θ) → A.ρ Θ (p v.1) = op (ev θ) • q v.2}
  zero_mem' := by simp
  add_mem' a b p q h := ((a p q h).and (b p q h)).mono fun _ k θ e => by simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, k.1 θ e, k.2 θ e]
  neg_mem' a p q h := (a p q h).mono fun _ k θ e => by simp only [Prod.fst_neg, Prod.snd_neg, map_neg, smul_neg, k θ e]

theorem turned_zero {g v} (m : (0, v) ∈ turned F g) : v = 0 := F.turn g v fun p q h => by
  obtain ⟨L, k⟩ := (m p q h).exists
  obtain ⟨θ, unit, swap⟩ := Far.Halves.Loom.exists_exchange A.Y.flat.C (γ := spare (spare (spare g))) (g := g) (J := (TestsBoundedBy.even.trans TestsBoundedBy.even).trans TestsBoundedBy.even)
    ⟨TestsBoundedBy.odd, by simp⟩ (by simp) (fun t no => by
      iterate 3 (obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := (TestsBoundedBy.even_or_odd t).symm; · simp)
      simp at no) (fun x : L => x.1.1) (·.1.2)
  rw [show moveHom _ θ = ev (ev (ev θ)) by change _ = QuaternionForms.move _ (QuaternionForms.move _ (QuaternionForms.move _ θ)); simp only [move_twice]; rfl] at swap
  exact (unit.map ev).op.smul_eq_zero.1 ((k θ fun x m => swap ⟨x, m⟩).symm.trans (by simp))

theorem mem_turned {f ξ} (m : f ∈ F.odd) (o : ∀ c, A.ρ (emb A.Y.flat.C _ (ev (ev (ev c)))) ξ = op (ev c) • ξ) (g : 𝔖) (k : A.Y.flat.C) (s) :
    (op k • F.u s (f ξ), op (spare g • k) • F.u (g • s) (f ξ)) ∈ turned F g := fun p q h => by
  obtain ⟨a, x, y⟩ := h f m s
  rw [← A.same] at x y
  refine (Filter.eventually_ge_atTop {(A.j a, k)}).mono fun L l θ swap => ?_
  replace swap := swap _ (l (Finset.mem_singleton_self _))
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, show p (F.u s (f ξ)) = A.ρ (A.j a) ξ from LinearMap.congr_fun x ξ,
    show q (F.u (g • s) (f ξ)) = A.ρ (A.j _) ξ from LinearMap.congr_fun y ξ, ← Module.End.mul_apply, ← map_mul, swap.1, map_mul, Module.End.mul_apply, o, LinearMap.map_smul,
    map_smul A.j, smul_smul (op _), smul_smul (op _), ← MulOpposite.op_mul, ← MulOpposite.op_mul, swap.2]

set_option maxHeartbeats 800000 in
theorem exists_freeCoverSubspace_hall [NeZero d] {wide U} (odd : A.Odd wide U) (big : 0 ≤ h.1) (fin : ∀ D, ParametrisedFamilies.gauge _ (F.of U D) ⊥ ≠ ∞) (e) :
    ∃ (Γ : Bed h (flatGroundFieldEmbedding A.Y)) (ι : _), Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel (keeps F U e).mod ι ∧ ∀ a v ω, 0 ≤ v.1 → 0 ≤ ω → Hall Γ.R a v ω := by
  have dense (D) := F.dense D odd.full
  simp only [gauge_is_Rk] at fin dense
  have act {a b : Deg h} {s} (m : s ∈ X.self.all.sec ↑(b - a)) (v) : ((keeps F U e).mod.act a b (X.self.all.of (b - a) s) v).1 = F.u (X.self.fn s) v.1 :=
    LinearMap.congr_fun ((congrArg _ (DirectSum.decompose_of_mem_same (X.self.all.deg h) (Tests.Filtration.of_mem (b - a) s))).trans (IsAction.hom_of _ m)) v.1
  refine Far.Halves.exists_freeCoverSubspace_hall_of_odd_span (flatGroundFieldEmbedding A.Y) big (keeps F U e).mod
    (fun _ => {v | ∃ (f : F.odd) (ξ : A.N), (∀ c, A.ρ (emb A.Y.flat.C _ (ev (ev (ev c)))) ξ = op (ev c) • ξ) ∧ v.1 = f.1 ξ})
    (fun a _ null v m => Subtype.ext (F.turn 1 _ fun _ f _ => A.closed.comap (f ∘ₗ (F.of U (a + e)).subtype) (bot_unique ((Rk.anti_right bot_le).trans null.le)) m))
    (fun a => (Rk.top_bot_subtype _).trans_ne (fin _)) (fun a => ?_) (fun a c v ⟨f, ξ, o, eq⟩ => Subtype.ext ?_)
    (fun b g => (turned F g).comap ((F.of U (b + e)).subtype.prodMap (F.of U (b + e)).subtype).toAddMonoidHom) (fun _ _ _ m => Subtype.ext (turned_zero F m))
    (fun {a b s} m v ⟨f, ξ, o, eq⟩ g k => ?_) fun a b ι J _ _ s c v k m unit zero => Subtype.ext ?_
  · have le : ⨆ (f) (_ : f ∈ F.odd ∧ U.map f ≤ F.of U (a + e)), U.map f ≤ F.of U (a + e) := iSup₂_le fun _ => And.right
    have null := ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (fin _) (Rk.mono_left le)) ((Rk.add_of_le le bot_le).trans_le ((dense _).trans (zero_add _).ge))
    rw [← Rk.map_eq (F.of U (a + e)).injective_subtype, Submodule.map_subtype_top]
    refine bot_unique ((Rk.triangle ..).trans (add_nonpos null (Rk.iSup_eq_zero.2 fun f => Rk.iSup_eq_zero.2 fun m => ?_).le))
    refine bot_unique ((Rk.anti_right ((Submodule.map_span_le ..).2 fun ξ x => ?_)).trans ((Rk.map_le f ..).trans odd.spans.le))
    exact ⟨⟨_, m.2 ⟨ξ, x.1, rfl⟩⟩, subset_span ⟨⟨f, m.1⟩, ξ, x.2, rfl⟩, rfl⟩
  · refine (act (by simpa using Free.const_mem X.self c) v).trans (.trans ?_ (congrArg (op (ev ((flatGroundFieldEmbedding A.Y).change.j (.mk late c))) • ·) eq).symm)
    rw [eq, Model.Over.fn_const, F.const f f.2, ← map_smul, ← o]
    refine congrArg f.1 ((LinearMap.congr_fun (RingHom.congr_fun A.same _) ξ).symm.trans (congrArg (A.ρ · ξ) ((A.j_raise _).trans ?_)))
    rw [(flatGroundFieldEmbedding A.Y).change.const]; simp only [map_ev]
  · have := mem_turned F f.2 o g k (X.self.fn s)
    rwa [← eq, show g • X.self.fn s = X.self.fn (g • s) from UltraPower.smul_mk .., ← act m v, ← act (X.self.hasSwaps.copy g m) v] at this
  choose f ξ o eq using (v · |>.2)
  obtain ⟨D, cv, le⟩ := Model.exists_convex_ge (b - a)
  replace zero := congrArg (F.of U (b + e)).subtype zero
  change (F.of U (a + e)).subtype _ = 0
  simp only [map_sum, map_smul, map_zero, Submodule.subtype_apply, act (m _), eq] at zero ⊢
  simpa only [map_smul] using F.injects (s := (X.self.fn <| s ·)) (c := c) f (fun l => k l • ξ l)
    ⟨A.terms, ⟨_, cv, fun i => Model.Over.IsCleared.sections_le_of_le le ⟨_, m i, rfl⟩⟩, by simpa only [j_raise] using unit⟩ A.same
    (by simpa only [LinearMap.map_smul, o, Finset.smul_sum] using zero)

end TrueValuedModule

end FormsAsCovers.Summit.Diagonal
