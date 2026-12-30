import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.PolynomialValues

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model Pairing
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

namespace Seeds

variable {Φ U M : Type} [OpField Φ] [AddCommGroup U] [Module Φᵐᵒᵖ U] [AddCommGroup M] [Module Φᵐᵒᵖ M] {A W : Submodule Φᵐᵒᵖ U}

structure IsHull (A W : Submodule Φᵐᵒᵖ U) (π : U →ₗ[Φᵐᵒᵖ] M) : Prop where
  le : W ≤ π.ker
  ker : Rk (A ⊓ π.ker) W = 0
  dense : Rk ⊤ (A.map π) = 0

theorem exists_through' {V : Type} [AddCommGroup V] [Module Φᵐᵒᵖ V] [IsLat Φ M] (f : U →ₗ[Φᵐᵒᵖ] V) (g : U →ₗ[Φᵐᵒᵖ] M) (h : ∀ x ∈ A, f x = 0 → g x = 0) :
    ∃ T : V →ₗ[Φᵐᵒᵖ] M, ∀ x ∈ A, T (f x) = g x := by
  obtain ⟨n, p, i, -, -, e⟩ := Module.Finite.exists_comp_eq_id_of_projective Φᵐᵒᵖ M
  let o := MulOpposite.opLinearEquiv Φᵐᵒᵖ (M := Φ)
  choose π k using fun j => Global.Charts.exists_through (X := A) f (o.symm ∘ₗ .proj j ∘ₗ i ∘ₗ g) fun x m z => by simp [h x m z]
  exact ⟨p ∘ₗ .pi (o ∘ₗ π ·), fun x m => .trans (congrArg p (funext fun j => by simp [k j x m])) congr($e (g x))⟩

theorem exists_isHull (fin : Rk A W ≠ ∞) : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module Φᵐᵒᵖ M) (_ : IsLat Φ M) (π : U →ₗ[Φᵐᵒᵖ] M), IsHull A W π := by
  obtain ⟨n, l⟩ := ENNReal.exists_nat_gt fin
  obtain ⟨ι, null⟩ := Model.exists_embedding (K := Φ) (M := A.map W.mkQ) (n := n) (by rw [Rk.top_bot_subtype, Rk.map_bot, W.ker_mkQ]; exact l.le)
  let N := Rk.closure ι.range
  have : IsLat Φ N := .of_fg (Saturated.fg (Rk.closed_closure _))
  obtain ⟨T, e⟩ := exists_through' (A := ⊤) (A.map W.mkQ).subtype (ι.codRestrict N fun x => Rk.le_closure _ ⟨x, rfl⟩) fun x _ z => by rw [show x = 0 from Subtype.ext z, map_zero]
  refine ⟨N, _, _, this, T ∘ₗ W.mkQ, fun w m => by simp [(Submodule.Quotient.mk_eq_zero W).2 m], le_zero_iff.1 ?_, le_zero_iff.1 ?_⟩
  · refine (Rk.anti_right W.ker_mkQ.le).trans ((Rk.map_bot ..).ge.trans (le_trans (Rk.mono ?_ (by simp)) ((Rk.map_le (A.map W.mkQ).subtype ..).trans null.le)))
    rintro _ ⟨x, ⟨m, z⟩, rfl⟩
    exact ⟨⟨_, x, m, rfl⟩, congrArg Subtype.val ((e ⟨_, x, m, rfl⟩ trivial).symm.trans z), rfl⟩
  · refine le_trans (Rk.anti_right ?_) ((Rk.top_comap_subtype N _).trans (Rk.closure_self _)).le
    rintro y ⟨⟨_, x, m, rfl⟩, k⟩
    exact ⟨x, m, (e ⟨_, x, m, rfl⟩ trivial).trans (Subtype.ext k)⟩

namespace IsHull

variable {π : U →ₗ[Φᵐᵒᵖ] M} (h : IsHull A W π) {Y Y' : Submodule Φᵐᵒᵖ U}
include h

theorem Rk_le (Y Y') : Rk (Y.map π) (Y'.map π) ≤ Rk Y (Y' ⊔ W) := by grw [Rk.map_map, h.le]

theorem le_Rk (a : Y ≤ A) (b : Y' ≤ A) : Rk Y (Y' ⊔ W) ≤ Rk (Y.map π) (Y'.map π) := by
  grw [Rk.map_map, Rk.triangle Y ((Y' ⊔ π.ker) ⊓ A), Rk.inf_le_add, Rk.eq_zero a, sup_inf_assoc_of_le _ b, Rk.sup_sup, inf_comm, h.ker]; simp

variable [IsLat Φ M]

theorem ext {f g : Module.End Φᵐᵒᵖ M} (e : ∀ u ∈ A, f (π u) = g (π u)) : f = g := sub_eq_zero.1 <| LinearMap.ker_eq_top.1 <| top_le_iff.1 <|
  Model.eq_zero_of_null h.dense (Submodule.map_le_iff_le_comap.2 fun u m => by simp [e u m])

theorem exists_lift {f : Module.End Φᵐᵒᵖ U} (k : W.map f ≤ W) : ∃ T : Module.End Φᵐᵒᵖ M, ∀ u ∈ A, T (π u) = π (f u) :=
  exists_through' π (π ∘ₗ f) fun _ m z => Model.eq_zero_of_null (f := π ∘ₗ f) h.ker (fun w i => h.le (k ⟨w, i, rfl⟩)) ⟨m, z⟩

end IsHull

theorem isUnit_of_dense [IsLat Φ M] {f : Module.End Φᵐᵒᵖ M} (h : Rk (⊤ : Submodule Φᵐᵒᵖ M) ⊥ ≤ Rk f.range ⊥) : IsUnit f := (Module.End.isUnit_iff f).2
  ⟨LinearMap.ker_eq_bot.1 (le_bot_iff.1 (QuaternionForms.saturated_bot (le_zero_iff.1 (ENNReal.le_of_add_le_add_left (Rk.ne_top f.range ⊥) (by rwa [Rk.range_add_ker, add_zero]))))),
    LinearMap.range_eq_top.1 (by simpa using QuaternionForms.saturated_bot.sup_of_field (Submodule.fg_range f) (Rk_eq_zero_of_le le_top (Rk.ne_top _ _) h))⟩

end Seeds

namespace Fibration.Seed

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (Z : B.Seed) (S : B.Square) {D : P → ℝ} {t : ℝ}

local notation "𝔽" => X.self.Fn
local notation "Φ" => UltraPower X.F tripleUltrafilter
local notation "𝔼" => UltraPower S.G tripleUltrafilter

theorem _root_.FormsAsCovers.Summit.Diagonal.move_mem_sections {s : 𝔽} (J) (m : s ∈ secs X D) : move J s ∈ secs X D := let ⟨γ, e⟩ := exists_move_eq J s; e ▸ smul_mem_sections₃ γ m

def inner : 𝔼 →+* Module.End Φᵐᵒᵖ (Z.AmbientModule₂ S) := (Module.toModuleEnd _ _).comp (ev.comp (ev : 𝔼 →+* 𝔼))

theorem inner_apply (f u) : Z.inner S f u = ev (ev f) • u := rfl

theorem inner_raise (f : S.E) : Z.inner S (raise f) = (Z.pairing S).act (ev f) := LinearMap.ext fun u => congrArg (ev · • u) (map_ev raise f).symm

theorem _root_.FormsAsCovers.Summit.Diagonal.Fibration.Square.raise_y (s : 𝔽) : raise (twice S.y s) = emb Φ 𝔼 (raise s) := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s; rw [twice_mk, raise_mk, raise_mk, emb_mk]

theorem inner_y (c : IsConvex D) (φ) {u} (m : u ∈ (Z.pairing S).gen D) : Z.inner S (emb Φ 𝔼 φ) u ∈ (Z.pairing S).gen D := by
  refine Global.Charts.map_mem_cl (Rk.le_closure_iff.2 ((Z.isPlain S).fresh (B := range od) (fun A f => (exists_move_on odd f.countable).imp fun _ e a m => ⟨a, e a m⟩)
    (Z.finite_gen S c)) m) _ (span_le (p := ((Z.pairing S).gen D).comap _).2 ?_)
  rintro _ ⟨_, ⟨i, a, rfl⟩, v, m, rfl⟩
  refine mem_of_eq_of_mem (s := ((Z.pairing S).gen D : Set (Z.AmbientModule₂ S))) ?_ (Submodule.smul_mem _ (op (ev (ev (ev φ)))) (lat_subset (S := Z.pairing S)
    ⟨_, i, v, (Z.isPlain S).subset_seed m, rfl⟩))
  obtain ⟨⟨z, -, rfl⟩, φ, rfl⟩ := And.intro m (UltraPower.mk_surjective _ φ)
  change ev (ev (emb Φ 𝔼 _)) • ev (raise (twice S.x (od a))) • Z.vec S _ = _ • ev (raise (twice S.x (od a))) • Z.vec S _
  rw [← smul_comm _ (op _), map_oddEmbedding, map_oddEmbedding, smul_smul, ((commute_evenEmbedding_oddEmbedding ..).map ev).eq, mul_smul]
  simp only [emb_mk, ev_mk, S.mk_smul_vec, S.op_vec, map_ev, x_rest, (Free.rest_spec _ _).2.2.eq]

theorem inner_y_all (φ) {u} (m : u ∈ (Z.pairing S).all) : Z.inner S (emb Φ 𝔼 φ) u ∈ (Z.pairing S).all :=
  Global.Charts.map_mem_cl m _ (iSup₂_le (a := (Z.pairing S).all.comap _) fun _ c _ m => gen_le_all c (Z.inner_y S c φ m))

variable {S} {M : Type} [AddCommGroup M] [Module (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ M]

structure Lifts (π : Z.AmbientModule₂ S →ₗ[Φᵐᵒᵖ] M) (f : 𝔼) (T : Module.End Φᵐᵒᵖ M) : Prop where
  mem {u} : u ∈ (Z.pairing S).all → Z.inner S f u ∈ (Z.pairing S).all
  eq {u} : u ∈ (Z.pairing S).all → T (π u) = π (Z.inner S f u)

structure Shows {C : S.Slight} (H : C.Action) (W : Submodule Φᵐᵒᵖ (Z.AmbientModule₂ S)) (π : Z.AmbientModule₂ S →ₗ[Φᵐᵒᵖ] H.M) : Prop extends IsHull (Z.pairing S).all W π where
  x {s} : s ∈ allDegreeSections X → Z.Lifts π (raise (twice S.x s)) (H.x s)
  y (φ) : Z.Lifts π (emb Φ 𝔼 φ) (H.y φ)

variable {Z} {π : Z.AmbientModule₂ S →ₗ[(UltraPower X.F tripleUltrafilter)ᵐᵒᵖ] M} {f g : UltraPower S.G tripleUltrafilter} {U V : Module.End (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ M}

namespace Lifts

theorem one : Z.Lifts π 1 1 := ⟨by simp, by simp⟩

theorem zero : Z.Lifts π 0 0 := ⟨by simp, by simp⟩

theorem mul (a : Z.Lifts π f U) (b : Z.Lifts π g V) : Z.Lifts π (f * g) (U * V) := ⟨fun m => by simpa using a.mem (b.mem m), fun m => by simp [b.eq m, a.eq (b.mem m)]⟩

theorem add (a : Z.Lifts π f U) (b : Z.Lifts π g V) : Z.Lifts π (f + g) (U + V) := ⟨fun m => by simpa using add_mem (a.mem m) (b.mem m), fun m => by simp [a.eq m, b.eq m]⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → 𝔼} {U : ι → _} (h : ∀ i ∈ s, Z.Lifts π (f i) (U i)) : Z.Lifts π (∑ i ∈ s, f i) (∑ i ∈ s, U i) := by
  simpa only [Finset.sum_attach] using Finset.sum_hom_rel (r := Z.Lifts π) (s := s.attach) (f := fun i : s => f i) (g := fun i : s => U i) zero fun i _ _ => (h i i.2).add

theorem le {Y} (h : Z.Lifts π f U) (l : Y ≤ (Z.pairing S).all) : Y.map (Z.inner S f) ≤ (Z.pairing S).all := Submodule.map_le_iff_le_comap.2 fun _ m => h.mem (l m)

theorem map {Y} (h : Z.Lifts π f U) (l : Y ≤ (Z.pairing S).all) : (Y.map (Z.inner S f)).map π = (Y.map π).map U :=
  SetLike.coe_injective (by simp only [Submodule.map_coe, image_image]; exact image_congr fun u m => (h.eq (l m)).symm)

end Lifts

section

variable [IsLat (UltraPower X.F tripleUltrafilter) M] {T : (Z.pairing S).Contacts} (J : T.Point t)

omit [IsLat (UltraPower X.F tripleUltrafilter) M] in
theorem lies_off {F : Type} [OpField F] (f : F) : Lies J.Tᶜ (ev f) := (lies_ev f).mono fun _ e m => disjoint_halves.notMem_of_mem_left e (J.subset m)

variable (h : IsHull (Z.pairing S).all ((Z.pairing S).ideal J.N) π)
include h

theorem Lifts.unique (a : Z.Lifts π f U) (b : Z.Lifts π g V) (e : f = g) : U = V := h.ext fun _ m => by rw [a.eq m, b.eq m, e]

theorem exists_lifts (k : ∀ u ∈ (Z.pairing S).all, Z.inner S f u ∈ (Z.pairing S).all) : ∃ U, Z.Lifts π f U := by
  refine (h.exists_lift (f := Z.inner S f) ?_).imp fun _ e => ⟨k _, e _⟩
  simp only [Pairing.ideal, Submodule.map_iSup]
  refine iSup₂_mono fun g m => Submodule.map_le_iff_le_comap.2 (Submodule.map_le_iff_le_comap.2 fun u i => ⟨_, k u i, ?_⟩)
  change ev (raise g) • ev (ev f) • u = ev (ev f) • ev (raise g) • u
  rw [smul_smul, ((commute_of_lies (raise.lies_iff.2 (J.lies g m)) (lies_off J f)).map ev).eq, mul_smul]

theorem Lifts.isUnit {σ : 𝔽ˣ} (l : Z.Lifts π (raise (twice S.x σ)) U) (m : σ.1 ∈ allDegreeSections X) : IsUnit U := by
  refine isUnit_of_dense (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
  obtain ⟨⟨δ, pos, k⟩, D, c, i⟩ := And.intro (J.modulus (NNReal.coe_pos.2 p)) m
  have := k ⟨.map (ev : 𝔽 →+* 𝔽).toMonoidHom σ, 1, ∅, finite_empty, _, Divisors.sup_mem c convex_zero, sections_mono₂ le_sup_left (move_mem_sections even i), one_mem_secs_of_nonneg le_sup_right,
    empty_subset _⟩ ⟨⟨lies_off J _, (lying 𝔽 _).one_mem⟩, by simp⟩ (T.mono pos.le le_rfl T.empty)
  simp only [Rule.val_den, Units.val_one, map_one, mul_one, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_ev, ENNReal.ofReal_coe_nnreal] at this
  rw [← Z.inner_raise S] at this
  grw [Rk.triangle ⊤ _ ⊥, h.dense, zero_add, Rk.map_bot, ← h.le, this, h.le_Rk (l.le le_rfl) (by simp [Pairing.ideal]), l.map le_rfl, LinearMap.map_le_range, Rk.anti_right bot_le]

omit [IsLat (UltraPower X.F tripleUltrafilter) M] in
theorem exists_small {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, ∀ (N : Set (S.E × Module.End Φᵐᵒᵖ M)) D, N.Finite → IsConvex D → 0 ≤ D → T.Slight δ (Prod.fst '' N) →
    (∀ p ∈ N, Z.Lifts π (raise p.1) p.2 ∧ p.1 ∈ (Z.pairing S).poly D D) → Rk (⨆ p ∈ N, p.2.range) ⊥ ≤ .ofReal ε := by
  obtain ⟨δ, z, k⟩ := J.exists_ker_le (Z.isFree S) p
  refine ⟨δ, z, fun N D f c pos slight l => ?_⟩
  obtain ⟨γ, e⟩ := exists_move_on even (f.image Prod.fst).countable
  let q : (Z.pairing S).Rule := ⟨1, 1, ev '' (Prod.fst '' N), (f.image _).image _, D, c, one_mem_secs_of_nonneg pos, one_mem_secs_of_nonneg pos,
    image_subset_iff.2 (image_subset_iff.2 fun p m => mem_of_eq_of_mem (s := ((Z.pairing S).poly D D : Set S.E)) (e _ ⟨p, m, rfl⟩) (copy_mem_poly γ (l p m).2))⟩
  replace k := k q ⟨⟨(lying 𝔽 _).one_mem, (lying 𝔽 _).one_mem⟩, forall_mem_image.2 fun _ _ => lies_off J _⟩ (T.mono le_rfl (image_congr e).le (T.copy γ slight))
  refine le_trans ((Rk.triangle ..).trans (add_le_of_nonpos_of_le (le_of_eq ?_) ((Rk.map_bot ..).trans_le (Rk.anti_right h.le)))) k
  simp only [Rk.iSup_eq_zero]
  refine fun p m => le_zero_iff.1 (le_trans (Rk.mono p.2.range_eq_map.le ?_) ((Rk.map_le p.2 ..).trans h.dense.le))
  rintro _ ⟨_, ⟨u, i, rfl⟩, rfl⟩
  refine ⟨_, ⟨(l p m).1.mem i, Submodule.mem_sup_left (le_image (mem_image_of_mem _ (mem_image_of_mem _ m)) ⟨u, i, ?_⟩)⟩, ((l p m).1.eq i).symm⟩
  simp [inner_raise, Rule.val_den, q]

end

theorem exists_shows (C : S.Slight) {T : (Z.pairing S).Contacts} (same : T.Slight = C.Exact) (J : T.Point t) : ∃ (H : C.Action) (π : _), Z.Shows H ((Z.pairing S).ideal J.N) π := by
  obtain ⟨M, _, _, _, π, h⟩ := exists_isHull (J.finite (Z.isFree S))
  choose ρ my using fun φ => exists_lifts J h fun _ => Z.inner_y_all S φ
  choose! x mx using fun s (m : s ∈ allDegreeSections X) => exists_lifts J h (f := raise (twice S.x s)) fun u i => by
    obtain ⟨D, c, m⟩ := m
    rw [inner_raise, ← map_ev]; exact x_ring (S := Z.pairing S) c (move_mem_sections even m) _ i
  obtain ⟨y, rfl⟩ : ∃ y : Φ →+* Module.End Φᵐᵒᵖ M, ⇑y = ρ := ⟨.mk' ⟨⟨ρ, (my 1).unique J h .one (map_one _)⟩, fun a b => (my _).unique J h ((my a).mul (my b)) (map_mul ..)⟩
    fun a b => (my _).unique J h ((my a).add (my b)) (map_add ..), rfl⟩
  suffices C.Acts (allDegreeSections X) x y from let ⟨e, acts, eq⟩ := this.exists_tight; ⟨⟨M, e, y, acts⟩, π, h, fun m => by simpa only [eq m] using mx _ m, my⟩
  refine ⟨fun a b => (mx _ (mul_mem a b)).unique J h ((mx _ a).mul (mx _ b)) (by simp only [map_mul]), fun m => (mx _ m).isUnit J h m, fun {a φ} m ap =>
    ((mx a m).mul (my φ)).unique J h ((my φ).mul (mx a m)) (raise.apart ((twice S.x).apart ((emb Φ 𝔼).apart ap.symm).symm)).commute,
    fun p => (exists_small J h p).imp fun δ k => ⟨k.1, fun N sub f slight => ?_⟩⟩
  have this (p) (m : p ∈ N) : ∀ᶠ n : ℕ in atTop, Z.Lifts π (raise p.1) p.2 ∧ p.1 ∈ (Z.pairing S).poly ((n : ℝ) • majorant) ((n : ℝ) • majorant) := by
    refine AddSubmonoid.closure_induction (forall_mem_image2.2 fun a ⟨D, c, i⟩ b ⟨_, e, j⟩ => ?_) (by simp [Lifts.zero])
      (fun p q _ _ a b => (a.and b).mono fun _ h => ⟨by simpa using h.1.1.add h.2.1, add_mem h.1.2 h.2.2⟩) (sub m)
    exact ((eventually_le_majorant c).and (eventually_le_majorant e)).mono fun _ l =>
      ⟨by rw [map_mul, S.raise_y]; exact (mx a ⟨D, c, i⟩).mul (my _), AddSubmonoid.subset_closure ⟨a, sections_mono₂ l.1 i, b, sections_mono₂ l.2 j, rfl⟩⟩
  obtain ⟨n, poly⟩ := (f.eventually_all.2 this).exists
  exact k.2 N _ f (convex_majorant n) (smul_nonneg n.cast_nonneg (majorant_pos · |>.le)) (same ▸ slight) poly

end Fibration.Seed

end FormsAsCovers.Summit.Diagonal
