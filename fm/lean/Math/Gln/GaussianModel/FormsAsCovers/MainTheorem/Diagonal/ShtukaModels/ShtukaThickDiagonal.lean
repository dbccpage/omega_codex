import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TorusRationalValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ShtukaField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.UniversalSystems

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Dense (SquareField Thin)
open FormsAsCovers.Blur.True (Close)
open Grand.Limit (IsConvex)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

section
variable {k Ω L F : Type} [OpField k] [OpField Ω] [OpField L] [OpField F] [Consts k F] [Consts Ω F] [Consts L F] {s N : Set F} {ε Λ : ℝ}

theorem Under.enlarge (h : Under k ε N s) (l : range (emb k F) ⊆ range (emb L F)) : Under L ε N s := by simpa using h.map (K := L) (.id F) fun a => l ⟨a, rfl⟩

theorem excess_ideal {g u : F} (reg : g * u * g = g) : excess k Λ N (ideal k g) = excess k Λ (((1 - g * u) * ·) '' N) ∅ := by
  have zero {A B : Set F} (h : A ⊆ span kᵐᵒᵖ B) : excess k Λ A B ≤ 0 := (excess_le_norm (y := 0) (h.trans fun _ => Submodule.mem_sup_left)).trans norm_zero.le
  refine le_antisymm (le_excess fun y r z l => excess_le z (le_trans ?_ l)) ?_
  · rw [show span kᵐᵒᵖ (((1 - g * u) * ·) '' N) = _ from Submodule.span_image (lmul k (1 - g * u)), Rk.map_left]
    exact Rk.anti_right fun a m => Submodule.mem_sup.2 ⟨g * (u * a), by simp, (1 - g * u) * a, by simpa using m, by noncomm_ring⟩
  grw [excess_triangle _ (((1 - g * u) * ·) '' ideal k g), excess_lmul, zero (B := ∅) (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; simp [← mul_assoc, sub_mul, reg]), add_zero]

theorem excess_descends [Serves k F] (const : range (emb k F) ⊆ range (emb Ω F)) (le : range (emb Ω F) ⊆ range (emb L F)) (copy : ∀ g : 𝔖, ∀ a ∈ s, g • a ∈ s)
    (base : range (emb Ω F) ⊆ s) (shadow : ∀ S : Set F, S.Finite → S ⊆ field s → ∀ t : L, ∃ b : Ω, ‖b‖ = ‖t‖ ∧ ∀ a ∈ S, ‖a * emb Ω F b‖ ≤ ‖a * emb L F t‖)
    (h : Under k ε N (field s)) (f : N.Finite) (pos : 0 < Λ) {g} (m : g ∈ N) : excess Ω Λ N (ideal Ω g) ≤ excess L Λ N (ideal L g) + 2 * ε := by
  obtain ⟨_, w, ⟨d, rfl⟩, small, h⟩ := h
  choose! b mem near using h
  replace mem (a m) : b a ∈ field s :=
    Submodule.span_induction (fun _ => id) (zero_mem _) (fun _ _ _ _ => add_mem) (fun _ _ _ x => mul_mem x (subset_field s (base (const ⟨_, rfl⟩)))) (mem a m)
  have step (K : Type) [OpField K] [Consts K F] (d w : F) (p q : F → F) (h : ∀ a ∈ N, w ∣ d * q a - p a) :
      excess K Λ (p '' N) (ideal K (p g)) ≤ excess K Λ (q '' N) (ideal K (q g)) + ‖w‖ := sub_le_iff_le_add.1 <| le_excess fun y r z l => by
    obtain ⟨v, a, b, n⟩ := exists_gcd (d * y) w
    have low (x m) : d * q x - p x ∈ span Kᵐᵒᵖ (ideal K (p g) : Set F) ⊔ ideal K v := Submodule.mem_sup_right ((Dvd.intro _ b).trans (h x m))
    refine sub_le_iff_le_add.2 ((excess_le (y := v) z (l.trans' ((Rk.map_le (lmul K d) ..).trans' (((Rk.sup_self ..).le.trans (Rk.anti_right ?_)).trans'
      (Rk.mono_left (span_le.2 (forall_mem_image.2 fun x m => Submodule.mem_sup.2 ⟨_, ⟨q x, subset_span ⟨x, m, rfl⟩, rfl⟩, _, neg_mem (low x m), by simp⟩))))))).trans
        (by linarith [rank_mul_le_right d y]))
    rw [Submodule.map_le_iff_le_comap, sup_le_iff, span_le]
    constructor <;> rintro _ ⟨t, rfl⟩
    · simpa [sub_mul, mul_assoc] using add_mem (Submodule.smul_mem _ (MulOpposite.op 1) (Submodule.mem_sup_right (S := ideal K (p g))
        (mem_ideal.2 (((Dvd.intro _ b).trans (h g m)).mul_right t)))) (Submodule.mem_sup_left (mem_ideal.2 (dvd_mul_right (p g) t)))
    exact Submodule.mem_sup_right ((Dvd.intro _ a).trans ⟨t, (mul_assoc ..).symm⟩)
  have one := step Ω d⁻¹.1 (d⁻¹.1 * w) id b fun a m => dvd_sub_comm.1 (by simpa [mul_sub] using mul_dvd_mul_left d⁻¹.1 (near a m))
  have two := step L d w b id near
  rw [image_id, id] at one two
  suffices excess Ω Λ (b '' N) (ideal Ω (b g)) ≤ excess L Λ (b '' N) (ideal L (b g)) by linarith [rank_mul_le_right d⁻¹.1 w]
  obtain ⟨R, _, c, e⟩ := exists_subfield _ (swaps_range k F) (const.trans (base.trans (subset_field s))) copy
  obtain ⟨⟨i, x⟩, j, y⟩ := And.intro (Variety.exists_lift c (emb Ω F) fun a => e.ge (subset_field s (base ⟨a, rfl⟩))) (Variety.exists_lift (emb L F) (emb Ω F) fun a => le ⟨a, rfl⟩)
  let _ : Consts Ω R := ⟨i⟩
  have : Serves Ω R := ((swaps_range k F).mono (const.trans (range_subset_iff.2 fun a => mem_range.2 ⟨a, x a⟩))).serves c
  let C : Change Ω R L F := ⟨j, c, fun a => (x a).trans (y a).symm, fun t S _ q => (shadow (c '' S) (toFinite _) (e ▸ image_subset_range ..) t).imp fun b h =>
    ⟨by linarith, fun a m => by rw [← c.rank_map, map_mul, show c (emb Ω R b) = _ from x b]; linarith [h.2 _ ⟨a, m, rfl⟩]⟩⟩
  obtain ⟨t, eq⟩ := e.ge (mem g m)
  obtain ⟨u, reg⟩ := OpField.regular t
  replace reg : b g * c u * b g = b g := by simpa [eq] using congrArg c reg
  have sub : ((1 - b g * c u) * ·) '' (b '' N) ⊆ range c :=
    forall_mem_image.2 (forall_mem_image.2 fun a i => e.ge (mul_mem (sub_mem (one_mem _) (mul_mem (mem g m) (e.le ⟨u, rfl⟩))) (mem a i)))
  rw [excess_ideal reg, excess_ideal reg, ← image_preimage_eq_of_subset sub, ← image_empty c]
  exact (excess_image_le (.id Ω) c.toRingHom x ..).trans (by rw [image_empty]; exact (C.excess _ (((f.image _).image _).preimage c.injective.injOn) _ pos).ge)

variable {k₀ F₀ ι : Type} [OpField k₀] [OpField F₀] [Consts k₀ F₀]

theorem HasValues.map {G : Type} [OpField G] {f : F₀ →ₒ F} {t : Set G} (φ : F →ₒ G) (l : ∀ a ∈ s, φ a ∈ t) : HasValues k₀ f s → HasValues k₀ (φ.comp f) t
  | ⟨U, K, _, j, p, sub, const, h⟩ => ⟨U, K, _, φ.comp j, p, range_subset_iff.2 fun a => l _ (sub ⟨a, rfl⟩),
    fun a => by rw [← UltraPower.map_comp_map, OpHom.comp_apply, const]; simp, h⟩

variable (Ω) in
theorem Product.copy_small (T : Product k₀ F₀ L F ι) (g : 𝔖) :
    ∀ a ∈ range (emb Ω F) ∪ (range T.z ∪ ⋃ i, range (T.f i)), g • a ∈ range (emb Ω F) ∪ (range T.z ∪ ⋃ i, range (T.f i)) := by
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩)
  exacts [.inl ⟨g • a, map_smul ..⟩, .inr (.inl ⟨a, (T.scalar ..).symm⟩), .inr (.inr (mem_iUnion.2 ⟨i, g • a, map_smul ..⟩))]

theorem Product.descends [Fintype ι] [Serves k F] (T : Product k₀ F₀ L F ι) (am : IsAmenable k₀ F₀) (const : range (emb k F) ⊆ range (emb Ω F))
    (le : range (emb Ω F) ⊆ range (emb L F)) (rat : ∀ q, T.rat q ∈ range (emb k F)) (values : ∀ i, HasValues k₀ (T.f i) (range (emb Ω F)))
    (h : Under k ε N (field (range (emb Ω F) ∪ (range T.z ∪ ⋃ i, range (T.f i))))) (f : N.Finite) (pos : 0 < Λ) {g} (m : g ∈ N) :
    excess Ω Λ N (ideal Ω g) ≤ excess L Λ N (ideal L g) + 2 * ε := by
  obtain ⟨_, _, U, Ψ, fix, mem⟩ := T.exists_point am le (const <| rat ·) values
  refine excess_descends const le (T.copy_small Ω) subset_union_left (fun S f sub t => ?_) h f pos m
  simpa [← fix, ← map_mul] using shadow_of_point (Ψ := Ψ) (fun a => let ⟨b, e⟩ := le ⟨a, rfl⟩; e ▸ fix b) mem f sub (emb L F t)

end

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] (𝓖 : Grand.Setting L n) {P : Type} [Grand.Limit.Divisors P] (X : Model P d) (ι : Type) [Fintype ι]

local notation "𝔽" => Op (Sht (matrices L) n)

section
variable {F Q R R' : Type} [OpField F] [OpField Q] [Consts F Q] [OpField R] [OpField R'] {x : F →ₒ Q}

def Dominated (𝓩 : Set (Valued x)) (ψ : poly x →+* R) : Prop :=
  ∀ δ > 0, ∃ γ > 0, ∀ N : Set (poly x), N.Finite → (∀ t ∈ 𝓩, Thin 1 γ (t.z '' N)) → ∃ w, ‖w‖ ≤ δ ∧ ∀ h ∈ N, w ∣ ψ h

theorem Dominated.exists_moved {𝓩 : Set (Valued x)} {φ : poly x →+* R} (h : Dominated 𝓩 φ) (J : Site ↪ Site) (χ : R →+* R') :
    ∃ ψ : poly x →+* R', (∀ s, ψ (px x s) = χ (φ (px x (move J s))) ∧ ψ (py x s) = χ (φ (py x (move J s)))) ∧ Dominated 𝓩 ψ := by
  let m : poly x →+* poly x := (moveHom J (A := Q)).restrict _ _ fun _ => move_mem x J
  refine ⟨(χ.comp φ).comp m, fun s => ⟨congrArg (χ.comp φ) (Subtype.ext (hom_move ..).symm), congrArg (χ.comp φ) (Subtype.ext (hom_move ..).symm)⟩,
    fun δ q => (h δ q).imp fun γ => .imp_right fun h N f thin => ?_⟩
  obtain ⟨w, l, h⟩ := h _ (f.image m) fun t i => let ⟨a, l, h⟩ := thin t i
    ⟨moveHom J a, by rwa [norm_hom], forall_mem_image.2 <| forall_mem_image.2 fun g i => let ⟨b, l⟩ := h _ ⟨g, i, rfl⟩; ⟨moveHom J b, by
      rwa [show t.z (m g) = moveHom J _ from t.move J g, ← map_mul, ← map_sub, moveHom_apply, move, rks_smul]⟩⟩
  exact ⟨_, (norm_hom χ w).trans_le l, fun g i => map_dvd χ (h _ ⟨g, i, rfl⟩)⟩

end

structure IsRay (η C μ : ℝ) (N A : Set 𝔽) : Prop where
  tiny : IsTiny 𝓖 η A
  large : 1 ≤ C * μ
  many : 1 - η ≤ excess (Legs 𝓖) μ A ∅
  few : Close (Legs 𝓖) η (C * μ) A ∅
  absorbs : excess (Legs 𝓖) (C * μ) (tens N A) ∅ ≤ η

structure Fibred extends Fibration X where
  two : 2 ≤ frank n
  dim : e ≠ 0
  T : Product (Legs 𝓖) 𝔽 toFibration.L X.F ι
  below (i) : range (emb X.k X.F) ⊆ range (T.f i <| emb (Legs 𝓖) 𝔽 ·)
  rat (q) : T.rat q ∈ range (emb X.k X.F)
  values (i) : HasValues (Legs 𝓖) (T.f i) (range (emb Ω X.F))
  near {D} {ε : ℝ} : IsConvex D → 0 < ε → ∀ᶠ N in X.systems D, Under X.k ε N (True.field (range (emb Ω X.F) ∪ (range T.z ∪ ⋃ i, range (T.f i))))
  𝓣 : Filter (Set 𝔽)
  rays (i) : ∀ η > 0, ∀ V ∈ X.systems 0, ∃ C > 0, ∀ᶠ N in 𝓣, ∃ A μ, T.f i '' A ∈ V ∧ IsRay 𝓖 η C μ N A
  boxes : ∀ ε > 0, ∀ V ∈ X.systems 0, ∀ S ∈ 𝓣, ∀ᶠ N in X.systems 0, ∃ Q ∈ V, ∃ ν, T.IsBox ν Q ∧ ∃ (Q' : Finset X.F) (M : ι → Set 𝔽), Q'.card ≤ 2 * ν ∧ (∀ i, M i ∈ S) ∧
    Under toFibration.L ε (tens N Q) (tens Q' (tensAll (fun i => T.f i '' M i) Finset.univ.toList))

namespace Fibred

variable {𝓖 X ι} (B : Fibred 𝓖 X ι)

theorem const : range (emb X.k X.F) ⊆ range (emb B.Ω X.F) := range_subset_iff.2 fun a => ⟨_, B.tower a⟩

instance : Serves B.L X.F := ((swaps_range X.k X.F).mono (B.const.trans B.le)).serves (.id _)

theorem nonempty_amalgam : Nonempty (Amalgam B.L X.F) := by
  obtain ⟨_, _, U, Ψ, fix, h⟩ := B.T.exists_point (isAmenable 𝓖 B.two) B.le (B.const <| B.rat ·) B.values
  obtain ⟨j, e⟩ := Variety.exists_lift (emb B.L X.F) (emb B.Ω X.F) fun a => B.le ⟨a, rfl⟩
  exact B.T.nonempty_amalgam fix fun s m => let ⟨w, k⟩ := h s m; ⟨.map U j w, by obtain ⟨w, rfl⟩ := UltraPower.mk_surjective U w; simp [← k, e]⟩

variable {B} (S : Amalgam B.L X.F) (R : Rep B.L X.F)

abbrev square : B.Square := ⟨S.G, S.x, S.agree, fun f p => (S.change.excess _ f _ p).ge⟩

def Resists (A : Set X.F) (μ : ℝ) : Prop := ∀ N, N.Finite → S.Slight R 4⁻¹ N → ∀ w : X.F, ‖w‖ ≤ 4⁻¹ →
  .ofReal (4⁻¹ * μ) ≤ Rk (span X.Fᵐᵒᵖ (S.x '' (od '' A))) (span X.Fᵐᵒᵖ (tens N (range S.x)) ⊔ ideal X.F (S.x w))

def Within (β : Set (Blur.Diagonal.Label n)) : Prop := ∀ i, ∃ ψ : poly (sqX L n) →+* R.R, (∀ s, ψ (px _ s) = R.e (B.T.f i s) ∧ ψ (py _ s) = R.c (B.T.f i s)) ∧
  Dominated (touches L β) ψ

variable (X) in
theorem exists_half (V) (m : V ∈ X.systems 0) : ∃ W ∈ X.systems 0, ∀ A ∈ W, ∀ B ∈ W, tens A B ∈ V :=
  (eventually_prod_self_iff (r := fun A B => tens A B ∈ V)).1 (Model.systems_tens tendsto_fst tendsto_snd (by rwa [add_zero]))

variable (X) in
theorem one_mem (V) (m : V ∈ X.systems 0) : 1 ∈ V := (X.chart 0).variety.one_mem_sections (Model.sections_le_systems (n := 0) (Q := 0) .zero m)

variable {P₀ : Type} [Grand.Limit.Divisors P₀] {d₀ : ℕ} {X₀ : Model P₀ d₀} {B₀ : Fibred 𝓖 X₀ ι}

variable (B₀ B) in
structure Hom extends Change B₀.L X₀.F B.L X.F where
  factor (i s) : hom (B₀.T.f i s) = B.T.f i s
  box {ν Q} : B₀.T.IsBox ν Q → B.T.IsBox ν (hom '' Q)

theorem grows (φ : Hom (B₀ := B₀) (B := B)) (h : B.T.HasRays (map (φ.hom '' ·) (X₀.systems 0)) B₀.𝓣 R Finset.univ.toList) :
    B₀.Grows fun A => Resists S (B.T.twist R) (φ.hom '' A) := fun δ q U u => by
  obtain ⟨ε, e, l, k⟩ := ((eventually_lt_nhds (div_pos q three_pos)).and (eventually_lt_nhds (inv_pos.2 four_pos))).exists_gt
  obtain ⟨V, v, mul⟩ := exists_half X₀ _ (inter_mem u (Model.systems_finite 0))
  obtain ⟨C, C0, T, t, h⟩ := h ε e _ (image_mem_map v)
  refine ⟨2 / ε * C, ((Model.systems_finite 0).and (B₀.boxes ε e V v T t)).mono fun N ⟨f, Q, m, ν, box, Q', M, card, tiny, under⟩ => ?_⟩
  obtain ⟨_, ⟨A, a, rfl⟩, μ, μ0, fixed, -, thick, few⟩ := h M tiny
  replace thick := (φ.box box).isThick fixed thick
  replace under := under.map (K := B.L) φ.hom.toRingHom fun a => ⟨_, (φ.const a).symm⟩
  classical
  rw [← image_tens] at thick
  simp only [OpHom.coe_toRingHom, image_tens, image_tensAll, image_image, φ.factor, ← Finset.coe_image] at under
  replace card := (Q'.card_image_le (f := φ.hom)).trans card
  generalize Q'.image φ.hom = Q' at card under
  have := box.pos
  have pos : 0 < ν * μ := by positivity
  obtain ⟨m, fin : Set.Finite _⟩ := mul Q m A a
  refine ⟨_, m, _, pos, fun N _ s w n => (Amalgam.le_Rk thick pos (s.times.mono le_rfl (tens_mono le_rfl subset_span)) w (under_move (fin.image _).countable _).1).trans'
    (by gcongr; linarith), ((thick.many (B.T.twist R).same pos).trans (φ.excess _ fin _ pos).le).trans' (by linarith), ?_⟩
  rw [← φ.excess _ (finite_tens f fin) _ (by positivity), image_tens, image_tens]
  have assoc (a b c : Set X.F) := excess_assoc (K := B.L) (Λ := 2 / ε * ν * (C * μ)) a b c ∅ ∅ ∅
  have le := excess_tens_le (K := B.L) (Λ := 2 / ε * ν) (mul_pos C0 μ0).le (Q' : Set X.F) ∅ (tens (tensAll (fun i => B.T.f i '' M i) Finset.univ.toList) (φ.hom '' A))
  simp only [empty_tens] at assoc le
  grw [mul_mul_mul_comm, ← assoc, (under.tens (under_of_span subset_span)).excess_le, assoc, le, few, excess_finset _ (by positivity), card]
  push_cast; field_simp; linarith

theorem Hom.exists_thick (φ : Hom (B₀ := B₀) (B := B)) {β : Set (Blur.Diagonal.Label n)} (cell : β ∈ 𝓝 1) :
    ∃ R : Rep B.L X.F, Within R β ∧ ∀ S, B₀.Grows fun A => Resists S R (φ.hom '' A) := by
  obtain ⟨J⟩ := nonempty_thickPoint 𝓖 B.two cell
  obtain ⟨R, rays, -, h⟩ := B.T.exists_rep (e := J.φ.comp (px _)) (J := J.J) (𝓣 := B₀.𝓣) (𝓕 := map (φ.hom '' ·) (X₀.systems 0)) (isAmenable 𝓖 B.two)
    (fun a => (congrArg J.φ (Subtype.ext ((isPair_sq 𝓖).const a))).trans (J.y _)) (fun _ v => by simpa [singleton_one] using one_mem X₀ _ v)
    (fun _ v => let ⟨_, w, h⟩ := exists_half X₀ _ v; ⟨_, image_mem_map w, by simpa [image_tens] using h⟩) (fun i δ q V v => by
      obtain ⟨η, z, sharp⟩ := J.sharp δ q
      obtain ⟨ε, e, l, k⟩ := ((eventually_lt_nhds (div_pos z three_pos)).and (eventually_le_nhds q)).exists_gt
      obtain ⟨C, C0, h⟩ := B₀.rays i ε e _ v
      refine ⟨2 * C / ε, by positivity, h.mono fun N ⟨A, μ, m, r⟩ => ?_⟩
      have μ0 := pos_of_mul_pos_right (one_pos.trans_le r.large) C0.le
      refine ⟨A, _, mul_pos e μ0, by simpa [image_image, φ.factor] using m, ?_, (excess_mono (by field_simp; norm_num) le_rfl le_rfl).trans (r.absorbs.trans k)⟩
      rw [← show J.φ.comp (py _) = (UltraPower.diag iteratedPairUltrafilter).toRingHom.comp (moveHom J.J) from RingHom.ext J.y]
      exact IsSharp.isThick (fun g m big => sharp _ ((r.tiny.move _).mono (by linarith)) g m (by linarith)) (isPair_sq 𝓖) r.tiny.finite e q.le μ0 r.large r.many r.few)
    (Finset.nodup_toList .univ)
  refine ⟨B.T.twist R, fun i => ?_, fun S => grows S R φ rays⟩
  obtain ⟨χ, J', e⟩ := h i (by simp)
  obtain ⟨ψ, k, h⟩ := Dominated.exists_moved J.slight J' ((UltraPower.diag late).toRingHom.comp χ)
  exact ⟨ψ, fun s => ⟨(k s).1.trans (((congrArg (termMap late R.e) (B.T.Δ_factor i s)).trans (termMap_diag ..)).trans (congrArg _ (e s).1)).symm,
    (k s).2.trans (congrArg (UltraPower.diag late) ((congrArg χ (J.y _)).trans (e s).2.symm))⟩, h⟩

variable (B) in
theorem exists_thick {β : Set (Blur.Diagonal.Label n)} (cell : β ∈ 𝓝 1) : ∃ R : Rep B.L X.F, Within R β ∧ ∀ S, B.Grows (Resists S R) := by
  have e (A : Set X.F) : (Change.id B.L X.F).hom '' A = A := image_id A
  simpa only [e] using Hom.exists_thick (B := B) (B₀ := B) ⟨.id .., fun _ _ => rfl, by simp [e]⟩ cell

end Fibred
end FormsAsCovers.Summit.Diagonal.True
