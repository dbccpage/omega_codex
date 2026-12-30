import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.TriangularOperators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.PolynomialValues

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {P K : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Fibration X) {R : P → ℝ} {L ε ε₀ η : ℝ}

local notation "Φ" => UltraPower X.F tripleUltrafilter

structure Mix (A : Finset X.F) where
  c : Bool → UltraPower B.L tripleUltrafilter
  ω : Bool → X.F → UltraPower B.L tripleUltrafilter
  unit : IsUnit (∑ b, ∑ a ∈ A, emb _ Φ (c b) * UltraPower.diag tripleUltrafilter a * emb _ Φ (ω b a))

namespace Square.Slight.Action

variable {B} {S : B.Square} {C : S.Slight} (H : C.Action) {A : Finset X.F} {J : Site ↪ Site} {U V : Set S.G} {Y Y' : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ H.M}

abbrev yAt (J : Site ↪ Site) : Φ →+* Module.End Φᵐᵒᵖ H.M := H.y.comp (moveHom J)

def mix (J : Site ↪ Site) (z : B.Mix A) : Module.End Φᵐᵒᵖ H.M := ∑ b, ∑ a ∈ A, H.yAt J (emb _ Φ (z.c b)) * H.at' J (S.x a) * H.yAt J (emb _ Φ (z.ω b a))

variable (K) [OpField K] [Consts K S.G]

def Covers (F₁ : Set X.F) (R : P → ℝ) (L ε₀ : ℝ) : Prop := ∀ η > 0, ∀ᶠ V in X.systems R, V ⊆ F₁ → ∀ A : Finset X.F, (A : Set X.F) ⊆ span B.Lᵐᵒᵖ V →
  S.x '' A ⊆ span Kᵐᵒᵖ (S.x '' V) → ∀ κ > 0, 3 / 4 ≤ excess B.L κ (A : Set X.F) ∅ → ∀ J, ∃ (z : B.Mix A) (Y : Submodule Φᵐᵒᵖ H.M), Y.FG ∧ (∀ φ, Y.map (H.y φ) ≤ Y) ∧
    Rk Y ⊥ ≤ .ofReal (L / κ) ∧ Rk ⊤ (H.mix J z).range ≤ .ofReal ε₀ ∧ Rk (H.mix J z).range (⨆ b, (H.row J (S.x '' A) Y).map (H.yAt J (emb _ Φ (z.c b)))) ≤ .ofReal η

@[gcongr] theorem row_mono (a : U ⊆ V) (b : Y ≤ Y') : H.row J U Y ≤ H.row J V Y' := iSup₂_le fun f m => le_iSup₂_of_le f (a m) (Submodule.map_mono b)

theorem Rk_row_row (f : U.Finite) (Y Y') : Rk (H.row J U Y) (H.row J U Y') ≤ U.ncard * Rk Y Y' := by
  lift U to Finset S.G using f
  exact (Rk.mono_left (U.sup_eq_iSup _).ge).trans ((Rk.finsetSup_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun f m =>
    (Rk.anti_right (le_iSup₂_of_le f m le_rfl)).trans (Rk.map_le ..)).trans (by simp)))

theorem row_odd_image (U Y) : H.row J (od '' U) Y = H.row (odd.trans J) U Y := by simp only [row, iSup_image, at', ← move_move']; rfl

theorem _root_.FormsAsCovers.Summit.Diagonal.Seeds.move_apart {F G : Type} [OpField F] [OpField G] {J J' : Site ↪ Site} (h : ∀ s t, J s ≠ J' t) (a : F) (b : G) : move J a ⫫ move J' b :=
  (lies_move J (Nominal.lies a)).apart (lies_move J' (Nominal.lies b)) (disjoint_image_image fun s _ t _ => h s t)

variable {K} {j : K →ₒ X.F} {F₀ : Set X.F} (core : S.IsCore j F₀)
include core

local notation "𝒦" => (span Kᵐᵒᵖ (S.x '' range j) : Set S.G)

theorem _root_.FormsAsCovers.Summit.Diagonal.Fibration.Square.IsCore.tens (a : U ⊆ 𝒦) (b : V ⊆ 𝒦) : tens U V ⊆ 𝒦 := (tens_subset_span a b).trans <| Submodule.span_mono <|
  image_tens S.x .. ▸ image_mono (tens_subset.2 (forall_mem_range.2 fun a => forall_mem_range.2 fun b => ⟨ev a * od b, by simp⟩))

theorem _root_.FormsAsCovers.Summit.Diagonal.Fibration.Square.IsCore.y_mem {a} : a ∈ range j → S.y a ∈ 𝒦 :=
  fun ⟨c, e⟩ => by simpa [core.emb_eq, e] using Submodule.smul_mem (span Kᵐᵒᵖ (S.x '' range j)) (op c) (subset_span ⟨_, ⟨1, rfl⟩, rfl⟩)

theorem row_tens (a : U ⊆ 𝒦) (b : V ⊆ 𝒦) (Y) : H.row J (tens U V) Y = H.row (even.trans J) U (H.row (odd.trans J) V Y) := by
  simp only [row, tens_eq, iSup_image2, Submodule.map_iSup, ← Submodule.map_comp]
  refine biSup_congr fun u m => biSup_congr fun v n => congrArg Y.map (.trans (congrArg H.val ?_)
    (H.val_mul (H.fixed_mem core (a m) _) (H.fixed_mem core (b n) _) (S.embed.apart (S.embed.apart (move_apart (by simp) ..)).symm)).2)
  rw [← move_move', ← move_move']; exact map_mul (S.embed.toRingHom.comp (moveHom J)) ..

theorem map_row {J' : Site ↪ Site} (a : U ⊆ 𝒦) (h : ∀ s t, J s ≠ J' t) (φ Y) : (H.row J U Y).map (H.yAt J' φ) = H.row J U (Y.map (H.yAt J' φ)) := by
  simp only [row, Submodule.map_iSup, ← Submodule.map_comp]
  exact biSup_congr fun u m => congrArg Y.map (H.commute_y (H.fixed_mem core (a m) J) (S.embed.apart (move_apart h ..))).symm

theorem exists_frame {δ} (cover : H.Covers K (range j) R L ε₀) (z : 0 ≤ ε) (l : ε ≤ 1 / 4) (p : 0 < η) {θ : ℝ≥0∞}
    (small : ∀ ⦃N : Set S.G⦄ J, N.Finite → N ⊆ 𝒦 → C.Is δ N → Rk (H.row J N ⊤) ⊥ ≤ θ) {n : ℕ} {g E : ℕ → Set S.G} (hg : ∀ i, (g i).Finite ∧ g i ⊆ 𝒦)
    (hE : ∀ i, (E i).Finite ∧ E i ⊆ 𝒦) (cert : ∀ U ∈ X.systems R, C.Certifies K (range j) U ε δ n g E) (J : Site ↪ Site) :
    letI J₂ := even.trans (odd.trans J); letI J₃ := odd.trans (odd.trans J)
    ∃ (A : Finset X.F) (z : B.Mix A) (Y : Submodule Φᵐᵒᵖ H.M), ↑A ⊆ range j ∧ Y.FG ∧ (∀ φ, Y.map (H.yAt (even.trans J) φ) ≤ Y) ∧
      Rk ⊤ (H.mix J₃ z).range ≤ .ofReal ε₀ ∧ Rk (H.mix J₃ z).range Y ≤ .ofReal η ∧
      ∑ i ∈ .range n, Rk (H.row (even.trans J) (E i) (H.row J₂ (g i) Y)) (H.row J₂ (⋃ k ∈ Ioc i n, g k) Y) ≤ 2 * (.ofReal (ε * L) + n * θ) := by
  obtain ⟨A, ⟨V, h, sub, above, coef⟩, κ, κ0, rich, M, tight, fM, AM, N, fN, hN, slight, sum⟩ := cert _ (cover η p)
  lift A to Finset X.F using fM.subset AM
  obtain ⟨w, Y, fg, keep, size, onto, near⟩ := h sub A above coef κ κ0 (by linarith) (odd.trans (odd.trans J))
  have hM : S.x '' M ⊆ 𝒦 := (image_mono tight).trans subset_span
  have later (i) : (⋃ k ∈ Ioc i n, g k) ⊆ 𝒦 := iUnion₂_subset fun k _ => (hg k).2
  refine ⟨A, w, ⨆ b, (H.row (odd.trans (odd.trans J)) (S.x '' M) Y).map (H.yAt (odd.trans (odd.trans J)) (emb _ Φ (w.c b))), AM.trans tight,
    Submodule.fg_iSup _ fun _ => .map _ ?_, fun φ => ?_, onto, by grw [← AM, near], ?_⟩
  · have := (fM.image S.x).to_subtype
    rw [row, iSup_subtype']; exact Submodule.fg_iSup _ fun _ => fg.map _
  · refine (Submodule.map_iSup ..).trans_le (iSup_mono fun b => ?_)
    grw [← Submodule.map_comp, show H.yAt (even.trans J) φ ∘ₗ H.yAt _ _ = H.yAt _ _ ∘ₗ H.yAt (even.trans J) φ from (move_apart (by simp) ..).commute.map H.y, Submodule.map_comp,
      H.map_row core hM (by simp) φ, show Y.map (H.yAt (even.trans J) φ) ≤ Y from keep _]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (le_of_eq_of_le (Finset.mul_sum ..).symm (mul_le_mul_right (Finset.sum_add_distrib.trans_le (add_le_add
    ((Finset.sum_mul ..).ge.trans ((mul_le_mul' sum size).trans_eq (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp))) (by simp : ∑ _ ∈ .range n, θ ≤ _))) 2))
  have both := core.tens (later i) hM
  have := H.Rk_row_le (J := J) core keep (finite_tens (hE i).1 (finite_tens (hg i).1 (fM.image _))) (core.tens (hE i).2 (core.tens (hg i).2 hM))
    (union_subset hN (one_tens.ge.trans (core.tens (one_subset.2 (subset_span ⟨_, ⟨1, rfl⟩, by simp⟩)) both)))
  rw [H.row_tens core (hE i).2 (core.tens (hg i).2 hM), H.row_tens core (hg i).2 hM, show H.row J (N ∪ _) Y = H.row J N Y ⊔ H.row J _ Y from iSup_union, row_odd_image,
    H.row_tens core (later i) hM] at this
  have sup (J U) (Y : Bool → Submodule Φᵐᵒᵖ H.M) : H.row J U (⨆ b, Y b) = ⨆ b, H.row J U (Y b) := by simp only [row, Submodule.map_iSup, iSup_comm (ι := Bool)]
  simp only [sup, ← H.map_row core (J := even.trans (odd.trans J)) (J' := odd.trans (odd.trans J)) (hg i).2 (by simp),
    ← H.map_row core (J := even.trans (odd.trans J)) (J' := odd.trans (odd.trans J)) (later i) (by simp),
    ← H.map_row core (J := even.trans J) (J' := odd.trans (odd.trans J)) (hE i).2 (by simp)]
  grw [iSup_bool_eq, iSup_bool_eq, Rk.sup_sup, Rk.map_le, Rk.map_le, ← two_mul, ← this, ← small J fN hN slight]
  exact mul_le_mul_right ((Rk.triangle ..).trans (add_le_add le_rfl ((Rk.sup_self ..).trans_le (Rk.mono (H.row_mono le_rfl le_top) bot_le)))) 2

theorem exists_row_le (p : 0 < ε) : ∃ δ > 0, ∀ ⦃N : Set S.G⦄ J, N.Finite → N ⊆ 𝒦 → C.Is δ N → Rk (H.row J N ⊤) ⊥ ≤ .ofReal ε := (H.modulus p).imp fun _ h => ⟨h.1, fun N J f sub s => by
  obtain ⟨γ, e⟩ := exists_move_on J f.countable
  simpa only [row, at', iSup_image, Submodule.map_top] using
    h.2 (image_subset_iff.2 (image_subset_iff.2 fun _ m => H.fixed_mem core (sub m) J)) (.embed (image_congr e ▸ C.copy γ s) (f.image (move J)))⟩

theorem at_x {a} (m : a ∈ range j) : H.at' J (S.x a) = H.x (X.self.embed (moveHom J a)) := by rw [at', ← hom_move, S.embed_x]; exact H.val_x (core.move m J)

theorem at_y {a} (m : a ∈ range j) : H.at' J (S.y a) = H.yAt J (.diag tripleUltrafilter a) := by
  rw [at', ← hom_move, S.embed_y, H.val_y (core.move m J)]; exact congrArg H.y ((raise_mk fun _ => move J a).trans (hom_move (UltraPower.diag tripleUltrafilter) J a))

theorem at_sub {u v} (m : u ∈ 𝒦) (n : v ∈ 𝒦) : H.at' J (u - v) = H.at' J u - H.at' J v := eq_sub_of_add_eq (by rw [← H.at_add core (sub_mem m n) n, sub_add_cancel])

variable {β : Set (X.F →ₒ X.F)} (fix : ∀ h ∈ β, ∀ c, h (emb B.L X.F c) = emb B.L X.F c)
include fix

theorem eventually_near {l : Filter (Seeds.Flag (H.yAt even) × (ℕ → β))}
    (h : ∀ a ∈ F₀, ∀ r > 0, ∀ᶠ p in l, p.1.Near r (H.at' even (S.x a)) fun i => .diag tripleUltrafilter ((p.2 i).1 a)) {a} (m : a ∈ range j) :
    ∀ r > 0, ∀ᶠ p in l, p.1.Near r (H.at' even (S.x a)) fun i => .diag tripleUltrafilter ((p.2 i).1 a) := by
  let R := {a ∈ j.toRingHom.range | ∀ r > 0, ∀ᶠ p in l, p.1.Near r (H.at' even (S.x a)) fun i => .diag tripleUltrafilter ((p.2 i).1 a)}
  have mem {a} (m : a ∈ range j) : S.x a ∈ 𝒦 := subset_span ⟨a, m, rfl⟩
  have const (c) : emb X.k X.F c ∈ R := ⟨core.subset (.inr ⟨c, rfl⟩), fun _ _ => .of_forall fun p => by
    obtain ⟨a, e⟩ := B.ground_le ⟨c, rfl⟩
    rw [S.x_emb, H.at_y core (core.subset (.inr ⟨c, rfl⟩)), ← e]; simpa only [fix _ (p.2 _).2] using .const _⟩
  have mul {a b} (m : a ∈ j.toRingHom.range) (n : b ∈ j.toRingHom.range) : H.at' even (S.x (a * b)) = H.at' even (S.x a) * H.at' even (S.x b) := by
    rw [H.at_x core m, H.at_x core n, H.at_x core (mul_mem m n), map_mul, map_mul]; exact H.acts.mul (core.move m _) (core.move n _)
  let T : Subring X.F := by
    have a {a b} (m : a ∈ R) (n : b ∈ R) : a * b ∈ R := ⟨mul_mem m.1 n.1, fun r p => ((m.2 _ (ENNReal.half_pos p.ne')).and (n.2 _ (ENNReal.half_pos p.ne'))).mono
      fun _ h => by rw [mul m.1 n.1]; simpa only [map_mul, ENNReal.add_halves] using! h.1.mul h.2⟩
    exact ⟨⟨⟨⟨R, a⟩, by simpa using const 1⟩, fun m n => ⟨add_mem m.1 n.1, fun r p => ((m.2 _ (ENNReal.half_pos p.ne')).and (n.2 _ (ENNReal.half_pos p.ne'))).mono
      fun _ h => by simpa only [map_add, H.at_add core (mem m.1) (mem n.1), ENNReal.add_halves] using! h.1.add h.2⟩, by simpa using const 0⟩,
      fun m => by simpa using a (const (-1)) m⟩
  refine (core.generates T (isClosed_of_closure_subset fun a c => ?_) (fun u m => ?_) (union_subset (fun a m => ⟨core.subset (.inl m), h a m⟩) (range_subset_iff.2 const)) m).2
  · have m : a ∈ j.toRingHom.range := closure_minimal (fun _ m => m.1) j.isometry.isClosedEmbedding.isClosed_range c
    refine ⟨m, fun r p => ?_⟩
    obtain ⟨ε, z, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 1 + (1 + Rk (⊤ : Submodule Φᵐᵒᵖ H.M) ⊥)) (by simp) p.ne'
    obtain ⟨δ, pos, small⟩ := H.exists_row_le core (NNReal.coe_pos.2 z)
    obtain ⟨b, i, near⟩ := Metric.mem_closure_iff.1 c _ (lt_min pos (NNReal.coe_pos.2 z))
    rw [dist_eq_norm, lt_min_iff] at near
    replace small := small even (finite_singleton _) (singleton_subset_iff.2 (mem (sub_mem m i.1))) (C.mono near.1.le (by simp) (C.left (a - b) (finite_singleton 1)))
    rw [row, iSup_singleton, Submodule.map_top] at small
    filter_upwards [i.2 ε (mod_cast z)] with p h
    simpa only [map_sub, H.at_sub core (mem m) (mem i.1), Pi.add_def, add_sub_cancel] using (h.add (.small (f := H.at' even (S.x (a - b)))
      (φ := fun i => .diag tripleUltrafilter ((p.2 i).1 (a - b))) fun _ => by simpa only [OpHom.rank_map] using near.2.le)).mono (s := r) (by grw [small, ← tiny]; simp [mul_add])
  · have i : u⁻¹.1 ∈ j.toRingHom.range := by
      obtain ⟨c, e : j c = _⟩ := m.1
      obtain ⟨v, k⟩ := (isUnit_iff_rank.2 ((j.rank_map c).symm.trans (isUnit_iff_rank.1 (e ▸ u.isUnit)))).exists_right_inv
      exact ⟨v, Units.eq_inv_of_mul_eq_one_left (by simpa [e] using congrArg j k)⟩
    exact ⟨i, fun r p => (m.2 r p).mono fun _ => .inv (funext fun _ => by simp [← map_mul]) (by rw [← mul i m.1, u.inv_mul, H.at_x core ⟨1, map_one j⟩, map_one, map_one, x_one])⟩

theorem onto (maps : ∀ h ∈ β, MapsTo h F₀ (range j)) (cert : C.HasCertificates K (range j) F₀ β)
    (cover : ∀ R, IsConvex R → 0 ≤ R → ∀ ε > 0, ∃ ν > (0 : ℝ), ∃ L, H.Covers K (range j) (ν • R) L ε) (sub : ↑A ⊆ range j) (z : B.Mix A) (J : Site ↪ Site) :
    Rk ⊤ (H.mix (J.trans even) z).range = 0 := by
  obtain ⟨R, cR, R0, cert⟩ := cert
  suffices ∀ ε > 0, Rk ⊤ (H.mix (J.trans even) z).range ≤ 4 * .ofReal ε from le_zero_iff.1 <| le_of_forall_gt fun _ p =>
    let ⟨ε, z, l⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 4) (by simp) p.ne'; (this ε z).trans_lt (by simpa [mul_comm] using l)
  intro ε p
  let Q (k : F₀ × Ioi (0 : ℝ≥0∞)) := {p : Seeds.Flag (H.yAt even) × (ℕ → β) | p.1.Near k.2 (H.at' even (S.x k.1)) fun i => .diag tripleUltrafilter ((p.2 i).1 k.1)}
  let Good (f) (φ : Φ) := ∀ r > 0, ∀ᶠ p in ⨅ k, 𝓟 (Q k), p.1.Near r f fun i => UltraPower.map tripleUltrafilter (p.2 i).1 φ
  have sum {ι : Type} (s : Finset ι) {f φ : ι → _} (h : ∀ i ∈ s, Good (f i) (φ i)) : Good (∑ i ∈ s, f i) (∑ i ∈ s, φ i) := by
    induction s using Finset.cons_induction with
    | empty => exact fun r _ => .of_forall fun p => by simpa only [map_zero, Finset.sum_empty] using Flag.Near.const (F := p.1) (r := r) 0
    | cons i s _ ih =>
      exact fun r p => ((h i (by simp) _ (ENNReal.half_pos p.ne')).and (ih (fun k m => h k (by simp [m])) _ (ENNReal.half_pos p.ne'))).mono fun _ h => by
        simpa only [Finset.sum_cons, map_add, ENNReal.add_halves] using! h.1.add h.2
  have base (h : β) (c) : UltraPower.map tripleUltrafilter h.1 (emb (UltraPower B.L tripleUltrafilter) Φ c) = emb _ Φ c := by
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective _ c; simp [emb_mk, fix _ h.2]
  have good : Good (H.mix (J.trans even) z) (moveHom J (∑ b, ∑ a ∈ A, emb _ Φ (z.c b) * UltraPower.diag tripleUltrafilter a * emb _ Φ (z.ω b a))) := by
    simp only [mix, map_sum]
    refine sum _ fun b _ => sum _ fun a m r p => (H.eventually_near core fix (fun a m r p => mem_iInf_of_mem (f := (𝓟 <| Q ·)) (⟨a, m⟩, ⟨r, p⟩) (mem_principal_self _))
      (a := move J a) (let ⟨c, e⟩ := sub m; ⟨_, e ▸ hom_move j J c⟩) r p).mono fun p h => ?_
    convert ((Flag.Near.const (r := 0) (move J (emb _ Φ (z.c b)))).mul h).mul (.const (r := 0) (move J (emb _ Φ (z.ω b a)))) using 1
    · simp
    · simp only [at', yAt, RingHom.comp_apply, show ∀ J (a : Φ), moveHom J a = move J a from fun _ _ => rfl, hom_move S.x, move_move']
    · ext i
      have : UltraPower.map tripleUltrafilter (p.2 i).1 (.diag tripleUltrafilter (move J a)) = .diag tripleUltrafilter ((p.2 i).1 (move J a)) := UltraPower.map_mk (p.2 i).1 fun _ => move J a
      simp only [map_mul, Pi.mul_apply]
      simp only [show ∀ a : Φ, moveHom J a = move J a from fun _ => rfl, ← hom_move (emb (UltraPower B.L tripleUltrafilter) Φ), base, ← hom_move (UltraPower.diag tripleUltrafilter), this]
  obtain ⟨s, f, near⟩ := (hasBasis_iInf_principal_finite Q).mem_iff.1 (good _ (ENNReal.ofReal_pos.2 p))
  obtain ⟨r, r0, le, less⟩ := ((eventually_le_nhds (ENNReal.ofReal_pos.2 p)).and (f.eventually_all.2 fun k _ => eventually_le_nhds (mem_Ioi.1 k.2.2))).exists_gt
  obtain ⟨⟨ν, ν0, L, cover⟩, θ, θ0, tiny⟩ := And.intro (cover R cR R0 ε p) (ENNReal.exists_nnreal_pos_mul_lt (a := 4) (by simp) r0.ne')
  obtain ⟨e, e0, quarter, loss⟩ := ((eventually_le_nhds (by simp : (0 : ℝ) < 1 / 4)).and (((continuous_mul_const L).tendsto' 0 0 (zero_mul L)).eventually_le_const
    (NNReal.coe_pos.2 θ0))).exists_gt
  obtain ⟨_, -, cert⟩ := cert ν ν0 e e0
  obtain ⟨n, h, cert⟩ := cert ((fun k : F₀ × Ioi (0 : ℝ≥0∞) => k.1.1) '' s) (image_subset_iff.2 fun k _ => k.1.2) (f.image _)
  obtain ⟨ζ, ζ0, share⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := n + 1) (b := θ) (by simp) (mod_cast θ0.ne')
  obtain ⟨δ, δ0, small⟩ := H.exists_row_le core (NNReal.coe_pos.2 ζ0)
  rw [ENNReal.ofReal_coe_nnreal] at small
  obtain ⟨g, hg, one, last, -, cert⟩ := cert δ δ0
  have letters (i) (a : F₀) := And.intro (subset_span ⟨_, core.subset (.inl a.2), rfl⟩ : S.x a ∈ 𝒦) (core.y_mem (maps _ (h i).2 a.2))
  obtain ⟨_, _, Y, -, fg, keep, a, b, sum⟩ := H.exists_frame core cover e0.le quarter p small hg (fun i => ⟨(f.image _).image _,
    by rintro _ ⟨_, ⟨k, -, rfl⟩, rfl⟩; exact sub_mem (letters i k.1).1 (letters i k.1).2⟩) cert (.refl _)
  let F : Seeds.Flag (H.yAt even) := ⟨n, fun i => H.row (even.trans odd) (g i) Y,
    fun i => by have := (hg i).1.to_subtype; rw [row, iSup_subtype']; exact Submodule.fg_iSup _ fun _ => fg.map _,
    fun i φ => (H.map_row core (hg i).2 (by simp) φ Y).trans_le (H.row_mono le_rfl (keep φ))⟩
  replace last : Rk (F.G n) ⊥ ≤ ζ := (Rk.mono_left (H.row_mono le_rfl le_top)).trans (small _ (hg n).1 (hg n).2 last)
  have total : ζ + 2 * (.ofReal (e * L) + n * ζ) ≤ r := by
    grw [← tiny, loss, ENNReal.ofReal_coe_nnreal, show (θ : ℝ≥0∞) * 4 = 2 * θ + 2 * θ by ring]
    exact le_trans (le_iff_exists_add.2 ⟨ζ, by ring⟩) (add_le_add le_rfl (mul_le_mul_right share.le 2))
  have first : Y ≤ F.G 0 := le_iSup₂_of_le 1 one (by rw [← map_one S.x, H.at_x core ⟨1, map_one j⟩, map_one, map_one, x_one]; exact (Submodule.map_id Y).ge)
  have := @near (F, h) <| mem_iInter₂.2 fun k m => (Flag.Near.of_sum (F.fg n)).mono <| le_trans (add_le_add last ((Finset.sum_le_sum fun i _ => Rk.mono
    (le_iSup₂_of_le _ ⟨_, ⟨k, m, rfl⟩, rfl⟩ (by rw [H.at_sub core (letters i k.1).1 (letters i k.1).2, H.at_y core (maps _ (h i).2 k.1.2)]; rfl)) (iSup₂_le fun u m => by
      obtain ⟨t, ⟨a, b⟩, m⟩ := mem_iUnion₂.1 m
      refine le_trans (b := F.G t) (le_iSup₂_of_le u m le_rfl) ?_
      rcases b.eq_or_lt with rfl | b
      exacts [le_sup_right, le_sup_of_le_left (le_sup_left.trans (F.le_after a b))])).trans sum)) (total.trans (less k m))
  have : Rk (F.G 0) (H.mix (J.trans even) z).range ≤ .ofReal ε := n.eq_zero_or_pos.elim
    (fun e => (Rk.anti_right bot_le).trans ((congrArg (Rk <| F.G ·) e ▸ last).trans (le_self_add.trans (total.trans le)))) (Flag.Near.onto (fun _ => (z.unit.map _).map _) · this)
  grw [Rk.triangle _ Y, (Rk.triangle ..).trans (add_le_add a b), first, this]
  exact le_iff_exists_add.2 ⟨.ofReal ε, by ring⟩

end Square.Slight.Action

end FormsAsCovers.Summit.Diagonal.Fibration
