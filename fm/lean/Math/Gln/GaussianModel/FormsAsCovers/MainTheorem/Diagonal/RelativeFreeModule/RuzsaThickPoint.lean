import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Stabilisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.RuzsaSurjectivity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.QuotientAction

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open Pairing (gen_mono gen_le_all lat_subset)
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {P K : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Fibration X) {D D' : P → ℝ} {θ κ r s ε t : ℝ} {A : Finset X.F} {V : Set X.F}

local notation "𝔽" => X.self.Fn
local notation "Φ" => UltraPower X.F tripleUltrafilter
local notation "I" => ℕ × ℕ × ℕ

structure Covering where
  c : Bool → B.L
  ω : Bool → X.F → B.L
  t : Set X.F

variable {B}

def Covering.sum (x : B.Covering) (A : Finset X.F) : X.F := ∑ b, ∑ a ∈ A, emb _ X.F (x.c b) * a * emb _ X.F (x.ω b a)

variable (S : B.Square)

local notation "𝔼" => UltraPower S.G tripleUltrafilter

theorem Square.exists_covering (f : V.Finite) (few : HasFewFunctions B.L θ r (tens (A : Set X.F) V)) (κ0 : 0 < κ) (rich : 3 / 4 ≤ excess B.L κ (A : Set X.F) ∅) (lt : 4 * r < s * κ) (p : 0 < θ) (J) :
    ∃ x : B.Covering, x.t ⊆ span B.Lᵐᵒᵖ V ∧ HasFewFunctions B.L 0 s x.t ∧ IsUnit (x.sum A) ∧ Close X.F (3 * θ) 0 ((fun v => S.x (ev (ev (move J (x.sum A))) * Free.rest v)) '' V)
      (⋃ k ∈ Finset.univ ×ˢ A, (fun v => S.x (ev (ev (move J (emb _ X.F (x.c k.1) * k.2))) * Free.rest v)) '' x.t) := by
  obtain ⟨j, e⟩ := exists_lift (emb B.L X.F) (emb X.k X.F) fun a => B.ground_le ⟨a, rfl⟩
  let _ : Algebra ℚ B.L := (j.toRingHom.comp (algebraMap ℚ X.k)).toAlgebra' fun q x => (j.apart (.of_fixed fun γ =>
    congr($(RingHom.ext_rat ((MulSemiringAction.toRingHom 𝔖 X.k γ).comp (algebraMap ℚ X.k)) (algebraMap ℚ X.k)) q))).commute
  have : Serves B.L X.F := ⟨fun g T x c k => let ⟨u, a, b, h⟩ := Serves.out (K := X.k) g T x c k; ⟨j u, a.map j, j.lies_iff.2 b, by simpa [e] using h⟩⟩
  obtain ⟨r0, y, ny, rank⟩ := few
  obtain ⟨t, -, sub, size, c, z, m, unit, w, nw, h⟩ := exists_unit_cover A.finite_toSet f finite_empty r0 ((Rk.anti_right le_sup_right).trans rank) κ0 rich lt p
  obtain ⟨_, a, _, b, eq⟩ := Submodule.mem_sup.1 ((Submodule.span_union ..).le m)
  obtain ⟨⟨u, -, rfl⟩, v, rfl⟩ := And.intro (Submodule.mem_span_finset.1 a) ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 b)
  let x : B.Covering := ⟨(cond · c 1), fun b a => (cond b v u a).unop, t⟩
  replace eq : x.sum A = z := by simp [← eq, x, Covering.sum, add_comm]
  obtain ⟨g, k⟩ := exists_move_on J ((A.finite_toSet.union (A.finite_toSet.image (emb _ X.F c * ·))).insert z).countable
  obtain ⟨w₁, l₁, l₂, n₁⟩ := exists_ideal_sup B.L y (ev (emb _ X.F c) * y)
  obtain ⟨w₂, l₃, l₄, n₂⟩ := exists_ideal_sup B.L w₁ w
  let γ := regroup⁻¹ * TestsBoundedBy.spare g
  have turn {a} (m : a ∈ insert z (↑A ∪ (emb _ X.F c * ·) '' A)) (v) : γ • (ev a * od v) = ev (ev (move J a)) * Free.rest (F := X.F) v := by
    rw [smul_mul', mul_smul, mul_smul, (spare_smul ..).1, (spare_smul ..).2, k a m, inv_smul_eq_iff.2 (regroup_smul _).1.symm]; simp [Free.rest]
  refine ⟨x, sub, size, eq ▸ unit, le_rfl, S.x (γ • w₂), by rw [OpHom.rank_map, rank_smul]; linarith [rank_mul_le_right (ev (emb _ X.F c)) y],
    (Rk.eq_zero (span_le.2 (image_subset_iff.2 fun v m => ?_))).trans_le bot_le⟩
  obtain ⟨b, i, d⟩ := mem_share.1 (sup_le (sup_le_sup_left ((sup_le l₁ l₂).trans l₃) _) (le_sup_of_le_right l₄) (h v m))
  refine mem_share.2 ⟨_, Submodule.span_mono (image_subset_iff.2 (image_subset_iff.2 (tens_subset.2 fun a m v i => ?_))) (S.mem_span (copy_mem_span γ i)), ?_⟩
  · rw [mem_preimage, turn (.inr m), mem_preimage, mem_iUnion₂]
    obtain m | ⟨a, m, rfl⟩ := m
    exacts [⟨(false, a), by simpa, v, by simpa using i, by simp [x]⟩, ⟨(true, a), by simpa, v, by simpa using i, rfl⟩]
  · dsimp only; rw [eq, ← turn (.inl rfl), ← map_sub, ← smul_sub]; exact map_dvd S.x (map_dvd (MulSemiringAction.toRingHom 𝔖 X.F γ) d)

abbrev _root_.FormsAsCovers.Summit.Diagonal.Fibration.placed (J : Site ↪ Site) (c : UltraPower B.L tripleUltrafilter) : Φ := moveHom J (emb _ Φ c)

def Mix.of (z : B.Mix A) (J : Site ↪ Site) (u : X.F → 𝔼) : 𝔼 := ∑ b, ∑ a ∈ A, emb Φ 𝔼 (placed J (z.c b)) * u a * emb Φ 𝔼 (placed J (z.ω b a))

namespace Seed

variable (Z : B.Seed)

def spread (z : B.Mix A) (J : Site ↪ Site) (u : X.F → 𝔼) (T : Submodule Φᵐᵒᵖ (Z.AmbientModule₂ S)) : Submodule Φᵐᵒᵖ (Z.AmbientModule₂ S) :=
  ⨆ b, ⨆ a ∈ A, T.map (Z.inner S (emb Φ 𝔼 (placed J (z.c b)) * u a))

abbrev aside (V : I → Set X.F) := Z.of S fun q => (S.x <| Free.rest ·) '' V q

theorem map_aside (f : I → X.F) (V) : (Z.aside S V).map (Z.inner S (.mk tripleUltrafilter (S.x <| f ·))) = Z.of S fun q => (fun v => S.x (ev (ev (f q)) * Free.rest v)) '' V q := by
  change ev (ev (UltraPower.mk tripleUltrafilter _ : 𝔼)) • Z.of S _ = _
  simp only [ev_mk, smul_of, image_image, map_mul, map_ev]

theorem aside_keep (V φ) : (Z.aside S V).map (Z.inner S (emb Φ 𝔼 φ)) ≤ Z.aside S V := by
  obtain ⟨φ, rfl⟩ := UltraPower.mk_surjective _ φ
  change ev (ev (emb Φ 𝔼 _)) • Z.of S _ ≤ _
  simp only [emb_mk, ev_mk, smul_of]
  refine Z.of_le S fun q => ?_
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  simpa [x_rest, (Free.rest_spec _ _).2.2.eq] using Submodule.smul_mem _ (op (ev (ev (φ q)))) (subset_span (mem_image_of_mem (S.x <| Free.rest ·) m))

theorem of_biUnion {ι : Type} (s : Finset ι) (N : ι → I → Set S.G) : (Z.of S fun q => ⋃ k ∈ s, N k q) = ⨆ k ∈ s, Z.of S (N k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ambient.of_empty]
  | insert k s _ ih => simp only [Finset.set_biUnion_insert, Finset.iSup_insert, of_union, ih]

theorem exists_aside (c : IsConvex D) (p : 0 < θ) : ∃ V, Tendsto V iteratedPairUltrafilter (X.systems D) ∧ (∀ i, (V i).Finite) ∧ Z.aside S (Z.times V) ≤ (Z.pairing S).gen D ∧
    Rk ((Z.pairing S).gen D) (Z.aside S (Z.times V)) ≤ .ofReal θ := by
  obtain ⟨A, sub, f, m, near⟩ := Z.exists_images S (good := (fun a q => od (a q)) '' (univ : Set (ℕ × ℕ → X.F))) (fun A f =>
    (exists_move_on odd (f.countable.biUnion fun a _ => countable_range a)).imp fun _ e a m => ⟨a, trivial, funext fun q => e _ (mem_biUnion m ⟨q, rfl⟩)⟩) c (ENNReal.ofReal_pos.2 p)
  obtain ⟨A, -, g, rfl⟩ := f.exists_subset_finite_image_eq sub
  have e : Z.aside S (Z.times fun i => (· i) '' A) = Z.images S (S.xs ((fun a q => od (a q)) '' A)) := by
    refine .trans ?_ (Z.of_terms S (𝒵 := S.xs _) (f.image _))
    exact congrArg (Z.of S) (funext fun q => by
      simp only [times, terms, tens_eq, image_image2, image2_image_left, image2_image_right, map_mul, (Free.rest_spec _ (0 : X.F)).1, (Free.rest_spec _ (0 : X.F)).2.1, map_ev, map_oddEmbedding])
  refine ⟨_, tendsto_terms c g fun a i => ?_, fun _ => g.image _, e.trans_le (Z.images_le S m), e ▸ near.le⟩
  obtain ⟨γ, k⟩ := exists_move_eq odd (mk₂ a)
  exact mem_of_eq_of_mem (eq_inv_smul_iff.2 (k.symm.trans (move_mk₂ ..))) (smul_mem_sections₃ γ⁻¹ (m _ ⟨a, i, rfl⟩))

theorem exists_mix {W : I → Set X.F} (f : ∀ q, (W q).Finite) (few : ∀ᶠ q : I in tripleUltrafilter, HasFewFunctions B.L θ (r * Z.κ q.2.2) (tens (A : Set X.F) (W q))) (κ0 : 0 < κ)
    (rich : 3 / 4 ≤ excess B.L κ (A : Set X.F) ∅) (lt : 4 * r < s * κ) (p : 0 < θ) (J) : ∃ (z : B.Mix A) (V : I → Set X.F) (w : 𝔼), ‖w‖ ≤ 3 * θ ∧ Z.aside S V ≤ Z.aside S W ∧
      Rk (Z.aside S V) ⊥ ≤ .ofReal s ∧ letI u (a) : 𝔼 := .diag tripleUltrafilter (S.x (move J a))
      IsUnit (z.of S J u) ∧ Rk ((Z.aside S W).map (Z.inner S (z.of S J u))) (Z.spread S z J u (Z.aside S V) ⊔ w • ⊤) = 0 := by
  have : Nonempty B.Covering := ⟨0, 0, ∅⟩
  obtain ⟨x, h⟩ := (few.mono fun q h => S.exists_covering (s := s * Z.κ q.2.2) (f q) h κ0 rich (by nlinarith [show (0 : ℝ) < Z.κ q.2.2 from mod_cast Z.pos _]) p J).choice
  have unit : IsUnit (UltraPower.mk tripleUltrafilter (x · |>.sum A)) :=
    isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank ..) (tendsto_const_nhds.congr' (h.mono fun _ h => (isUnit_iff_rank.1 h.2.2.1).symm)))
  let z : B.Mix A := ⟨fun b => .mk tripleUltrafilter (x · |>.c b), fun b a => .mk tripleUltrafilter (x · |>.ω b a), by
    simpa only [emb_mk, show ∀ a : X.F, UltraPower.diag tripleUltrafilter a = .mk tripleUltrafilter fun _ => a from fun _ => rfl, ← map_mul (UltraPower.mk tripleUltrafilter), ← map_sum, Finset.sum_fn] using! unit⟩
  have place (c : I → B.L) : emb Φ 𝔼 (placed J (.mk tripleUltrafilter c)) = .mk tripleUltrafilter fun q => S.x (moveHom J (emb _ X.F (c q))) := by
    simp only [placed, show ∀ a : Φ, moveHom J a = move J a from fun _ => rfl, emb_mk, move_mk, hom_move S.y, ← S.agree, ← hom_move S.x]; rfl
  have prod (b a) : emb Φ 𝔼 (placed J (z.c b)) * .diag tripleUltrafilter (S.x (move J a)) = .mk tripleUltrafilter fun q => S.x (moveHom J (emb _ X.F ((x q).c b) * a)) := by
    simp only [z, place, map_mul]; exact (map_mul (UltraPower.mk tripleUltrafilter) ..).symm
  have sum : z.of S J (fun a => .diag tripleUltrafilter (S.x (move J a))) = .mk tripleUltrafilter fun q => S.x (moveHom J ((x q).sum A)) := by
    simp only [Mix.of, prod]
    simp only [z, place, ← map_mul (UltraPower.mk tripleUltrafilter), ← map_sum, Finset.sum_fn, Pi.mul_apply, ← map_mul]; rfl
  obtain ⟨w, n, l⟩ := Z.exists_share S (θ := 3 * θ) (N := fun q => (fun v => S.x (ev (ev (move J ((x q).sum A))) * Free.rest v)) '' W q)
    (N' := fun q => ⋃ k ∈ Finset.univ ×ˢ A, (fun v => S.x (ev (ev (move J (emb _ X.F ((x q).c k.1) * k.2))) * Free.rest v)) '' ((x q).t ∩ span B.Lᵐᵒᵖ (W q))) le_rfl
    (h.mono fun _ h => by simpa only [mul_zero, inter_eq_left.2 h.1] using h.2.2.2)
  refine ⟨z, fun q => (x q).t ∩ span B.Lᵐᵒᵖ (W q), w, n, Z.of_le S fun q => image_subset_iff.2 fun v m => image_image S.x Free.rest _ ▸ S.mem_span (Free.rest_mem m.2), ?_, ?_, ?_⟩
  · have := Ambient.Rk_of_le (S.dimLe (s := s) (V := fun q => Free.rest '' ((x q).t ∩ span B.Lᵐᵒᵖ (W q))) (Z.pos ·.2.2) fun η p =>
      h.mono fun _ h => ((h.2.1.of (.of_subset inter_subset_left)).map Free.rest Free.rest Free.rest_emb).weaken p.le le_rfl)
    simpa only [Ambient.of_empty, image_image] using this
  · rw [sum]
    simpa only [show ∀ a : Φ, moveHom J a = move J a from fun _ => rfl, move_mk, UltraPower.map_mk] using! (unit.map (moveHom J)).map (UltraPower.map tripleUltrafilter S.x)
  · rw [of_biUnion] at l
    simp only [iSup_prod, Finset.mem_product, Finset.mem_univ, true_and, ENNReal.ofReal_zero, le_zero_iff] at l
    simpa only [sum, spread, prod, map_aside] using! l

end Seed

end FormsAsCovers.Summit.Diagonal.Fibration
