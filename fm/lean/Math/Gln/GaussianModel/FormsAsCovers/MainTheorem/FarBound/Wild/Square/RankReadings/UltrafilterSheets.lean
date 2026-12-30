import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.Scalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Summit.Robustness.Join
open Grand.Variety (late ev od emb)
open Diagonal.Seeds (twice)
open Set (Icc)
open QuaternionForms (Rk)
open scoped ENNReal NNReal Grand.Volume

variable {P I : Type} [Divisors P] {d n r k N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} {D : Data X c} {H : (convex P).Convex}

variable {U Y : P → ℝ} {γ : ℝ} (L : I → Compare.Level D.slow D.footed.pull U) (l : Filter I) (z : Budget r)

structure Tames {s : Whole.Level → I} (𝕋 : Whole.Level → Summit.Near.EvenSiteBaseChange D.slow.self) (A : ∀ q, Side D.slow (L (s q)).H (𝕋 q).base.Cᵐᵒᵖ) : Prop where
  finite (q : Whole.Level) : (A q).G.IsFinite ∧ (A q).N ≤ (A q).G
  tame : ∀ᶠ q in levels, (A q).IsTame (𝕋 q) (L (s q)).p (L (s q)).D z.k z.R r (5 * z.θ) z.b (z.δ / 2) z.η
  bounded (t : ℝ) : ∀ᶠ q in levels, Rk ((A q).G.row (t • (L (s q)).p)) ⊥ ≤ z.bound t

set_option maxHeartbeats 800000 in
structure Case (Y : P → ℝ) (γ : ℝ) (cell : Set (Blur.Diagonal.Label n)) (𝓐 : Finset (Op (Sht (matrices Ω) n))) where
  s : Whole.Level → I
  deep (i : ℕ × ℕ) : Tendsto (s ⟨i, ·⟩) late l
  g : c.𝔾
  mem : g.1 ∈ Subtype.val '' cell
  𝕋 : Whole.Level → Summit.Near.EvenSiteBaseChange D.slow.self
  (A B : ∀ q, Side D.slow (L (s q)).H (𝕋 q).base.Cᵐᵒᵖ)
  left : Tames L z 𝕋 A
  right : Tames L z 𝕋 B
  regular : ∀ᶠ q in levels, (B q).IsRegular (𝕋 q) (L (s q)).ample r z.ξ z.s z.η
  υ (q : Whole.Level) : Deg (L (s q)).H
  eq (q : Whole.Level) : (υ q).1 = D.tilt z.κ q.1.1 g
  φ (q : Whole.Level) : X.self.Fn × X.self.Fn →+* Module.End (𝕋 q).base.Cᵐᵒᵖ ((A q).V × (B q).V)
  W : ℚ → ℚ → ℚ → Bool → ∀ q, Submodule (𝕋 q).base.Cᵐᵒᵖ ((A q).V × (B q).V)
  keeps : ∀ b ∈ z.𝓠, D.Keeps Y γ g 𝓐 z.e₀ levels (A := fun q => Compare.native ((A q).both (B q))) φ (·.1.1) (z.δ / 9) z.B z.𝓠 (W b)
  base : ∀ t ∈ z.𝓠, ∀ a ∈ z.𝓠, ∀ b ∈ z.𝓠, a ≤ b → ∀ q, ∀ x ∈ D.exact ((b - a : ℝ) • (L (s q)).Z.1), W a t t false q ≤ (W b t t false q).comap ((A q).both (B q) x)
  ties : ∀ t ∈ z.𝓠, ∀ᶠ q in levels, letI a := (t : ℝ) • (L (s q)).p + (t : ℝ) • υ q
    Compare.IsNearIsoToQuotients (((A q).top (B q)).row a) ((W t t t false q).map (φ q (origins D g (-t)))) ((A q).ker (B q) · |>.row a) z.η

variable {L l z} {cell : Set (Blur.Diagonal.Label n)}

local notation "𝕀" => Finset (Op (Sht (matrices Ω) n)) × Whole.Level

set_option maxHeartbeats 1600000 in
theorem exists_alike (F : Join.Frame D.footed.map L) (exact : F.B = D.exact) (letters : F.F = D.outline.shape.rest D.o) (compact : IsCompact cell) (big : D.slow.IsBig U)
    (margin : D.HasMargin U Y z.κ) (γ0 : 0 < γ) (deep : ∀ N : ℝ, ∀ᶠ i in l, U + N • D.footed.size ≤ (L i).p) (C : ∀ 𝓐, Case L l z Y γ cell 𝓐) :
    ∃ 𝒰 : Ultrafilter 𝕀, (∀ ⦃p : 𝕀 → Prop⦄, (∀ 𝓐, ∀ᶠ q in levels, p (𝓐, q)) → ∀ᶠ i in 𝒰, p i) ∧
      Nonempty (Compare.Alike D.footed.map 𝒰.1 (L := fun i => L ((C i.1).s i.2)) (𝕋 := fun i => (C i.1).𝕋 i.2) (Compare.Twister.even _).mover
        (fun i => ((C i.1).A i.2).top ((C i.1).B i.2)) (fun i => ((C i.1).A i.2).ker ((C i.1).B i.2)) r (100 * z.η)) := by
  classical
  let 𝒱 : Ultrafilter (Finset (Op (Sht (matrices Ω) n))) := .of atTop
  have all ⦃p : 𝕀 → Prop⦄ (h : ∀ 𝓐, ∀ᶠ q in levels, p (𝓐, q)) : ∀ᶠ i in Ultrafilter.of (𝒱.1.curry levels.1), p i :=
    Ultrafilter.of_le _ (eventually_curry_iff.2 (.of_forall h))
  obtain ⟨_, ⟨g₁, -, rfl⟩, lim⟩ := (compact.image continuous_subtype_val).ultrafilter_le_nhds (𝒱.map (C · |>.g.1)) (tendsto_principal.2 (.of_forall (C · |>.mem)))
  obtain ⟨ρ, back⟩ := (Rat.cast_injective (α := ℝ)).hasLeftInverse
  have each {p : ℝ → Prop} : (∀ t ∈ z.𝓢, p t) ↔ ∀ t ∈ z.𝓠, p t := z.eq ▸ Finset.forall_mem_image
  refine ⟨_, all, Join.Frame.nonempty_alike (g := z.toGrid) (υ := fun i => (C i.1).υ i.2) (B := z.bound (2 * r + 3) + z.bound (2 * r + 3) + z.B)
    (Φ := fun i t b => ((C i.1).W (ρ b) (ρ t) (ρ t) false i.2).map ((C i.1).φ i.2 (origins D (C i.1).g (-ρ t))))
    { F with proper _ := F.proper _, base := { F.base with mem _ := F.base.mem _ }, toric _ := F.toric _, cleared _ := F.cleared _ } z.sparse (all fun 𝓐 => ?_)
    (fun i => Side.finite_top ((C _).left.finite _).1 ((C _).right.finite _).1) (fun i => Side.ker_sup ((C _).left.finite _).2 ((C _).right.finite _).2)
    (fun t => ⟨z.bound t + z.bound t, all fun 𝓐 => (((C 𝓐).left.bounded t).and ((C 𝓐).right.bounded t)).mono fun _ h => (Side.len_prod ..).trans_le (add_le_add h.1 h.2)⟩) ?_
    fun ε pos => ?_⟩
  · filter_upwards [(C 𝓐).left.tame, (C 𝓐).right.tame, (C 𝓐).regular, (C 𝓐).left.bounded (2 * r + 3), (C 𝓐).right.bounded (2 * r + 3), z.𝓠.eventually_all.2 (C 𝓐).ties,
      z.𝓠.eventually_all.2 fun b m => z.𝓠.eventually_all.2 ((C 𝓐).keeps b m).near] with q x y regular u v ties near
    refine Side.isWide x y regular ((F.base.mem _).1.trans (F.base.mem _).2) ((add_le_add u v).trans (mod_cast le_self_add)) ?_ ?_ <;> simp only [each, back _]
    exacts [ties, fun t m b i => ⟨fun k => map_le_comap _ (commute_origins ..) (((C 𝓐).keeps b i).acts q _) (((C 𝓐).keeps b i).full t m t m false q k),
      ((Rk.map_bot ..).trans_le (Rk.anti_right bot_le)).trans ((fam_eq ..).ge.trans ((near b i t m).1.trans (mod_cast le_add_self)))⟩]
  · simp only [each, back _, exact, Rat.cast_le]
    exact fun t m a i b j le q s k => map_le_comap _ (commute_origins ..) (((C q.1).keeps a i).acts q.2 s) ((C q.1).base t m a i b j le q.2 s k)
  obtain ⟨u, orders, takes⟩ := D.exists_units (𝒱 := 𝒱) (l := levels.1) (term := (·.1.1)) (e₀ := z.e₀) (δ := z.δ / 9) (B := z.B) (𝓢 := z.𝓠)
    (g := (C · |>.g)) (𝓐 := id) (A := fun i => Compare.native (((C i.1).A i.2).both ((C i.1).B i.2)))
    (φ := fun i => (C i.1).φ i.2) (Φ := fun (b : z.𝓠) t s o i => (C i.1).W b t s o i.2) (p := fun i => (L ((C i.1).s i.2)).p) (fun b 𝓐 => (C 𝓐).keeps b b.2) γ0 z.e0
    (div_pos z.sparse.1 (by norm_num)).ne' Whole.runs.term (tendsto_id'.2 (Ultrafilter.of_le _)) lim big margin (fun _ => (L _).ample.nef)
    (fun 𝓐 N => Whole.eventually_levels.2 (.of_forall fun i => ((C 𝓐).deep i).eventually (deep (N i.1)))) pos z.pos
  refine ⟨u ∘ ρ, Ultrafilter.of_le _ (orders.mono fun i h => each.2 fun t m => ?_), ?_⟩
  · rw [Function.comp, back]; simp only [← (C i.1).eq] at h; exact h t m
  simp only [each, Function.comp, back _, Rat.cast_le]
  rw [show (9 * ↑(z.δ / 9) : ℝ≥0∞) = z.δ from mod_cast mul_div_cancel₀ _ (by norm_num)] at takes
  exact fun a i t j b k le => (takes a i t j le ⟨b, k⟩).mono fun _ h m => Ultrafilter.of_le _ (h (letters.le m))

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
