import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.DeepFamilyExcess
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Defs

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Pairing FormsAsCovers.Summit.Far.Line Filter Topology
open GaussianFoundations.TestsBoundedBy (even)
open Words (Lat Case)
open Lift.Worlds (weight)
open scoped NNReal

variable {P P' P₀ K Ψ α ι Arr N σ : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {V : Boxes.Surface K Ψ P₀} {z : P₀ → ℝ} [Fintype σ] {C c₀ : ℝ≥0} {w : σ → N → ℤ}

theorem excess_mem {J I E Q part o} {Y : Case K Ψ Arr N J I E Q} {f : σ → Lift.Worlds.Family Arr C} (rule : Y.R = Lift.Worlds.rule f w) (one : Y.F.letter (.inl o) = 1)
    (bits : ∀ k p, weight w part k p = 0 ∨ weight w part k p = 1) (y : Bool → _) (p) :
    |Y.excess part o ((Orders.Formula.map ⊤ (y false)).comap (y true)) p| ≤ Fintype.card σ * (C * RamanujanBound.len (spaceOf (wordOf Y))) := by
  rw [Lift.Worlds.excess_eq rule one bits y p]
  refine le_of_eq_of_le (by rw [zero_mul, sub_zero]) (abs_weights (κ := 0) (b := 0) (bits · p) fun k => ?_)
  have h := (f k).limit.2 Y.P.V
  have le {Z} (g : Z ⟶ (Y.single.comap .inl).spaces) := (h.mono (cokernel.π g) inferInstance).trans ((f k).limit.le Y.P.V _)
  have pos Z := (h.zero (isZero_cokernel_of_epi (𝟙 Z))).ge.trans (h.mono (cokernel.π _) inferInstance)
  rw [zero_mul, sub_zero]; exact abs_sub_le_of_nonneg_of_le (pos _) (le _) (pos _) (le _)

variable [Divisors P] [Divisors P'] [Nonempty P] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} [Fintype α] [DecidableEq α] [Fintype ι]
  (list : Option α → Terms X X') {H : (Summit.convex P).Convex} (g : Deg H) (U : P' → ℝ) {t : ℝ} {S : Pairing X'} {f : Lined ι X X'} {Λ₀ Λ : Degrees K Ψ} (δ : f.link.Lowering S Λ₀)
  {I : Type} (l : Filter I) {fl : Flow X Λ t} (κ : X.k →ₒ K) {E : Diagonal.Base X'} {slope : (P' → ℝ) → ℝ → E.cone} {𝓢 : I → S.Scene slope} [∀ i, Algebra ℚ (𝓢 i).R]
  [∀ i, RamanujanBound.BigLength (𝓢 i).R] {φ : ∀ i, Ψ →+* Module.End (𝓢 i).R (𝓢 i).N} (acts : ∀ i x, φ i (fl.back x) = Module.toModuleEnd (𝓢 i).R (S := S.Φ) (𝓢 i).N (δ.j x))

variable (n V z) in
set_option maxHeartbeats 800000 in
theorem exists_accuracy [RamanujanBound.IsHard (lin K)] (R : ℕ → σ → Lift.Worlds.Family Arr C) {π : Fin 3 ↪ N} (bits : ∀ k p, weight w (some ∘ π) k p = 0 ∨ weight w (some ∘ π) k p = 1)
    (c0 : 0 < c₀) (c₁ : ℝ≥0) (M : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ θ > 0, ∀ s : Script list δ n (t • g) U, s.IsTied κ θ → ∀ c ∈ Set.Icc c₀ c₁, ∀ ⦃r D₀ 𝒩 a⦄ ⦃m : ℕ → ℝ≥0⦄ ⦃Z : ℕ → Boxes.Cross V z⦄
      (F : ℕ → ∀ j, Words.Letters Arr (OwnSymbol X) (Shared X) (Z j).degrees (even '' s.Q)) ⦃B : ∀ j i, Boxes.Blocks (V := valuesOf (𝓢 i)) (Block α) r D₀ (Z j) (φ i)⦄
      (passes : ∀ j i, s.Passes (B j i)), letI ring := s.b.frame.ring.map fl.back.toRingHom
      Boxes.Decides c r D₀ Z 𝒩 ring (F · · |>.arrow) (fun n => Lift.Worlds.rule (R n) w) π → (∀ n j, (F n j).ring = ring ∧ ∀ e, (F n j).letter e = fl.back (s.letter e)) →
      (∀ x ∈ 𝒩, Lies ∅ x) → (∀ j, Tendsto (B j · |>.lat) l (Lat.deep _ {A | (Z j).degrees.IsTame A} 𝒩 (m j) ⊓ (Z j).boxed r D₀ a)) →
      ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ᶠ i in l, letI Y := s.case κ (acts i) (passes j i) (F n j) (Lift.Worlds.rule (R n) w)
        letI x := Y.excess (some ∘ π) none ((Orders.Formula.map ⊤ (polyOf list false)).comap (polyOf list true)); Y.len ≤ M → x 0 - x 1 ≤ ε := by
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt pos (c₁ * M)
  obtain ⟨γ, γ0, main⟩ := (eventually_mem_nhdsWithin.and (Case.eventually_excess_lt.{0} (K := K) (made_poly list) e0)).exists
  obtain ⟨θ, θ0, tight⟩ := exists_pos_mul_lt (mul_pos γ0.out (NNReal.coe_pos.2 c0)) (Fintype.card σ * C)
  obtain ⟨μ, μ0, short⟩ := exists_pos_mul_lt pos (4 * (Fintype.card σ * C))
  refine ⟨θ, θ0, fun s tied c bounds r D₀ 𝒩 a m Z F B passes decides letters central deep => ?_⟩
  let Y (p : (ℕ × ℕ) × I) := s.case κ (acts p.2) (passes p.1.2 p.2) (F p.1.1 p.1.2) (Lift.Worlds.rule (R p.1.1) w)
  let x p := (Y p).excess (some ∘ π) none ((Orders.Formula.map ⊤ (polyOf list false)).comap (polyOf list true))
  suffices ∀ᶠ p in (atTop.curry atTop).curry l, (Y p).len ≤ M → x p 0 - x p 1 ≤ ε from this
  have one n j : (F n j).letter (.inl none) = 1 := Subtype.ext (((letters n j).2 _).trans (map_one fl.back))
  have plain j := (Lat.tendsto_deep fun _ => id).1 (tendsto_inf.1 (deep j)).1
  have moved j := deep_move (plain j).1 (s.b.g⁻¹ : Site ≃ Site).toEmbedding
  have generic y (m : y ∈ s.b.frame.ring) η (p : 0 < η) : ∀ᶠ p in (atTop.curry atTop).curry l, Line.IsGeneric (Y p).P.φ (wordOf (Y p)) (Y p).len η (fl.back y) :=
    eventually_curry_iff.2 (.of_forall fun a => eventually_generic (F a.1 a.2).isRing.tame (moved a.2) (F a.1 a.2).isRing.tame ((letters ..).1.ge ⟨y, m, rfl⟩) p)
  have lim : Tendsto Y ((atTop.curry atTop).curry l) (Boxes.cases _ F (fun n => Lift.Worlds.rule (R n) w) fun j => Lat.deep _ {A | (Z j).degrees.IsTame A} 𝒩 (m j) ⊓ (Z j).boxed r D₀ a) :=
    fun T h => ((Boxes.eventually_cases (p := (· ∈ T))).1 h).mono fun n h => h.mono fun j h => ((tendsto_inf.2 ⟨(Lat.tendsto_deep fun _ => id).2 ⟨moved j, (plain j).2.mono fun i =>
      .imp_right fun h y m => (h y m).imp fun k h => by
        rwa [← move_eq_self (s.b.g⁻¹ : Site ≃ Site).toEmbedding (show Lies ∅ (y ^ k) from (lying Ψ ∅).pow_mem (central y m) k) nofun] at h⟩,
      (Boxes.Cross.closed_boxed.move _).comp (tendsto_inf.1 (deep j)).2⟩).eventually h).mono fun _ h => h ..
  refine mem_iff_ultrafilter.2 fun 𝓘 le => ?_
  obtain large | tiny := 𝓘.em fun p => μ ≤ (Y p).len
  · obtain ⟨b⟩ := Words.nonempty_blocks (s.countable.image even)
    obtain ⟨𝒰, 𝒱, limit, compares⟩ := decides (s.countable.image even) b F none _ (fun n j => ⟨(letters n j).1, rfl, one n j⟩) (fun _ _ => id)
      (fun n j => ⟨(letters n j).1 ▸ (F n j).isRing.tame, fun s => (((F n j).setup Unit b (some ∘ π)).rings s).tame⟩) m a 𝓘 Y (lim.mono_left le) μ μ0 large
    filter_upwards [large, main limit compares (s.definesAt (fl := fl) (Y := Y) tied limit (fun _ => (letters ..).1) (fun _ => (letters ..).2)
      (fun p y l => (ite_eq_left l).trans (congrArg (LinearMap.compLeft · (Block α)) (s.regroup_back (acts p.2) _).symm)) μ0 large (fun y m η p => le (generic y m η p))
      (fun p => Lift.Worlds.rank_idem (X := Y p) rfl (one ..) bits) γ0.out.le fun _ => tight.le.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 bounds.1) γ0.out.le))] with p a b bound
    exact ((div_lt_iff₀ (mul_pos (NNReal.coe_pos.2 (c0.trans_le bounds.1)) (μ0.trans_le a))).1 b).le.trans
      (by have := μ0.le.trans a; grw [NNReal.coe_le_coe.2 bounds.2, bound]; linarith only [small])
  filter_upwards [tiny, le (generic 1 (one_mem _) μ μ0)] with p a b _
  rw [Line.IsGeneric, map_one, map_one, onPairs_id ⟨le_rfl, le_rfl⟩ (by simp), RamanujanBound.rank_id, norm_one] at b
  have each k : |x p k| ≤ Fintype.card σ * (C * (2 * μ)) := (excess_mem (Y := Y p) rfl (one ..) bits (polyOf list) k).trans (by gcongr; linarith only [le_of_abs_le b, not_le.1 a])
  linarith only [short, le_of_abs_le (each 0), neg_le_of_abs_le (each 1)]

end FormsAsCovers.Summit.Far.Subquotient₃
