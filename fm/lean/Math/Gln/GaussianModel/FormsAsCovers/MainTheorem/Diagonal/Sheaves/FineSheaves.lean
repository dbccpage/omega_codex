import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.GeneratedLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChangeLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FineSheaves.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.LatticeEmbedding

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding Native
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {H : P → ℝ} {l : Filter I} {𝔅 : (P → ℝ) → Set X.self.Fn} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}

variable (X) in
def wildHom : UltraPower X.F tripleUltrafilter →ₒ X.self.flat.Fn := ⟨wild X, fun g => (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun z => by
    rw [UltraPower.smul_mk, wild_mk, wild_mk]; exact (congrArg mk₃ (funext fun q => map_smul X.self.embed g (z q))).trans (smul_mk₃ ..).symm,
  fun _ => norm_hom ..⟩

variable [NeZero d]

abbrev TrueLimit.host {V : Type} {Y : X.Over} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} (L : TrueLimit ρ) : TrueValuedModule X where
  Y := Y
  N := L.N
  closed := L.closed
  y := L.limit.host.even.y
  ρ := L.w.comp ev
  j := (UltraPower.map late (UltraPower.map late (UltraPower.map late (groundFn Y)))).comp (wildHom X)
  terms z := (congrArg _ (wild_mk z)).trans ((map_mk₃ (groundFn Y) _).trans (congrArg mk₃ (funext fun _ =>
    (UltraPower.map_mk _ _).trans (congrArg (UltraPower.mk late) (funext fun _ => UltraPower.map_mk _ _)))))
  same := RingHom.ext fun s => congrArg L.w (move_hom ((UltraPower.map late (UltraPower.map late (UltraPower.map late (groundFn Y)))).comp (wildHom X)) TestsBoundedBy.even s)

theorem Scales.finite_wide (S : Scales κ B H l) [l.NeBot] (spans : B.Spans 𝔅 wide) (large : IsLarge H) {i} {A : Native X} (L : A.Limit) {Γ : Deg (S.h i) → _} (k : A.Lattice Γ) (D n) :
    𝔤 (⨆ s ∈ wide n, (L.lim (Γ D)).map (L.host.even.y s)) ⊥ ≠ ∞ := by
  obtain ⟨j, based⟩ := (S.deep.eventually (spans.wide n 1 one_pos)).exists
  obtain ⟨t, le, pos⟩ := ((large.eventually_le (B.convex (S.E j).2)).and (eventually_ge_atTop 0)).exists
  have above : H ≤ S.h i := S.eq i ▸ le_add_of_nonneg_right (S.up i)
  refine ne_top_of_le_ne_top (k.finite (t • (convex P).polar _ + D + (1 : ℝ) • (convex P).polar _))
    ((Gauge.mono_left _ (iSup₂_le fun s m => ?_)).trans ((Gauge.closure_left ..).trans_le (L.gauge_bot _)))
  refine le_trans (le_iSup₂_of_le (wildHom X (ev s)) ?_ le_rfl) (L.hull_le (large.isBig (S.h i).2 above) k D _ one_pos)
  exact Set.mem_of_eq_of_mem (move_hom ..).symm (Robustness.Covers.move_wide _ (Model.Over.wideSec_mono ((one_smul ..).trans_le (le.trans (smul_le_smul_of_nonneg_left above pos)))
    ((based s m).mem (fun _ => spans.exact) (B.convex (S.E j).2) zero_le_one)))

set_option maxHeartbeats 800000 in
theorem SheafComparison.HasLinks.decides {J} (links : HasLinks d J) (pJ : 0 < J) : ∃ (N : ℕ) (C : ℝ≥0), 3 * d < N ∧ ∀ {P : Type} (κ : Type) [Divisors P] [Fintype κ] {X : Model P d} {H}, IsConvex H →
    IsLarge H → ∀ δ ∈ Set.Ioc (0 : ℝ) 5⁻¹, ∀ m, ∀ η > 0, ∃ ε > 0, ∀ {I : Type} {B : Base X} {l : Filter I} {𝔅 wide β F₀ s a b} (S : Scales κ B H l), HasKernels B wide β F₀ → IsCell F₀ β →
      B.Spans 𝔅 wide → S.IsSmall N → S.IsSteady β ε s b → 1 ≤ s → b ∈ Set.Ioc 0 1 → a ∈ Set.Ioc 0 1 →
      Transport.Deep X l (H := S.h) (S.T · |>.lin) (fun i => Subtype.val '' Set.range (S.g i)) (fun i => (convex P).polar (S.h i)) a →
      ∀ {Y : I → X.Over} {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (Y i).Cᵐᵒᵖ (V i)] {ρ : ∀ i, (Y i).Fn →+* Module.End (Y i).Cᵐᵒᵖ (V i)}
        {Γ Z : Bool → ∀ i, Deg (S.h i) → (Native.over (ρ i)).Sub} {x : Bool → I → ℝ} {Φ} {ζ ξ m' : ℝ≥0}, (∀ k i, (Native.over (ρ i)).Lattice (Γ k i) ∧ ∀ D, IsOdd (ρ i) (Γ k i D)) →
        IsSlowFamily 𝔅 H l (S.E ·) S.h (.over <| ρ ·) N m' Φ →
        (∀ᶠ i in l, ∀ k, (Native.over (ρ i)).Quotient (S.T i) (S.g i) N (5 * δ) m η ζ (Γ k i) (Z k i) (x k i) ∧
          (Native.over (ρ i)).Extends (∀ s, Commute · (ρ i s)) (N - (3 * d + 1)) δ ξ (Φ i) (Γ k i) (Z k i) (Z (!k) i)) →
        ∀ᶠ i in l, |x true i - x false i| ≤ C * (η + a * ξ) + C * (s * (η + b * ζ)) := by
  classical
  obtain ⟨K, far, K', blurs⟩ := exists_hasBlurs d J
  obtain ⟨N, C, pC, pN, sides⟩ := exists_sides d K K'
  obtain ⟨c, eq⟩ : ∃ c : ℝ≥0, 4 * (2 * (J * (J + 1))) * (K + 5 * K' + 4) = c := ⟨_, rfl⟩
  obtain ⟨O, top⟩ := exists_gt (N + J + K + 3 * d + 7)
  refine ⟨O, c * (2 * C + 4) + 2 * C, by omega, fun {P} κ _ _ X H cv large δ narrow m η pos => ?_⟩
  obtain ⟨θ, mem, ε, pε, sides⟩ := sides κ (X := X) cv large δ narrow m η pos
  refine ⟨ε, pε, fun {I B l 𝔅 wide β F₀ s a b} S kernels cell spans little steady ls lb la norm Y V _ _ ρ Γ Z x Φ ζ ξ m' free slow pairs => ?_⟩
  obtain rfl | _ := l.eq_or_neBot; · exact eventually_bot
  have := Divisors.nonempty P
  have L (i) : TrueLimit (ρ i) := Classical.ofNonempty
  have big (i) : X.IsBig (S.h i) := large.isBig (S.h i).2 (S.eq i ▸ le_add_of_nonneg_right (S.up i))
  obtain ⟨W, lattice, same⟩ : ∃ W : Bool → ∀ i, Deg (S.h i) → _, (∀ k i, (Native.over (ρ i)).Lattice (W k i)) ∧ ∀ᶠ i in l, ∀ k, W k i = Z k i :=
    ⟨fun k i => if (Native.over (ρ i)).Lattice (Z k i) then Z k i else Γ k i, fun k i => by dsimp only; split; exacts [‹_›, (free k i).1],
      pairs.mono fun _ p k => ite_eq_left (p k).1.tame.choose_spec.2.1⟩
  obtain ⟨M, Φ', Γ', Z', rΦ, rΓ, rZ, facts⟩ := (sides S spans (little.mono' pN (by omega)) steady ls lb
    (L · |>.limit) (Z := W) (x := x) (ζ := ζ) (ξ := ξ) (fun k i => ⟨(free k i).1, lattice k i⟩)
    (fun k => (pairs.and same).mono fun i p => ⟨(p.2 k).symm ▸ (p.1 k).1.shorten (big i).nonneg (by omega), fun D => (L i).keeps ((free k i).2 D) ((free k i).1.finite D)⟩)
    (slow.shorten (big · |>.nonneg) (by positivity) (by norm_cast; omega)) ((pairs.and same).mono fun i p k => by
      rw [p.2, p.2]; exact ⟨(p.1 k).2.maps.imp fun _ => .imp_left (L i).lifts, fun n o => (p.1 k).2.short n (by omega)⟩)).exists
  have compares := links.compares (large := fun i => large.imp fun _ k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (S.eq i ▸ le_add_of_nonneg_right (S.up i)) k.1.le)⟩)
    (wide := wide) (E := S.E) (eq := S.eq) (deep := S.deep) (A := (L · |>.host))
    (U := fun i k => (L i).lim (Γ k i ((3 * d : ℝ) • (convex P).polar (S.h i)))) (fun i => ⟨big i, (S.plain i).1⟩) norm <| little.mono fun i o => ⟨(o · |>.1), fun k =>
      ⟨((L i).limit.full ((free k i).1.full _)).even, S.finite_wide spans large (L i).limit (free k i).1 _, (gauge_eq_Rk ..).symm.trans ((L i).odd ((free k i).2 _) ((free k i).1.finite _))⟩⟩
  refine (joined (S := (S.limit (L · |>.limit)).even) (x := fun i k => x k i) far (blurs kernels cell) cv large (fun i => ⟨S.up i, S.plain i⟩) compares
    (facts.mono fun i o k => ⟨((L i).limit.full ((free k i).1.full _)).even, o.1 k⟩) la mem (mul_pos pC pos)
    ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)) rΦ rΓ rZ (((little.mono' pJ (by omega)).and facts).mono fun i ⟨k, _, kills, _⟩ j =>
      ⟨(k j).1, S.dom cv (k j).2.2.2, (k j).2.2.1, kills j⟩) (facts.mono fun _ k => k.2.2)).mono fun i k => k.trans ?_
  rw [eq]; push_cast
  have := la.1; have := lb.1
  linarith only [mul_le_mul_of_nonneg_left la.2 (show (0 : ℝ) ≤ c * (4 + C) * η by positivity),
    show (0 : ℝ) ≤ c * (2 * C + 3) * (a * ξ) + 2 * C * (η + a * ξ) + c * (2 * C + 4) * (s * (η + b * ζ)) by positivity]

end FormsAsCovers.Summit.Diagonal
