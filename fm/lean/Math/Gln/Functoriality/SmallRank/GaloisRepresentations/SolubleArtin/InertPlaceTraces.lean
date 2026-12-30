import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.CocycleRestriction
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.M9
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {c : Cfg} {X : Type} [MulAction (Gal c.F) X]
theorem good_lvl {e : Coc (Gal c.F) X} {L : Fld} (k : e.Kill (RelativeGaloisSubgroup c.F L)) {w : PrimeWithFrobenius c.F}
    (hI : Ine w.P ⊓ Gal c.F ≤ Gal L) (hA : c.sys.In w ≤ c.sys.A) : c.sys.Good e w :=
  ⟨hA, fun n hn x => k n (Subgroup.mem_subgroupOf.2 (hI ⟨Subgroup.mem_subgroupOf.1 hn, n.2⟩)) x⟩
theorem good_pow {e : Coc (Gal c.F) X} {w : PrimeWithFrobenius c.F} (g : c.sys.Good e w) (n : ℕ) : c.sys.Good (e ^ n) w :=
  ⟨g.1, kill_pow g.2 n⟩
theorem chf (hM : MonomialRepresentationOfCocycle) {e : Coc (Gal c.F) X} (a : c.sys.Adm e) (x : X) : Chf c.F (subgroupExtendByZero₃ e.ch) := by
  obtain ⟨fi, fx, N, ⟨L, fL, gL, rfl⟩, k⟩ := a
  haveI := fi
  exact (hM c.F c.F c.M L X e x le_rfl c.sol.1 (gal_sol c.sol) fL k fx).1
theorem eta_pow (ax : c.sys.Base) (g : Gal c.F) {j : ℕ} (h : c.sys.p ∣ j) : ((c.sys.η g : ℂˣ) : ℂ) ^ j = 1 := by
  obtain ⟨m, rfl⟩ := h
  have e : (c.sys.η g) ^ c.sys.p = 1 := by
    have := congrArg (fun f : Gal c.F →* ℂˣ => f g) ax.2.1
    simpa using this
  rw [pow_mul, ← Units.val_pow_eq_pow_val, e]; simp
theorem dvd_of (ax : c.sys.Base) {g : Gal c.F} (n : c.sys.η g ≠ 1) {j : ℕ} (h : ((c.sys.η g : ℂˣ) : ℂ) ^ j = 1) :
    c.sys.p ∣ j := by
  have e : (c.sys.η g) ^ c.sys.p = 1 := by
    have := congrArg (fun f : Gal c.F →* ℂˣ => f g) ax.2.1
    simpa using this
  haveI : Fact c.sys.p.Prime := ⟨ax.1⟩
  have o := orderOf_eq_prime e n
  have : (c.sys.η g) ^ j = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h]; rfl)
  exact o ▸ orderOf_dvd_of_pow_eq_one this
theorem character_eq_of_place_eq (hE : MtE) (hM : MonomialRepresentationOfCocycle) {e : Coc (Gal c.F) X} (a : c.sys.Adm e) (x : X) {w w' : PrimeWithFrobenius c.F} (g : c.sys.Good e w)
    (v : w.v = w'.v) : e.ch w.g = e.ch w'.g := by
  have := ((hE c.F).2.2.2 0 e.ch (chf hM a x)).2.2 w w' v (fun u hu => ?_) 1
  · simpa using this
  · have hu' : u ∈ Gal c.F := hu.2
    rw [subgroupExtendByZero₃, dif_pos hu']
    exact cocycle_character_eq_of_mem_kill g.2 (Subgroup.mem_subgroupOf.2 hu.1)
theorem sat_same {w w' : PrimeWithFrobenius c.F} (y : CF c.F) (v : w.v = w'.v) : c.sys.sat y w = c.sys.sat y w' := by
  change satI {y} w.v = satI {y} w'.v
  rw [v]
end SolubleTowers.M9
namespace SolubleTowers
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction M9
theorem M9.m9_aux (hR : Ref) (hE : MtE) (hM : MonomialRepresentationOfCocycle) : M9 := by
  intro c ax tr X _ φ aφ ok trs
  have aφ' := aφ
  obtain ⟨fi, fx, N, ⟨L, fL, gL, rfl⟩, k⟩ := aφ'
  haveI := fi
  obtain ⟨y, dy⟩ := ax.ex X (φ ^ c.p) ok
  obtain ⟨r1, tw, ine⟩ := hR c X (φ ^ c.p) ok
  obtain ⟨w₀, -, i₀, g₀, e₀, c₀⟩ := ine trs L ∅ fL gL
  obtain ⟨w₁, n₁, i₁, g₁, e₁, c₁⟩ := ine trs L {w₀.v} fL gL
  have G₀ : c.sys.Good φ w₀ := good_lvl k i₀ g₀.1
  have G₁ : c.sys.Good φ w₁ := good_lvl k i₁ g₁.1
  have ne₁ : c.sys.Ne w₁ w₀ := fun e => n₁ (by rw [Finset.mem_singleton]; exact e)
  obtain ⟨x₀, fx₀⟩ := fix_of c₀
  obtain ⟨j₀, -, s₀'⟩ := tr X φ w₁ w₀ y aφ ok G₁ G₀ ne₁ e₁ e₀ ⟨x₀, fx₀⟩ dy
  have s₀ : (c.sys.sat y w₀).sum = ((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j₀ * (φ ^ c.p).ch w₀.g := s₀'
  obtain ⟨y', dy', sy⟩ := tw y ((c.p - 1) * j₀) dy
  refine ⟨y', dy', fun w gw => ?_⟩
  have hp : 1 ≤ c.p := c.pp.one_lt.le
  have hw₀ : (c.sys.sat y' w₀).sum = (φ ^ c.p).ch w₀.g := by
    rw [sy w₀ g₀, Multiset.sum_map_mul_left, Multiset.map_id', s₀, ← mul_assoc, ← pow_add,
      eta_pow ax.base w₀.g (j := (c.p - 1) * j₀ + j₀) ⟨j₀, by
        change (c.p - 1) * j₀ + j₀ = c.p * j₀
        nth_rewrite 2 [show c.p = c.p - 1 + 1 by omega]
        ring⟩, one_mul]
  by_cases h1 : c.sys.η w.g = 1
  · have := (r1 y' w dy' (good_pow gw _)).2 h1 1
    simpa using this
  by_cases h2 : w.v = w₀.v
  · rw [sat_same y' h2, hw₀]
    exact (character_eq_of_place_eq hE hM ok.1 x₀ (good_pow gw _) h2).symm
  · obtain ⟨j, s, s'⟩ := tr X φ w w₀ y' aφ ok gw G₀ h2 h1 e₀ ⟨x₀, fx₀⟩ dy'
    have e : ((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j = 1 := by
      have : (φ ^ c.p).ch w₀.g = ((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j * (φ ^ c.p).ch w₀.g := hw₀.symm.trans s'
      exact (mul_eq_right₀ c₀).1 this.symm
    have d := dvd_of ax.base e₀ e
    have := eta_pow ax.base w.g d
    change (c.sys.sat y' w).sum = _ at s
    rw [s]
    change ((c.sys.η w.g : ℂˣ) : ℂ) ^ j * _ = _
    rw [this, one_mul]
    rfl
end SolubleTowers
