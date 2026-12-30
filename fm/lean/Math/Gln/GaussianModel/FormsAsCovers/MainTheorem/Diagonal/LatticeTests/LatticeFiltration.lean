import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.Rank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.CutAtAngle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.SubquotientDefect
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.ThickPartAlongDivisor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Rate.Roof Transport FormsAsCovers.Language Finset
open RamanujanBound.Descent (cone toCone tri_cone)
open FormsAsCovers.Tests.Mods (covers_ofFn)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ρ : B →+* Module.End R V}
  [Module ℝ G] [BigLength R] {X Y Z : 𝔸.Large R} {a : G} {b n m : ℕ} {N : G → Submodule R V} {η δ : ℝ≥0} {E : 𝔸.Mod R} {f : E.obj ⟶ (𝔸.of R).obj (amb 𝒜 ρ)}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

abbrev dimOf (M : Submodule R V) : ℝ := (𝔤 M ⊥).toReal

theorem IsAmbient.hl (h : IsAmbient 𝔸 ρ) (a) {j} (n : j ≠ 0) : ((𝔸.of R).obj (amb 𝒜 ρ)).hl a j = 0 := (cohomologyLength_of_good₂ (h.good a) j).trans (ite_eq_right n)

theorem IsAmbient.earlier (h : IsAmbient 𝔸 ρ) (A : Rich 𝔸) (g : Y ⟶ (𝔸.of R).obj (amb 𝒜 ρ)) (l : n ≤ m) : hrank g (n • 𝔸.h) 0 ≤ (r + 1) * hrank g (m • 𝔸.h) 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s, e, no⟩ := A.sections (nsmul_mem A.mem k)
  simpa using hrank_earlier (a := n • 𝔸.h) (covers_ofFn no _) (List.forall_mem_ofFn_iff.2 e) (fun _ _ _ p => h.hl _ p.ne) g (η := hrank g ((n + k) • 𝔸.h) 0)
    fun _ _ => by grw [comp_times, hrank_comp_le_right (Y.times ..), hrank_twist, add_smul]

theorem earlier (A : Rich 𝔸) (g : Y ⟶ X) (l : n ≤ m) (z : ∀ k ≤ (r + 2) * m, ∀ j < 0, X.hl (k • 𝔸.h) j = 0) :
    hrank g (n • 𝔸.h) 0 ≤ (r + 1) * hrank g (m • 𝔸.h) 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s, e, no⟩ := A.sections (nsmul_mem A.mem k)
  simpa using hrank_earlier (a := n • 𝔸.h) (covers_ofFn no _) (List.forall_mem_ofFn_iff.2 e) (fun i l => by
    rw [List.length_ofFn] at l; rw [smul_smul, ← add_smul]; exact z _ (by nlinarith)) g (η := hrank g ((n + k) • 𝔸.h) 0)
    fun _ _ => by grw [comp_times, hrank_comp_le_right (Y.times ..), hrank_twist, add_smul]

theorem hrank_le_gauge (g : Y ⟶ X) {P : 𝔸.Large R} {f : P ⟶ X} {q : X ⟶ Z} (e : f ≫ q = 0) : hrank (g ≫ q) a 0 ≤ 𝔤 (rng g a) (rng f a) := by
  grw [← (𝔤).map_le ((Sec 𝔸 R a).map q).hom, ← rng_comp, ← rng_comp, e, ← gauge_rng]; simp [rng]

theorem homologyLength_cone_le₂ {u : X ⟶ Y} {q : Y ⟶ Z} (t : IsTri u q) {j} (fin : X.hl a (j + 1) ≠ ∞) (i : X.hl a (j + 1) ≤ hrank u a (j + 1)) : Z.hl a j ≤ Y.hl a j := by
  obtain ⟨k, t₂⟩ := t.inv
  have z : hrank k a (j + 1) ≤ 0 := ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (hrank_le_src u ..)) (by rwa [← cohomologyLength_eq_hrank_add t₂, zero_add])
  obtain ⟨o, t₃⟩ := t₂.inv
  have := (cohomologyLength_eq_hrank_add t₃ a (j + 1)).trans_le (add_le_add (hrank_le_src ..) z)
  simpa using this

theorem Rounds.hl_cone_le_of_rounds (h : Rounds b N η E f) {u : E.obj ⟶ Y} {q : Y ⟶ Z} (t : IsTri u q) {g} (e : u ≫ g = f) (l : n ≤ b) {j} (p : j < 0) :
    Z.hl (n • 𝔸.h) j ≤ Y.hl (n • 𝔸.h) j := homologyLength_cone_le₂ t (cohomologyLength_ne_top₂ E.2 _ _) <| by
  obtain z | z : j + 1 = 0 ∨ j + 1 < 0 := by omega
  · grw [z, h.inj l, ← e, hrank_comp_le_left]
  · rw [h.neg l _ z]; exact zero_le

theorem Rounds.abs_chi (h : Rounds b N η E f) (l : n ≤ b) : |E.obj.chi (n • 𝔸.h) - dimOf (N (n • 𝔸.h))| ≤ (r + 2) * η := by
  have fin := cohomologyLength_ne_top₂ E.2 (n • 𝔸.h)
  have p := ENNReal.toReal_le_add (h.homologyLength_le_add₂ l) ENNReal.coe_ne_top (h.finite l)
  have q := ENNReal.toReal_le_add (h.le_add_homologyLength l) ENNReal.coe_ne_top (fin 0)
  have c := abs_le.1 (Frame.abs_chi_le E (n • 𝔸.h))
  have i : Frame.irreg E (n • 𝔸.h) ≤ (r + 1) * η := by
    have := ENNReal.toReal_mono (by finiteness) (h.tsum_le l (J := {0}ᶜ) (by simp))
    rw [ENNReal.tsum_toReal_eq fun _ => fin _, _root_.tsum_subtype _ fun j => (E.obj.hl (n • 𝔸.h) j).toReal] at this
    rw [← (Frame.hasSum_irreg ..).tsum_eq]
    simpa [Set.indicator, Thick.len_coh, ENNReal.toReal_add] using this
  rw [Thick.len_coh] at c
  rw [ENNReal.coe_toReal] at p q
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [NeZero r]

variable (r) in
irreducible_def width : ℕ := (hullScale r).b₁.toNat

theorem le_width : r ≤ width r ∧ (width r : ℤ) = (hullScale r).b₁ := by
  have : (0 : ℤ) ≤ _ := (hullScale r).le_far
  have := (hullScale r).far_le
  rw [width_def]; omega

theorem hsum_eq (X : 𝔸.Large R) (J) : X.hsum (hullScale r) J = ∑ n ∈ range (width r + 1), ∑' j : J, X.hl (n • 𝔸.h) j := by
  rw [Large.hsum, ← le_width.2, show (hullScale r).b₀ = 0 from rfl, Int.Icc_eq_finset_map, sum_map]; simp

theorem hsum_le {J x} (h : ∀ n ≤ width r, ∑' j : (J : Set ℤ), X.hl (n • 𝔸.h) j ≤ x) : X.hsum (hullScale r) J ≤ (width r + 1) * x := by
  rw [hsum_eq]; exact (sum_le_card_nsmul _ _ _ fun n m => h n (mem_range_succ_iff.1 m)).trans (by simp)

local notation "Tm" => Descent.Tame (hullScale r)

theorem tame_iff : Tm X ↔ ∀ n ≤ width r, (∀ j < 0, X.hl (n • 𝔸.h) j = 0) ∧ X.hl (n • 𝔸.h) 0 ≠ ∞ := by
  refine Iff.trans (b := _ ∧ _) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩ ?_
  simp [hsum_eq, Nat.lt_succ_iff, forall_and]

variable (r) in
def stepCostConstant : ℝ := 40 * (hullScale r).C ^ 3 * (width r + 1) * (r + 2)

theorem stepCostConstant_pos : 0 < stepCostConstant r := by have := (hullScale r).one_le_C; unfold stepCostConstant; positivity

variable [Algebra ℚ R] {t : 𝔸.Mod R → ℝ} {ν : 𝔸.Large R → ℝ}

theorem IsRank.small (k : IsRank (hullScale r) t ν) (h : ∀ n ≤ width r, (∀ j < 0, X.hl (n • 𝔸.h) j = 0) ∧ X.hl (n • 𝔸.h) 0 ≤ (r + 2) * η) :
    Tm X ∧ ν X ≤ stepCostConstant r * η := by
  have := (hullScale r).one_le_C
  have x : Tm X := tame_iff.2 fun n l => (h n l).imp_right (ne_top_of_le_ne_top (by finiteness))
  refine ⟨x, ?_⟩
  grw [k.le x, ENNReal.toReal_mono (by finiteness) (hsum_le (x := (r + 2) * η) fun n l => by simpa using (h n l).2)]
  simp [stepCostConstant, ENNReal.toReal_add, mul_assoc]

theorem IsRank.step (k : IsRank (hullScale r) t ν) (A : Rich 𝔸) (h : Rounds ((r + 2) * width r) N η E f) (y : Tm Y) {g : Y ⟶ _}
    (l : 𝔤 (rng g (width r • 𝔸.h)) ((N (width r • 𝔸.h)).map (up 𝔸 ρ _)) ≤ δ) : ∃ (X : _) (i : X ⟶ Y), Tm X ∧ i ≫ g = 0 ∧
      (∀ n ≤ width r, ∀ ⦃Z⦄ (z : Z ⟶ X), hrank z (n • 𝔸.h) 0 ≤ hrank (z ≫ i) (n • 𝔸.h) 0) ∧ ν Y ≤ ν X + ν E.obj + stepCostConstant r * (δ + η) := by
  have far {n} (l : n ≤ width r) : n ≤ (r + 2) * width r := by nlinarith
  obtain ⟨Q, q, z, same⟩ := exists_kill (Γ := {c | width r • 𝔸.h - c ∈ A.nef}) (b := width r • 𝔸.h) (fun _ m n => A.good (add_mem m (nsmul_mem A.mem n)))
    (cone (biprod.desc f g))
  obtain ⟨H, p, t⟩ := IsTri.cocone (toCone _ ≫ q)
  obtain ⟨v, e⟩ := t.lift (biprod.desc f g) (by rw [← Category.assoc, (tri_cone _).zero, zero_comp])
  obtain ⟨d, t₁⟩ := t.inv
  have hull {n} (l : n ≤ width r) {j} (o : j ≤ 0) : H.hl (n • 𝔸.h) j ≤ hrank p (n • 𝔸.h) j := by
    grw [cohomologyLength_eq_hrank_add t₁, hrank_le_src d, cohomologyLength_shift₂, z _ (by simpa [sub_nsmul _ l, sub_eq_add_neg] using nsmul_mem A.mem (width r - n)) _ (by omega), zero_add]
  have neg {n} (l : n ≤ width r) (j) (o : j < 0) : H.hl (n • 𝔸.h) j = 0 := le_zero_iff.1 (by grw [hull l o.le, hrank_le_tgt, h.1.hl _ o.ne])
  have first : (biprod.inl ≫ v) ≫ p = f := by simp [e]
  have size {n} (o : n ≤ width r) : H.hl (n • 𝔸.h) 0 ≤ hrank f (n • 𝔸.h) 0 + (r + 1) * (δ + η) := by
    grw [hull o le_rfl, hrank_le_comp_add (tri_cone f) p, add_comm, earlier A _ o fun k l j p => le_zero_iff.1
      ((h.hl_cone_le_of_rounds (tri_cone f) (Category.comp_id f) l p).trans (h.1.hl _ p.ne).le), hrank_comp_le_add (tri_cone (biprod.desc f g)) p, ← same, Category.assoc, t.zero,
      hrank_zero, zero_add, hrank_le_gauge _ (tri_cone f).zero, rng_desc, (𝔤).self_sup, ← l, ← h.ge (far le_rfl), ← (𝔤).triangle]
  have fin n : hrank f (n • 𝔸.h) 0 ≠ ∞ := ne_top_of_le_ne_top (cohomologyLength_ne_top₂ E.2 ((n : ℕ) • 𝔸.h) 0) (hrank_le_src ..)
  have tame : Tm H := tame_iff.2 fun n l => ⟨neg l, ne_top_of_le_ne_top (by have := fin n; finiteness) (size l)⟩
  obtain ⟨C, c, tc⟩ := IsTri.cone (biprod.inl ≫ v)
  obtain ⟨tame', small⟩ := k.small (X := C) (η := δ + η) fun n l => ⟨fun j p => le_zero_iff.1 ((h.hl_cone_le_of_rounds tc first (far l) p).trans (neg l j p).le), by
    obtain ⟨c', tc'⟩ := tc.rot
    have : hrank c (n • 𝔸.h) 0 ≤ (r + 1) * (δ + η) := ENNReal.le_of_add_le_add_left (fin n) (by grw [← size l, cohomologyLength_eq_hrank_add tc, ← first, hrank_comp_le_left])
    grw [cohomologyLength_eq_hrank_add tc', this, hrank_le_tgt, cohomologyLength_shift₂, h.pos (far l) _ (by simp)]
    exact le_of_le_of_eq (add_le_add le_rfl (le_add_self (b := (δ : ℝ≥0∞)))) (by push_cast; ring)⟩
  obtain ⟨X, i, ti⟩ := IsTri.cocone (biprod.inr ≫ v)
  obtain ⟨o, t₂⟩ := ti.inv
  have inj {n} (l : n ≤ width r) {j} (p : j ≤ 0) {Z} (z : Z ⟶ X) : hrank z (n • 𝔸.h) j ≤ hrank (z ≫ i) (n • 𝔸.h) j := by
    grw [hrank_le_comp_add t₂ z, hrank_le_src o, cohomologyLength_shift₂, neg l _ (by omega), add_zero]
  have x : Tm X := tame_iff.2 fun n l => (tame_iff.1 y n l).imp (fun z j p => le_zero_iff.1 (((inj l p.le _).trans (hrank_le_tgt ..)).trans (z j p).le))
    (ne_top_of_le_ne_top · ((inj l le_rfl _).trans (hrank_le_tgt ..)))
  refine ⟨X, i, x, by simpa [e] using ti.zero =≫ p, fun n l _ => inj l le_rfl, ?_⟩
  push_cast at small
  linarith [k.ext ti.isExt x y tame, k.ext tc.isExt (tame_iff.2 fun n l => ⟨h.neg (far l), cohomologyLength_ne_top₂ E.2 _ _⟩) tame tame']

variable {U : ℕ → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)] {π : ∀ i, B →+* Module.End R (U i)} {φ : ∀ i, V →ₗ[R] U i}
  {M : ∀ i, G → Submodule R (U i)} {ε : ℕ → ℝ≥0} {P : ℕ → 𝔸.Mod R} {L : ℕ → Submodule R V}

variable (ρ π φ M ε P L) in
structure IsStep (i : ℕ) : Prop where
  commutes : Commutes ρ (π i) (φ i)
  rounds : ∃ f, Rounds (ρ := π i) ((r + 2) * width r) (M i) (ε i) (P i) f
  ker : L i ⊓ (φ i).ker ≤ L (i + 1)
  map : 𝔤 ((L i).map (φ i)) (M i (width r • 𝔸.h)) ≤ ε i

theorem IsRank.le_sum (k : IsRank (hullScale r) t ν) (A : Rich 𝔸) (h : Rounds (width r) N η E f) (s : ∀ i < m, IsStep ρ π φ M ε P L i)
    (first : N (width r • 𝔸.h) ≤ L 0) (last : 𝔤 (L m) ⊥ ≤ η) : ν E.obj ≤ ∑ i ∈ range m, (ν (P i).obj + 2 * stepCostConstant r * ε i) + 2 * stepCostConstant r * η := by
  have c := stepCostConstant_pos (r := r)
  suffices ∃ (Y : _) (g : Y ⟶ _) (d : ℝ≥0), Tm Y ∧ (∀ n ≤ width r, ∀ ⦃Z⦄ (z : Z ⟶ Y), hrank z (n • 𝔸.h) 0 ≤ hrank (z ≫ g) (n • 𝔸.h) 0) ∧
      𝔤 (rng g (width r • 𝔸.h)) ((L m).map (up 𝔸 ρ _)) ≤ d ∧
      ν E.obj + stepCostConstant r * d ≤ ν Y + ∑ i ∈ range m, (ν (P i).obj + 2 * stepCostConstant r * ε i) + stepCostConstant r * η by
    obtain ⟨Y, g, d, y, inj, l, le⟩ := this
    have := (k.small (X := Y) (η := d + η) fun n o => ⟨(tame_iff.1 y n o).1, by
      grw [hl, inj n o, Category.id_comp, h.1.earlier A g o, ← gauge_rng, (𝔤).triangle _ ((L m).map (up 𝔸 ρ _)), l, h.1.gauge_bot, last]
      exact mul_le_mul' (by gcongr; simp) le_rfl⟩).2
    push_cast at this; linarith
  clear last
  induction m with
  | zero => exact ⟨_, f, η, tame_iff.2 fun n l => ⟨h.neg l, cohomologyLength_ne_top₂ E.2 _ _⟩, fun n l _ => h.hrank_le l, by grw [← first, h.le le_rfl], by simp⟩
  | succ m ih =>
    obtain ⟨Y, g, d, y, inj, l, le⟩ := ih fun i l => s i (by omega)
    obtain ⟨u, ⟨p, o⟩, ker, map⟩ := s m m.lt_succ_self
    set ψ := ((Sec 𝔸 R (width r • 𝔸.h)).map ((𝔸.of R).map (u.hom 𝒜))).hom
    rw [← (𝔤).map_add_comap ψ (Submodule.le_comap_map ..)] at l
    obtain ⟨e, he, -⟩ := ENNReal.le_coe_iff.1 (le_self_add.trans l)
    obtain ⟨d', hd, -⟩ := ENNReal.le_coe_iff.1 (le_add_self.trans l)
    replace l : (e + d' : ℝ) ≤ d := by rw [he, hd] at l; exact mod_cast l
    obtain ⟨X, i, x, z, mono, step⟩ := k.step A o y (g := g ≫ (𝔸.of R).map (u.hom 𝒜)) (δ := e + ε m)
      (by grw [ENNReal.coe_add, ← he, ← map, ← o.1.gauge (a := width r • 𝔸.h), u.up, rng_comp]; exact (𝔤).triangle ..)
    refine ⟨X, i ≫ g, d', x, fun n l _ z => (mono n l z).trans (Category.assoc z i g ▸ inj n l _), ?_, by rw [sum_range_succ]; push_cast at step; nlinarith⟩
    have dies : rng (i ≫ g) _ ≤ ψ.ker := LinearMap.le_ker_iff_map.2 (by rw [← rng_comp, Category.assoc, z]; simp [rng])
    have null : 𝔤 ((L m).map (up 𝔸 ρ _) ⊓ ψ.ker) ((L (m + 1)).map (up 𝔸 ρ _)) ≤ 0 := by
      have : ψ.ker.comap (up 𝔸 ρ _) = (up 𝔸 (π m) (width r • 𝔸.h)).ker.comap (φ m) := congr($((toSec 𝔸 R _).naturality (u.hom 𝒜)).hom.ker).symm
      grw [Submodule.map_inf_eq_map_inf_comap, h.1.gauge, ← ker, (𝔤).inf_inf, this, (𝔤).self, zero_add, ← Submodule.comap_bot (φ m), (𝔤).comap_le, (o.1.null _).1]
    grw [(𝔤).triangle _ ((L m).map (up 𝔸 ρ _) ⊓ ψ.ker), null, (𝔤).inf_le_add, (𝔤).eq_zero dies, add_zero, add_zero, ← hd]
    exact (𝔤).mono_left (le_inf (rng_comp_le ..) (dies.trans (Submodule.comap_mono bot_le)))

variable (r) in
def hullCoefficientCostBound : ℝ := 20 * (hullScale r).C * ∑ n, |((hullScale r).coef n).re|

variable (r) in
def nearCostConst₂ : ℝ := 120 * (hullScale r).C ^ 2 * ((width r + 1) * (r + 1)) + hullCoefficientCostBound r * (r + 2)

variable (r) in
irreducible_def sumCost : ℝ := 4 ^ Tests.Mods.twistCostConstant r * (2 * stepCostConstant r + nearCostConst₂ r + hullCoefficientCostBound r)

theorem hullCoefficientCostBound_nonneg : 0 ≤ hullCoefficientCostBound r := by have := (hullScale r).one_le_C; unfold hullCoefficientCostBound; positivity

theorem cost_filtration_const_pos : 0 < sumCost r := by have := stepCostConstant_pos (r := r); have := hullCoefficientCostBound_nonneg (r := r); rw [sumCost_def, nearCostConst₂]; positivity

variable (r) in
def charge (u : ℕ → ℝ) : ℝ := 20 * (hullScale r).C * ∑ n : Fin (r + 1), ((hullScale r).coef n).re * u n

theorem abs_charge {u v : ℕ → ℝ} {x} (h : ∀ n ≤ r, |u n - v n| ≤ x) : |charge r u - charge r v| ≤ hullCoefficientCostBound r * x := by
  have p : 0 ≤ 20 * (hullScale r).C := by linarith [(hullScale r).one_le_C]
  grw [charge, charge, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg p, abs_sum_le_sum_abs, hullCoefficientCostBound, mul_assoc _ _ x, sum_mul]
  gcongr with n
  grw [← mul_sub, abs_mul, h n n.is_le]

theorem IsRank.abs_le (k : IsRank (hullScale r) t ν) (h : Rounds (width r) N η E f) : |ν E.obj - t E - charge r fun n => dimOf (N (n • 𝔸.h))| ≤ nearCostConst₂ r * η := by
  have a := k.near (tame_iff.2 fun n l => ⟨h.neg l, cohomologyLength_ne_top₂ E.2 _ _⟩)
  grw [ENNReal.toReal_mono (by finiteness) (hsum_le fun n l => h.tsum_le l (by simp))] at a
  refine (abs_sub_le ..).trans ((add_le_add a (abs_charge fun n l => h.abs_chi (l.trans le_width.1))).trans_eq ?_)
  simp [nearCostConst₂, ENNReal.toReal_add]; ring

open Infinity.Thickness (Thick) in
theorem Rounds.filter (A : Rich 𝔸) {ξ γ} (pow : Thick.IsPowers (𝒜 := 𝒜) ξ γ) (add : TriAdditive t) (bound : ∀ E, Thick ξ E → |t E| ≤ ‖E‖)
    (h : Rounds (width r) N η E f) (thick : Thick ξ E) (s : ∀ i < m, IsStep ρ π φ M ε P L i ∧ Thick ξ (P i)) (first : N (width r • 𝔸.h) ≤ L 0)
    (last : 𝔤 (L m) ⊥ ≤ η) (dims : ∀ n ≤ r, |dimOf (N (n • 𝔸.h)) - ∑ i ∈ range m, dimOf (M i (n • 𝔸.h))| ≤ η) :
    |t E - ∑ i ∈ range m, t (P i)| ≤ sumCost r * (η + ∑ i ∈ range m, (ε i : ℝ)) := by
  suffices ∀ {t : 𝔸.Mod R → ℝ}, TriAdditive t → (∀ E, Thick ξ E → |t E| ≤ ‖E‖) → t E - ∑ i ∈ range m, t (P i) ≤ sumCost r * (η + ∑ i ∈ range m, (ε i : ℝ)) from
    abs_le.2 ⟨by have := this (add.const_mul (-1)) (by simpa); rw [← mul_sum] at this; linarith, this add bound⟩
  intro t add bound
  obtain ⟨u, add, k⟩ := pow.exists_test A.toAmple ∅ (t := t) zero_le_one (fun t _ _ _ => add t) fun E h => (one_mul ‖E‖).symm ▸ bound E h.1
  replace k E := k E (by simp)
  have p : (0 : ℝ) < 4 ^ Tests.Mods.twistCostConstant r := by positivity
  obtain ⟨σ, st⟩ := (Grand.GradedComplexes.exists_standard r 0).choose_spec (hullScale r) le_rfl 𝔸 (fun n _ => A.good (nsmul_mem A.mem n)) R
  obtain ⟨ν, o⟩ := exists_rank st (t := fun E => (4 ^ Tests.Mods.twistCostConstant r)⁻¹ * u E) ⟨TriAdditive.const_mul (fun _ _ _ t => add t (by simp) (by simp) (by simp)) _, fun E => by
    rw [abs_mul, abs_inv, abs_of_pos p, inv_mul_le_iff₀ p]; simpa using (k E).1⟩
  rw [← (k E).2 thick, ← sum_congr rfl fun i m => (k _).2 (s i (mem_range.1 m)).2, sumCost_def, mul_assoc, ← inv_mul_le_iff₀ p]
  have all := sum_le_sum fun i m => (abs_le.1 (o.abs_le ((s i (mem_range.1 m)).1.rounds.choose_spec.mono (Nat.le_mul_of_pos_left _ (by simp)) le_rfl))).2
  have main := o.le_sum A h (fun i l => (s i l).1) first last
  have e : charge r (fun n => ∑ i ∈ range m, dimOf (M i (n • 𝔸.h))) = ∑ i ∈ range m, charge r fun n => dimOf (M i (n • 𝔸.h)) := by
    simp only [charge, mul_sum]; exact sum_comm
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at all main
  linarith [(abs_le.1 (o.abs_le h)).1, (abs_le.1 (abs_charge dims)).1, mul_nonneg (hullCoefficientCostBound_nonneg (r := r)) (sum_nonneg fun i (_ : i ∈ range m) => (ε i).coe_nonneg)]

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
