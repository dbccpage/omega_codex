import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.IwasawaAlgebraLimits
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_73r
open ArtinGalois.Fam ArtinGaloisProofs.ComplexRankBound ArtinGaloisProofs.GroupRingAugmentation₂ ArtinGaloisProofs.h0lvl0n
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem delta_norm (χ : Arith D) (g : Dg D) : ‖(χ.δ g : Ql B.p)‖ = 1 := by
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 χ.fδ
  have : (χ.δ g : Ql B.p) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, show χ.δ g ^ m = 1 from DFunLike.congr_fun h g, Units.val_one]
  exact IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, this⟩)

set_option maxHeartbeats 400000 in
theorem tendsto_of_isIwasawaUltralimit (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hS : EvSr χ fS)
    (x : ℕ → WeightDiamondIwasawaAlgebra D c) (y : WeightDiamondIwasawaAlgebra D c) (h : IsIwasawaUltralimit B.p x y) : Tendsto (fun n => fS (x n)) NatHyperfilter₂ (𝓝 (fS y)) := by
  obtain ⟨U1, hU1⟩ := hS.2.2 1
  have ha : ∀ a : c.O, ‖(a : Ql B.p)‖ ≤ 1 := fun a => ((Oof_mem c).1 a.2).2
  have ev : ∀ (a : c.O) (g : WeightGroup D × Dg D),
      fS (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g) = (a : Ql B.p) * ((χ.μ g.1 : Ql B.p) * χ.δ g.2) := fun a g =>
    (map_mul fS _ _).trans (congrArg₂ (· * ·) (hS.1 a) (hS.2.1 g))
  have hn : ∀ a g, ‖fS (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g)‖ ≤ 1 := fun a g => by
    rw [ev, norm_mul, norm_mul, mu_norm χ hμ g.1, delta_norm χ g.2, mul_one, mul_one]; exact ha a
  have hq : ((B.p : ℝ)⁻¹) ^ 1 ≤ 1 := by rw [pow_one]; exact inv_prime_lt_one₇.le
  have h1 : ∀ z : WeightDiamondIwasawaAlgebra D c, ‖fS z‖ ≤ 1 := fun z =>
    (gen_le fS (Oof B c.Ep).subtype U1 _ 1 hU1 hq hq hn
      (fun a g => le_trans (norm_sub_le_max_of_ultrametric₄ _ _) (max_le (hn a g) (ha a))) z).1
  exact lim_gen fS h1 hS.2.2 x y h

theorem exists_points_seq_tendsto (hA : WeightRingProperties) (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (y : bT D c →+* Ql B.p) (hy : LiesOverCharacter χ y) :
    ∃ g : ∀ n, LevelWeightDiamondAlgebra D c n →+* Ql B.p,
      (∀ᶠ n in NatHyperfilter₂, 1 ≤ n ∧ χ.Lev n ∧ EvS χ n (g n) ∧ ∀ f : LevelWeightDiamondAlgebra D c n →+* Ql B.p, EvS χ n f → f = g n) ∧
      ∀ x : bS D c, Tendsto (fun n => g n (x n)) NatHyperfilter₂ (𝓝 (y (levelwiseAlgebraMap D c x))) := by
  obtain ⟨-, ⟨l, -, hl⟩, hχ, h4, h5, -, -⟩ := hA B D c
  obtain ⟨χ', hμ', hδ', -, hL'⟩ := h4 χ.μ χ.δ hμ χ.fδ
  have hL : ∀ᶠ n in NatHyperfilter₂, χ.Lev n := by
    have e : χ' = χ := h5 χ' χ hμ' hδ'
    rw [← e]; exact hL'
  obtain ⟨χ1, -, hδ1, -, -⟩ := h4 1 1 IsOfFinOrder.one IsOfFinOrder.one
  have hL1 : ∀ n, χ1.Lev n := fun n x => by rw [hδ1]; rfl
  let g1 : ∀ n, LevelWeightDiamondAlgebra D c n →+* Ql B.p := fun n => Classical.choose ((hχ χ1).2 n (hL1 n)).1.exists
  let g : ∀ n, LevelWeightDiamondAlgebra D c n →+* Ql B.p := fun n =>
    if h : χ.Lev n then Classical.choose ((hχ χ).2 n h).1.exists else g1 n
  obtain ⟨fS, hfS, hyS⟩ := hy
  have h1 : ∀ᶠ n in NatHyperfilter₂, 1 ≤ n := eventually_UF_of_eventually_atTop (eventually_ge_atTop 1)
  have key : ∀ n (h : χ.Lev n), EvS χ n (g n) ∧ ∀ f : LevelWeightDiamondAlgebra D c n →+* Ql B.p, EvS χ n f → f = g n := by
    intro n h
    have hs := Classical.choose_spec ((hχ χ).2 n h).1.exists
    have hg : g n = Classical.choose ((hχ χ).2 n h).1.exists := dif_pos h
    rw [hg]
    exact ⟨hs, fun f hf => ((hχ χ).2 n h).1.unique hf hs⟩
  refine ⟨g, (hL.and h1).mono fun n hn => ⟨hn.2, hn.1, key n hn.1⟩, fun x => ?_⟩
  have hlx : IsLimS D c x (l x) := (hl x (l x)).2 rfl
  rw [hyS x (l x) hlx]
  refine (tendsto_of_isIwasawaUltralimit χ hμ hfS _ _ hlx).congr' ?_
  filter_upwards [hL] with n hn
  exact ((hχ χ).2 n hn).2 fS (g n) hfS (key n hn).1 (x n) |>.symm

end ArtinGaloisProofs.f7_73r
