import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InducedSystem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ExponentLists

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)

namespace CuspFormExponents₂
open GeneralLinearForms.Main.Top
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.ArchimedeanWhittaker (rA dd)
variable (Z : Scene) (k : Type) [Field k] [NumberField k] [IsTotallyComplex k]

theorem tot (φ) (γ : Sys k) (g : Form k) (L l : (k →+* ℂ) → Multiset ℂ) (h : TraceMatchesFrobenius (Z.M.Fr k) φ γ) (s : ∀ᶠ v in cofinite, Sat v g.φ (γ v)) (i : ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ g.φ (L σ))
    (hl : Lists Z k φ l) (ζ : ℂ) : ∑ σ, tx (l σ) ζ = ∑ σ, tx (L σ) ζ := by
  obtain ⟨d, c⟩ := h.1
  obtain ⟨wa, -, -, ψ, t, e, -⟩ := s_over Z k φ γ d h c
  obtain ⟨-, l₀, u, sm, -⟩ := s_lists Z k inferInstance φ γ h
  obtain rfl := (u l).1 hl
  obtain ⟨Y, hY⟩ := (Descent.was ℚ).toI _ wa
  obtain ⟨L₀, hL₀, -⟩ := (exact_transfers_aux_one ℚ).2.2.1 Y _ hY
  have q := Proofs₂.ExactTransfers_hlI.sums s_Ra_adelesLocallyCompact numberFieldPlaces_aux_holds deepCharacters_dch_holds s_CayleyRelation_godementJacquetTestFunction euler_product_functions_far_right s_CayleyRelation_St_rel
    s_CayleyRelation_St_key s_CayleyRelation_St_sets s_WhittakerExponentBound_St_cL s_WhittakerExponentBound_St_cIv global_archimedean_vectors_aux_three
    s_RankinSelbergIntegrals_St_herm weak_induction_has_no_shift g γ L s i L₀ hL₀
  rw [Fintype.sum_subsingleton _ (Z.P.b ℚ (1 : Z.M.Z))] at q
  have n := Z.P.named ℚ ψ _ L₀ t hL₀ 1 ζ
  rw [inv_one, one_mul, mul_one, e, sm, q] at n
  rw [n]
  exact map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => LanglandsGroupStatements.ex z ζ)) _ _

theorem tx_map_add (l : Multiset ℂ) (s ζ : ℂ) : tx (l.map (· + s)) ζ = ex s ζ * tx l ζ := by
  rw [tx, tx, Multiset.map_map, mul_comm, ← Multiset.sum_map_mul_right]
  simp only [Function.comp_def, s_ex.add_l]

theorem each (φ) (γ : Sys k) (g : Form k) (L l : (k →+* ℂ) → Multiset ℂ) (h : TraceMatchesFrobenius (Z.M.Fr k) φ γ) (s : ∀ᶠ v in cofinite, Sat v g.φ (γ v)) (i : ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ g.φ (L σ))
    (hl : Lists Z k φ l) (x : k →+* ℂ) : l x = L x := by
  have X := s_ex
  obtain ⟨σ, hσ, hκ⟩ := s_ExactTransfers_St_hkA k k
  obtain ⟨κ, hκ, -⟩ := hκ 1
  simp only [Nat.cast_one, one_mul] at hκ
  obtain ⟨θ, n1, h1, h2⟩ := hκ
  have cκ : Chr κ := ⟨θ, fun v _ => h1 v⟩
  have lκ : HasIsobaricInfinitesimalCharacter₂ (ch κ) fun τ => {σ τ} := by
    obtain ⟨L, a, e⟩ := (exact_transfers_aux_one k).2.2.2.1 θ (ch κ) (.of_forall h1)
    rwa [funext fun τ => e τ _ (h2 τ)]
  obtain ⟨χ, tχ, -⟩ := (Z.liftingCondition.rules k).2.2.1.chr κ cκ
  have nχ := Z.P.named k χ _ _ tχ lκ
  have tws : ∀ j : ℕ, ∃ (φ' : _) (γ' : Sys k) (g' : Form k) (L' l' : (k →+* ℂ) → Multiset ℂ), TraceMatchesFrobenius (Z.M.Fr k) φ' γ' ∧ (∀ᶠ v in cofinite, Sat v g'.φ (γ' v)) ∧ (∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ g'.φ (L' σ)) ∧
      Lists Z k φ' l' ∧ ∀ τ ζ, tx (l' τ) ζ - tx (L' τ) ζ = ex (σ τ) ζ ^ j * (tx (l τ) ζ - tx (L τ) ζ) := fun j => by
    induction j with
    | zero => exact ⟨φ, γ, g, L, l, h, s, i, hl, by simp⟩
    | succ j ih =>
      obtain ⟨φ', γ', g', L', l', ⟨⟨d, a0⟩, a1⟩, a2, a3, a4, a5⟩ := ih
      obtain ⟨g'', -, b1, b2⟩ := s_ExactTransfers_St_twI k g' θ n1
      obtain ⟨e, c⟩ := tχ.1
      refine ⟨φ' * χ, tw γ' κ, g'', fun τ => (L' τ).map (· + σ τ), fun τ => (l' τ).map (· + σ τ), ⟨⟨_, a0.mul c⟩, (a1.and tχ.2.1).mono fun v ⟨p, r⟩ u hu m => ?_⟩,
        a2.mono fun v hv => b1 v _ _ hv (h1 v), fun τ => b2 τ _ _ (a3 τ) (h2 τ), fun y ζ => ?_, fun τ ζ => ?_⟩
      · rw [ContinuousMap.mul_apply, p u hu, r u hu]
        simp [FunctorialLifts₂.ps, tw, ch, mul_pow, Multiset.sum_map_mul_right]
      · have : ex (σ (Z.P.b k y)) ζ = extend χ (y⁻¹ * Z.P.ι (eW ζ) * y) := by simp [nχ, tx]
        rw [tx_map_add, this, ← a4 y ζ]
        unfold extend
        split_ifs
        · exact mul_comm _ _
        · simp
      · rw [tx_map_add, tx_map_add, ← mul_sub, a5, pow_succ', mul_assoc]
  have c : ∀ m, Continuous (tx m) := fun m => continuous_multiset_sum _ fun z _ => X.cont z
  refine X.auxiliaryMapInjective (Continuous.ext_on (X.dense _ σ hσ) (c _) (c _) fun ζ hζ => ?_)
  refine sub_eq_zero.1 (vandermonde_moment_uniqueness.1 _ Finset.univ (fun x => ex (σ x) ζ) (fun x => tx (l x) ζ - tx (L x) ζ)
    (Function.Injective.injOn hζ) (fun j => ?_) x (Finset.mem_univ x))
  obtain ⟨φ', γ', g', L', l', a0, a1, a2, a3, a4⟩ := tws j
  simp only [← a4, Finset.sum_sub_distrib, tot Z k φ' γ' g' L' l' a0 a1 a2 a3 ζ, sub_self]

theorem en_rA_eq_self (x : CharacterEntry) (m : ℤ) (h : |x.2.re| < 1 / 2) (e : 2 * (rA ℂ x).re = m) : en (rA ℂ x) = x := by
  have d : (dd ℂ : ℂ) = 2 := by simp [dd, Complex.finrank_real_complex]
  have r : rA ℂ x = x.2 + ((x.1 / 2 : ℝ) : ℂ) := by rw [rA, d]; push_cast; ring
  rw [r] at e ⊢
  simp only [add_re, ofReal_re] at e
  have a := abs_lt.1 h
  have z : m - x.1 = 0 := by
    have p : ((m - x.1 : ℤ) : ℝ) < 1 := by push_cast; linarith [a.2]
    have p' : (-1 : ℝ) < ((m - x.1 : ℤ) : ℝ) := by push_cast; linarith [a.1]
    have p1 : m - x.1 < 1 := by exact_mod_cast p
    have p2 : -1 < m - x.1 := by exact_mod_cast p'
    omega
  obtain rfl : m = x.1 := sub_eq_zero.1 z
  refine Prod.ext ?_ ?_
  · simp only [en, add_re, ofReal_re, e, Int.floor_intCast]
  · have : x.2.re = 0 := by linarith
    simp only [en, add_im, ofReal_im, add_zero]
    apply Complex.ext <;> simp [this]

end CuspFormExponents₂

open GeneralLinearForms.Main.Top in
theorem descentParameterListMatch_holds (Z : Scene) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] [IsTotallyComplex k] : ParameterListMatch Z k := by
  intro E φ f S τ l w p h hl
  have s : ∀ᶠ v in cofinite, Sat v f.φ (τ v) := S.eventually_cofinite_notMem.mono p
  obtain ⟨g, -, sg, -, i, -⟩ := s_ExactTransfers_St_max k f (s.mono fun v h => ⟨_, h⟩)
  choose L i using i
  have s' : ∀ᶠ v in cofinite, Sat v g.φ (τ v) := (s.and sg).mono fun v ⟨a, _, b, c⟩ => satake_uniqueness k f v _ _ b a ▸ c
  have eg : Eigen g := s'.mono fun v h => ⟨_, h⟩
  have e := CuspFormExponents₂.each Z k φ τ g L l h s' i hl w.embedding
  obtain ⟨-, l₀, u, -, hz⟩ := s_lists Z k inferInstance φ τ h
  obtain rfl := (u l).1 hl
  have m := (s_ComplexPlaces_St_infK k ℂ _ E.A E.μ g (fun w => (E.Φ g w).toList) w _ E.dual eg
    (E.lists.mdl g _ eg fun w => Multiset.coe_toList _).1).1 ((complex_places_conjugation k E.A E.usual _ w _ _).1.1 (i w.embedding))
  rw [Multiset.coe_toList, ← e] at m
  rw [E.lists.same f g sg, m, Multiset.map_map]
  refine (Multiset.map_congr rfl fun x hx => ?_).trans (Multiset.map_id' _)
  obtain ⟨n, hn⟩ := (hz w.embedding).2 _ (m ▸ Multiset.mem_map_of_mem _ hx)
  exact CuspFormExponents₂.en_rA_eq_self x n (E.lists.ht g w x hx) hn

end GeneralLinearForms.OneLevel
