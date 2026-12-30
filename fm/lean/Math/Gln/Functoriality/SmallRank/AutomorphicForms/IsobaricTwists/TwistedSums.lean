import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp pz antiholomorphicExponents chC rhoB coE CP Hecke)
open AutomorphicTensorProduct (Isob satI sat)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistInfinitesimalCharacter
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem map_subweight_add_rho_eq₂ {M a b : ℕ} (hM : M = a + b) (l : Fin M → ℤ) (S : Finset (Fin M)) (hS : S.card = a) :
    (Finset.univ.val.map fun j : Fin a => (sub l S a j : ℂ) + rhoB a j) =
      S.val.map fun j => (l j : ℂ) + rhoB M j + (b : ℂ) / 2 := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S hS, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have hMc : (M : ℂ) = a + b := by exact_mod_cast hM
  simp only [sub, dif_pos hS, Function.comp, rhoB, RelEmbedding.coe_toEmbedding]
  push_cast
  rw [hMc]
  ring
theorem ms_neg_map_add {a M : ℕ} (x : Fin a → ℂ) (T : Multiset (Fin M)) (g : Fin M → ℂ) (c : ℂ)
    (e : (Finset.univ.val.map x) = T.map fun j => g j + c) :
    (AutomorphicRepresentationsGL.ms fun j => -x j).map (· + c) = T.map fun j => -g j := by
  have := congrArg (Multiset.map fun y => -y + c) e
  simp only [Multiset.map_map, Function.comp] at this
  simp only [AutomorphicRepresentationsGL.ms, Multiset.map_map, Function.comp]
  refine this.trans (Multiset.map_congr rfl fun j _ => ?_)
  ring
theorem ms_map_sub {a M : ℕ} (x : Fin a → ℂ) (T : Multiset (Fin M)) (g : Fin M → ℂ) (c : ℂ)
    (e : (Finset.univ.val.map x) = T.map fun j => g j + c) :
    (AutomorphicRepresentationsGL.ms x).map (· - c) = T.map g := by
  have := congrArg (Multiset.map fun y => y - c) e
  simp only [Multiset.map_map, Function.comp] at this
  simp only [AutomorphicRepresentationsGL.ms, Multiset.map_map, Function.comp]
  refine this.trans (Multiset.map_congr rfl fun j _ => ?_)
  ring
theorem split_univ {M : ℕ} (S : Finset (Fin M)) (f : Fin M → ℂ) : S.val.map f + Sᶜ.val.map f = Finset.univ.val.map f := by
  rw [← Multiset.map_add, ← Finset.disjUnion_val S Sᶜ disjoint_compl_right, Finset.disjUnion_eq_union, Finset.union_compl]
theorem infinitesimalCharacter_isobaric_twist (A : Isob E) (χ : Hecke E) (k : ℤ) (h : ∀ (w : CP E) (y : ℂˣ), (χ.co w y : ℂ) = chC k 0 y) (i : CP E) :
    ((AutomorphicTensorProduct.twI χ A).bind fun π => π.f.inf (coE i)) = (A.bind fun π => π.f.inf (coE i)).map (· + (k : ℂ) / 2) ∧
    ((AutomorphicTensorProduct.twI χ A).bind fun π => π.f.inf (ComplexEmbedding.conjugate (coE i))) =
      (A.bind fun π => π.f.inf (ComplexEmbedding.conjugate (coE i))).map (· - (k : ℂ) / 2) := by
  simp only [AutomorphicTensorProduct.twI, Multiset.bind_map, Multiset.map_bind]
  exact ⟨Multiset.bind_congr fun π _ => (inf_tw π.f χ k h i).1, Multiset.bind_congr fun π _ => (inf_tw π.f χ k h i).2⟩
theorem rank_isobaric_twist (χ : Hecke E) (A : Isob E) : AutomorphicTensorProduct.rank (AutomorphicTensorProduct.twI χ A) = AutomorphicTensorProduct.rank A := by
  simp [AutomorphicTensorProduct.rank, AutomorphicTensorProduct.twI, Multiset.map_map]
theorem mu_conj {μ : Hecke E} (hμ : IsSplittingCharacter μ) : ∀ᶠ w in cofinite, cP w ≠ w →
    (μ.loc (cP w) (SymplecticTransfer.unif (cP w)) : ℂ) = ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹ := by
  have inj : Function.Injective (cP : Pl E → Pl E) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  filter_upwards [inj.tendsto_cofinite.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae μ)] with w u h
  have h1 := hμ.spl w h (SymplecticTransfer.unif w)
  set y := Units.map (UnitaryLift.cL (rfl : cP w = cP w)).toMonoidHom (SymplecticTransfer.unif w) with hy
  have n1 : ‖(y : Fv E (cP w))‖ = ‖(SymplecticTransfer.unif w).val‖ := UnitaryLift.norm_cL rfl _
  have nm : ‖(SymplecticTransfer.unif (cP w) * y⁻¹).val‖ = 1 := by
    have q0 : (SymplecticTransfer.qv (cP w) : ℝ) ≠ 0 := (by have := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ (cP w); linarith)
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, n1, SymplecticTransfer.norm_unif, SymplecticTransfer.norm_unif, UnitaryLift.residueCard_conjPlace₅]
    rw [UnitaryLift.residueCard_conjPlace₅] at q0
    field_simp
  have e := u _ nm
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  rw [e, h1]
  simp
theorem loc_pow (μ : Hecke E) (n : ℤ) (w : Pl E) (x) : ((μ.pow n).loc w x : ℂ) = (μ.loc w x : ℂ) ^ n := by
  rw [Hecke.loc_apply, Hecke.loc_apply]
  show (((μ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x)) ^ n : ℂˣ) : ℂ) = _
  rw [Units.val_zpow_eq_zpow_val]
theorem exists_twist_isobaric_sum (I : AutomorphicTensorProduct.In) (W : UnitaryTraceComparison.Half E) (a b : ℕ) (μ : Hecke E) (l : Wt E (a + b)) (S : CP E → Finset (Fin (a + b)))
    (lA lB lam : Pl E → Multiset ℂ) (A B : Isob E) (hμ : IsSplittingCharacter μ) (hS : ∀ i, (S i).card = a)
    (hA : IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (l i) (S i) a) lA A) (hB : IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (l i) (S i)ᶜ b) lB B)
    (hl : ∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ a b w (lA w) (lB w)) :
    ∃ χ χ' : Hecke E, (∀ x, χ.χ x = (μ.χ x ^ b)⁻¹ ∧ χ'.χ x = (μ.χ x ^ a)⁻¹) ∧ IsIsobaricOfWeightAndSatakeSystem W l lam (AutomorphicTensorProduct.twI χ A + AutomorphicTensorProduct.twI χ' B) := by
  have inj : Function.Injective (cP : Pl E → Pl E) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  refine ⟨μ.pow (-(b : ℤ)), μ.pow (-(a : ℤ)), fun x => ⟨?_, ?_⟩, ?_, fun i => ?_, ?_⟩
  · show (μ.χ x) ^ (-(b : ℤ)) = _
    simp [zpow_neg]
  · show (μ.χ x) ^ (-(a : ℤ)) = _
    simp [zpow_neg]
  · have e : AutomorphicTensorProduct.rank (AutomorphicTensorProduct.twI (μ.pow (-(b : ℤ))) A + AutomorphicTensorProduct.twI (μ.pow (-(a : ℤ))) B) =
        AutomorphicTensorProduct.rank (AutomorphicTensorProduct.twI (μ.pow (-(b : ℤ))) A) + AutomorphicTensorProduct.rank (AutomorphicTensorProduct.twI (μ.pow (-(a : ℤ))) B) := by simp [AutomorphicTensorProduct.rank]
    rw [e, rank_isobaric_twist, rank_isobaric_twist, hA.1, hB.1]
  · have hSc : ((S i)ᶜ).card = b := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    have e1 := map_subweight_add_rho_eq₂ rfl (l i) (S i) (hS i)
    have e2 := map_subweight_add_rho_eq₂ (add_comm a b) (l i) (S i)ᶜ hSc
    have p1 : (A.bind fun π => π.f.inf (coE i)) = AutomorphicRepresentationsGL.ms fun j => -((sub (l i) (S i) a j : ℂ) + rhoB a j) := (hA.2.1 i).1
    have p2 : (B.bind fun π => π.f.inf (coE i)) = AutomorphicRepresentationsGL.ms fun j => -((sub (l i) (S i)ᶜ b j : ℂ) + rhoB b j) := (hB.2.1 i).1
    have p3 : (A.bind fun π => π.f.inf (ComplexEmbedding.conjugate (coE i))) = AutomorphicRepresentationsGL.ms fun j => (sub (l i) (S i) a j : ℂ) + rhoB a j := (hA.2.1 i).2
    have p4 : (B.bind fun π => π.f.inf (ComplexEmbedding.conjugate (coE i))) = AutomorphicRepresentationsGL.ms fun j => (sub (l i) (S i)ᶜ b j : ℂ) + rhoB b j := (hB.2.1 i).2
    have q1 : (AutomorphicRepresentationsGL.ms fun j => -((sub (l i) (S i) a j : ℂ) + rhoB a j)).map (· + (b : ℂ) / 2) =
      (S i).val.map fun j => -((l i j : ℂ) + rhoB (a + b) j) := ms_neg_map_add _ _ (fun j => (l i j : ℂ) + rhoB (a + b) j) _ e1
    have q2 : (AutomorphicRepresentationsGL.ms fun j => -((sub (l i) (S i)ᶜ b j : ℂ) + rhoB b j)).map (· + (a : ℂ) / 2) =
      ((S i)ᶜ).val.map fun j => -((l i j : ℂ) + rhoB (a + b) j) := ms_neg_map_add _ _ (fun j => (l i j : ℂ) + rhoB (a + b) j) _ e2
    have q3 : (AutomorphicRepresentationsGL.ms fun j => (sub (l i) (S i) a j : ℂ) + rhoB a j).map (· - (b : ℂ) / 2) =
      (S i).val.map fun j => (l i j : ℂ) + rhoB (a + b) j := ms_map_sub _ _ (fun j => (l i j : ℂ) + rhoB (a + b) j) _ e1
    have q4 : (AutomorphicRepresentationsGL.ms fun j => (sub (l i) (S i)ᶜ b j : ℂ) + rhoB b j).map (· - (a : ℂ) / 2) =
      ((S i)ᶜ).val.map fun j => (l i j : ℂ) + rhoB (a + b) j := ms_map_sub _ _ (fun j => (l i j : ℂ) + rhoB (a + b) j) _ e2
    have A1 := infinitesimalCharacter_isobaric_twist A _ (b : ℤ) (mu_co hμ b) i
    have B1 := infinitesimalCharacter_isobaric_twist B _ (a : ℤ) (mu_co hμ a) i
    simp only [Int.cast_natCast] at A1 B1
    constructor
    · rw [Multiset.add_bind, A1.1, B1.1, p1, p2, q1, q2]
      exact split_univ (S i) _
    · rw [Multiset.add_bind, A1.2, B1.2, p3, p4, q3, q4]
      exact split_univ (S i) _
  · filter_upwards [AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I (μ.pow (-(b : ℤ))) A, AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I (μ.pow (-(a : ℤ))) B,
      inj.tendsto_cofinite.eventually (AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I (μ.pow (-(b : ℤ))) A),
      inj.tendsto_cofinite.eventually (AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I (μ.pow (-(a : ℤ))) B), hA.2.2, hB.2.2, hl, mu_conj hμ]
      with w a1 b1 a2 b2 a3 b3 h3 m hw
    obtain ⟨x1, x2⟩ := a3 hw
    obtain ⟨y1, y2⟩ := b3 hw
    have ne : cP w ≠ w := fun e => W.disj w hw (by show cP w ∈ W.W; rw [e]; exact hw)
    have m' := m ne
    have sadd : ∀ (X Y : Isob E) (v : Pl E), satI (X + Y) v = satI X v + satI Y v := fun X Y v => Multiset.add_bind _ _ _
    constructor
    · rw [sadd, a1, b1, x1, y1, h3 hw, twistedParameterSum]
      simp only [loc_pow, zpow_neg, zpow_natCast]
    · rw [sadd, a2, b2, x2, y2, h3 hw, twistedParameterSum, Multiset.map_add]
      simp only [Multiset.map_map, Function.comp, loc_pow, m', zpow_neg, zpow_natCast, mul_inv, inv_pow, inv_inv]
end UnitaryTraceFormula.TwistInfinitesimalCharacter
