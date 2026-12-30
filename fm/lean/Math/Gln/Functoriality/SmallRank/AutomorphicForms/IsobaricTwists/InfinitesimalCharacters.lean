import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.PartialLFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.UnitaryQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
section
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
theorem conj_sat (I : AutomorphicTensorProduct.In) {Pi : Cusp E (Fin N)} (hN : 0 < N) (u : Pi.Unitary)
    (h : Pi.cj (IsCMField.complexConj E).toRingEquiv = Pi.dual) (w : Pl E) (s : (Pi.loc w).Sph) :
    (Pi.loc (cP w)).Sph ∧ sat (Pi.loc (cP w)) = (sat (Pi.loc w)).map (·⁻¹) := by
  obtain ⟨a, b⟩ := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp Pi hN u (IsCMField.complexConj E).toRingEquiv w s
  rw [h] at a b
  have e : AutomorphicTensorProduct.below (IsCMField.complexConj E).toRingEquiv.toRingHom w = cP w := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply w
  rw [e] at a b
  obtain ⟨c, d⟩ := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp Pi.dual hN u.dual _ a
  rw [Cusp.dual_dual] at c d
  exact ⟨c, by rw [d, b]⟩
theorem rho_rev (j : Fin N) : rhoB N j.rev = -rhoB N j := by
  have h : ((j.rev : ℕ) : ℂ) + (j : ℕ) + 1 = N := by
    have := j.2
    have e : (j.rev : ℕ) + j + 1 = N := by rw [Fin.val_rev]; omega
    exact_mod_cast e
  simp only [rhoB]
  linear_combination -h
theorem map_neg_rev_add_rho_eq (a : Fin N → ℤ) : Finset.univ.val.map (fun j : Fin N => -(((-a j.rev : ℤ) : ℂ) + rhoB N j)) =
    Finset.univ.val.map fun j : Fin N => (a j : ℂ) + rhoB N j := by
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp, Fin.revPerm_apply, rho_rev]
  push_cast; ring
theorem inf_tw (π : Cusp E (Fin N)) (χ : Hecke E) (k : ℤ) (h : ∀ (w : CP E) (y : ℂˣ), (χ.co w y : ℂ) = chC k 0 y) (i : CP E) :
    (π.tw χ).inf (coE i) = (π.inf (coE i)).map (· + (k : ℂ) / 2) ∧
    (π.tw χ).inf (ComplexEmbedding.conjugate (coE i)) = (π.inf (ComplexEmbedding.conjugate (coE i))).map (· - (k : ℂ) / 2) := by
  show (π.tw χ).inf i.1.embedding = (π.inf i.1.embedding).map _ ∧
    (π.tw χ).inf (ComplexEmbedding.conjugate i.1.embedding) = (π.inf (ComplexEmbedding.conjugate i.1.embedding)).map _
  rw [RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_conj, RankinSelbergTheory.UnitaryExponents.inf_conj, ArchimedeanWhittakerTheory.TemperednessPoleOrders.complexParameter_twist π χ i k 0 (h i)]
  simp only [pz, antiholomorphicExponents, Multiset.map_map, Function.comp]
  constructor <;> refine Multiset.map_congr rfl fun a _ => ?_ <;> push_cast <;> ring
theorem mu_co {μ : Hecke E} (hμ : IsSplittingCharacter μ) (b : ℤ) (w : CP E) (y : ℂˣ) : ((μ.pow (-b)).co w y : ℂ) = chC b 0 y := by
  have e : ((μ.pow (-b)).co w y : ℂˣ) = (μ.co w y) ^ (-b) := rfl
  have e2 : (μ.co w y : ℂ) = ‖y.val‖ / y.val := hμ.inf w y
  have y0 : y.val ≠ 0 := y.ne_zero
  have n0 : (‖y.val‖ : ℂ) ≠ 0 := by simp [y0]
  rw [e, Units.val_zpow_eq_zpow_val, e2]
  simp only [chC, mul_zero, Complex.cpow_zero, mul_one]
  rw [zpow_neg, ← inv_zpow, inv_div]
theorem twist_infChar_and_satake_conj (I : AutomorphicTensorProduct.In) (W : UnitaryTraceComparison.Half E) (hN : 0 < N) (l : Wt E N) (a) (Pi : Cusp E (Fin N)) (ha : ∀ i, a (coE i) = l i)
    (hc : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) (hC : Coh a Pi) :
    IsIsobaricOfWeightAndSatakeSystem W l (fun w => sat (Pi.loc w)) {AutomorphicTensorProduct.cf Pi hN} ∧ (∃ φ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf Pi hN))) ∧
    ∀ w, (Pi.loc w).Sph → (Pi.loc (cP w)).Sph ∧ sat (Pi.loc (cP w)) = (sat (Pi.loc w)).map (·⁻¹) := by
  have u := hC.1
  have hw := hC.2.2
  have hd : Pi.cj (IsCMField.complexConj E).toRingEquiv = Pi.dual := hC.2.1
  have cs := fun w => conj_sat I hN u hd w
  refine ⟨⟨by simp [AutomorphicTensorProduct.rank], fun i => ⟨?_, ?_⟩, ?_⟩, ?_, cs⟩
  · rw [Multiset.singleton_bind]
    show Pi.inf (coE i) = _
    rw [(hw _).2, ha]
  · rw [Multiset.singleton_bind]
    show Pi.inf _ = _
    rw [(hw _).2]
    refine Eq.trans ?_ (map_neg_rev_add_rho_eq (l i))
    refine Multiset.map_congr rfl fun j _ => ?_
    rw [hc, ha]
  · filter_upwards [BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf Pi hN)] with w s _
    have := cs w s
    simpa [AutomorphicTensorProduct.satI] using this.2
  · obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
    refine ⟨φ, fun x hx y hy => ?_⟩
    have e : CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf Pi hN) = (Pi.inf φ).map (·.re) := rfl
    rw [e, (hw φ).2, Multiset.map_map] at hx hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
    refine ⟨a φ j - a φ i + i - j, ?_⟩
    simp [rhoB]
    ring
end UnitaryTraceFormula.TwistInfinitesimalCharacter
end
end
section
open scoped Classical
open AutomorphicRepresentationsGL (rhoB)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistInfinitesimalCharacter
theorem strict_gap {r : ℕ} (f : Fin r → ℤ) (hf : StrictMono f) (k : ℕ) : ∀ i j : Fin r, (j : ℕ) = i + k → f i + k ≤ f j := by
  induction k with
  | zero => intro i j e; have : i = j := Fin.ext (by omega); simp [this]
  | succ k ih =>
    intro i j e
    have hj := j.2
    have h1 := ih i ⟨(j : ℕ) - 1, by omega⟩ (by simp only; omega)
    have h2 : f ⟨(j : ℕ) - 1, by omega⟩ < f j := hf (Fin.lt_def.2 (by simp only; omega))
    push_cast
    omega
theorem exists_wt {r : ℕ} (M : Multiset ℂ) (hc : Multiset.card M = r) (hn : M.Nodup)
    (hi : ∀ x ∈ M, ∃ n : ℤ, x = n + ((r : ℂ) - 1) / 2) :
    ∃ a : Fin r → ℤ, Antitone a ∧ M = Finset.univ.val.map fun i => -((a i : ℂ) + rhoB r i) := by
  let g : ℂ → ℤ := fun x => ⌊(x - ((r : ℂ) - 1) / 2).re⌋
  have hg : ∀ x ∈ M, x = g x + ((r : ℂ) - 1) / 2 := fun x m => by
    obtain ⟨n, e⟩ := hi x m
    have : g x = n := by
      simp only [g]
      rw [e, add_sub_cancel_right]
      simp
    rw [this]; exact e
  have nd : (M.map g).Nodup := Multiset.Nodup.map_on (fun x m y m' e => by rw [hg x m, hg y m', e]) hn
  have hT : (M.map g).toFinset.card = r := by
    rw [Multiset.toFinset_card_of_nodup nd, Multiset.card_map, hc]
  let f := (M.map g).toFinset.orderEmbOfFin hT
  have e1 : M.map g = Finset.univ.val.map f := by
    have := congrArg Finset.val (Finset.map_orderEmbOfFin_univ (M.map g).toFinset hT)
    rw [Finset.map_val, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd] at this
    exact this.symm
  have e2 : M = Finset.univ.val.map fun j => (f j : ℂ) + ((r : ℂ) - 1) / 2 := by
    have := congrArg (Multiset.map fun n : ℤ => (n : ℂ) + ((r : ℂ) - 1) / 2) e1
    rw [Multiset.map_map, Multiset.map_map] at this
    exact (Multiset.map_id' M).symm.trans ((Multiset.map_congr rfl fun x m => hg x m).trans this)
  refine ⟨fun j => -f j - ((r : ℤ) - 1) + (j : ℕ), ?_, ?_⟩
  · intro i j h
    have h1 := strict_gap f f.strictMono ((j : ℕ) - i) i j (by have : (i : ℕ) ≤ j := h; omega)
    have h2 : (i : ℕ) ≤ j := h
    push_cast [Nat.cast_sub h2] at h1
    simp only
    omega
  · rw [e2]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [rhoB]; push_cast; ring
theorem uniq_wt {r : ℕ} {a a' : Fin r → ℤ} (h : Antitone a) (h' : Antitone a')
    (e : (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB r i)) = Finset.univ.val.map fun i => -((a' i : ℂ) + rhoB r i)) : a = a' := by
  have sm : ∀ b : Fin r → ℤ, Antitone b → StrictMono fun j : Fin r => -(2 * b j) + 2 * (j : ℕ) := fun b hb i j hij => by
    have h1 := hb hij.le
    have h2 : (i : ℕ) < j := hij
    simp only
    omega
  have key : ∀ b b' : Fin r → ℤ, (Finset.univ.val.map fun i => -((b i : ℂ) + rhoB r i)) = (Finset.univ.val.map fun i => -((b' i : ℂ) + rhoB r i)) →
      ∀ j, ∃ j', -(2 * b' j') + 2 * ((j' : ℕ) : ℤ) = -(2 * b j) + 2 * ((j : ℕ) : ℤ) := fun b b' e j => by
    have m : -((b j : ℂ) + rhoB r j) ∈ Finset.univ.val.map fun i => -((b' i : ℂ) + rhoB r i) := by
      rw [← e]; exact Multiset.mem_map_of_mem (fun i => -((b i : ℂ) + rhoB r i)) (Finset.mem_univ j)
    obtain ⟨j', -, e'⟩ := Multiset.mem_map.1 m
    refine ⟨j', ?_⟩
    have : ((-(2 * b' j') + 2 * ((j' : ℕ) : ℤ) : ℤ) : ℂ) = ((-(2 * b j) + 2 * ((j : ℕ) : ℤ) : ℤ) : ℂ) := by
      simp only [rhoB] at e'
      push_cast
      linear_combination 2 * e'
    exact_mod_cast this
  have rg : Set.range (fun j : Fin r => -(2 * a j) + 2 * ((j : ℕ) : ℤ)) = Set.range fun j : Fin r => -(2 * a' j) + 2 * ((j : ℕ) : ℤ) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; obtain ⟨j', h⟩ := key a a' e j; exact ⟨j', h⟩
    · rintro ⟨j, rfl⟩; obtain ⟨j', h⟩ := key a' a e.symm j; exact ⟨j', h⟩
  have eq := (StrictMono.range_inj (sm a h) (sm a' h')).1 rg
  funext j
  have := congrFun eq j
  omega
end UnitaryTraceFormula.TwistInfinitesimalCharacter
end
end
