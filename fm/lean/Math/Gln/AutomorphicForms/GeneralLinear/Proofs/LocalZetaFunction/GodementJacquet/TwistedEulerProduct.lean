import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InvariantPairing.LocalSchurLemma

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem eulMap (a : Multiset ℂ) (c X : ℂ) : eulerFactorPolynomial (a.map (c * ·)) X = eulerFactorPolynomial a (c * X) := by
  unfold eulerFactorPolynomial
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]; ring

theorem norm_unramified_char_uniformizer_eq_one (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) (u : Pl k) (e : ℂ) (h : IsUnramifiedWithValueAt χ u e) : ‖e‖ = 1 := by
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer k
  have hv : Valued.v (π : u.adicCompletion k) = WithZero.exp (-(1 : ℤ)) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have ne : (π : u.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at hv; exact WithZero.exp_ne_zero.symm hv
  have := h (Units.mk0 _ ne) 1 hv
  rw [zpow_one] at this
  rw [← this]; exact hχ.abs _

theorem prodEx (hlog : RankinSelbergIntegrals.St_log) (P : Finset (Pl k)) (γ : Sys k) (e : Pl k → ℂ) (N : ℕ) (h : ∀ u ∉ P, (γ u).card ≤ N ∧ ‖e u‖ = 1 ∧ ∀ z ∈ γ u, ‖z‖ ≤ q u) (s : ℂ) (hs : 3 < s.re) :
    ∃ L : ℂ, HasProd (fun u : {u // u ∉ P} => (eulerFactorPolynomial (γ u) (e u * qs u.1 s))⁻¹) L := by
  obtain ⟨h1, h2⟩ := hlog k P fun u => (γ u).map (e u * ·)
  have hsum := h1 N 1 3 (fun u hu => ⟨by rw [Multiset.card_map]; exact (h u hu).1, fun z hz => by
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, (h u hu).2.1, one_mul, Real.rpow_one]; exact (h u hu).2.2 z' hz'⟩) (by norm_num)
  have := (h2 3 hsum).2.2 s hs
  simp only [eulMap] at this
  exact ⟨_, this⟩

theorem mem_congruenceSubgroup_of_norm_eq_one (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (l : Pl k) (t : l.adicCompletion k) (ht : ‖t‖ = 1) (κ : GL (Fin n) (l.adicCompletion k)) (hκ : κ ∈ KO l n) : κ ∈ PrincipalCongruenceSubgroup₉ l n t := by
  refine ⟨hκ, fun a b => ?_⟩
  have h1 := (((hcmp k n).ko l κ).1 hκ a b).1
  have um := (((hbas k).nrm l (κ.val a b)).2.2 (-((1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a b))).2
  rw [ht, Matrix.sub_apply, sub_eq_add_neg]
  refine um.trans (max_le h1 ?_)
  rw [norm_neg, Matrix.one_apply]
  split_ifs <;> simp

end GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation
