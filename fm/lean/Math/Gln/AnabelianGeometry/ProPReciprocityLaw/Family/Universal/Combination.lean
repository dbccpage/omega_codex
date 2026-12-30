import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.HeatEquationInFrame

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Universal
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing.J MumfordTateTateForms.LG.LevelRing.D

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {ι κ X : Type} [Fintype ι]
  [Fintype κ]

theorem span_eq_top_of_fields {S : Type} [CommRing S] (r : X → ι → S)
    (h : ∀ (k : Type) [Field k] (f : S →+* k) (v : ι → k), (∀ x, (f ∘ r x) ⬝ᵥ v = 0) → v = 0) :
    Submodule.span S (Set.range r) = ⊤ := by
  classical
  refine (eq_top_or_exists_le_coatom _).resolve_right ?_
  rintro ⟨N, hN, hle⟩
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hN)
  let := Ideal.Quotient.field m
  let φ := e.toLinearMap ∘ₗ N.mkQ
  have hφ (x : ι → S) : φ x = 0 ↔ x ∈ N := by simp [φ]
  have expand (x : ι → S) :
      φ x = (Ideal.Quotient.mk m ∘ x) ⬝ᵥ fun i => φ fun j => if i = j then 1 else 0 := by
    rw [φ.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  have zero := h (S ⧸ m) (Ideal.Quotient.mk m) _ fun x =>
    (expand _).symm.trans ((hφ _).2 (hle (Submodule.subset_span ⟨x, rfl⟩)))
  exact hN.1 (eq_top_iff.2 fun x _ => (hφ x).1 (by rw [expand, zero, dotProduct_zero]))

theorem regular_sum {f : ι → Fn n} (h : ∀ i, f i ∈ RegularFunctionSubring Φ) : (fun y => ∑ i, f i y) ∈ RegularFunctionSubring Φ :=
  regularOnBase_congr (sum_mem (t := Finset.univ) fun i _ => h i) fun _ _ => (Finset.sum_apply ..).symm

theorem regular_const {c : ℂ} (h : c ∈ IntegersAwayFrom₂ K₀ Φ.b) : (fun _ => c) ∈ RegularFunctionSubring Φ :=
  mem_regularOnBase_of_regular (Φ.Reg.algebraMap_mem ⟨c, h⟩)

variable (Φ) in
def IsCombination (G : κ → (Fin n → ℂ) → X → ℂ) (F : (Fin n → ℂ) → X → ℂ) : Prop :=
  ∃ c : κ → Φ.Reg, ∀ y ∈ Φ.T, ∀ x, F y x = ∑ j, (c j).1 y * G j y x

namespace IsCombination
variable {G : κ → (Fin n → ℂ) → X → ℂ} {F F' : (Fin n → ℂ) → X → ℂ}

theorem self (G : κ → (Fin n → ℂ) → X → ℂ) (j : κ) : IsCombination Φ G (G j) := by
  classical
  refine ⟨Pi.single j 1, fun y _ x => ?_⟩
  rw [Fintype.sum_eq_single j fun i h => by simp [h]]
  simp

theorem congr (h : IsCombination Φ G F) (e : ∀ y ∈ Φ.T, ∀ x, F' y x = F y x) :
    IsCombination Φ G F' :=
  h.imp fun _ h y hy x => (e y hy x).trans (h y hy x)

theorem sum {c : ι → Fn n} {F : ι → (Fin n → ℂ) → X → ℂ} (hc : ∀ i, c i ∈ RegularFunctionSubring Φ)
    (h : ∀ i, IsCombination Φ G (F i)) : IsCombination Φ G fun y x => ∑ i, c i y * F i y x := by
  choose d hd using h
  choose e he using fun j => regular_sum fun i => mul_mem (hc i) (mem_regularOnBase_of_regular (d i j).2)
  refine ⟨e, fun y hy x => ?_⟩
  simp only [hd _ y hy, ← he _ y hy, Finset.mul_sum, Finset.sum_mul, Pi.mul_apply, mul_assoc]
  exact Finset.sum_comm

theorem add_mul {c : Fn n} (h : IsCombination Φ G F) (hc : c ∈ RegularFunctionSubring Φ) (h' : IsCombination Φ G F') :
    IsCombination Φ G fun y x => F y x + c y * F' y x :=
  (sum (c := ![1, c]) (F := ![F, F']) (Fin.forall_fin_two.2 ⟨one_mem _, hc⟩)
    (Fin.forall_fin_two.2 ⟨h, h'⟩)).congr fun _ _ _ => by simp

theorem mul {H H' : ι → (Fin n → ℂ) → X → ℂ} (h : IsCombination Φ H F) (h' : IsCombination Φ H' F')
    (hG : ∀ i j, IsCombination Φ G fun y x => H i y x * H' j y x) :
    IsCombination Φ G fun y x => F y x * F' y x := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  refine (sum (fun i => mem_regularOnBase_of_regular (c i).2) fun i => sum (fun j => mem_regularOnBase_of_regular (d j).2) (hG i)).congr
    fun y hy x => ?_
  rw [hc y hy, hd y hy, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end IsCombination

variable {f h : Fn g}

theorem analytic_mul (hf : AnalyticEverywhere f) (hh : AnalyticEverywhere h) : AnalyticEverywhere fun z => f z * h z :=
  fun z => (hf z).mul (hh z)

theorem gradient_mul (hf : AnalyticEverywhere f) (hh : AnalyticEverywhere h) (k : Fin g) :
    gr (fun z => f z * h z) k = f 0 * gr h k + gr f k * h 0 :=
  (partialDeriv_mul (hf 0).differentiableAt (hh 0).differentiableAt k).trans (add_comm _ _)

theorem hessian_mul (hf : AnalyticEverywhere f) (hh : AnalyticEverywhere h) (k l : Fin g) :
    HessianAtOrigin (fun z => f z * h z) k l =
      f 0 * HessianAtOrigin h k l + HessianAtOrigin f k l * h 0 + (gr f k * gr h l + gr f l * gr h k) := by
  have a := gradient_mul (hf.pd l) hh k
  have b := gradient_mul hf (hh.pd l) k
  simp only [gr, HessianAtOrigin, of_apply] at a b ⊢
  rw [funext fun z => partialDeriv_mul (hf z).differentiableAt (hh z).differentiableAt l,
    partialDeriv_add (analytic_mul (hf.pd l) hh 0).differentiableAt
      (analytic_mul hf (hh.pd l) 0).differentiableAt, a, b]
  ring

theorem hessian_double (hf : AnalyticEverywhere f) (k l : Fin g) :
    HessianAtOrigin (fun z => f (z + z)) k l = 4 * HessianAtOrigin f k l := by
  have e : (fun z => f (z + z)) = rf (1 + 1) 0 f := by funext z; simp [rf, add_mulVec]
  rw [e, hessian_reframe hf _ isSymm_zero]
  simp only [smul_zero, transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.zero_apply]
  ring

theorem quadric_jets {θ : ι → Fn g} (hθ : ∀ i, AnalyticEverywhere (θ i)) {c : ι × ι → ℂ}
    (e : ∀ u, ∑ s, c s * (θ s.1 u * θ s.2 u) = 0) (k l : Fin g) :
    ∑ s, c s * (θ s.1 0 * gr (θ s.2) k + gr (θ s.1) k * θ s.2 0) = 0 ∧
    ∑ s, c s * (θ s.1 0 * HessianAtOrigin (θ s.2) k l + HessianAtOrigin (θ s.1) k l * θ s.2 0) =
      -∑ s, c s * (gr (θ s.1) k * gr (θ s.2) l + gr (θ s.1) l * gr (θ s.2) k) := by
  have an (s : ι × ι) := analytic_mul (hθ s.1) (hθ s.2)
  have zero (k : Fin g) : pd k (fun _ => 0) = fun _ => 0 := by funext z; simp [pd]
  constructor
  · simp only [← gradient_mul (hθ _) (hθ _)]
    rw [← gr_sum an, funext e, gr, zero]
  · rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    simp only [← mul_add, ← hessian_mul (hθ _) (hθ _)]
    rw [← hs_sum an, funext e, HessianAtOrigin, of_apply, zero, zero]

end MainClauses.AnabelianReciprocity.ProP.Family.Universal
