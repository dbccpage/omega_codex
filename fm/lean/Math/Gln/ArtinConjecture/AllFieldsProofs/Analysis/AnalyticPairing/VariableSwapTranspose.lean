import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.TransposedFrame
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.VariableSwapFubini
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.IntegralBase
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont adic)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}

def pairTr {V : Type} (f : GL (Fin N) K × GL (Fin N) K → V) : GL (Fin N) K × GL (Fin N) K → V :=
  fun k => f (idOrInverseTranspose false k.2⁻¹, idOrInverseTranspose false k.1⁻¹)

omit [Fact (7 ≤ p)] [HasQuad K] [NeZero N] in
theorem ori_false_inv_involutive (x : GL (Fin N) K) : idOrInverseTranspose false (idOrInverseTranspose false x⁻¹)⁻¹ = x := Units.ext (by rw [false_inv, false_inv, Matrix.transpose_transpose])

omit [Fact (7 ≤ p)] [HasQuad K] [NeZero N] in
theorem orient_mem_cpt {x : GL (Fin N) K} (h : x ∈ Vec.cpt K N) : idOrInverseTranspose false x⁻¹ ∈ Vec.cpt K N :=
  ⟨fun i j => by rw [false_inv]; exact h.1 j i, by rw [MeasureTranspose.tr_det]; exact h.2⟩

variable {F} in
theorem pairTr_std (𝔉 : Vec.Frame N F) (j : ℕ) (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) (D) :
    pairTr (stdFn 𝔉 j a b m D) = stdFn (frameTr 𝔉) j (idOrInverseTranspose false b⁻¹) (idOrInverseTranspose false a⁻¹) (fun σ i j => m σ j i) D := by
  funext k
  have e : a * (idOrInverseTranspose false k.2⁻¹ * idOrInverseTranspose false k.1⁻¹) * b = idOrInverseTranspose false (idOrInverseTranspose false b⁻¹ * (k.1 * k.2) * idOrInverseTranspose false a⁻¹)⁻¹ := Units.ext (by
    simp only [false_inv, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc])
  by_cases h : k ∈ (frameTr 𝔉).U j
  · rw [pairTr, stdFn, stdFn, Set.indicator_of_mem h, Set.indicator_of_mem ((mem_frameTr_U 𝔉 j k.1 k.2).1 h), e, monom_transpose]
  · rw [pairTr, stdFn, stdFn, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (mem_frameTr_U 𝔉 j k.1 k.2).2 h)]

omit [Fact (7 ≤ p)] [HasQuad K] [NeZero N] in
theorem deg_transpose (m : Emb p K → Fin N → Fin N → ℕ) (D) : deg (fun σ i j => m σ j i) D = deg m D := by
  simp only [deg]; exact Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_comm]

variable {F} in
theorem cont_std {𝔉 : Vec.Frame N F} {j h : ℕ} (le : 𝔉.U j ⊆ Vec.cpt K N ×ˢ Vec.cpt K N) (cl : IsClopen (𝔉.U j)) (cp : IsCompact (𝔉.U j))
    (st : ∀ k ∈ 𝔉.U j, ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, (k.1 * u, k.2 * v) ∈ 𝔉.U j) {a b : GL (Fin N) K} (ha : a ∈ Vec.cpt K N) (hb : b ∈ Vec.cpt K N)
    {m D} {Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K} (e : ⇑(algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ Ω = stdFn 𝔉 j a b m D) :
    IsCont (E.𝕀 (NormalClosureIntegers K)) (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) := by
  have z {k} (n : k ∉ 𝔉.U j) : Ω k = 0 := Subtype.ext ((map_eq_zero (algebraMap (PadicAlgCl p) ℂ_[p])).1 ((congrFun e k).trans (Set.indicator_of_notMem n _)))
  suffices q : IsCont (IsLocalRing.maximalIdeal (NormalClosureIntegers K)) Ω from
    MeasureScalarRules.cont_map q _ fun _ m => Ideal.mem_map_of_mem (algebraMap (Iwasawa (NormalClosureIntegers K) G) (E.𝔸 (NormalClosureIntegers K))) (E.algebraMap_mem_I m)
  refine ⟨HasCompactSupport.intro (K := 𝔉.U j) cp (fun k n => z n), fun e' => (IsLocallyConstant.iff_eventually_eq _).2 fun k => ?_⟩
  by_cases mk : k ∈ 𝔉.U j
  swap
  · filter_upwards [cl.compl.2.mem_nhds mk] with k' mk'
    simp only [Function.comp_apply, z mk, z mk']
  have l2 : ∀ {d}, h ≤ d → lev K N d ≤ lev K N h := fun d => basis_lev.antitone d
  have near : ∀ᶠ k' in 𝓝 k, k.1⁻¹ * k'.1 ∈ lev K N (h + e') ∧ k.2⁻¹ * k'.2 ∈ lev K N (h + e') := by
    refine (Continuous.tendsto' (by fun_prop) k 1 (by simp)).eventually_mem (basis_lev.mem _) |>.and ?_
    exact (Continuous.tendsto' (by fun_prop) k 1 (by simp)).eventually_mem (basis_lev.mem _)
  filter_upwards [near] with k' ⟨u, v⟩
  have m' : k' ∈ 𝔉.U j := by simpa using st k mk _ (l2 (Nat.le_add_right h e') u) _ (l2 (Nat.le_add_right h e') v)
  refine Ideal.Quotient.eq.2 ?_
  have cp' {g : GL (Fin N) K} (q : g ∈ Vec.cpt K N) : g ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := q
  have w : b⁻¹ * (k.2⁻¹ * (k.1⁻¹ * k'.1) * k.2 * (k.2⁻¹ * k'.2)) * b ∈ lev K N e' := by
    refine basis_lev.antitone (Nat.le_add_left e' h) ?_
    have c1 := Circ.conj_lev (inv_mem (cp' (le mk).2)) u
    rw [inv_inv] at c1
    have c2 := Circ.conj_lev (inv_mem (cp' hb)) (mul_mem c1 v)
    rwa [inv_inv] at c2
  have n := (Overconvergence.monom_cong (mul_mem (mul_mem (cp' ha) (mul_mem (cp' (le mk).1) (cp' (le mk).2))) (cp' hb)) w m D).2
  rw [show a * (k.1 * k.2) * b * (b⁻¹ * (k.2⁻¹ * (k.1⁻¹ * k'.1) * k.2 * (k.2⁻¹ * k'.2)) * b) = a * (k'.1 * k'.2) * b by group] at n
  have e1 := congrFun e k
  have e2 := congrFun e k'
  rw [Function.comp_apply, stdFn, Set.indicator_of_mem mk] at e1
  rw [Function.comp_apply, stdFn, Set.indicator_of_mem m'] at e2
  have d : (p : NormalClosureIntegers K) ^ e' ∣ Ω k' - Ω k := Overconvergence.dvd_iff.2 (by rw [map_sub, e1, e2]; exact n)
  refine Ideal.mem_of_dvd _ d (Ideal.pow_mem_pow ?_ _)
  refine (IsLocalRing.mem_maximalIdeal _).2 fun u => ?_
  have q := (Overconvergence.dvd_iff (e := 1) (a := (1 : NormalClosureIntegers K))).1 (by rw [pow_one]; exact u.dvd)
  rw [map_one, norm_one, pow_one] at q
  exact absurd q (not_le.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)))

variable {F} in

theorem pairMeasure_pairTranspose {Φ : GL (Fin N) K × GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)} (h : IsCont (E.𝕀 (NormalClosureIntegers K)) Φ) (α β : Pole p (F.Idx N)) :
    PairMeasure F S false (pairTr Φ) α β = PairMeasure F S true Φ (subPole (Prod.map id Prod.swap) β) (subPole (Prod.map id Prod.swap) α) := by
  let g : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K) := fun y => mu F true S (NormalClosureIntegers K) (fun x => Φ (x, y)) (subPole (Prod.map id Prod.swap) β)
  have d (s) (γ : Pole p (F.Idx N)) := (ArtinAllFields.EF.Op.isMeas F s N S (NormalClosureIntegers K)).dist γ
  have cl (y) : IsCont (E.𝕀 (NormalClosureIntegers K)) fun x => Φ (x, y) := h.swap.right y
  have cg : IsCont (E.𝕀 (NormalClosureIntegers K)) g := ArtinAllFields.EF.Op.isCont_adic (d _ _) h.swap
  have inner : (fun k => mu F true S (NormalClosureIntegers K) (fun k' => Φ (idOrInverseTranspose false k'⁻¹, idOrInverseTranspose false k⁻¹)) β) = fun k => g (idOrInverseTranspose false k⁻¹) :=
    funext fun k => mu_transpose (F := F) (S := S) (s := true) (f := fun x => Φ (x, idOrInverseTranspose false k⁻¹)) (cl (idOrInverseTranspose false k⁻¹)) β
  have outer := mu_transpose (F := F) (S := S) (s := false) (f := g) cg α
  have comm := ArtinAllFields.EF.Op.adic_comm (d true (subPole (Prod.map id Prod.swap) β)) (d false (subPole (Prod.map id Prod.swap) α)) h.swap
  unfold PairMeasure
  simp only [Bool.not_false, Bool.not_true]
  unfold pairTr
  rw [inner, outer]
  unfold g mu
  exact comm

omit [HasQuad K] in
theorem tn_comp_transpose_inv_eq_tn_swap {s : Bool} {φ : GL (Fin N) K → ℂ_[p]} {x : Vec.Pt K} (hφ : φ ∈ BoundaryVector.dom N s x.χ) (α : Pole p (F.Idx N)) :
    tn F s (fun g => φ (idOrInverseTranspose false g⁻¹)) x α = tn F s φ x (subPole (Prod.map id Prod.swap) α) := by
  obtain ⟨h, c, u⟩ := hφ
  rw [BoundaryVector.dilatedDistribution_eq_dilate, BoundaryVector.dilatedDistribution_eq_dilate]
  show dilate _ _ α = dilate _ _ _
  unfold dilate
  rw [show (fun g => ((x.χ g.det : ℂ_[p]ˣ) : ℂ_[p])⁻¹ • φ (idOrInverseTranspose false g⁻¹)) =
    fun g => (fun g' => ((x.χ g'.det : ℂ_[p]ˣ) : ℂ_[p])⁻¹ • φ g') (idOrInverseTranspose false g⁻¹) from funext fun g => by simp only [MeasureTranspose.tr_det],
    tt_transpose u]
  rfl

end ArtinAllFieldsProofs.AnalyticPairing
