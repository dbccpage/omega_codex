import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.DeRhamClass
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.CohomologousCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Symbol
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FractionPolarPart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Fractions
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {ι X V : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] {D : Disc p ι X} {v : V → X} {Ψ : V → ℂ_[p]}

structure Thin (z : ι → Hol D) (v : V → X) (Ψ : V → ℂ_[p]) (g : Pt p (Hol D) → ℂ_[p]) (A : Set (Pt p (Hol D))) : Prop where
  tube : IsTube (spec D) z (cpt D ∘ v) Ψ g
  le : A ⊆ spec D
  compact : IsCompact A
  thin : ∀ x ∈ spec D, (∀ i, x (z i) ≤ 1) → (∀ᶠ y in 𝓝 x, g y = g x) ∧ (g x ≠ 0 → x ∈ A)

variable {z : ι → Hol D} {g : Pt p (Hol D) → ℂ_[p]} {A : Set (Pt p (Hol D))} {U W S T : Hol D} {ε δ : ℝ} {Δ : MvPolynomial ι ℂ_[p]}
  {κ : AlexanderSpanierDeRhamCochain p (MvPolynomial ι ℂ_[p])} {m : ℕ} {L : MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]}

theorem Thin.symbols (h : Thin z v Ψ g A) (ok : D.FractionHypotheses (fun i x => Hol.ev D x (z i)) v Ψ (Hol.ev D · U) (Hol.ev D · W)) (e0 : 0 < ε)
    (hε : ∀ x ∈ A, ε < x W) (s : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → ℂ_[p]) : ∀ r > 0,
    HasPolar D r (AlexanderSpanierDeRhamCochain.var U * AlexanderSpanierDeRhamCochain.inv ε W * (AlexanderSpanierDeRhamCochain.step g * ∑ e ∈ s, c e • AlexanderSpanierDeRhamCochain.symbol (fun _ => 1) fun i => z i ^ (e i + 1)))
      (∑ e ∈ s, c e • D.frac (fun i => (Hol.ev D · (z i)) ^ (e i + 1)) v Ψ (Hol.ev D · U) (Hol.ev D · W)) := by
  have mk (f : Hol D) : Hol.mk D (Hol.ev D · f) = f := Hol.ext (Hol.ev_mk (Hol.mem _ f))
  have mk' (f : Hol D) (n : ℕ) : Hol.mk D ((Hol.ev D · f) ^ n) = f ^ n := by rw [← mk (f ^ n)]; simp only [map_pow]; rfl
  rw [← VectorMap₂.mem_graph, Finset.mul_sum, Finset.mul_sum, prod_mk_sum]
  refine sum_mem fun e _ => ?_
  rw [mul_smul_comm, mul_smul_comm, ← Prod.smul_mk]
  refine Submodule.smul_mem _ _ (VectorMap₂.mem_graph.2 ?_)
  have := hasPolar_frac (D := D) (g := g) { ok with zeros := ok.zeros.pow (k := fun i => e i + 1) (by simp) }
    { h.tube with const := by simpa [mk'] using h.tube.const } e0 fun _ => one_pos
  simp only [mk, mk'] at this
  refine this fun x hx l => (h.thin x hx fun i => ?_).imp_right fun k n => hε x (k n)
  exact (pow_le_one_iff_of_nonneg (x.nonneg _) (Nat.succ_ne_zero _)).1 ((map_pow x _ _).ge.trans (l i))

theorem deg_symbol {R : Type} [CommRing R] [Algebra ℂ_[p] R] (r : ι → ℝ) (u : ι → R) : (AlexanderSpanierDeRhamCochain.symbol r u : AlexanderSpanierDeRhamCochain p R) ∈ deRhamComplex.deg (Fintype.card ι) := by
  rw [AlexanderSpanierDeRhamCochain.symbol, AlexanderSpanierDeRhamCochain.prod, ← Finset.card_univ, ← Finset.length_toList]
  induction Finset.univ.toList (α := ι) with
  | nil => exact mem_of_eq (AlexanderSpanierDeRhamCochain.deg_fn 1) (map_one _).symm
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact Tr.deg_mul (AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) (AlexanderSpanierDeRhamCochain.cocycle_rim (Z := ∅) _ _).deg) ih

def Reps (P : MvPolynomial ι ℂ_[p]) (L : MvPolynomial ι ℂ_[p] → ℂ_[p]) : Prop :=
  ∀ e, L (MvPolynomial.monomial e 1) = (∏ i, ((e i).factorial : ℂ_[p])) * P.coeff e

theorem fact_ne (e : ι →₀ ℕ) : ∏ i, ((e i).factorial : ℂ_[p]) ≠ 0 := by simp [Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]

set_option maxHeartbeats 600000 in
theorem Thin.polar_eq (h : Thin z v Ψ g A) (ok : D.FractionHypotheses (fun i x => Hol.ev D x (z i)) v Ψ (Hol.ev D · U) (Hol.ev D · W)) (e0 : 0 < ε)
    (hW : ∀ x ∈ A, ε < x W) (hT : ∀ x ∈ A, δ ≤ x (MvPolynomial.aeval z Δ) → ε < x T) (hκ : IsClass Δ δ κ) (res : HasRes Δ κ m L)
    (eq : S * W * MvPolynomial.aeval z Δ ^ m = U * T) {q : X → ℂ_[p]} (hq : ∀ x, Hol.ev D x W ≠ 0 → q x * Hol.ev D x W = Hol.ev D x U) :
    ∃ P, Reps P L ∧ polar D (AlexanderSpanierDeRhamCochain.var S * AlexanderSpanierDeRhamCochain.inv ε T * (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.map (MvPolynomial.aeval z) κ)) =
      D.dfrac (fun i x => Hol.ev D x (z i)) v Ψ q P := by
  obtain ⟨F, s, hs, hF, b, db, hb⟩ := res
  refine ⟨∑ e ∈ s, MvPolynomial.monomial e (L (MvPolynomial.monomial e 1) / ∏ i, ((e i).factorial : ℂ_[p])), fun e => ?_, BerkovichSpaces.polar_eq fun r r0 => ?_⟩
  · by_cases l : e ∈ s <;> simp [MvPolynomial.coeff_sum, l, hs, mul_div_cancel₀ _ (fact_ne (p := p) e)]
  have ef (e : ι →₀ ℕ) := Disc.FractionHypotheses.rationalFractionSymbol_eq { ok with zeros := ok.zeros.pow (k := fun i => e i + 1) (by simp) } hq
  simp only [map_sum, Disc.dfrac_monomial, div_mul_cancel₀ _ (fact_ne (p := p) (ι := ι) _), ef]
  obtain ⟨a, ha, ex⟩ := h.symbols ok e0 hW s (fun e => L (MvPolynomial.monomial e 1)) r r0
  refine ⟨a, ha, (congrArg _ (sub_add_sub_cancel _ _ _)).mp (Cx.Exact.add ?_ ex)⟩
  clear ex ha ef
  generalize hσ : (∑ e ∈ s, L (MvPolynomial.monomial e 1) • AlexanderSpanierDeRhamCochain.symbol (fun _ => 1) fun i => z i ^ (e i + 1) : AlexanderSpanierDeRhamCochain p (Hol D)) = σ
  have dσ : σ ∈ deRhamComplex.deg (Fintype.card ι) := hσ ▸ sum_mem fun _ _ => AlexanderSpanierDeRhamCochain.deg_smul (deg_symbol _ _) _
  have oσ {x : Pt p (Hol D)} {i} (l : 1 < x (z i)) : σ ∈ deRhamComplex.null x := hσ ▸ sum_mem fun e _ => AlexanderSpanierDeRhamCochain.null_smul (Tr.gm_zero.1 (by
    rw [AlexanderSpanierDeRhamCochain.symbol, AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map]
    exact List.prod_eq_zero (List.mem_map.2 ⟨i, by simp, Tr.gm_zero.2 (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne (by
      rw [map_pow]; exact (one_lt_pow₀ l (by simp)).ne')))⟩))) _
  generalize hf : MvPolynomial.aeval (R := ℂ_[p]) z = f at eq hT
  have fX (i) : f (.X i) = z i := by simp [← hf]
  have key (x : Pt p (Hol D)) : AlexanderSpanierDeRhamCochain.fn (CylinderFunction.rename f F) * AlexanderSpanierDeRhamCochain.map f κ - σ - AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.map f b) ∈ AlexanderSpanierDeRhamCochain.bdd x 0 := mem_of_eq (AlexanderSpanierDeRhamCochain.bdd_map (hb (x.comap f)).2.2) (by
    simp only [← hσ, map_sub, map_mul, map_sum, map_smul, AlexanderSpanierDeRhamCochain.map_fn, AlexanderSpanierDeRhamCochain.D_map, AlexanderSpanierDeRhamCochain.symbol, Tr.map_coprod, AlexanderSpanierDeRhamCochain.map_inv, AlexanderSpanierDeRhamCochain.map_radialCocycle, map_pow, fX])
  simp only [AlexanderSpanierDeRhamCochain.var, AlexanderSpanierDeRhamCochain.inv, ← map_mul]
  have dg (G) {φ k} (l : φ ∈ deRhamComplex.deg k) : AlexanderSpanierDeRhamCochain.fn G * (AlexanderSpanierDeRhamCochain.step g * φ) ∈ deRhamComplex.deg k := Tr.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn G) (AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_step h.tube.finite) l)
  have cases (x) (hx : x ∈ spec D) : (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.map f b ∈ deRhamComplex.null x ∧ AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.map f κ ∈ deRhamComplex.null x ∧ AlexanderSpanierDeRhamCochain.step g * σ ∈ deRhamComplex.null x) ∨
      x ∈ A ∧ AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step g) ∈ deRhamComplex.null x := by
    by_cases! l : ∃ i, 1 < x (z i)
    · obtain ⟨i, l⟩ := l
      have k : 1 < x.comap f (.X i) := by rwa [Pt.comap_apply, fX]
      exact .inl ⟨AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_map ((hb _).2.1 i k)), AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_map (hκ.out _ i k)), AlexanderSpanierDeRhamCochain.mul_null _ (oσ l)⟩
    obtain ⟨c, k⟩ := h.thin x hx l
    by_cases z : g x = 0
    · have := AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_step (z ▸ c)); exact .inl ⟨this _, this _, this _⟩
    · exact .inr ⟨k z, AlexanderSpanierDeRhamCochain.null_D_step c⟩
  have an {x : Pt p (Hol D)} (U) {W} (l : ε < x W) : CylinderFunction.X U * CylinderFunction.inv ε W ∈ Calc.analyticCylSubalgebra x := (x.isAnalytic_coord U).mul (Pt.isAnalytic_cylinderInv l)
  have rb (x : Pt p (Hol D)) := AlexanderSpanierDeRhamCochain.reg_map (hb (x.comap f)).1
  refine ⟨sub_mem (dg _ (AlexanderSpanierDeRhamCochain.deg_map hκ.cocycle.deg)) (dg _ dσ), AlexanderSpanierDeRhamCochain.fn (.X U * .inv ε W) * (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.map f b),
    ⟨dg _ (AlexanderSpanierDeRhamCochain.deg_map db), fun x hx => (cases x hx).elim (fun l => AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.mul_null _ l.1))
      fun l => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_fn (an U (hW x l.1))) (AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_step g) (rb x)), A, h.le, h.compact,
      fun x hx => AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ ((cases x hx.1).resolve_right fun l => hx.2 l.1).1)⟩, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ | ⟨l, hg⟩ := cases x hx
  · exact AlexanderSpanierDeRhamCochain.small_of_null (sub_mem (sub_mem (AlexanderSpanierDeRhamCochain.mul_null _ h2) (AlexanderSpanierDeRhamCochain.mul_null _ h3)) (AlexanderSpanierDeRhamCochain.null_D (AlexanderSpanierDeRhamCochain.mul_null _ h1)))
  have aG := an U (hW x l)
  have rel : AlexanderSpanierDeRhamCochain.fn (.X S * .inv ε T - .X U * .inv ε W * CylinderFunction.rename f F) * (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.map f κ) ∈ AlexanderSpanierDeRhamCochain.bdd x 0 := by
    by_cases n : κ ∈ deRhamComplex.null (x.comap f)
    · exact ideal_bdd.null (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_map n)))
    replace hT := hT x l (not_lt.1 (mt (hκ.near (x.comap f)) n))
    have aF : CylinderFunction.rename f F ∈ Calc.analyticCylSubalgebra x := (hF _ n).1.rename
    refine (AlexanderSpanierDeRhamCochain.reg_mul_bdd (AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_step g) (AlexanderSpanierDeRhamCochain.reg_map (hκ.cocycle.reg _ trivial))) (bdd_zero (sub_mem (an S hT) (mul_mem aG aF))
      (((Pt.isAnalytic_cylinderInv hT).mul (Pt.isAnalytic_cylinderInv (hW x l))).mul aF) (.X S * .X W * MvPolynomial.rename z Δ ^ m - .X U * .X T)
      (by simp [MvPolynomial.aeval_rename, hf, eq]) ?_)).2
    filter_upwards [inv_near e0 hT, inv_near e0 (hW x l), (x.tendsto_comp f).eventually (hF _ n).2] with u ⟨_, a⟩ ⟨_, b⟩ c
    rw [show (u ∘ f) ∘ MvPolynomial.X = u ∘ z from funext fun i => congrArg u (fX i)] at c
    simp [a, b, MvPolynomial.eval_rename]; field_simp
    linear_combination -(u S * u W) * c
  generalize (CylinderFunction.X U * CylinderFunction.inv ε W : CylinderFunction ℂ_[p] (Hol D)) = G at aG rel ⊢
  refine AlexanderSpanierDeRhamCochain.small_of_bdd (mem_of_eq (sub_mem (add_mem rel (ideal_bdd.mul (AlexanderSpanierDeRhamCochain.reg_fn aG)
    (sub_mem (ideal_bdd.mul (AlexanderSpanierDeRhamCochain.reg_step g) (key x)) (ideal_bdd.null (AlexanderSpanierDeRhamCochain.null_mul hg (AlexanderSpanierDeRhamCochain.map f b))))))
    (AlexanderSpanierDeRhamCochain.reg_mul_bdd (AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_step g) (rb x)) (AlexanderSpanierDeRhamCochain.bdd_of_small (AlexanderSpanierDeRhamCochain.small_D_fn aG) le_rfl)).2) ?_) le_rfl r0
  rw [show ∀ φ : AlexanderSpanierDeRhamCochain p (Hol D), (small r).d φ = AlexanderSpanierDeRhamCochain.D φ from fun _ => rfl, AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_fn G), AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_step h.tube.finite)]
  simp only [zpow_zero, one_smul, map_sub, map_mul, sub_mul, mul_sub, mul_add, mul_assoc, (AlexanderSpanierDeRhamCochain.fn_comm (CylinderFunction.rename f F) (AlexanderSpanierDeRhamCochain.step g)).left_comm]
  abel

variable {z₀ : ι → X → ℂ_[p]} {q : X → ℂ_[p]} {P : MvPolynomial ι ℂ_[p]}

theorem dfrac_mul (ok : D.IsRationalFractionData (fun i x => Hol.ev D x (z i)) v Ψ q) (h : Reps P L) (f : MvPolynomial ι ℂ_[p]) : ∃ Q, Reps Q (fun h => L (f * h)) ∧
    D.dfrac (fun i x => Hol.ev D x (z i)) v Ψ ((Hol.ev D · (MvPolynomial.aeval z f)) * q) P = D.dfrac (fun i x => Hol.ev D x (z i)) v Ψ q Q := by
  induction f using MvPolynomial.induction_on generalizing q with
  | C t =>
    refine ⟨t • P, fun e => by simp [MvPolynomial.C_mul', h e, mul_left_comm], ?_⟩
    simp only [MvPolynomial.aeval_C, AlgHom.commutes, map_smul]
    exact LinearMap.congr_fun (ok.smul_right t) P
  | add f f' a b =>
    obtain ⟨⟨Q, a, a'⟩, Q', b, b'⟩ := And.intro (a ok) (b ok)
    refine ⟨Q + Q', fun e => by simpa [add_mul, mul_add] using congrArg₂ (· + ·) (a e) (b e), ?_⟩
    simp only [map_add]
    rw [← a', ← b', ← LinearMap.add_apply, ← (Disc.RF.ratOk_hol_mul ok (Hol.mem D _)).add_right (Disc.RF.ratOk_hol_mul ok (Hol.mem D _)), ← add_mul]; rfl
  | mul_X f i a =>
    obtain ⟨Q, a, a'⟩ := a (Disc.RF.ratOk_hol_mul ok (Hol.mem D (z i)))
    refine ⟨MvPolynomial.pderiv i Q, fun e => ?_, ?_⟩
    · refine Eq.trans (by simp [mul_assoc, MvPolynomial.X, add_comm]) ((a (e + .single i 1)).trans ?_)
      rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
        Finset.prod_congr (s₁ := {i}ᶜ) rfl (g := fun j => ((e j).factorial : ℂ_[p])) (by simp +contextual)]
      simp [Nat.factorial_succ]; ring
    · rw [← ok.dfrac_pderiv, ← a', ← mul_assoc]
      simp only [map_mul, MvPolynomial.aeval_X]; rfl

theorem dfrac_smul (ok : D.IsRationalFractionData z₀ v Ψ q) {t : ℂ_[p]} (t0 : t ≠ 0) {c : ℂ_[p]} (hP : ∀ x, P.eval (t • x) = c * P.eval x) :
    (t ^ Fintype.card ι * c) • D.dfrac (fun i => t • z₀ i) v Ψ q P = D.dfrac z₀ v Ψ q P := by
  rw [← ok.dfrac_linSubst P (A := .diagonal fun _ => t) (by simp [t0]), show linSubst _ P = c • P from MvPolynomial.funext fun x => ?_]
  · simp [Matrix.diagonal_apply, mul_smul]
  rw [MvPolynomial.smul_eval, ← hP]
  clear hP
  induction P using MvPolynomial.induction_on with
  | C t => simp
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X P i a => simp only [map_mul, a]; simp [linSubst, Matrix.diagonal_apply]

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
