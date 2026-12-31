import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.MonomialExpansion
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Matrix
open ArtinSoluble.X.Katz (ev SquareMatrix₂ MatrixCoordinates₂.Bases)
open scoped Classical
namespace ArtinAllFieldsLemmas.MonomialExpansion₂

section poly
variable {α β : Type} [Fintype α] [Fintype β]

def supp (P : MvPolynomial (α × β) ℂ) : Finset (α → β → ℕ) := P.support.image fun d i τ => d (i, τ)

def cf (P : MvPolynomial (α × β) ℂ) (e : α → β → ℕ) : ℂ :=
  P.coeff (Finsupp.equivFunOnFinite.symm fun q => e q.1 q.2)

theorem expand {R : Type} [CommRing R] (f : ℂ →+* R) (g : α × β → R) (P : MvPolynomial (α × β) ℂ) :
    eval₂Hom f g P = ∑ e ∈ supp P, f (cf P e) * ∏ i, ∏ τ, g (i, τ) ^ e i τ := by
  rw [supp, Finset.sum_image (fun d _ d' _ h => Finsupp.ext fun q => congrFun (congrFun h q.1) q.2),
    coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_prod_type]
  congr 2
  exact congrArg (fun d => coeff d P) (Finsupp.ext fun q => rfl)

theorem ev_hom {R : Type} [CommRing R] (f : ℂ →+* R) (M : SquareMatrix₂ 1 R) (Q : MvPolynomial (Fin 1 × Fin 1) ℂ) {m : ℕ}
    (h : Q.IsHomogeneous m) : ev f M Q = f (Q.coeff (Finsupp.single (0, 0) m)) * M 0 0 ^ m := by
  have hQ : Q = monomial (Finsupp.single (0, 0) m) (Q.coeff (Finsupp.single (0, 0) m)) := by
    ext d
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial]
    have hd : d = Finsupp.single (0, 0) (d (0, 0)) := by
      ext q; obtain rfl : q = (0, 0) := Subsingleton.elim _ _; simp
    split_ifs with hm
    · rw [hm]
    · refine h.coeff_eq_zero fun he => hm ?_
      rw [hd, Finsupp.degree_single] at he
      rw [hd, he]
  conv_lhs => rw [hQ]
  show eval₂ f _ (monomial _ _) = _
  rw [eval₂_monomial, Finsupp.prod_single_index (by simp)]

variable {γ : Type} [Fintype γ]

def pol (l : γ → β) (c : γ → α → ℂ) (a : γ → ℂ) (m : γ → ℕ) : MvPolynomial (α × β) ℂ :=
  ∏ s, C (a s) * (∑ i, C (c s i) * X (i, l s)) ^ m s

theorem eval_pol {R : Type} [CommRing R] (f : ℂ →+* R) (g : α × β → R) (l : γ → β) (c : γ → α → ℂ) (a : γ → ℂ)
    (m : γ → ℕ) : eval₂Hom f g (pol l c a m) = ∏ s, f (a s) * (∑ i, f (c s i) * g (i, l s)) ^ m s := by
  simp only [pol, map_prod, map_mul, map_pow, map_sum, eval₂Hom_C, eval₂Hom_X']

theorem deg_pol (l : γ → β) (c : γ → α → ℂ) (a : γ → ℂ) (m : γ → ℕ) {e : α → β → ℕ}
    (he : e ∈ supp (pol l c a m)) (τ : β) : ∑ i, e i τ = ∑ s ∈ Finset.univ.filter (fun s => l s = τ), m s := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
  let w : α × β → ℕ := fun q => if q.2 = τ then 1 else 0
  have hP : IsWeightedHomogeneous w (pol l c a m) (∑ s, if l s = τ then m s else 0) := by
    refine IsWeightedHomogeneous.prod _ _ _ fun s _ => ?_
    have hl : IsWeightedHomogeneous w (∑ i, C (c s i) * X (i, l s)) (if l s = τ then 1 else 0) :=
      IsWeightedHomogeneous.sum _ _ _ fun i _ => by
        simpa [w] using (isWeightedHomogeneous_C w (c s i)).mul (isWeightedHomogeneous_X ℂ w (i, l s))
    simpa [mul_ite] using (isWeightedHomogeneous_C w (a s)).mul (hl.pow (m s))
  have h := hP (mem_support_iff.1 hd)
  rw [Finset.sum_filter, ← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
    Fintype.sum_prod_type]
  simp [w]

end poly

section field
variable {E : Type} [Field E] [NumberField E] (ιE : E →+* ℂ)
variable {K : Type} [Field K] [NumberField K] [Algebra E K]

theorem mem_Φ {σ : K →+* ℂ} : σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K ↔ σ.comp (algebraMap E K) = ιE := by simp [ArtinAllFieldsProofs.Z.Φ]

theorem sum_Φ {M : Type} [AddCommMonoid M] (g : (K →+* ℂ) → M) :
    letI := ιE.toAlgebra
    ∑ σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K, g σ = ∑ f : K →ₐ[E] ℂ, g f.toRingHom := by
  letI := ιE.toAlgebra
  refine (Finset.sum_bij (fun (f : K →ₐ[E] ℂ) _ => f.toRingHom)
    (fun f _ => (mem_Φ ιE).2 (RingHom.ext f.commutes)) (fun f _ f' _ h => AlgHom.coe_ringHom_injective h)
    (fun σ hσ => ⟨⟨σ, fun x => RingHom.congr_fun ((mem_Φ ιE).1 hσ) x⟩, Finset.mem_univ _, rfl⟩)
    fun f _ => rfl).symm

theorem sum_Φ_trace (x : K) : ∑ σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K, σ x = ιE (Algebra.trace E K x) := by
  letI := ιE.toAlgebra
  haveI : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  rw [sum_Φ ιE fun σ => σ x]
  exact (trace_eq_sum_embeddings ℂ).symm

theorem card_Φ {n : Type} [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1) :
    (ArtinAllFieldsProofs.Z.Φ E ιE K).card = Fintype.card n := by
  letI := ιE.toAlgebra
  haveI : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  rw [Finset.card_eq_sum_ones, sum_Φ ιE fun _ => 1, ← Finset.card_eq_sum_ones, Finset.card_univ, AlgHom.card,
    ← Module.finrank_eq_card_basis B.b]
  simp [Module.finrank_matrix]

variable {n : Type} [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1)

theorem sum_dual (i j : n) :
    ∑ σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K, σ (B.d i 0 0) * σ (B.b j 0 0) = if i = j then 1 else 0 := by
  have h := B.dual i j
  rw [trace_fin_one, mul_apply, Fin.sum_univ_one] at h
  simp only [← map_mul, sum_Φ_trace, h, apply_ite ιE, map_one, map_zero]

theorem coord_unique (x y : n → ℂ)
    (h : ∀ σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K, ∑ i, σ (B.b i 0 0) * x i = ∑ i, σ (B.b i 0 0) * y i) : x = y := by
  have key : ∀ (z : n → ℂ) (j : n), z j = ∑ σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K, σ (B.d j 0 0) * ∑ i, σ (B.b i 0 0) * z i := by
    intro z j
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, sum_dual]
  funext j
  rw [key x, key y]
  exact Finset.sum_congr rfl fun σ hσ => by rw [h σ hσ]

theorem coords (v : n → E) (σ : K →+* ℂ) :
    σ ((B.b.equivFun.symm v) 0 0) = ∑ i, σ (B.b i 0 0) * σ.comp (algebraMap E K) (v i) := by
  rw [B.b.equivFun_symm_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, Algebra.smul_def, map_mul, mul_comm]
  rfl

end field
end ArtinAllFieldsLemmas.MonomialExpansion₂
