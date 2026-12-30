import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanFunctional
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriDualSatake
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

section cos
variable {H : Type} [Group H] (K : Subgroup H) (f : H → ℂ) (hf : ∀ x, ∀ κ ∈ K, f (x * κ) = f x)
include hf
theorem f_out (x : H) : f ((x : H ⧸ K).out) = f x := by
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hκ, hf x κ κ.2]
theorem sum_auto (θ : H ≃* H) (h1 : ∀ κ ∈ K, θ κ ∈ K) (h2 : ∀ κ ∈ K, θ.symm κ ∈ K) (t : H) :
    ∑ᶠ h ∈ MulAction.orbit K (t : H ⧸ K), f (θ h.out) = ∑ᶠ h ∈ MulAction.orbit K ((θ t : H) : H ⧸ K), f h.out := by
  have hΘ : ∀ x : H, (((θ (x : H ⧸ K).out : H)) : H ⧸ K) = ((θ x : H) : H ⧸ K) := fun x => by
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
    rw [hκ, map_mul, QuotientGroup.eq]
    simpa using h1 κ κ.2
  refine finsum_mem_eq_of_bijOn (fun h : H ⧸ K => ((θ h.out : H) : H ⧸ K)) ⟨?_, ?_, ?_⟩ fun h _ => (f_out K f hf _).symm
  · rintro _ ⟨κ, rfl⟩
    refine ⟨⟨θ κ, h1 κ κ.2⟩, ?_⟩
    show (((θ κ * θ t : H)) : H ⧸ K) = (((θ (((κ : H) * t : H) : H ⧸ K).out : H)) : H ⧸ K)
    rw [hΘ, map_mul]
  · intro a _ b _ hab
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    simp only [hΘ] at hab
    rw [QuotientGroup.eq] at hab ⊢
    have := h2 _ hab
    simpa using this
  · rintro _ ⟨κ, rfl⟩
    refine ⟨(((θ.symm κ * t : H)) : H ⧸ K), ⟨⟨θ.symm κ, h2 κ κ.2⟩, rfl⟩, ?_⟩
    show (((θ (((θ.symm κ * t : H)) : H ⧸ K).out : H)) : H ⧸ K) = (((κ : H) * θ t : H) : H ⧸ K)
    rw [hΘ, map_mul, MulEquiv.apply_symm_apply]
theorem sum_central (z : H) (hz : ∀ x, z * x = x * z) (s : H) :
    ∑ᶠ h ∈ MulAction.orbit K ((s * z : H) : H ⧸ K), f h.out = ∑ᶠ h ∈ MulAction.orbit K (s : H ⧸ K), f (z * h.out) := by
  symm
  refine finsum_mem_eq_of_bijOn (fun h : H ⧸ K => ((z * h.out : H) : H ⧸ K)) ⟨?_, ?_, ?_⟩ fun h _ => (f_out K f hf _).symm
  all_goals
    have hΘ : ∀ x : H, (((z * (x : H ⧸ K).out : H)) : H ⧸ K) = ((z * x : H) : H ⧸ K) := fun x => by
      obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
      rw [hκ, QuotientGroup.eq]; simp [mul_assoc]
  · rintro _ ⟨κ, rfl⟩
    refine ⟨κ, ?_⟩
    show (((κ : H) * (s * z) : H) : H ⧸ K) = (((z * ((((κ : H) * s : H)) : H ⧸ K).out : H)) : H ⧸ K)
    rw [hΘ, hz, mul_assoc]
  · intro a _ b _ hab
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    simp only [hΘ] at hab
    rw [QuotientGroup.eq] at hab ⊢
    simpa [mul_assoc] using hab
  · rintro _ ⟨κ, rfl⟩
    refine ⟨((((κ : H) * s : H)) : H ⧸ K), ⟨κ, rfl⟩, ?_⟩
    show (((z * ((((κ : H) * s : H)) : H ⧸ K).out : H)) : H ⧸ K) = (((κ : H) * (s * z) : H) : H ⧸ K)
    rw [hΘ, hz, mul_assoc]
theorem sum_one (z : H) (hz : ∀ x, z * x = x * z) : ∑ᶠ h ∈ MulAction.orbit K (z : H ⧸ K), f h.out = f z := by
  have : MulAction.orbit K (z : H ⧸ K) = {(z : H ⧸ K)} := by
    ext h
    constructor
    · rintro ⟨κ, rfl⟩
      show ((((κ : H) * z : H)) : H ⧸ K) = (z : H ⧸ K)
      rw [← hz, QuotientGroup.eq]; simp
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [this, finsum_mem_singleton, f_out K f hf]
end cos

theorem esymm_cons (z : ℂ) (b : Multiset ℂ) (q : ℕ) : (z ::ₘ b).esymm (q + 1) = b.esymm (q + 1) + z * b.esymm q := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left]

theorem esymm_big (b : Multiset ℂ) {q : ℕ} (h : b.card < q) : b.esymm q = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty q h]

theorem esymm_card (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem esymm_zero' (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_map_inv_mul_prod (β : Multiset ℂ) : (0 : ℂ) ∉ β → ∀ j ≤ β.card, (β.map (·⁻¹)).esymm j * β.prod = β.esymm (β.card - j) := by
  induction β using Multiset.induction_on with
  | empty => intro _ j hj; have : j = 0 := by simpa using hj
             subst this; simp [esymm_zero']
  | cons x s ih =>
    intro h0 j hj
    have hx : x ≠ 0 := fun e => h0 (by simp [e])
    have hs : (0 : ℂ) ∉ s := fun e => h0 (Multiset.mem_cons_of_mem e)
    rw [Multiset.card_cons] at hj ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    rcases j with _ | j
    · rw [esymm_zero', one_mul, Nat.sub_zero, ← Multiset.card_cons x s, esymm_card, Multiset.prod_cons]
    · rw [esymm_cons, Nat.add_sub_add_right]
      have i1 := ih hs j (by omega)
      by_cases hjs : j + 1 ≤ s.card
      · have i2 := ih hs (j + 1) hjs
        have e : s.card - j = (s.card - (j + 1)) + 1 := by omega
        rw [e, esymm_cons, ← e, ← i1, ← i2]
        have hxx : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
        linear_combination ((Multiset.map (fun x => x⁻¹) s).esymm j * s.prod) * hxx
      · have e : s.card - j = 0 := by omega
        rw [e] at i1 ⊢
        rw [esymm_zero'] at i1 ⊢
        rw [esymm_big _ (by rw [Multiset.card_map]; omega)]
        have hxx : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
        linear_combination ((Multiset.map (fun x => x⁻¹) s).esymm j * s.prod) * hxx + i1

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem ent {R : Type} [CommRing R] {n : ℕ} (y : GL (Fin n) R) (a b : Fin n) : (wl n * transposeInverse₃ y * wl n).val a b = y⁻¹.val (Fin.rev b) (Fin.rev a) := by
  have h1 : ∀ c d : Fin n, (wl n : GL (Fin n) R).val c d = if Fin.rev c = d then 1 else 0 := fun c d => by
    simp [wl, Matrix.one_apply]
  have h2 : ∀ c d : Fin n, (transposeInverse₃ y).val c d = y⁻¹.val d c := fun c d => rfl
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
  simp only [Matrix.mul_apply, h1, h2]
  rw [Finset.sum_eq_single (Fin.rev b)]
  · rw [Finset.sum_eq_single (Fin.rev a)]
    · simp
    · intro c _ hc; rw [if_neg (Ne.symm hc)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [if_neg (fun h => hc (by rw [← h, Fin.rev_rev])), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

section mats
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem longWeyl_mul_transposeInv_partialDiagonal_mul_longWeyl (i : ℕ) (hi : i ≤ n) (t : Rˣ) : wl n * transposeInverse₃ (blockScalarDiagonal i t : GL (Fin n) R) * wl n = blockScalarDiagonal (n - i) t * blockScalarDiagonal n t⁻¹ := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [ent]
  show (diagonal fun c : Fin n => if c.val < i then ((t⁻¹ : Rˣ) : R) else 1) (Fin.rev b) (Fin.rev a) =
    ((diagonal fun c : Fin n => if c.val < n - i then (t : R) else 1) * (diagonal fun c : Fin n => if c.val < n then ((t⁻¹ : Rˣ) : R) else 1)) a b
  rw [diagonal_mul_diagonal]
  simp only [diagonal_apply, Fin.rev_inj]
  by_cases hab : a = b
  · subst hab
    have ha := a.isLt
    simp only [if_true, ha]
    by_cases h : a.val < n - i
    · rw [if_pos h, if_neg (by simp only [Fin.val_rev]; omega)]; simp
    · rw [if_neg h, if_pos (by simp only [Fin.val_rev]; omega)]; simp
  · rw [if_neg hab, if_neg (fun h => hab h.symm)]
theorem partialDiagonal_top_central (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((diagonal fun c : Fin n => if c.val < n then (t : R) else 1) * g.val) a b = (g.val * diagonal fun c : Fin n => if c.val < n then (t : R) else 1) a b
  rw [mul_diagonal, diagonal_mul, if_pos a.isLt, if_pos b.isLt, mul_comm]
theorem partialDiagonal_mul₂ (j : ℕ) (t t' : Rˣ) : (blockScalarDiagonal j (t * t') : GL (Fin n) R) = blockScalarDiagonal j t * blockScalarDiagonal j t' := by
  refine Units.ext ?_
  show (diagonal fun c : Fin n => if c.val < j then ((t * t' : Rˣ) : R) else 1) = (diagonal fun c : Fin n => if c.val < j then (t : R) else 1) * diagonal fun c : Fin n => if c.val < j then (t' : R) else 1
  rw [diagonal_mul_diagonal]; congr 1; funext c; split_ifs <;> simp
end mats

section more
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem partialDiagonal_one₂ (j : ℕ) : (blockScalarDiagonal j (1 : Rˣ) : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show (diagonal fun c : Fin n => if c.val < j then ((1 : Rˣ) : R) else 1) = 1
  rw [← diagonal_one]; congr 1; funext c; split_ifs <;> simp
end more

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → DualInvolutionLocalProperties → DualSatakeParameters := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hwl _ _ _ _ _ _ _ _ _ hdlJ k _ _ v n φ a hne hS
  obtain ⟨hc, hK, hT⟩ := hS
  obtain ⟨h1, hw1, hw2, -, -, -⟩ := hwl (Ad k) n
  obtain ⟨k1, kw1, kw2, -, -, -⟩ := hwl (v.adicCompletion k) n
  have levelCharacter_mul : ∀ g g' : G k n, wl n * transposeInverse₃ (g * g') * wl n = (wl n * transposeInverse₃ g * wl n) * (wl n * transposeInverse₃ g' * wl n) := fun g g' => by
    rw [(h1 g g').1]
    calc wl n * (transposeInverse₃ g * transposeInverse₃ g') * wl n = wl n * transposeInverse₃ g * 1 * transposeInverse₃ g' * wl n := by group
      _ = _ := by rw [← hw2]; group
  have thK_mul : ∀ g g' : GL (Fin n) (v.adicCompletion k), wl n * transposeInverse₃ (g * g') * wl n = (wl n * transposeInverse₃ g * wl n) * (wl n * transposeInverse₃ g' * wl n) := fun g g' => by
    rw [(k1 g g').1]
    calc wl n * (transposeInverse₃ g * transposeInverse₃ g') * wl n = wl n * transposeInverse₃ g * 1 * transposeInverse₃ g' * wl n := by group
      _ = _ := by rw [← kw2]; group
  have thK_th : ∀ g : GL (Fin n) (v.adicCompletion k), wl n * transposeInverse₃ (wl n * transposeInverse₃ g * wl n) * wl n = g := fun g => by
    rw [(k1 _ _).1, (k1 _ _).1, kw1, (k1 g g).2.1]
    calc wl n * (wl n * g * wl n) * wl n = (wl n * wl n) * g * (wl n * wl n) := by group
      _ = g := by rw [kw2]; group
  have key : ∀ (g : G k n) x, dl φ (g * finitePlaceEmbedding v x) = φ ((wl n * transposeInverse₃ g * wl n) * finitePlaceEmbedding v (wl n * transposeInverse₃ x * wl n)) := fun g x => by
    show φ _ = _
    rw [levelCharacter_mul, (hdlJ k v n x).1]
  let θ : GL (Fin n) (v.adicCompletion k) ≃* GL (Fin n) (v.adicCompletion k) :=
    { toFun := fun x => wl n * transposeInverse₃ x * wl n, invFun := fun x => wl n * transposeInverse₃ x * wl n, left_inv := thK_th, right_inv := thK_th, map_mul' := thK_mul }
  have hθ : ∀ κ ∈ KO v n, θ κ ∈ KO v n := fun κ hκ => (hdlJ k v n κ).2.1 hκ
  have inv : ∀ (g : G k n) x, ∀ κ ∈ KO v n, φ (g * finitePlaceEmbedding v (x * κ)) = φ (g * finitePlaceEmbedding v x) := fun g x κ hκ => by
    rw [map_mul, ← mul_assoc, hK κ hκ]
  refine ⟨by rw [Multiset.card_map, hc], fun κ hκ g => by rw [key]; exact hK _ (hθ κ hκ) _, fun ϖ hϖ i hi g => ?_⟩
  have hZ : ∀ g, φ (g * finitePlaceEmbedding v (blockScalarDiagonal n ϖ)) = a.prod * φ g := fun g => by
    have := hT ϖ hϖ n le_rfl g
    unfold hecke at this
    rw [sum_one (KO v n) (fun x => φ (g * finitePlaceEmbedding v x)) (inv g) (blockScalarDiagonal n ϖ) (partialDiagonal_top_central ϖ)] at this
    rw [this, Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, ← hc, esymm_card]
  have hp : a.prod ≠ 0 := fun h0 => hne (funext fun g => by
    have := hZ (g * (finitePlaceEmbedding v (blockScalarDiagonal n ϖ))⁻¹)
    rw [inv_mul_cancel_right, h0, zero_mul] at this
    exact this)
  have h0a : (0 : ℂ) ∉ a := fun h => hp (Multiset.prod_eq_zero h)
  have hZi : ∀ g, φ (g * finitePlaceEmbedding v (blockScalarDiagonal n ϖ⁻¹)) = a.prod⁻¹ * φ g := fun g => by
    have := hZ (g * finitePlaceEmbedding v (blockScalarDiagonal n ϖ⁻¹))
    rw [mul_assoc, ← map_mul, ← partialDiagonal_mul₂, inv_mul_cancel, partialDiagonal_one₂, map_one, mul_one] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  have e1 : hecke v (blockScalarDiagonal i ϖ) (dl φ) g = ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n),
      (fun x => φ ((wl n * transposeInverse₃ g * wl n) * finitePlaceEmbedding v x)) (θ h.out) := finsum_mem_congr rfl fun h _ => key g h.out
  generalize hf : (fun x => φ ((wl n * transposeInverse₃ g * wl n) * finitePlaceEmbedding v x)) = f at e1
  have finite_invariance : ∀ x, ∀ κ ∈ KO v n, f (x * κ) = f x := fun x κ hκ => by rw [← hf]; exact inv _ x κ hκ
  have e0 : θ (blockScalarDiagonal i ϖ) = blockScalarDiagonal (n - i) ϖ * blockScalarDiagonal n ϖ⁻¹ := longWeyl_mul_transposeInv_partialDiagonal_mul_longWeyl i hi ϖ
  rw [e1, sum_auto (KO v n) f finite_invariance θ hθ hθ, e0, sum_central (KO v n) f finite_invariance (blockScalarDiagonal n ϖ⁻¹) (partialDiagonal_top_central ϖ⁻¹)]
  have e2 : ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal (n - i) ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n), f (blockScalarDiagonal n ϖ⁻¹ * h.out) =
      hecke v (blockScalarDiagonal (n - i) ϖ) φ ((wl n * transposeInverse₃ g * wl n) * finitePlaceEmbedding v (blockScalarDiagonal n ϖ⁻¹)) := finsum_mem_congr rfl fun h _ => by rw [← hf]; show φ _ = φ _; rw [map_mul]; simp only [mul_assoc]
  rw [e2, hT ϖ hϖ (n - i) (Nat.sub_le _ _), hZi, Nat.sub_sub_self hi, Nat.mul_comm (n - i) i]
  have e3 := esymm_map_inv_mul_prod a h0a i (by rw [hc]; exact hi)
  rw [hc] at e3
  rw [← e3]
  show _ = _ * _ * φ _
  field_simp

end GeneralLinearForms.Proofs₂.IwahoriDualSatake
