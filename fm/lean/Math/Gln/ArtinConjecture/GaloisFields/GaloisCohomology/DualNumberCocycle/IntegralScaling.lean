import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.DualNumberCocycleExtraction
variable {p : ℕ} [hp : Fact p.Prime] (E : Cf p)

lemma mem_Ol_iff_norm_le_one₅ (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  show Valued.v x ≤ 1 ↔ _
  rw [PadicAlgCl.valuation_def]
  exact Iff.rfl

lemma norm_O (o : OE E) : ‖(o : Ql p)‖ ≤ 1 := (mem_Ol_iff_norm_le_one₅ _).1 o.2.2

lemma norm_p : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  have := PadicAlgCl.valuation_coe p (p : Ql p)
  rw [PadicAlgCl.valuation_p] at this
  rw [← this]
  simp

lemma norm_p_lt : ‖(p : Ql p)‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

lemma norm_p_pos : 0 < ‖(p : Ql p)‖ := by
  rw [norm_p]
  have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  positivity

def integralLift₂ (x : E) : OE E := if h : (x : Ql p) ∈ Ol p then ⟨x, ⟨x.2, h⟩⟩ else 0

lemma coe_integralLift₂ (x : E) (h : ‖(x : Ql p)‖ ≤ 1) : ((integralLift₂ E x : OE E) : Ql p) = x := by
  rw [integralLift₂, dif_pos ((mem_Ol_iff_norm_le_one₅ _).2 h)]

lemma toE_integralLift (x : E) (h : ‖(x : Ql p)‖ ≤ 1) : toE E (integralLift₂ E x) = x := by
  apply Subtype.ext
  exact coe_integralLift₂ E x h

lemma coe_toE₂ (o : OE E) : ((toE E o : E) : Ql p) = o := rfl

lemma toE_injective₃ : Function.Injective (toE E) := fun a b h => by
  apply Subtype.ext
  have := congrArg (fun x : E => (x : Ql p)) h
  simpa [coe_toE₂] using this

lemma integralLift_mem_span_pow (x : E) (m : ℕ) (h : ‖(x : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ m) :
    integralLift₂ E x ∈ Ideal.span {(p : OE E) ^ m} := by
  have hpm : 0 < ‖(p : Ql p)‖ ^ m := pow_pos norm_p_pos m
  have h1 : ‖(x : Ql p)‖ ≤ 1 := h.trans (pow_le_one₀ norm_p_pos.le norm_p_lt.le)
  set w : E := x / (p : E) ^ m
  have hw : ((w : E) : Ql p) = (x : Ql p) / (p : Ql p) ^ m := by simp [w]
  have hw1 : ‖((w : E) : Ql p)‖ ≤ 1 := by
    rw [hw, norm_div, norm_pow, div_le_one hpm]
    exact h
  refine Ideal.mem_span_singleton'.2 ⟨integralLift₂ E w, ?_⟩
  apply Subtype.ext
  have hp0 : (p : Ql p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [Subring.coe_mul, coe_integralLift₂ E w hw1, coe_integralLift₂ E x h1, hw]
  simp [hp0]


section ad
variable {δ : Qb} (r₀ : Rep p (OE E))

lemma integralAdjoint_map_toE (g : G) (x : Matrix (Fin p) (Fin p) (OE E)) :
    (aO E δ r₀ g x).map (toE E) = (r₀ g).val.map (toE E) *
      (if g δ = δ then x.map (toE E) else -(x.map (toE E))ᵀ) * (r₀ g)⁻¹.val.map (toE E) := by
  refine Matrix.ext fun i j => ?_
  by_cases hd : g δ = δ
  · simp only [aO, adA, AddMonoidHom.mk'_apply, adM, hd, if_true, Matrix.map_apply, Matrix.mul_apply, map_sum,
      smul_eq_mul, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · simp only [aO, adA, AddMonoidHom.mk'_apply, adM, hd, if_false, Matrix.map_apply, Matrix.mul_apply, map_sum,
      smul_eq_mul, map_mul, Finset.sum_mul, Matrix.neg_apply, Matrix.transpose_apply, map_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

lemma aO_entry_mem_ideal (I : Ideal (OE E)) (g : G) (x : Matrix (Fin p) (Fin p) (OE E)) (hx : ∀ i j, x i j ∈ I) (i j : Fin p) :
    aO E δ r₀ g x i j ∈ I := by
  simp only [aO, adA, AddMonoidHom.mk'_apply, adM, smul_eq_mul]
  refine Ideal.sum_mem _ fun k _ => Ideal.sum_mem _ fun l _ => I.mul_mem_left _ ?_
  split_ifs
  · exact hx k l
  · exact I.neg_mem (hx l k)
end ad

section crys
def sc (c : E) : DualNumber E →ₐ[E] DualNumber E := TrivSqZeroExt.map (c • LinearMap.id)

lemma sc_fst (c : E) (x : DualNumber E) : (sc E c x).fst = x.fst := TrivSqZeroExt.fst_map _ _
lemma sc_snd (c : E) (x : DualNumber E) : (sc E c x).snd = c * x.snd := by
  rw [sc, TrivSqZeroExt.snd_map]; simp

def scE (c : E) (hc : c ≠ 0) : DualNumber E ≃ₐ[E] DualNumber E :=
  AlgEquiv.ofAlgHom (sc E c) (sc E c⁻¹)
    (AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [sc_fst]) (by simp [sc_snd, hc]))
    (AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [sc_fst]) (by simp [sc_snd, hc]))

lemma crystalline_map_algEquiv {n : ℕ} {A : Type} [CommRing A] [Algebra E A] {H : Subgroup (DworkFamily.St.Γ p)}
    {ρ : DworkFamily.St.Γ p → GL (Fin n) A} (φ : A ≃ₐ[E] A) (h : IsCrystallineOverFiniteAlgebra E A H ρ) :
    IsCrystallineOverFiniteAlgebra E A H (fun g => Matrix.GeneralLinearGroup.map (φ : A →+* A) (ρ g)) := by
  obtain ⟨m, b, σ, hσ, hb⟩ := h
  refine ⟨m, b.map φ.toLinearEquiv, σ, hσ, fun g hg i j a c => ?_⟩
  rw [hb g hg i j a c]
  congr 2
  simp [Algebra.leftMulMatrix_eq_repr_mul]

lemma crysAAt_map {n : ℕ} {A : Type} [CommRing A] [Algebra E A] {k : Fld} {P : Ideal Zb} {ρ : Rep n A}
    (φ : A ≃ₐ[E] A) (h : CrysAAt E A k P ρ) : CrysAAt E A k P (push (φ : A →+* A) ρ) :=
  fun j hj => crystalline_map_algEquiv E φ (h j hj)

lemma dn_ext {n : ℕ} {X Y : Matrix (Fin n) (Fin n) (DualNumber E)}
    (h1 : X.map TrivSqZeroExt.fst = Y.map TrivSqZeroExt.fst) (h2 : X.map TrivSqZeroExt.snd = Y.map TrivSqZeroExt.snd) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  exact TrivSqZeroExt.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
end crys
end ArtinGaloisProofs.DualNumberCocycleExtraction
