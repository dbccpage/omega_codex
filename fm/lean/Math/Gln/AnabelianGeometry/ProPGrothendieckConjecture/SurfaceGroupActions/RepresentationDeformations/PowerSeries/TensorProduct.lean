import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open Filter Matrix
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
section
variable {Γ : Type} [Monoid Γ]
def matrixRepTensor (ρ : Γ →* Matrix ι ι ℚ_[p]) (ρ' : Γ →* Matrix κ κ ℚ_[p]) : Γ →* Matrix (ι × κ) (ι × κ) ℚ_[p] where
  toFun e := ρ e ⊗ₖ ρ' e
  map_one' := by simp
  map_mul' a b := by simp [mul_kronecker_mul]
def matrixRepSum (ρ : Γ →* Matrix ι ι ℚ_[p]) (ρ' : Γ →* Matrix κ κ ℚ_[p]) : Γ →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ_[p] where
  toFun e := fromBlocks (ρ e) 0 0 (ρ' e)
  map_one' := by simp
  map_mul' a b := by simp [fromBlocks_multiply]
def characterMatrixRep (χ : Γ →* ℤ_[p]ˣ) : Γ →* Matrix Unit Unit ℚ_[p] where
  toFun e := of fun _ _ => ((χ e : ℤ_[p]) : ℚ_[p])
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_apply]
variable [TopologicalSpace Γ] {ρ : Γ →* Matrix ι ι ℚ_[p]} {ρ' : Γ →* Matrix κ κ ℚ_[p]}
lemma continuous_matrixRepTensor (h : Continuous ρ) (h' : Continuous ρ') : Continuous (matrixRepTensor ρ ρ') :=
  continuous_matrix fun i j => (h.matrix_elem i.1 j.1).mul (h'.matrix_elem i.2 j.2)
lemma continuous_matrixRepSum (h : Continuous ρ) (h' : Continuous ρ') : Continuous (matrixRepSum ρ ρ') :=
  h.matrix_fromBlocks continuous_const continuous_const h'
lemma continuous_characterMatrixRep {χ : Γ →* ℤ_[p]ˣ} (h : Continuous χ) : Continuous (characterMatrixRep χ) :=
  continuous_matrix fun _ _ => continuous_subtype_val.comp (show Continuous fun e => (χ e : ℤ_[p]) from Units.continuous_val.comp h)
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma bc_mul₂ {μ : Type} (A : Matrix κ ι ℚ_[p]) (B : Matrix ι μ ℚ_[p]) : bc (A * B) = bc A * bc B := Matrix.map_mul
omit [Fintype ι] in
lemma bc_one₂ : bc (1 : Matrix ι ι ℚ_[p]) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma bc_mulVec_apply (A : Matrix κ ι ℚ_[p]) (c : ι → ℂ_[p]) (k : κ) : (bc A *ᵥ c) k = ∑ i, A k i • c i := by
  simp [mulVec, dotProduct, Algebra.smul_def]
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma bc_mulVec_linearMap_comp (l : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p]) (A : Matrix κ ι ℚ_[p]) (c : ι → ℂ_[p]) : bc A *ᵥ (l ∘ c) = l ∘ (bc A *ᵥ c) := by
  ext k; simp [bc_mulVec_apply]
variable {χ : Γ → ℤ_[p]ˣ} {w : ℂ_[p]} {ν : Fam p Γ} (h : IsNaturalTensorDerivation χ w ν)
include h
lemma kronecker_tensorDerivation_matrixRepTensor (hρ : Continuous ρ) (hρ' : Continuous ρ') : ν _ (matrixRepTensor ρ ρ') = ν ι ρ ⊗ₖ 1 + 1 ⊗ₖ ν κ ρ' :=
  (h.2 ι κ ρ ρ' hρ hρ').2 _ fun _ => rfl
lemma tensorDerivation_intertwine (hρ : Continuous ρ) (hρ' : Continuous ρ') (A : Matrix κ ι ℚ_[p]) (hA : ∀ᶠ e in nhds 1, A * ρ e = ρ' e * A) : bc A * ν ι ρ = ν κ ρ' * bc A :=
  (h.2 ι κ ρ ρ' hρ hρ').1 A hA
lemma tensorDerivation_unit : ν Unit 1 = 0 := by
  have c1 : Continuous (1 : Γ →* Matrix Unit Unit ℚ_[p]) := continuous_const
  have := tensorDerivation_intertwine h (continuous_matrixRepTensor c1 c1) c1 (of fun _ _ => 1) (.of_forall fun e => by ext; simp [matrixRepTensor])
  rw [kronecker_tensorDerivation_matrixRepTensor h c1 c1] at this
  have := congrFun (congrFun this ()) ((), ())
  ext; simpa [mul_apply, Fintype.sum_prod_type] using this
lemma mul_tensorDerivation_eq_zero_of_invariant (hρ : Continuous ρ) {μ : Type} (A : Matrix μ ι ℚ_[p]) (hA : ∀ᶠ e in nhds 1, A * ρ e = A) : bc A * ν ι ρ = 0 := by
  ext m i
  have := tensorDerivation_intertwine h (ρ' := (1 : Γ →* Matrix Unit Unit ℚ_[p])) hρ continuous_const (of fun _ => A m)
    (hA.mono fun e he => by ext _ k; simpa [mul_apply] using congrFun (congrFun he m) k)
  rw [tensorDerivation_unit h] at this
  simpa [mul_apply] using congrFun (congrFun this ()) i
lemma tensorDerivation_eq_zero_of_eventually_one (hρ : Continuous ρ) (h1 : ∀ᶠ e in nhds 1, ρ e = 1) : ν ι ρ = 0 := by
  simpa [bc_one₂] using mul_tensorDerivation_eq_zero_of_invariant h hρ (1 : Matrix ι ι _) (h1.mono fun e he => by simp [he])
lemma tensorDerivation_matrixRepSum (hρ : Continuous ρ) (hρ' : Continuous ρ') : ν _ (matrixRepSum ρ ρ') = fromBlocks (ν ι ρ) 0 0 (ν κ ρ') := by
  have a := tensorDerivation_intertwine h (continuous_matrixRepSum hρ hρ') hρ (fromCols 1 0) (.of_forall fun e => by simp [matrixRepSum, fromCols_mul_fromBlocks, mul_fromCols])
  have b := tensorDerivation_intertwine h (continuous_matrixRepSum hρ hρ') hρ' (fromCols 0 1) (.of_forall fun e => by simp [matrixRepSum, fromCols_mul_fromBlocks, mul_fromCols])
  ext (i | i) (j | j)
  · simpa [mul_apply, one_apply, apply_ite] using congrFun (congrFun a i) (.inl j)
  · simpa [mul_apply, one_apply, apply_ite] using congrFun (congrFun a i) (.inr j)
  · simpa [mul_apply, one_apply, apply_ite] using congrFun (congrFun b i) (.inl j)
  · simpa [mul_apply, one_apply, apply_ite] using congrFun (congrFun b i) (.inr j)
lemma tensorDerivation_dual {r : Γ →* Matrix ι ι ℚ_[p]} (hρ : Continuous ρ) (hr : Continuous r) (hd : ∀ᶠ e in nhds 1, (r e)ᵀ * ρ e = 1) : ν ι r = -(ν ι ρ)ᵀ := by
  have := mul_tensorDerivation_eq_zero_of_invariant h (continuous_matrixRepTensor hr hρ) (of fun (_ : Unit) x => (1 : Matrix ι ι ℚ_[p]) x.1 x.2) (hd.mono fun e he => by
    ext _ ⟨i, j⟩
    simpa [mul_apply, one_apply, matrixRepTensor, Fintype.sum_prod_type] using congrFun (congrFun he i) j)
  rw [kronecker_tensorDerivation_matrixRepTensor h hr hρ] at this
  ext i j
  have := congrFun (congrFun this ()) (j, i)
  simp [mul_apply, one_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p]), Fintype.sum_prod_type, Finset.sum_add_distrib] at this
  simpa using eq_neg_of_add_eq_zero_left this
lemma tensorDerivation_mulVec_mem (hρ : Continuous ρ) (S : AddSubmonoid (ι → ℂ_[p])) (hl : ∀ l : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p], ∀ c ∈ S, l ∘ c ∈ S)
    (hs : ∀ e, ∀ c ∈ S, bc (ρ e) *ᵥ c ∈ S) : ∀ c ∈ S, ν ι ρ *ᵥ c ∈ S := by
  let W : Submodule ℚ_[p] (ι → ℚ_[p]) :=
    { carrier := {v | algebraMap _ ℂ_[p] ∘ v ∈ S}
      add_mem' := fun {a b} ha hb => by show _ ∈ S; convert S.add_mem ha hb; ext; simp
      zero_mem' := by show _ ∈ S; convert S.zero_mem; ext; simp
      smul_mem' := fun r v hv => by show _ ∈ S; convert hl (r • LinearMap.id) _ hv; ext; simp [Algebra.smul_def] }
  obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  set P := LinearMap.toMatrix' (W.subtype ∘ₗ g)
  have P1 v : P *ᵥ v ∈ W := by simp [P]
  have P2 v (hv : v ∈ W) : P *ᵥ v = v := by simpa [P] using congr(($hg ⟨v, hv⟩).1)
  have P3 e : P * (ρ e * P) = ρ e * P := by
    refine toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [toLin'_apply, ← mulVec_mulVec]
    refine P2 _ ?_
    show _ ∈ S
    convert hs e _ (P1 v)
    generalize P *ᵥ v = u
    ext; simp [mulVec, dotProduct]
  have P4 : P * P = P := by simpa using P3 1
  let r : Γ →* Matrix ι ι ℚ_[p] :=
    { toFun e := ρ e * P + (1 - P)
      map_one' := by simp
      map_mul' a b := by simp [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, P3, P4] }
  have hn := tensorDerivation_intertwine h (ρ := r) (by simp only [r, MonoidHom.coe_mk, OneHom.coe_mk]; fun_prop) hρ P (.of_forall fun e => by simp [r, mul_add, mul_sub, P3, P4])
  intro c hc
  have : bc P *ᵥ c = c := by
    ext i
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ_[p]]
    intro l
    have := congrFun (P2 (l ∘ c) (hl (Algebra.linearMap _ _ ∘ₗ l) c hc)) i
    rw [bc_mulVec_apply]
    simpa [sub_eq_zero, mulVec, dotProduct] using this
  rw [← this, mulVec_mulVec, ← hn, ← mulVec_mulVec]
  generalize ν ι r *ᵥ c = x
  have : bc P *ᵥ x = ∑ j, LinearMap.mulRight ℚ_[p] (x j) ∘ (algebraMap _ ℂ_[p] ∘ (P *ᵥ Pi.single j 1)) := by
    ext; simp [mulVec, dotProduct]
  rw [this]
  exact S.sum_mem fun j _ => hl _ _ (P1 _)
end
section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {ρ : Γ →* Matrix ι ι ℚ_[p]} {ρ' : Γ →* Matrix κ κ ℚ_[p]} {w : ℂ_[p]} {ν : Fam p Γ}
omit [IsTopologicalGroup Γ] in
lemma continuous_characterMatrixRep_inv {χ : Γ →* ℤ_[p]ˣ} (h : Continuous χ) : Continuous (characterMatrixRep χ⁻¹) := continuous_characterMatrixRep (show Continuous fun e => (χ e)⁻¹ from h.inv)
omit [IsTopologicalGroup Γ] in
lemma tensorDerivation_characterMatrixRep {χ : Γ →* ℤ_[p]ˣ} (h : IsNaturalTensorDerivation χ w ν) (hc : Continuous χ) : ν _ (characterMatrixRep χ) () () = w ∧ ν _ (characterMatrixRep χ⁻¹) () () = -w := by
  have a := h.1 (characterMatrixRep χ) fun _ => rfl
  refine ⟨a, ?_⟩
  rw [tensorDerivation_dual h (continuous_characterMatrixRep hc) (continuous_characterMatrixRep_inv hc) (.of_forall fun e => ?_), ← a]; · rfl
  ext; simp [characterMatrixRep, mul_apply, ← PadicInt.coe_mul]
variable [CompactSpace Γ] {χ : Γ → ℤ_[p]ˣ} (h : IsNaturalTensorDerivation χ w ν)
include h
lemma tensorDerivation_mulVec_mem_of_eventually (hρ : Continuous ρ) (S : AddSubmonoid (ι → ℂ_[p])) (hl : ∀ l : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p], ∀ c ∈ S, l ∘ c ∈ S)
    (hs : ∀ᶠ e in nhds 1, ∀ c ∈ S, bc (ρ e) *ᵥ c ∈ S) : ∀ c ∈ S, ν ι ρ *ᵥ c ∈ S := by
  classical
  let U : Subgroup Γ :=
    { carrier := {e | (∀ c ∈ S, bc (ρ e) *ᵥ c ∈ S) ∧ ∀ c ∈ S, bc (ρ e⁻¹) *ᵥ c ∈ S}
      mul_mem' := fun ha hb => by
        simp only [Set.mem_ofPred, _root_.mul_inv_rev, map_mul, bc_mul₂, ← mulVec_mulVec]
        exact ⟨fun c hc => ha.1 _ (hb.1 c hc), fun c hc => hb.2 _ (ha.2 c hc)⟩
      one_mem' := by simp
      inv_mem' := fun ha => ⟨ha.2, by simpa using ha.1⟩ }
  have hU : IsOpen (U : Set Γ) := U.isOpen_of_mem_nhds (hs.and ((continuous_inv.tendsto' 1 1 inv_one).eventually hs))
  have := U.quotient_finite_of_isOpen hU
  have := QuotientGroup.discreteTopology hU
  let _ := Fintype.ofFinite (Γ ⧸ U)
  let π : Γ →* Matrix (Γ ⧸ U) (Γ ⧸ U) ℚ_[p] :=
    { toFun e := of fun j k => if e⁻¹ • j = k then 1 else 0
      map_one' := by ext; simp [one_apply]
      map_mul' a b := by ext; simp only [mul_apply, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq]; simp [mul_smul] }
  have ha (j : Γ ⧸ U) : Continuous fun e : Γ => e⁻¹ • j := by fun_prop
  have hπ : Continuous π := continuous_matrix fun j k => (continuous_of_discreteTopology (f := fun i => if i = k then (1 : ℚ_[p]) else 0)).comp (ha j)
  have h0 : ν _ π = 0 := tensorDerivation_eq_zero_of_eventually_one h hπ <| (eventually_all.2 fun j => ((ha j).tendsto' 1 j (by simp)).eventually ((isOpen_discrete {j}).mem_nhds rfl)).mono fun e he => by
    ext j k
    simp [π, show e⁻¹ • j = j from he j, one_apply]
  let S' : AddSubmonoid ((Γ ⧸ U) × ι → ℂ_[p]) :=
    { carrier := {c | ∀ g : Γ, bc (ρ g⁻¹) *ᵥ (fun i => c (g, i)) ∈ S}
      add_mem' := fun ha hb g => by convert S.add_mem (ha g) (hb g); exact mulVec_add _ _ _
      zero_mem' := fun g => by convert S.zero_mem; exact mulVec_zero _ }
  intro c hc
  have := tensorDerivation_mulVec_mem h (continuous_matrixRepTensor hπ hρ) S' (fun l c hc g => by convert hl l _ (hc g); exact bc_mulVec_linearMap_comp l _ _) (fun e c hc g => by
    have := hc (e⁻¹ * g)
    rw [_root_.mul_inv_rev, inv_inv, map_mul, bc_mul₂, ← mulVec_mulVec] at this
    convert this using 2
    ext i
    simp [bc_mulVec_apply, matrixRepTensor, π, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((e⁻¹ * g : Γ) : Γ ⧸ U) (fun b _ hb => by simp [hb.symm]) (by simp)]
    simp) (fun x => if x.1 = (1 : Γ) then c x.2 else 0) (fun g => by
      by_cases hg : (g : Γ ⧸ U) = (1 : Γ)
      · simpa [hg] using (QuotientGroup.eq.1 hg).1 c hc
      · convert S.zero_mem; simp only [hg, if_false]; exact mulVec_zero _) 1
  rw [kronecker_tensorDerivation_matrixRepTensor h hπ hρ, h0, inv_one, map_one, bc_one₂, one_mulVec] at this
  convert this using 1
  ext i
  simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
lemma tensorDerivation_mulVec_pair_mem (hρ : Continuous ρ) (hρ' : Continuous ρ') (S : AddSubmonoid ((ι → ℂ_[p]) × (κ → ℂ_[p]))) (hl : ∀ (l : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p]) c d, (c, d) ∈ S → (l ∘ c, l ∘ d) ∈ S)
    (hs : ∀ᶠ e in nhds 1, ∀ c d, (c, d) ∈ S → (bc (ρ e) *ᵥ c, bc (ρ' e) *ᵥ d) ∈ S) : ∀ c d, (c, d) ∈ S → (ν ι ρ *ᵥ c, ν κ ρ' *ᵥ d) ∈ S := fun c d hc => by
  have := tensorDerivation_mulVec_mem_of_eventually h (continuous_matrixRepSum hρ hρ') ⟨⟨{x | (x ∘ .inl, x ∘ .inr) ∈ S}, fun ha hb => S.add_mem ha hb⟩, S.zero_mem⟩ (fun l c hc => hl l _ _ hc)
    (hs.mono fun e he c hc => by
      show _ ∈ S
      convert he _ _ hc <;> ext <;> simp [bc_mulVec_apply, matrixRepSum]) (Sum.elim c d) hc
  rw [tensorDerivation_matrixRepSum h hρ hρ'] at this
  change _ ∈ S at this
  simpa [fromBlocks_mulVec] using this
end
section
variable {X : Fr p} {ρ : X.E →* Matrix ι ι ℚ_[p]} {ρ' : X.E →* Matrix κ κ ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {φ' : κ → X.Q → ℚ_[p]}
def ntL (φ : ι → X.Q → ℚ_[p]) : (ι → ℂ_[p]) →ₗ[ℂ_[p]] X.F where
  toFun := cb φ
  map_add' a b := by ext; simp [cb, Finset.sum_add_distrib]
  map_smul' a b := by ext; simp [cb, Finset.mul_sum]
omit [DecidableEq ι] in
lemma combination_linearMap_comp (l : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p]) (c : ι → ℂ_[p]) (q : X.Q) : cb φ (l ∘ c) q = l (cb φ c q) := by simp [cb]
lemma combination_mulVec_of_transformsBy (h : TransformsBy ρ φ) (e : X.E) (c : ι → ℂ_[p]) (q : X.Q) : cb φ (bc (ρ e) *ᵥ c) q = cb φ c (X.κ e⁻¹ q) := by
  simp only [cb, bc_mulVec_apply, (h.2 _).2, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm]
  exact Finset.sum_comm
lemma continuous_combination_of_transformsBy (h : TransformsBy ρ φ) (c : ι → ℂ_[p]) : Continuous (cb φ c) := continuous_finsetSum _ fun i _ => (h.2 i).1.smul continuous_const
lemma transformsBy_matrixRepSum (h : TransformsBy ρ φ) (h' : TransformsBy ρ' φ') : TransformsBy (matrixRepSum ρ ρ') (Sum.elim φ φ') := ⟨continuous_matrixRepSum h.1 h'.1, by
  rintro (i | i)
  · exact ⟨(h.2 i).1, fun e q => by simpa [matrixRepSum] using (h.2 i).2 e q⟩
  · exact ⟨(h'.2 i).1, fun e q => by simpa [matrixRepSum] using (h'.2 i).2 e q⟩⟩
lemma transformsBy_matrixRepTensor (h : TransformsBy ρ φ) (h' : TransformsBy ρ' φ') : TransformsBy (matrixRepTensor ρ ρ') fun t q => φ t.1 q * φ' t.2 q := ⟨continuous_matrixRepTensor h.1 h'.1, fun t => ⟨(h.2 _).1.mul (h'.2 _).1, fun e q => by
  simp only [(h.2 _).2, (h'.2 _).2, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [matrixRepTensor, mul_mul_mul_comm]⟩⟩
lemma eventually_rel_action_inv {R : X.Q → X.Q → Prop} (hR : ∀ q, ∀ᶠ x in nhds (q, q), R x.1 x.2) : ∀ᶠ e in nhds (1 : X.E), ∀ q, R q (X.κ e⁻¹ q) := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : X.E)) (P := fun e q => R q (X.κ e⁻¹ q)) fun q _ =>
    ((continuous_snd.prodMk (X.con.2.2.comp (continuous_inv.prodMap continuous_id))).tendsto' (1, q) (q, q) (by simp)).eventually (hR q)
  exact this.mono fun e he q => he q trivial
end
end ProPGrothendieck.SurfaceGroupOuterActions
