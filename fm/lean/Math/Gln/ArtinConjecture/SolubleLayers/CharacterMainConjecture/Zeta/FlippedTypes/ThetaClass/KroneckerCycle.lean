import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Boxes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.ThetaConvergence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Integral
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.IntegralCycle
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  {p : ℕ} [Fact p.Prime] (β : Module.Basis n k F) (X : CMTypeData k p) {d : ℕ} (Φ : Fin d → F →+* ℂ)
open Classical ComplexEmbedding

def EmbeddingMatrix₃ (y : n → F) : Matrix (Fin d) (n × X.Φ) ℂ := .of fun s a => if res k (Φ s) = a.2 then Φ s (y a.1) else 0

def pt (x : F) : n × X.Φ → ℂ := Z.K.emb X.Φ (β.equivFun x)

theorem pt_inj : Function.Injective (pt β X) := X.emb_injective.comp β.equivFun.injective

def rho : (𝓞 F)ˣ →* GL n k := Units.map ((Algebra.leftMulMatrix β).toRingHom.comp (algebraMap (𝓞 F) F)).toMonoidHom

theorem dual_mul (x : F) : Algebra.leftMulMatrix β.traceDual x = (Algebra.leftMulMatrix β x)ᵀ := by
  ext i j
  simpa [Algebra.leftMulMatrix_eq_repr_mul, mul_right_comm] using (β.traceDual.traceDual_repr_apply (x * β i) j).symm

theorem gl_eq (γ) : (X.gl (rho β γ)).val = blockDiagonal fun σ : X.Φ => (Algebra.leftMulMatrix β γ).map σ.1 := rfl

theorem gl_pt (γ x) : (X.gl (rho β γ)).val *ᵥ pt β X x = pt β X (γ * x) := by
  funext a
  simp [gl_eq, pt, Z.K.emb, ← Algebra.leftMulMatrix_mulVec_repr, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem Pm_smul_mulVec (c : F) (y : n → F) (l s) : (EmbeddingMatrix₃ X Φ (c • y) *ᵥ l) s = Φ s c * (EmbeddingMatrix₃ X Φ y *ᵥ l) s := by
  simp [EmbeddingMatrix₃, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem embeddingMatrix_mul_blockDiagonal (c : F) : EmbeddingMatrix₃ X Φ β * (blockDiagonal fun σ : X.Φ => (Algebra.leftMulMatrix β c).map σ.1) = EmbeddingMatrix₃ X Φ (c • ⇑β) := by
  ext s a
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, EmbeddingMatrix₃, of_apply]
  split_ifs with h
  · simp only [← h, map_apply, Algebra.leftMulMatrix_eq_repr_mul]; exact sum_repr ..
  · simp

theorem Pm_mulVec_gl_rho (γ l s) : (EmbeddingMatrix₃ X Φ β *ᵥ ((X.gl (rho β γ)).val *ᵥ l)) s = Φ s γ * (EmbeddingMatrix₃ X Φ β *ᵥ l) s := by rw [mulVec_mulVec, gl_eq, embeddingMatrix_mul_blockDiagonal, Pm_smul_mulVec]

theorem Pm_traceDual_vecMul_gl_rho (γ u s) : (EmbeddingMatrix₃ X Φ β.traceDual *ᵥ (u ᵥ* (X.gl (rho β γ)).val)) s = Φ s γ * (EmbeddingMatrix₃ X Φ β.traceDual *ᵥ u) s := by
  rw [← Pm_mulVec_gl_rho, ← mulVec_transpose, gl_eq, gl_eq, dual_mul, blockDiagonal_transpose]; rfl

theorem det_smul (o : Fin d ≃ n × X.Φ) (c : F) (y) : ((EmbeddingMatrix₃ X Φ (c • y)).submatrix id o).det = (∏ s, Φ s c) * ((EmbeddingMatrix₃ X Φ y).submatrix id o).det := by
  rw [← det_mul_column]; congr 1; ext; simp [EmbeddingMatrix₃]

def frF (e : (F →+* ℂ) → ℕ) : (F → ℂ) →ₗ[ℂ] Z.K.Frac (n × X.Φ) where
  toFun g l u := Function.ExtendByZero.linearMap ℂ (pt β X) g l *
    ∏ s, (EmbeddingMatrix₃ X Φ β.traceDual *ᵥ u) s ^ e (Φ s) * star ((EmbeddingMatrix₃ X Φ β *ᵥ l) s) ^ e (conjugate (Φ s))
  map_add' _ _ := by funext _ _; simp only [map_add, Pi.add_apply, add_mul]
  map_smul' _ _ := by funext _ _; simp only [map_smul, Pi.smul_apply, smul_mul_assoc, RingHom.id_apply]

theorem fractionFunction_pt (e g x u) : frF β X Φ e g (pt β X x) u =
    g x * ∏ s, (EmbeddingMatrix₃ X Φ β.traceDual *ᵥ u) s ^ e (Φ s) * star ((EmbeddingMatrix₃ X Φ β *ᵥ pt β X x) s) ^ e (conjugate (Φ s)) :=
  congrArg (· * _) ((pt_inj β X).extend_apply g 0 x)

theorem fractionFunction_eq_zero_of_notMem_range (e g) {l} (h : l ∉ Set.range (pt β X)) (u) : frF β X Φ e g l u = 0 := mul_eq_zero_of_left (Function.extend_apply' (f := pt β X) g 0 l h) _

def var (l u : n × X.Φ → ℂ) (i : n) (σ : k →+* ℂ) : ℂ := if h : σ ∈ X.Φ then u (i, ⟨σ, h⟩) else star (l (i, ⟨_, (X.type σ).2 h⟩))

theorem frac_pt (φ e x u) : X.frac φ e (pt β X x) u = φ (scaledAdelicCoordinates β X.b⁻¹ x) * mono e (var X (pt β X x) u) :=
  congrArg₂ (· * ·) (X.emb_injective.extend_apply (φ ∘ X.co) 0 (β.equivFun x)) (by simp [mono_split X, var, conj_not, conj_conj])

theorem frac_off (φ e) {l} (h : l ∉ Set.range (pt β X)) (u) : X.frac φ e l u = 0 :=
  mul_eq_zero_of_left (Function.extend_apply' (f := Z.K.emb X.Φ) (φ ∘ X.co) 0 l fun q => h (β.equivFun.surjective.exists.1 q)) _

def unitMetricWeights (u : (𝓞 F)ˣ) (s : Fin d) : ℝ := (‖Φ s u‖ ^ 2)⁻¹

theorem unitMetricWeights_pos (u s) : 0 < unitMetricWeights Φ u s := inv_pos.2 (pow_pos (by simp) _)

def scaledEmbeddingMetric (γ : F) (u : (𝓞 F)ˣ) := metric (EmbeddingMatrix₃ X Φ (γ⁻¹ • ⇑β)) (unitMetricWeights Φ u)

variable {X Φ} (mem : ∀ s, res k (Φ s) ∈ X.Φ) (bij : Function.Bijective (Sum.elim Φ fun s => conjugate (Φ s))) (o : Fin d ≃ n × X.Φ) {γ : F}
include mem

theorem embeddingMatrix_mulVec_apply₂ (y : n → F) (l s) : (EmbeddingMatrix₃ X Φ y *ᵥ l) s = ∑ i, Φ s (y i) * l (i, ⟨_, mem s⟩) :=
  (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_eq_single ⟨_, mem s⟩ fun σ h => mul_eq_zero_of_left (if_neg fun e => h (Subtype.ext e.symm)) _).trans (by simp [EmbeddingMatrix₃]))

theorem Pm_mulVec_pt (x s) : (EmbeddingMatrix₃ X Φ β *ᵥ pt β X x) s = Φ s x := (embeddingMatrix_mulVec_apply₂ mem ..).trans (sum_repr β _ x)

theorem Pm_inv_smul_mulVec_pt (h : γ ≠ 0) (x) : EmbeddingMatrix₃ X Φ (γ⁻¹ • ⇑β) *ᵥ pt β X (γ * x) = (Φ · x) :=
  funext fun s => by rw [Pm_smul_mulVec, Pm_mulVec_pt β mem, ← map_mul, inv_mul_cancel_left₀ h]

theorem gauss_metric_eq_det_mul_integ (h : γ ≠ 0) (v : Fin d → _) {α : Z.K.Frac (n × X.Φ)} (s : ∀ {l}, l ∉ Set.range (pt β X) → ∀ u, α l u = 0) :
    gauss (fun a => scaledEmbeddingMetric β X Φ γ (v (o.symm a))) α = ((EmbeddingMatrix₃ X Φ (γ⁻¹ • ⇑β)).submatrix id o).det * (Matrix.of (unitMetricWeights Φ ∘ v)).det *
      integ (fun x s => Φ s x) (.of (unitMetricWeights Φ ∘ v)) fun x u => α (pt β X (γ * x)) (u ᵥ* EmbeddingMatrix₃ X Φ (γ⁻¹ • ⇑β)) :=
  (gauss_eq o _ (.of (unitMetricWeights Φ ∘ v)) ((pt_inj β X).comp (mul_right_injective₀ h)) fun l q => s (by rwa [(mul_left_surjective₀ h).range_comp] at q)).trans
    (by simp only [Function.comp_apply, Pm_inv_smul_mulVec_pt β mem h])

include bij

theorem gram (y y' : n → F) : (EmbeddingMatrix₃ X Φ y)ᵀ * EmbeddingMatrix₃ X Φ y' = blockDiagonal fun σ : X.Φ => σ.1.mapMatrix (.of fun i j => Algebra.trace k F (y i * y' j)) := by
  ext ⟨i, σ⟩ ⟨j, τ⟩
  simp only [Matrix.mul_apply, transpose_apply, EmbeddingMatrix₃, of_apply, ite_zero_mul_ite_zero, blockDiagonal_apply, ← map_mul]
  split_ifs with h; swap
  · exact Finset.sum_eq_zero fun s _ => if_neg fun e => h (Subtype.ext (e.1.symm.trans e.2))
  subst h
  let _ := σ.1.toAlgebra
  refine .trans ?_ (trace_eq_sum_embeddings (K := k) ℂ (x := y i * y' j)).symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s h => ⟨Φ s, RingHom.congr_fun (Finset.mem_filter.1 h).2.1⟩) (by simp)
    (fun s _ t _ e => Sum.inl_injective (bij.1 (congrArg AlgHom.toRingHom e))) (fun τ _ => ?_) fun _ _ => rfl
  have r : res k τ.toRingHom = σ := τ.comp_algebraMap
  obtain ⟨s | s, e⟩ := bij.2 τ.toRingHom <;> rw [← e] at r
  · exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, r, r⟩, AlgHom.coe_ringHom_injective e⟩
  · exact (conj_not X ⟨_, mem s⟩ ((congrArg (· ∈ X.Φ) r).mpr σ.2)).elim

theorem Pm_transpose_mul_Pm_eq_one (h : γ ≠ 0) : (EmbeddingMatrix₃ X Φ (γ • ⇑β.traceDual))ᵀ * EmbeddingMatrix₃ X Φ (γ⁻¹ • ⇑β) = 1 := by
  rw [gram mem bij, ← blockDiagonal_one]; congr 1; ext σ i j
  simp [mul_mul_mul_comm γ _ γ⁻¹, h, Matrix.one_apply, eq_comm]

theorem det_sq : ((EmbeddingMatrix₃ X Φ β).submatrix id o).det ^ 2 = ∏ σ ∈ X.Φ, σ (Algebra.discr k β) := by
  nth_rw 1 [sq, ← det_transpose, ← det_mul, transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, det_submatrix_equiv_self,
    gram mem bij, det_blockDiagonal, ← X.Φ.prod_coe_sort]
  simp only [← RingHom.map_det]; rfl

theorem isMetric (h : γ ≠ 0) : IsMetric (X.gl.comp (rho β)) (scaledEmbeddingMetric β X Φ γ) := by
  refine ⟨fun u => ?_, fun a u z w => ?_⟩
  · open ComplexOrder in
    exact (PosDef.diagonal fun s => Complex.zero_lt_real.2 (unitMetricWeights_pos Φ u s)).mul_mul_conjTranspose_same fun a b e => by
      simpa only [vecMul_transpose, mulVec_mulVec, Pm_transpose_mul_Pm_eq_one β mem bij h, one_mulVec] using congrArg ((EmbeddingMatrix₃ X Φ (γ • ⇑β.traceDual))ᵀ *ᵥ ·) e
  simp only [scaledEmbeddingMetric, herm_metric, Pm_smul_mulVec, MonoidHom.comp_apply, Pm_mulVec_gl_rho, unitMetricWeights, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.mul_conj']
  refine Finset.sum_congr rfl fun s _ => ?_
  have : Φ s a ≠ 0 := by simp
  have : starRingEnd ℂ (Φ s a) ≠ 0 := by simp
  simp only [smul_eq_mul, NumberField.Units.coe_mul, map_mul, Complex.star_def]; field_simp

include o in
theorem push_fractionFunction (e a) (g : F → ℂ) : Z.K.push (X.gl (rho β a)) (frF β X Φ e fun x => invMon Φ (e ∘ Φ) (fun s => e (conjugate (Φ s))) a * g (a * x)) = frF β X Φ e g := by
  have det : (X.gl (rho β a)).val.det = ∏ s, Φ s a := mul_left_cancel₀ (a := ((EmbeddingMatrix₃ X Φ β).submatrix id o).det)
    (ne_zero_pow two_ne_zero (by simp [det_sq β mem bij, Finset.prod_eq_zero_iff, Algebra.discr_not_zero_of_basis])) <| by
      rw [← det_submatrix_equiv_self o, ← det_mul, submatrix_mul_equiv, gl_eq, embeddingMatrix_mul_blockDiagonal, det_smul, mul_comm]
  funext l u
  simp only [Z.K.push, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : l ∈ Set.range (pt β X); swap
  · rw [fractionFunction_eq_zero_of_notMem_range _ _ _ _ _ h, fractionFunction_eq_zero_of_notMem_range, mul_zero]
    exact fun ⟨x, q⟩ => h ⟨a * x, by rw [← gl_pt, q, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  obtain ⟨x, rfl⟩ := h
  have a0 : (a : F) ≠ 0 := by simp
  rw [← map_inv, ← map_inv, gl_pt, fractionFunction_pt, fractionFunction_pt, map_units_inv, mul_inv_cancel_left₀ a0, det, mul_comm _ (g x), mul_assoc, mul_left_comm, invMon,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun s _ => ?_)
  have : Φ s a ≠ 0 := by simp
  have : star (Φ s a) ≠ 0 := by simp
  simp only [Pm_traceDual_vecMul_gl_rho, Pm_mulVec_pt β mem, map_mul, map_inv₀, star_mul', star_inv₀, mul_pow, inv_pow, pow_succ, Function.comp_apply]; field_simp

variable (Φ) in
def kr (γ : F) (B : List (𝓞 F)ˣ → Z.K.Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p]) (v : Fin d → (𝓞 F)ˣ) (α : Z.K.Frac (n × X.Φ)) : ℂ_[p] :=
  X.ι (gauss (fun a => scaledEmbeddingMetric β X Φ γ (v (o.symm a))) α) + cob (fun s => B s α) (.ofFn v)

omit mem in
theorem exists_succ : ∃ r, d = r + 1 := by
  obtain ⟨s | s, -⟩ := bij.2 (Classical.arbitrary _) <;> exact Nat.exists_eq_add_one.2 s.pos

theorem kronecker_sum_frac (h : γ ≠ 0) (B v) {A A' : Type} [Fintype A] [Fintype A'] {a : A → ℂ} {a' : A' → ℂ} {x : A → n → Af k} {ex : A' → _} {m : ℕ} {P e c} {g : F → ℂ}
    (m0 : m ≠ 0) (z : ∀ q, 0 ∉ box P (x q) (m : k) ∧ 0 ∉ box Pᶜ (x q) (m : k))
    (hg : ∀ l, ∑ q, a q * schwartz P (x q) m (scaledAdelicCoordinates β X.b⁻¹ l) = c * g l) (he : ∀ Y, ∑ q, a' q * mono (ex q) Y = poly β X (.id ℂ) e Y) :
    ∑ q, ∑ q', X.ι (a q * a' q') * kr β Φ o γ B v (X.frac (schwartz P (x q) m) (ex q')) = X.ι c * kr β Φ o γ B v (frF β X Φ e g) := by
  obtain ⟨d, rfl⟩ := exists_succ bij
  have adm (q) := adm_schwartz β X.b⁻¹ bij h m0 (z q).1 (z q).2
  obtain ⟨φ, hφ⟩ : ∃ φ : A → _, ∀ q, schwartz P (x q) m = φ q := ⟨_, fun _ => rfl⟩
  simp only [hφ] at adm hg ⊢
  have sum : ∑ q : A × A', (a q.1 * a' q.2) • X.frac (φ q.1) (ex q.2) = c • frF β X Φ e g := by
    funext l u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases r : l ∈ Set.range (pt β X); swap; simp [frac_off β X _ _ r, fractionFunction_eq_zero_of_notMem_range β X _ _ _ r]
    obtain ⟨y, rfl⟩ := r
    simp only [frac_pt, fractionFunction_pt, Fintype.sum_prod_type, mul_mul_mul_comm (a _) (a' _), ← Finset.sum_mul_sum, hg, he]
    rw [mul_assoc, poly, ← bij.prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    have cj (s) : res k (conjugate (Φ s)) = conjugate (res k (Φ s)) := rfl
    simp [cj, X.type, mem, var, embeddingMatrix_mulVec_apply₂ mem, conj_conj]
  rw [← Fintype.sum_prod_type']
  simp only [kr, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ _ ?_ ?_; swap
  · have t (α) : cob (fun s => B s α) (.ofFn v) = cob B (.ofFn v) α :=
      (map_cob (AddMonoidHom.mk' (fun f : Z.K.Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p] => f α) fun _ _ => rfl) B _).symm
    simpa only [t, map_sum, LinearMap.map_smulₛₗ, smul_eq_mul] using LinearMap.congr_arg (f := cob B (.ofFn v)) sum
  simp only [← map_mul X.ι, ← map_sum X.ι, gauss_metric_eq_det_mul_integ β mem o h v (frac_off β X _ _), gauss_metric_eq_det_mul_integ β mem o h v (fractionFunction_eq_zero_of_notMem_range β X Φ _ _)]
  generalize ((EmbeddingMatrix₃ X Φ (γ⁻¹ • ⇑β)).submatrix id o).det * (Matrix.of (unitMetricWeights Φ ∘ v)).det = D
  simp only [mul_left_comm _ D, ← Finset.mul_sum]
  rw [← (integ_sum_smul _ _ fun q => ?_).2, ← integ_smul _ _ _ c]
  · refine congrArg (fun α => X.ι (D * integ _ _ α)) (funext₂ fun y u => ?_)
    simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun₂ sum _ _
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have back (y) : pt β X (γ * y) = (EmbeddingMatrix₃ X Φ (γ • ⇑β.traceDual))ᵀ *ᵥ (Φ · y) := by rw [← Pm_inv_smul_mulVec_pt β mem h, mulVec_mulVec, Pm_transpose_mul_Pm_eq_one β mem bij h, one_mulVec]
  simp only [frac_pt]; simp only [back]
  generalize EmbeddingMatrix₃ X Φ (γ • ⇑β.traceDual) = Q, EmbeddingMatrix₃ X Φ (γ⁻¹ • ⇑β) = R
  refine (congrArg (Ok _ _) (funext₂ fun y u => congrArg _ ?_)).mp (ok_mul_mvPolynomial_eval (adm q.1) (V := .of (unitMetricWeights Φ ∘ v)) (fun _ => unitMetricWeights_pos Φ _) (mono (ex q.2) fun i σ =>
    if h : σ ∈ X.Φ then ∑ s, .X (.inl s) * .C (R s (i, ⟨σ, h⟩)) else ∑ s, .C (star (Q s (i, ⟨_, (X.type σ).2 h⟩))) * .X (.inr s)))
  simp [mono, var, apply_dite (MvPolynomial.eval _), mulVec, vecMul, dotProduct]

theorem kronecker_cycle_eq {Cn : Set (Pl F)} (fin : Cn.Finite) (ne : Cn.Nonempty) {w : Pl F} (hw : w ∉ Cn) :
    ∃ (A M : ℕ) (s : Fin A → Fin d → (𝓞 F)ˣ) (c : Fin A → F → ℤ), 0 < M ∧ (∀ a x x', Zeta.Near {w} M x x' → c a x = c a x') ∧
      ∀ γ B (e : (F →+* ℂ) → ℕ) φ, w.valuation F γ = 1 → Z.K.IsCochain (X.gl.comp (rho β)) B → IsTest Cn ∅ 0 φ → (∀ z, φ z ≠ 0 → w.valuation F z.1 = 1) →
        (∀ g : UnitsAt Cn, g.1 ∈ UnitsAt .univ → invMon Φ (e ∘ Φ) (fun s => e (conjugate (Φ s))) g.1 • Zeta.pull g φ = φ) →
        ∃ y, IsHecke Cn Φ (e ∘ Φ) (fun s => e (conjugate (Φ s))) φ y ∧ ∑ a, kr β Φ o γ B (s a) (frF β X Φ e fun x => c a x * transform Cn φ (γ⁻¹ * x)) =
          X.ι (((EmbeddingMatrix₃ X Φ β).submatrix id o).det * invMon Φ (e ∘ Φ) (fun s => e (conjugate (Φ s))) γ * ((∏ s, ((e (Φ s)).factorial : ℂ)) * y)) := by
  obtain ⟨d, rfl⟩ := exists_succ bij
  obtain ⟨A, M, s, c, M0, per, H⟩ := exists_cycle Φ bij fin ne hw
  refine ⟨A, M, s, c, M0, per, fun γ B e φ γ1 hB test supp inv => ?_⟩
  have h : γ ≠ 0 := by rintro rfl; simp at γ1
  obtain ⟨hy, cyc⟩ := H γ γ1 _ _ φ test supp inv
  replace cyc : ∑ a, cob (fun t => B t (frF β X Φ e fun x => c a (γ * (γ⁻¹ * x)) * transform Cn φ (γ⁻¹ * x))) (.ofFn (s a)) = 0 :=
    cyc ℂ_[p] (fun t => ((B t).comp (frF β X Φ e ∘ₗ LinearMap.funLeft ℂ ℂ (γ⁻¹ * ·))).toAddMonoidHom) (by rw [hB.nil]; rfl) fun a t g => by
      refine ((congrArg (B _) (push_fractionFunction β mem bij o e a fun x => g (γ⁻¹ * x)).symm).trans (hB.smul a t _)).trans ?_
      simp only [mul_left_comm γ⁻¹]; rfl
  simp only [mul_inv_cancel_left₀ h] at cyc
  refine ⟨_, hy, ?_⟩
  simp only [kr, Finset.sum_add_distrib, cyc, add_zero, ← map_sum X.ι, Function.comp_apply]
  rw [mul_inv_cancel_left₀ (by simp [Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]), Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  have one : (fun i => diagonal fun σ => (((‖Φ σ (s a i)‖ ^ 2)⁻¹ : ℝ) : ℂ)) = fun i => metric 1 (Matrix.of (unitMetricWeights Φ ∘ s a) ((Equiv.refl _).symm i)) := by
    simp [metric, unitMetricWeights]
  have dual (u t) : (EmbeddingMatrix₃ X Φ β.traceDual *ᵥ (u ᵥ* EmbeddingMatrix₃ X Φ (γ⁻¹ • ⇑β))) t = (Φ t γ)⁻¹ * u t := by
    rw [eq_inv_mul_iff_mul_eq₀ (by simpa), ← Pm_smul_mulVec, ← vecMul_transpose, vecMul_vecMul, (mul_eq_one_comm_of_equiv o).2 (Pm_transpose_mul_Pm_eq_one β mem bij h), vecMul_one]
  have inj : Function.Injective fun x σ => Φ σ x := fun _ _ q => (Φ 0).injective (congrFun q 0)
  rw [gauss_metric_eq_det_mul_integ β mem o h _ (fractionFunction_eq_zero_of_notMem_range β X Φ _ _), one, gauss_eq _ _ _ inj fun l q u => mul_eq_zero_of_left (Function.extend_apply' _ _ l q) _,
    ← integ_smul, ← integ_smul, ← integ_smul]
  simp only [one_mulVec]
  refine congrArg _ (funext₂ fun x u => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, fractionFunction_pt, dual, Pm_mulVec_pt β mem, inj.extend_apply, vecMul_one, inv_mul_cancel_left₀ h, ThetaClass.det_smul, invMon, Equiv.coe_refl,
    submatrix_id_id, det_one, map_mul, map_inv₀, star_mul', mul_pow, inv_pow, pow_succ, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Function.comp_apply]
  ring

end ArtinSoluble.C.Zeta.Flip.ThetaClass
