import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.MapOfPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.WordBeforeGenerator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.AdmissibleFunctions.Part02

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module LinearMap
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
section
variable {C G V W : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W]
theorem v2_eps : ∃ (B : Type) (_ : CommRing B) (_ : Algebra C B) (_ : Module.Finite C B) (ε : B) (l : Dual C B), ε ^ 3 = 0 ∧ l 1 = 0 ∧ l ε = 0 ∧ l (ε ^ 2) = 1 := by
  let b := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := C) 3)
  have d : b.dim = 3 := Polynomial.natDegree_X_pow 3
  have k : ∀ i (h : i < 3), b.basis.coord ⟨2, by omega⟩ (b.gen ^ i) = if i = 2 then 1 else 0 := fun i h => by
    rw [← b.basis_eq_pow ⟨i, by omega⟩]
    simp [Finsupp.single_apply, -PowerBasis.coe_basis]
  exact ⟨_, _, _, b.finite, b.gen, _, (map_pow (AdjoinRoot.mk _) _ 3).symm.trans AdjoinRoot.mk_self, pow_zero b.gen ▸ k 0 (by omega), pow_one b.gen ▸ k 1 (by omega), k 2 (by omega)⟩
theorem v2_ring [Module.Finite C V] : ∃ (B : Type) (_ : CommRing B) (_ : Algebra C B) (_ : Module.Finite C B) (m : ℕ) (Ψ : End C V × End C V × End C V →ₗ[C] Matrix (Fin m) (Fin m) B) (l : Dual C B),
    (∀ a b, Ψ a * Ψ b = Ψ (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1, a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)) ∧ Ψ (1, 0, 0) = 1 ∧ ∀ a, l (Ψ a).trace = trace C V a.2.2 := by
  obtain ⟨B, _, _, _, ε, l, e3, l0, l1, l2⟩ := v2_eps (C := C)
  let φ := (Algebra.ofId C B).mapMatrix.comp (toMatrixAlgEquiv (finBasis C V)).toAlgHom
  have t : ∀ a, (φ a).trace = trace C V a • (1 : B) := fun a => by
    rw [trace_eq_matrix_trace C (finBasis C V), ← Algebra.algebraMap_eq_smul_one]
    exact (map_sum (algebraMap C B) _ _).symm
  refine ⟨B, _, _, ‹_›, _, φ.toLinearMap.coprod ((ε • φ.toLinearMap).coprod (ε ^ 2 • φ.toLinearMap)), l, fun a b => ?_, by simp, fun a => ?_⟩
  · simp only [coprod_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_add, map_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) e3 • (φ a.2.1 * φ b.2.2 + φ a.2.2 * φ b.2.1 + ε • (φ a.2.2 * φ b.2.2))
  · simp [t, l0, l1, l2]
theorem v2_ex (L : V →ₗ[C] W) (c : G → V) (a) : ex (fun y => L (c y)) a = L (ex (C := C) c a) := (Finsupp.apply_linearCombination C L c a).symm
theorem linearExtension_pair (c : G → V) (d : G → W) (a) : ex (fun y => (c y, d y)) a = (ex (C := C) c a, ex d a) := Prod.ext (v2_ex (fst C V W) _ a).symm (v2_ex (snd C V W) _ a).symm
theorem v2_tri {A : Type} [Ring A] [Algebra C A] (μ : Dual C A) (M M' : G → A) (a b c : G →₀ C) (h : ∀ x ∈ a.support, ∀ y ∈ b.support, ∀ z ∈ c.support, μ (M x * M y * M z) = μ (M' x * M' y * M' z)) :
    μ (ex M a * ex M b * ex M c) = μ (ex M' a * ex M' b * ex M' c) := by
  simp only [ex, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x hx => congrArg _ ?_
  simp only [Finset.mul_sum _ _ (M x), Finset.mul_sum _ _ (M' x), Finset.sum_mul, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
  refine Finset.sum_congr rfl fun y hy => congrArg _ ?_
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
  exact Finset.sum_congr rfl fun z hz => congrArg _ (h x hx y hy z hz)
def diagonalBlockMap : End C W × C →ₗ[C] End C (W × C) := ⟨⟨fun a => a.1.prodMap (a.2 • .id), fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩
def v2N : W × Dual C W →ₗ[C] End C (W × C) := ⟨⟨fun a => ((snd C W C).smulRight a.1).prod (a.2 ∘ₗ fst C W C), fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩
@[simp] theorem v2_D (a) (w : W × C) : diagonalBlockMap a w = (a.1 w.1, a.2 * w.2) := rfl
@[simp] theorem v2_N (a) (w : W × C) : v2N a w = (w.2 • a.1, a.2 w.1) := rfl
theorem linearExtension_diagonalBlockMap (c : G → End C W) (d : G → C) (a) : ex (fun y => diagonalBlockMap (c y, d y)) a = diagonalBlockMap (ex (C := C) c a, ex d a) := (v2_ex (V := End C W × C) (W := End C (W × C)) diagonalBlockMap _ a).trans (congrArg _ (linearExtension_pair c d a))
theorem v2_xN (c : G → W) (d : G → Dual C W) (a) : ex (fun y => v2N (c y, d y)) a = v2N (ex (C := C) c a, ex d a) := (v2_ex (V := W × Dual C W) (W := End C (W × C)) v2N _ a).trans (congrArg _ (linearExtension_pair c d a))
theorem v2_tr [Module.Finite C W] (a b : W × Dual C W) : trace C _ (v2N a * v2N b * diagonalBlockMap (0, 1)) = a.2 b.1 := by
  rw [show v2N a * v2N b * diagonalBlockMap (0, 1) = (0 : End C W).prodMap (a.2 b.1 • .id) by ext <;> simp, trace_prodMap']
  simp
theorem v2_fin [Module.Finite C W] {ρ : G → End C W} {z z' : End C W} {v w : G → W} {v' w' : G → Dual C W} {a a' e : G →₀ C} (a2 : ex ρ a = 0) (a3 : ex (fun _ => (1 : C)) a = 0) (b2 : ex ρ a' = 0)
    (b3 : ex (fun _ => (1 : C)) a' = 0) (e2 : ex ρ e = 0) (e3 : ex (fun _ => (1 : C)) e = 1) (F : ex (fun y => diagonalBlockMap (ρ y, 1)) a = 0 → ex (fun y => diagonalBlockMap (ρ y, 1)) a' = 0 → ex (fun y => diagonalBlockMap (z * ρ y * z', 1)) a = 0 →
      ex (fun y => diagonalBlockMap (z * ρ y * z', 1)) a' = 0 → trace C _ (ex (fun y => v2N (v y, llcomp _ W W _ (v' y) (ρ y))) a * ex (fun y => v2N (v y, llcomp _ W W _ (v' y) (ρ y))) a' * ex (fun y => diagonalBlockMap (ρ y, 1)) e) =
      trace C _ (ex (fun y => v2N (w y, llcomp _ W W _ (w' y) (z * ρ y * z'))) a * ex (fun y => v2N (w y, llcomp _ W W _ (w' y) (z * ρ y * z'))) a' * ex (fun y => diagonalBlockMap (z * ρ y * z', 1)) e)) :
    ex (fun y => v' y ∘ₗ ρ y) a (ex v a') = ex (fun y => w' y ∘ₗ z ∘ₗ ρ y) a (z' (ex w a')) := by
  have k : ∀ a : G →₀ C, ex (fun y => z * ρ y * z') a = z * ex ρ a * z' := v2_ex (mulLeftRight C (z, z')) ρ
  simp only [linearExtension_diagonalBlockMap, v2_xN, k, a2, b2, e2, a3, b3, e3, mul_zero, zero_mul, v2_tr, Prod.mk_zero_zero, map_zero, forall_true_left] at F
  exact F.trans (LinearMap.congr_fun (v2_ex (lcomp C C z') (fun y => w' y ∘ₗ z ∘ₗ ρ y) a) _)
theorem homRepresentation_apply [Group G] (ρ : G → End C W) (ρ' : G → End C V) (y f w) : hm ρ ρ' y f w = ρ' y (f (ρ y⁻¹ w)) := rfl
theorem v2_inv [Group G] [Module.Finite C W] {O : Subgroup G} {ρ : G → End C W} (r : ∀ y ∈ O, ρ y * ρ y⁻¹ = 1) (s : ∀ t, (∀ y ∈ O, Commute t (ρ y)) → ∃ s : C, t = s • 1) (l : Dual C (W →ₗ[C] W))
    (h : ∀ y ∈ O, l ∘ₗ hm ρ ρ y = l) : ∃ c : C, ∀ (f : Dual C W) w, l (f.smulRight w) = c * f w := by
  let t : End C W := (evalEquiv C W).symm.toLinearMap ∘ₗ (smulRightₗ.compr₂ l).flip
  have k : ∀ (f : Dual C W) w, f (t w) = l (f.smulRight w) := fun f w => apply_evalEquiv_symm_apply ..
  obtain ⟨c, e⟩ := s t fun y m => LinearMap.ext fun w => eval_apply_injective C (LinearMap.ext fun f => show f (t (ρ y w)) = (f ∘ₗ ρ y) (t w) by
    rw [k, k, ← LinearMap.congr_fun (h y m) ((f ∘ₗ ρ y).smulRight w)]
    exact congrArg l (LinearMap.ext fun u => by simp [homRepresentation_apply, show ρ y (ρ y⁻¹ u) = u from LinearMap.congr_fun (r y m) u]))
  exact ⟨c, fun f w => by simp [← k, e]⟩
theorem v2_e [Group G] {O : Set G} {ρ : G → End C W} (h : 1 ∈ Submodule.span C ((ρ · - 1) '' O)) (r : ρ 1 = 1) (o : 1 ∈ O) : ∃ e : G →₀ C, (∀ y ∈ e.support, y ∈ O) ∧ ex ρ e = 0 ∧ ex (1 : G → C) e = 1 := by
  have s : ∀ y ∈ O, Finsupp.single y (1 : C) ∈ Finsupp.supported C C O := fun y => Finsupp.single_mem_supported _ _
  obtain ⟨b, ⟨b1, b2⟩, b3⟩ := (Submodule.span_le (p := (Finsupp.supported C C O ⊓ ker (ex (1 : G → C))).map (ex ρ))).2 (by
    rintro _ ⟨y, m, rfl⟩
    exact ⟨.single y 1 - .single 1 1, ⟨sub_mem (s y m) (s 1 o), by simp [ex]⟩, by simp [ex, r]⟩) h
  exact ⟨.single 1 1 - b, (Finsupp.mem_supported C _).1 (sub_mem (s 1 o) b1), by rw [map_sub, b3]; simp [ex, r], by rw [map_sub, mem_ker.1 b2]; simp [ex]⟩
def unitExtensionMap : (End C W × C) × W →ₗ[C] End C (W × C) := diagonalBlockMap.coprod (v2N ∘ₗ inl _ _ _)
@[simp] theorem v2_M (a) (w : W × C) : unitExtensionMap a w = (a.1.1 w.1 + w.2 • a.2, a.1.2 * w.2) := by simp [unitExtensionMap]
theorem v2_a1 (A B : End C W) (u v : W) : diagonalBlockMap (A * B, 1) = diagonalBlockMap (A, 1) * diagonalBlockMap (B, 1) ∧ diagonalBlockMap ((1 : End C W), 1) = 1 ∧ unitExtensionMap ((A * B, 1), u + A v) = unitExtensionMap ((A, 1), u) * unitExtensionMap ((B, 1), v) ∧ unitExtensionMap (((1 : End C W), 1), 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [add_comm]
theorem v2_a2 [Module.Finite C W] {A A' : End C W} (B S T : End C W) (u v : W) (f h : Dual C W) (i : A' * A = 1) :
    v2N (u + A v, llcomp _ W W _ (f + h ∘ₗ A') (A * B)) = diagonalBlockMap (A, 1) * v2N (v, llcomp _ W W _ h B) + v2N (u, llcomp _ W W _ f A) * diagonalBlockMap (B, 1) ∧
    diagonalBlockMap (mul C _ (S + A * T * A' + (h ∘ₗ A').smulRight u) (A * B), coprod .id (-trace C W) ((f + h ∘ₗ A') (u + A v), S + A * T * A' + (h ∘ₗ A').smulRight u)) =
      diagonalBlockMap (A, 1) * diagonalBlockMap (mul C _ T B, coprod .id (-trace C W) (h v, T)) + v2N (u, llcomp _ W W _ f A) * v2N (v, llcomp _ W W _ h B) + diagonalBlockMap (mul C _ S A, coprod .id (-trace C W) (f u, S)) * diagonalBlockMap (B, 1) := by
  have t : trace _ W (A * T * A') = trace _ W T := by rw [trace_mul_comm, ← mul_assoc, i, one_mul]
  have i : ∀ u, A' (A u) = u := LinearMap.congr_fun i
  constructor <;> ext <;> simp [i, t, trace_smulRight] <;> abel
variable [Group G] {ρ : G → End C W} {v : G → W}
theorem diagonalBlocks_aux {ι Y : Type} [Fintype ι] (j : Y → G) (d : ι → Y →₀ ℤ) (x : ι → G) {v' : G → Dual C W}
    (hl : ∀ l : Dual C (W →ₗ[C] W), (∀ i, l ∘ₗ ((d i).sum fun y k => k • hm ρ ρ (j y)) = 0) → ∃ c : C, ∀ (f : Dual C W) w, l (f.smulRight w) = c * f w)
    (be : (∑ i, (d i).sum fun y k => k • (Dual.eval C W ∘ₗ ρ (j y)⁻¹ ∘ₗ proj (φ := fun _ => W) (j y)).compl₂ (proj (φ := fun _ => Dual C W) (x i))) v v' = 0)
    (e' : ∑ i, ((d i).sum fun y k => k • hm ρ 1 (j y)) (v' (x i)) = 0) : ∃ τ : ι → End C W, ∑ i, ((d i).sum fun y k => k • hm ρ (fun y => unitExtensionMap ((ρ y, 1), v y)) (j y)) ((τ i).prod (v' (x i))) = 0 := by
  classical
  obtain ⟨τ, e⟩ : (∑ i, (d i).sum fun y k => k • (v' (x i) ∘ₗ ρ (j y)⁻¹).smulRight (v (j y))) ∈ range (∑ i, ((d i).sum fun y k => k • hm ρ ρ (j y)) ∘ₗ proj i) :=
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m => by
      obtain ⟨s, e⟩ := hl l fun i => LinearMap.ext fun t => (Submodule.mem_dualAnnihilator l).1 m _ ⟨Pi.single i t, by simp [Pi.single_apply, apply_ite]⟩
      simp only [Finsupp.sum, map_sum, map_zsmul, e]
      simpa [Finsupp.sum, Finset.mul_sum, mul_left_comm s] using congrArg (s * ·) be
  exact ⟨-τ, LinearMap.ext fun u => Prod.ext (by simpa [Finsupp.sum, homRepresentation_apply, Prod.fst_sum, Finset.sum_add_distrib, neg_add_eq_zero, -zsmul_eq_mul] using LinearMap.congr_fun e u)
    (by simpa [Finsupp.sum, homRepresentation_apply, Prod.snd_sum] using LinearMap.congr_fun e' u)⟩
def sndSubFunctional : (W →ₗ[C] W × C) × Dual C W →ₗ[C] Dual C W := (llcomp _ W _ _ (snd _ W _)).coprod (-.id)
theorem v2_a3 (x : G) (c c' : W →ₗ[C] W × C) (f f' : Dual C W) (τ : End C W) : sndSubFunctional (c + hm ρ (fun y => unitExtensionMap ((ρ y, 1), v y)) x c', f + hm ρ 1 x f') = sndSubFunctional (c, f) + hm ρ 1 x (sndSubFunctional (c', f')) ∧ sndSubFunctional (τ.prod f, f) = 0 ∧
    (sndSubFunctional (c', f') = 0 → llcomp _ W _ _ (fst _ W _) (c + hm ρ (fun y => unitExtensionMap ((ρ y, 1), v y)) x c') = llcomp _ W _ _ (fst _ W _) c + ρ x * llcomp _ W _ _ (fst _ W _) c' * ρ x⁻¹ + (f' ∘ₗ ρ x⁻¹).smulRight (v x)) := by
  refine ⟨by ext; simp [sndSubFunctional, homRepresentation_apply]; ring, by ext; simp [sndSubFunctional], fun h => ?_⟩
  have : ∀ u, (c' u).2 = f' u := fun u => by simpa [sndSubFunctional, add_neg_eq_zero] using LinearMap.congr_fun h u
  ext; simp [homRepresentation_apply, this, add_assoc]
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O : OpenSubgroup X.F} {V W Q : Type} [AddCommGroup V] [Module ℂ_[p] V] [AddCommGroup W] [Module ℂ_[p] W]
  [AddCommGroup Q] [Module ℂ_[p] Q] {c c' : X.F → V} {d d' : X.F → W} {ρ : X.F → End ℂ_[p] W} {σ : X.F → End ℂ_[p] V}
theorem isTransform_prodMk (h : Tr ζ O c c') (k : Tr ζ O d d') : Tr ζ O (fun y => (c y, d y)) fun y => (c' y, d' y) := fun l y m => by
  rw [show l ∘ (fun y => (c y, d y)) = (l ∘ₗ inl _ V W) ∘ c + (l ∘ₗ inr _ V W) ∘ d from funext fun y => by simp [← map_add], map_add, Pi.add_apply, ← h _ y m, ← k _ y m]
  simp [← map_add]
theorem v2_t1 (pz : IsSemisimplePoint ζ) : Tr ζ O (1 : X.F → ℂ_[p]) 1 := fun l y _ => show l 1 = ζ (fun _ => l 1) by
  rw [show (fun _ => l 1) = l 1 • (1 : X.E → ℂ_[p]) from funext fun _ => (mul_one _).symm, map_smul, pz.1, smul_eq_mul, mul_one]
theorem v2_c1 (r : IsAdmissibleRepresentation₂ O ρ) (h : IsAdmissibleCocycle O ρ d) : d 1 = 0 := by simpa [r.2.1] using h.2 1 (one_mem _) 1 (one_mem _)
theorem mul_inv_eq_one_of_isAdmissibleRepresentation (r : IsAdmissibleRepresentation₂ O ρ) {y} (m : y ∈ O) : ρ y * ρ y⁻¹ = 1 ∧ ρ y⁻¹ * ρ y = 1 := by
  rw [← r.2.2 _ m _ (inv_mem m), ← r.2.2 _ (inv_mem m) _ m]; simp [r.2.1]
variable (hp : p ≠ 2) (k3 : K3)
include hp k3
theorem v2_ap (h : IsAdmissibleFunction O c) (k : IsAdmissibleFunction O d) : IsAdmissibleFunction O fun y => (c y, d y) := (((k3 p g n X O hp V W ℂ_[p] c d).2 h).2.2.2.2 k).1
theorem v2_ab [Module.Finite ℂ_[p] Q] (b : V →ₗ[ℂ_[p]] W →ₗ[ℂ_[p]] Q) (h : IsAdmissibleFunction O c) (k : IsAdmissibleFunction O d) : IsAdmissibleFunction O fun y => b (c y) (d y) := (((k3 p g n X O hp V W Q c d).2 h).2.2.2.2 k).2 b
theorem v2_ac [Module.Finite ℂ_[p] Q] (q : Q) : IsAdmissibleFunction O fun _ => q := (k3 p g n X O hp Q Q Q 0 0).1 _ (.inl (.const q))
theorem isAdmissibleRepresentation_hom [Module.Finite ℂ_[p] V] [Module.Finite ℂ_[p] W] (r : IsAdmissibleRepresentation₂ O ρ) (s : IsAdmissibleRepresentation₂ O σ) : IsAdmissibleRepresentation₂ O (hm ρ σ) :=
  ⟨v2_ab hp k3 ((mul ℂ_[p] (End ℂ_[p] (W →ₗ[ℂ_[p]] V))).compl₁₂ (llcomp _ W V V) (llcomp _ W W V).flip) s.1 ((k3 p g n X O hp _ V V ρ 0).2 r.1).2.1, by ext; simp [homRepresentation_apply, r.2.1, s.2.1],
    fun x a y b => by ext; simp [homRepresentation_apply, s.2.2 x a y b, r.2.2 _ (inv_mem b) _ (inv_mem a)]⟩
theorem trace_triple_product_eq_second_coefficient (k4 : K4) (pz : IsSemisimplePoint ζ) (cf : TracesAreFixed ζ) [Module.Finite ℂ_[p] V] {A B D A' B' : X.F → End ℂ_[p] V} (a : IsAdmissibleRepresentation₂ O A) (b : IsAdmissibleFunction O B) (d : IsAdmissibleFunction O D) (a' : Tr ζ O A A') (b' : Tr ζ O B B') (b1 : B 1 = 0) (d1 : D 1 = 0)
    (h : ∀ x ∈ O, ∀ y ∈ O, B (x * y) = A x * B y + B x * A y ∧ D (x * y) = A x * D y + B x * B y + D x * A y) : ∃ O' ≤ O, ∀ u v e : X.F →₀ ℂ_[p], (∀ y ∈ u.support, y ∈ O') → (∀ y ∈ v.support, y ∈ O') →
      (∀ y ∈ e.support, y ∈ O') → ex A u = 0 → ex A v = 0 → ex A' u = 0 → ex A' v = 0 → trace _ V (ex B u * ex B v * ex A e) = trace _ V (ex B' u * ex B' v * ex A' e) := by
  obtain ⟨R, _, _, _, m, Ψ, l, mu, o, t⟩ := v2_ring (C := ℂ_[p]) (V := V)
  obtain ⟨D', d'⟩ := (k4 p g n X O hp ζ _ pz D d).2.1
  have am := isAdmissibleFunction_map Ψ (v2_ap hp k3 a.1 (v2_ap hp k3 b d))
  have tr := isTransform_map Ψ (isTransform_prodMk a' (isTransform_prodMk b' d'))
  have r : IsAdmissibleRepresentation₂ O fun y => Ψ (A y, B y, D y) := ⟨am, by simp only [a.2.1, b1, d1, o], fun x i y j => by simp only [mu, a.2.2 x i y j, h x i y j]⟩
  have r' : ∀ x ∈ O, ∀ y ∈ O, Ψ (A' (x * y), B' (x * y), D' (x * y)) = Ψ (A' x, B' x, D' x) * Ψ (A' y, B' y, D' y) := fun x i y j => eval_apply_injective ℂ_[p] (LinearMap.ext fun f =>
    ((tr f _ (mul_mem i j)).trans (point_congr_of_eventuallyEq pz (((eventually_action_mem_of_mem i).and (eventually_action_mem_of_mem j)).mono fun e q => congrArg f ((congrArg (fun y => Ψ (A y, B y, D y)) (map_mul _ x y)).trans (r.2.2 _ q.1 _ q.2))))).trans
      ((k4 p g n X O hp ζ _ pz _ am).2.2.2.2 _ _ (mul ℂ_[p] _) _ _ _ f am tr tr x i y j))
  obtain ⟨O', le, f⟩ := cf O R m _ r
  refine ⟨O', le, fun u v e hu hv he u1 v1 u2 v2 => ?_⟩
  have := v2_tri (l ∘ₗ Matrix.traceLinearMap _ ℂ_[p] R) (fun y => Ψ (A y, B y, D y)) (fun y => Ψ (A' y, B' y, D' y)) u v e fun x i y j z k => by
    have q := mul_mem (hu x i) (hv y j)
    rw [← r.2.2 _ (le (hu x i)) _ (le (hv y j)), ← r.2.2 _ (le q) _ (le (he z k)), ← r' _ (le (hu x i)) _ (le (hv y j)), ← r' _ (le q) _ (le (he z k))]
    exact (f l _ (mul_mem q (he z k))).trans (tr (l ∘ₗ Matrix.traceLinearMap _ ℂ_[p] R) _ (le (mul_mem q (he z k)))).symm
  simpa [v2_ex, linearExtension_pair, mu, t, u1, v1, u2, v2] using this
theorem v2_T (cy : CocyclesFromValues₂) (r : IsAdmissibleRepresentation₂ O ρ) (sc : ∀ t, (∀ y ∈ O, Commute t (ρ y)) → ∃ s : ℂ_[p], t = s • 1) : ∃ β : (X.F → W) →ₗ[ℂ_[p]] (X.F → Dual ℂ_[p] W) →ₗ[ℂ_[p]] ℂ_[p], ∀ v v', IsAdmissibleCocycle O ρ v → IsAdmissibleCocycle O (hm ρ o1) v' → β v v' = 0 →
    ∃ T : X.F → End ℂ_[p] W, IsAdmissibleFunction O T ∧ T 1 = 0 ∧ ∀ x ∈ O, ∀ y ∈ O, T (x * y) = T x + ρ x * T y * ρ x⁻¹ + (v' y ∘ₗ ρ x⁻¹).smulRight (v x) := by
  obtain ⟨x, d, H⟩ := cy p g n X O hp
  refine ⟨∑ i, (d i).sum fun y k => k • (Dual.eval _ W ∘ₗ ρ y⁻¹ ∘ₗ proj y.1).compl₂ (proj (x i).1), fun v v' cv cv' be => ?_⟩
  have := cv.1.1
  have r1 : IsAdmissibleRepresentation₂ O (o1 (X := X)) := ⟨v2_ac hp k3 1, rfl, fun _ _ _ _ => (mul_one _).symm⟩
  have a1 := v2_ap hp k3 r.1 (v2_ac hp k3 (1 : ℂ_[p]))
  have r2 : IsAdmissibleRepresentation₂ O fun y => unitExtensionMap ((ρ y, 1), v y) := ⟨isAdmissibleFunction_map _ (v2_ap hp k3 a1 cv.1), by simp only [r.2.1, v2_c1 r cv]; exact (v2_a1 1 1 0 0).2.2.2, fun x a y b => by simp only [r.2.2 x a y b, cv.2 x a y b, v2_a1]⟩
  obtain ⟨h1, -, h3⟩ := H _ _ _ (isAdmissibleRepresentation_hom hp k3 r r1) rfl
  obtain ⟨τ, e⟩ := diagonalBlocks_aux Subtype.val d (fun i => (x i).1) (fun l m => v2_inv (O := O.toSubgroup) (fun y m => (mul_inv_eq_one_of_isAdmissibleRepresentation r m).1) sc l ((H _ _ _ (isAdmissibleRepresentation_hom hp k3 r r) rfl).2.1 l m)) be ((h1 _).2 ⟨v', cv', fun _ => rfl⟩)
  obtain ⟨c, cc, hc⟩ := ((H _ _ _ (isAdmissibleRepresentation_hom hp k3 r r2) rfl).1 _).1 e
  have c2 := h3 (fun y => sndSubFunctional (c y, v' y)) ⟨isAdmissibleFunction_map _ (v2_ap hp k3 cc.1 cv'.1), fun x a y b => by
    simp only [cc.2 x a y b, cv'.2 x a y b]; exact (v2_a3 x _ _ _ _ 0).1⟩ fun i => by simp only [hc]; exact (v2_a3 (ρ := ρ) (v := v) 1 0 0 _ 0 _).2.1
  exact ⟨fun y => llcomp _ W _ _ (fst _ W _) (c y), isAdmissibleFunction_map _ cc.1, by simp only [v2_c1 (isAdmissibleRepresentation_hom hp k3 r r2) cc, map_zero], fun x a y b => by
    simp only [cc.2 x a y b]; exact (v2_a3 x _ _ 0 _ 0).2.2 (c2 y b)⟩
omit hp k3
theorem diagonalBlocks_of_cocyclesFromValues (cy : CocyclesFromValues₂) (k3 : K3) (k4 : K4) : ProPGrothendieck.IR.J2.V2 := by
  intro p _ g n X O hp ζ W _ _ pz ρ cf z ⟨r, _, tz⟩ nt sc
  obtain ⟨β, H⟩ := v2_T hp k3 cy r sc
  refine ⟨β, fun v v' w w' cv cv' be tv tv' => ?_⟩
  obtain ⟨T, aT, T1, hT⟩ := H v v' cv cv' be
  have := cv.1.1
  have r1 : IsAdmissibleRepresentation₂ O (o1 (X := X)) := ⟨v2_ac hp k3 1, rfl, fun _ _ _ _ => (mul_one _).symm⟩
  have a1 := v2_ap hp k3 r.1 (v2_ac hp k3 (1 : ℂ_[p]))
  obtain ⟨O', le, F⟩ := trace_triple_product_eq_second_coefficient hp k3 k4 pz cf (A := fun y => diagonalBlockMap (ρ y, 1)) (A' := fun y => diagonalBlockMap (z.1 * ρ y * z.inv, 1)) (B := fun y => v2N (v y, llcomp _ W W _ (v' y) (ρ y)))
    (D := fun y => diagonalBlockMap (mul _ _ (T y) (ρ y), coprod .id (-trace _ W) ((.id : Dual ℂ_[p] W →ₗ[ℂ_[p]] _) (v' y) (v y), T y))) (B' := fun y => v2N (w y, llcomp _ W W _ (w' y) (z.1 * ρ y * z.inv)))
    ⟨isAdmissibleFunction_map _ a1, by simp only [r.2.1]; exact (v2_a1 1 1 0 0).2.1, fun x a y b => by simp only [r.2.2 x a y b]; exact (v2_a1 _ _ 0 0).1⟩ (isAdmissibleFunction_map _ (v2_ap hp k3 cv.1 (v2_ab hp k3 _ cv'.1 r.1)))
    (isAdmissibleFunction_map _ (v2_ap hp k3 (v2_ab hp k3 _ aT r.1) (isAdmissibleFunction_map _ (v2_ap hp k3 (v2_ab hp k3 _ cv'.1 cv.1) aT)))) (isTransform_map diagonalBlockMap (isTransform_prodMk tz (v2_t1 pz)))
    (isTransform_map _ (isTransform_prodMk tv fun l y m => ((k4 p g n X O hp ζ _ pz _ cv'.1).2.2.2.2 _ _ _ _ _ _ l r.1 tv' tz y m y m).symm)) (by simp only [v2_c1 r cv, v2_c1 (isAdmissibleRepresentation_hom hp k3 r r1) cv', map_zero, LinearMap.zero_apply, Prod.mk_zero_zero])
    (by simp only [v2_c1 r cv, T1, map_zero, LinearMap.zero_apply, Prod.mk_zero_zero]) fun x a y b => by
      simp only [r.2.2 x a y b, cv.2 x a y b, cv'.2 x a y b, hT x a y b]
      exact v2_a2 _ _ _ _ _ _ _ (mul_inv_eq_one_of_isAdmissibleRepresentation r a).2
  obtain ⟨e, e1, e2, e3⟩ := v2_e (nt O' le) r.2.1 (one_mem O')
  exact ⟨O', le, fun a a' ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => v2_fin a2 a3 b2 b3 e2 e3 (F a a' e a1 b1 e1)⟩
theorem v2_of (sf : OpenSubgroupIsSurfaceGroup₂) (k3 : K3) (k4 : K4) (re : RepresentationsFromValues) : ProPGrothendieck.IR.J2.V2 := diagonalBlocks_of_cocyclesFromValues (cocyclesFromValues_of_representationsFromValues sf k3 re) k3 k4
end ProPGrothendieck.IR.J2
