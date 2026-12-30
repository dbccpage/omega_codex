import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.KidaFormula.Flag
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.KidaFormula.Shapiro
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.KidaFormula
open Charts Function Matrix Module
variable {ι α G O κ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [CommRing O] [Field κ] [Algebra O κ]
  [CommGroup G] [Fintype G] [DecidableEq G] {χ : Bool → G →* κ} {m r : ℕ}

abbrev val (χ : G →* O) : MonoidAlgebra O G →ₐ[O] O := MonoidAlgebra.lift O O G χ

variable (χ m) in
structure Two : Prop where
  onto : ∀ c : Bool → κ, ∃ x, ∀ b, val (χ b) x = c b
  det : ∀ x, (reg x).det = (∏ b, val (χ b) x) ^ m

theorem two {p} [Fact p.Prime] [CharP κ p] (h2 : (2 : κ) ≠ 0) {ω : G →* ℤˣ} (pg : IsPGroup p ω.ker) {σ} (hσ : ω σ = -1) (hm : Fintype.card G = 2 * m)
    (e0 : ∀ g, χ false g = 1) (e1 : ∀ g, χ true g = (ω g : ℤ)) : Two χ m := by
  refine ⟨fun c => ⟨.single 1 ((c false + c true) / 2) + .single σ ((c false - c true) / 2), fun b => ?_⟩, fun x => ?_⟩
  · cases b <;> simp [e0, e1, hσ] <;> field_simp <;> ring
  have k : ∀ h : ω.ker, ω h = 1 := fun h => h.2
  obtain ⟨e, he⟩ : ∃ e : Fin 2 × ω.ker ≃ G, ∀ i h, e (i, h) = σ ^ i.1 * h := by
    refine ⟨.ofBijective (fun z => σ ^ z.1.1 * z.2) ⟨fun ⟨i, a⟩ ⟨j, b⟩ e => ?_, fun g => ?_⟩, fun _ _ => rfl⟩
    · obtain rfl : i = j := by have := congrArg ω e; fin_cases i <;> fin_cases j <;> first | rfl | simp [k, hσ] at this
      simpa using e
    obtain h | h := Int.units_eq_one_or (ω g)
    exacts [⟨(0, ⟨g, h⟩), by simp⟩, ⟨(1, ⟨σ⁻¹ * g, by simp [h, hσ]⟩), by simp⟩]
  have inv : ∀ g i j a b, reg x (e (i, g * a)) (e (j, g * b)) = reg x (e (i, a)) (e (j, b)) := fun g i j a b => by
    simp only [he, reg_apply, Subgroup.coe_mul, mul_left_comm (σ ^ _) g.1]; congr 1; group
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2) (Fin 2) κ, ∀ i j a, ∑ b, reg x (e (i, a)) (e (j, b)) = M i j :=
    ⟨of fun i j => ∑ b, reg x (e (i, 1)) (e (j, b)), fun i j a => Fintype.sum_equiv (.mulLeft a⁻¹) _ _ fun b => by rw [← inv a⁻¹, inv_mul_cancel]; rfl⟩
  have row : ∀ b g, ∑ h, reg x g h * χ b h = val (χ b) x * χ b g := fun b g => by
    clear * -
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => simp only [_root_.map_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib, a, b]
    | single s c => simp [reg_single]; ring
  have row := fun b i => row b (e (i, 1))
  have om : ∀ i h, ω (e (i, h)) = (-1) ^ i.1 := by simp [he, k, hσ]
  simp [← e.sum_comp, Fintype.sum_prod_type, e0, e1, om, hM] at row
  rw [← det_submatrix_equiv_self e, Aug.det pg (M := (reg x).submatrix e e) ⟨inv, hM⟩, det_fin_two, Fintype.prod_bool]
  congr 1
  · refine mul_left_cancel₀ h2 ?_; clear * - row; grind
  · have := Fintype.card_congr e; rw [Fintype.card_prod, Fintype.card_fin] at this; omega

theorem Two.det_ex (h : Two χ m) (M : Matrix α α (MonoidAlgebra κ G)) : (ex M).det = (∏ b, (M.map (val (χ b))).det) ^ m :=
  ((det_det M reg.toRingHom).symm.trans (h.det _)).trans (by simp only [AlgHom.map_det]; rfl)

theorem Two.mat (h : Two χ m) (P : Bool → Matrix α ι κ) : ∃ M : Matrix α ι (MonoidAlgebra κ G), ∀ b, M.map (val (χ b)) = P b := by
  choose M e using fun i j => h.onto (P · i j)
  exact ⟨of M, fun b => Matrix.ext fun i j => e i j b⟩

variable (χ m) in
def Kid (w : (ι × G → ι × G ⊕ ι × G) → κ) (v : Bool → (ι → ι ⊕ ι) → κ) : Prop :=
  ∃ (f : Matrix (ι ⊕ ι) ι (MonoidAlgebra κ G)) (d : Bool → κ),
    w = (∏ b, d b) ^ m • pluckerVector₂ ((ex f).submatrix dist id) ∧ ∀ b, v b = d b • pluckerVector₂ (f.map (val (χ b)))

theorem of_phi {w} {v : Bool → (ι → ι ⊕ ι) → κ} (vec : IsVec w) (st : ∀ g, ∀ u ∈ space w, LagrangianSigns.tr g u ∈ space w) (hv : ∀ b, IsVec (v b))
    (eig : ∀ b, space (v b) = (space w).comap (LagrangianSigns.emb (χ b))) {x c} {d : Bool → κ} (ne : ∀ b, d b * LagrangianSigns.phi (v b) x ≠ 0)
    (eq : c * LagrangianSigns.phi w (x ∘ Prod.fst) = (∏ b, d b * LagrangianSigns.phi (v b) x) ^ m) : Kid χ m (c • w) fun b => d b • v b := by
  have su := LagrangianSigns.sl_surj vec (right_ne_zero_of_mul (eq.trans_ne (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun b _ => ne b))))
  choose u mem e using fun j => su fun z => if z.2 = 1 then if z.1 = j then 1 else 0 else 0
  have B : LagrangianSigns.Bas (space w) x u := ⟨st, LagrangianSigns.sl_inj vec su, mem, fun j q g => congrFun (e j) (q, g)⟩
  have key : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {w} (_ : IsVec w) (x : ι → κ) (F), LagrangianSigns.slM x F = 1 → colSpan F ≤ space w →
      ∀ c : κ, c • w = (c * LagrangianSigns.phi w x) • pluckerVector₂ F := fun {_ _ _ w} h x F s le c => by
    have o : LagrangianSigns.phi (pluckerVector₂ F) x = 1 := by rw [LagrangianSigns.phi_pluck, s, det_one]
    have k := LagrangianSigns.isVec_of_phi (isPlucker_pluckerVector₂ F) (o.trans_ne one_ne_zero)
    obtain ⟨a, e⟩ := h.eq_smul k ((k.space_eq (one_smul _ _).symm).trans_le le)
    rw [e, LagrangianSigns.phi_smul, mul_comm] at o
    rw [e, smul_smul, mul_assoc, o, mul_one]
  let f : Matrix (ι ⊕ ι) ι (MonoidAlgebra κ G) := of fun k j => ∑ s, .single s⁻¹ (u j (k.map (·, s) (·, s)))
  refine ⟨f, fun b => d b * LagrangianSigns.phi (v b) x, ?_, fun b => ?_⟩
  · have sw : ∀ g s h : G, g * s⁻¹ = h ↔ h⁻¹ * g = s := fun _ _ _ => by rw [mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]
    rw [← eq, show (ex f).submatrix dist id = of fun k z => LagrangianSigns.tr z.2⁻¹ (u z.1) k by
      ext (⟨k, g⟩ | ⟨k, g⟩) z <;> simp [ex, f, Matrix.sum_apply, reg_single, sw]]
    refine key vec _ _ (Matrix.ext fun a z => ?_)
      ((range_mulVecLin _).trans_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun z => by exact st z.2⁻¹ _ (mem z.1)))) c
    refine (B.val z.1 a.1 (z.2⁻¹ * a.2)).trans ?_
    simp only [one_apply, Prod.ext_iff, inv_mul_eq_one]; clear * -; grind
  · rw [show f.map (val (χ b)) = LagrangianSigns.mat (χ b) u by ext k j; simp [f, LagrangianSigns.proj_apply, mul_comm]]
    exact key (hv b) x _ (B.slM_mat_eq_one (χ b)) (by rw [← B.blk_eq, B.eig, eig]) _

theorem vec_of_kernel (B : Matrix α (α ⊕ ι) κ) (C : Matrix (ι ⊕ ι) (α ⊕ ι) κ) (U : Matrix (α ⊕ ι) (α ⊕ ι) κ) (h : B * U = fromCols 1 0) (n : U.det ≠ 0) (a) :
    (fromRows B (C.submatrix a id)).det = U.det⁻¹ * pluckerVector₂ (C * U).toCols₂ a := by
  rw [eq_inv_mul_iff_mul_eq₀ n, mul_comm, ← det_mul, fromRows_mul, h, ← fromCols_toCols (C.submatrix a id * U), fromRows_fromCols_eq_fromBlocks,
    det_fromBlocks_zero₁₂, det_one, one_mul]; rfl

theorem Two.auxiliary_term (h : Two χ m) (M : GalMat (MonoidAlgebra κ G) ι) (ne : ∀ b, ∃ a, val (χ b) (M.vec a) ≠ 0) :
    Kid χ m (exVec M) fun b a => val (χ b) (M.vec a) := by
  have vm : ∀ b a, val (χ b) (M.vec a) = (fromRows (M.B.map (val (χ b))) ((M.C.map (val (χ b))).submatrix a id)).det :=
    fun b a => (M.vec_map (val (χ b)).toRingHom a).symm
  simp only [vm] at ne ⊢
  choose a ne using ne
  obtain ⟨N, hN⟩ := h.mat fun b => (M.C.map (val (χ b))).submatrix (a b) id
  have := IsArtinianRing.of_finite κ (MonoidAlgebra κ G)
  have u : IsUnit (reg (fromRows M.B N).det) := by
    rw [isUnit_iff_isUnit_det, h.det]
    exact (IsUnit.prod_univ_iff.2 fun b => by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, fromRows_map, hN]; exact (ne b).isUnit).pow _
  obtain ⟨U, hU⟩ := ((fromRows M.B N).isUnit_iff_isUnit_det.2 (IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_injective reg_injective u.mem_nonZeroDivisors))).exists_right_inv
  have n : ∀ b, (U.map (val (χ b))).det ≠ 0 := fun b => (AlgHom.map_det _ U).symm.trans_ne ((isUnit_det_of_left_inverse hU).map _).ne_zero
  have BU : M.B * U = fromCols 1 0 := by
    rw [fromRows_mul, ← fromBlocks_one, ← fromRows_fromCols_eq_fromBlocks] at hU; exact (fromRows_inj hU).1
  refine ⟨(M.C * U).toCols₂, fun b => (U.map (val (χ b))).det⁻¹, funext fun a => ?_, fun b => funext fun a => ?_⟩
  · rw [exVec, vec_of_kernel _ _ ((ex U).submatrix dist dist), det_submatrix_equiv_self, h.det_ex, submatrix_mul_equiv, ← ex_mul,
      Finset.prod_inv_distrib, inv_pow]
    · rfl
    · rw [submatrix_mul_equiv, ← ex_mul, BU]
      ext ⟨i, g⟩ (⟨j, s⟩ | j)
      · by_cases e : i = j <;> simp [ex, one_apply, e]
      · simp [ex]
    · simp [h.det_ex, n]
  · beta_reduce
    rw [vec_of_kernel _ _ _ (by rw [← Matrix.map_mul, BU]; simp [fromCols_map]) (n b), ← Matrix.map_mul]; rfl

theorem Two.tensor (h : Two χ m) {w : Pair (ι × G) κ} {v : Bool → Pair ι κ} (k : ∀ t, Kid χ m (w t) (v · t)) (X P) :
    onForms w (fun j => X (dist j).1) ((ex P).submatrix dist dist) = (∏ b, onForms (v b) X (P.map (val (χ b)))) ^ m := by
  choose f d e e' using k
  rw [funext e, show v = _ from funext₂ fun b t => e' t b]
  simp only [onForms_smul, onForms_pluck, submatrix_mul_equiv, ← ex_mul, ← Matrix.map_mul]
  have a : ∀ F : Bool → Matrix (ι ⊕ ι) ι (MonoidAlgebra κ G),
      (gm (fun j => X (dist j).1) fun t => (ex (F t)).submatrix dist id) = (ex (gm X F)).submatrix dist dist := fun F => by
    ext j (i | i) <;> cases x : X (dist j).1 <;> simp [gm, big, ex, x]
  have b : ∀ b (F : Bool → Matrix (ι ⊕ ι) ι (MonoidAlgebra κ G)), (gm X fun t => (F t).map (val (χ b))) = (gm X F).map (val (χ b)) := fun b F => by
    ext j (i | i) <;> cases x : X j <;> simp [gm, big, x]
  simp only [a, b, det_submatrix_equiv_self, h.det_ex, Fintype.prod_bool]; ring

theorem Two.pr (h : Two χ m) [IsLocalRing O] (inj : Injective (algebraMap O κ)) {w : Pair (ι × G) κ} {v : Bool → Pair ι κ}
    {L : Bool → Matrix _ (ι × G) O} {l : Bool → Bool → Matrix _ ι O} (cL : Cross (Fintype.card G * r) L) (cl : ∀ b, Cross r (l b))
    (vec : ∀ t, IsVec (w t)) (f1 : flag w true = flag (fib κ L) true) (f0 : flag w false ≤ flag (fib κ L) false)
    {X} (hX : Fits r X) (pr : ∀ b, IsPrimitiveTensor O (LagrangianBundles.tensor (v b) X)) {E : κ} {e β : Bool → κ} (ne : ∀ b, e b ≠ 0) {γ : Oˣ} (hβ : β true * β false = algebraMap O κ γ)
    (kw : ∀ t, Kid χ m ((E / β t) • w t) fun b => e b • v b t)
    (kL : ∀ t, ∃ (U : Oˣ) (u : Bool → Oˣ), Kid χ m ((algebraMap O κ U * E) • fib κ L t) fun b => (algebraMap O κ (u b) * e b) • fib κ (l b) t) :
    ∃ Y, Fits (Fintype.card G * r) Y ∧ IsPrimitiveTensor O (LagrangianBundles.tensor w Y) := by
  have hY : Fits (Fintype.card G * r) fun j : ι × G ⊕ ι × G => X (dist j).1 := by
    rw [Fits, Fintype.card_subtype, Finset.card_filter] at hX ⊢
    rw [← dist.symm.sum_comp, Fintype.sum_prod_type_right]
    simp only [Equiv.apply_symm_apply, hX]; simp; ring
  obtain ⟨c, hc⟩ := proportional vec (cL κ).1 (by rw [f1, (cL κ).2]) (Bool.rec f0 f1.le) hY
  choose U u kL using kL
  have n : ∀ u : Oˣ, algebraMap O κ u ≠ 0 := fun u => (u.isUnit.map _).ne_zero
  obtain ⟨δ, hδ⟩ : ∃ δ : Oˣ, δ * (γ * ∏ t, U t) = (∏ b, ∏ t, u t b) ^ m := mul_right_surjective _ _
  have hδ := congrArg (fun u : Oˣ => algebraMap O κ u) hδ
  obtain ⟨s, hs⟩ := (IsPrimitiveTensor.forms pr m).ratio (IsPrimitiveTensor.forms (fun b => (cl b).pr hX) m) inj (c := c * algebraMap O κ δ) fun P => by
    obtain ⟨M, hM⟩ := h.mat fun b => (P b).map (algebraMap O κ)
    have a := h.tensor (v := fun b t => e b • v b t) kw X M
    have b := h.tensor (v := fun b t => (algebraMap O κ (u t b) * e b) • fib κ (l b) t) kL X M
    have k : ∀ P, onForms w (fun j => X (dist j).1) P = c * onForms (fib κ L) (fun j => X (dist j).1) P := by
      simp only [onForms, hc, Finset.mul_sum, mul_left_comm c, implies_true]
    simp only [onForms_smul, hM, k, Finset.prod_mul_distrib] at a b
    rw [div_mul_div_comm, hβ, div_mul_eq_mul_div, div_eq_iff (n _)] at a
    generalize ∏ b, onForms (fib κ (l b)) X _ = T at b ⊢
    refine mul_left_cancel₀ (a := algebraMap O κ (γ * U true * U false) * ((e true * e false) ^ m) ^ 2) (by simp [n, ne]) ?_
    simp only [Fintype.prod_bool, Units.val_mul, Units.val_pow_eq_pow_val, _root_.map_mul, _root_.map_pow] at a b hδ ⊢
    linear_combination c * b - algebraMap O κ (U true) * algebraMap O κ (U false) * a - c * ((e true * e false) ^ m) ^ 2 * T ^ m * hδ
  obtain ⟨s, rfl⟩ : ∃ s : Oˣ, c = algebraMap O κ s := ⟨s * δ⁻¹, by simp [← hs, n]⟩
  obtain ⟨i, a, t, ht⟩ := cL.pr (κ := κ) hY
  exact ⟨_, hY, fun a => hc a ▸ mul_mem ⟨_, rfl⟩ (i a), a, s * t, by simp [hc, ht]⟩

end ArtinSoluble.L.LagrangianBundles.Tr.KidaFormula
