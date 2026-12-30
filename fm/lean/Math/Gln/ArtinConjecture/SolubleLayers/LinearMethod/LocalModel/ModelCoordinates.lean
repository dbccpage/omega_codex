import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ClassicalVectors

noncomputable section
open Filter Topology Function

namespace ArtinSoluble.L.Loc
open C.Rec Matrix IntermediateField

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

namespace LocalModelProperties
variable {ι X V V' R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem linSubst_cancel {A B : Matrix ι ι R} (h : A * B = 1) (P) : linSubst Aᵀ (linSubst Bᵀ P) = P := by
  refine DFunLike.congr_fun (show (linSubst Aᵀ).comp (linSubst Bᵀ) = .id _ _ from MvPolynomial.algHom_ext fun i => ?_) P
  simp only [linSubst, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, mul_comm (B _ _), ← Matrix.mul_apply, h, Matrix.one_apply]

theorem isZeros_lin [TopologicalSpace V] {D : Disc p ι X} {f} {v : V → X} (h : D.IsZeros f v) {A : Matrix ι ι ℂ_[p]}
    (hA : A.det ≠ 0) : D.IsZeros (fun i => ∑ j, A i j • f j) v := by
  refine ⟨fun i => Subring.sum_mem _ fun j _ => Subring.mul_mem _ (Disc.const_mem (Subring.mem_top (A i j))) (h.mem j),
    by simp [h.zero], h.inj, h.cont, h.proper, fun ρ hρ U hU t => h.near ρ hρ U hU fun i => ?_⟩
  have e : f i = fun x => (A⁻¹ *ᵥ A *ᵥ (f · x)) i := by simp [nonsing_inv_mul _ hA.isUnit]
  rw [e]
  simpa only [mul_zero, Finset.sum_const_zero, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    tendsto_finsetSum .univ fun j _ => (t j).const_mul (A⁻¹ i j)

theorem dfrac_comp (D : Disc p ι X) (f) (v : V → X) (Ψ g) {e : V' → V} (he : Surjective e) :
    D.dfrac f (v ∘ e) (Ψ ∘ e) g = D.dfrac f v Ψ g := by
  unfold Disc.dfrac Disc.rationalFractionSymbol Disc.frac Disc.IsFrac
  simp only [← comp_assoc, he.right_cancellable, Set.image_comp, support_comp_eq_preimage, he.image_preimage]

def blk (G H : ι → Matrix (Fin N) (Fin N) R) : Matrix (ι × Fin N × Fin N) (ι × Fin N × Fin N) R :=
  (blockDiagonal fun i => kroneckerMap (· * ·) (G i) (H i)ᵀ).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem blk_apply (G H : ι → Matrix (Fin N) (Fin N) R) (a b) :
    blk G H a b = if a.1 = b.1 then G a.1 a.2.1 b.2.1 * H a.1 b.2.2 a.2.2 else 0 := rfl

theorem sum_blk (G H x : ι → Matrix (Fin N) (Fin N) R) (a) :
    ∑ b, blk G H a b * x b.1 b.2.1 b.2.2 = (G a.1 * x a.1 * H a.1) a.2.1 a.2.2 := by
  simp [blk_apply, Fintype.sum_prod_type_right, Matrix.mul_apply, Finset.sum_mul, mul_right_comm]

theorem det_blk (G H : ι → Matrix (Fin N) (Fin N) R) : (blk G H).det = ∏ i, ((G i).det * (H i).det) ^ N := by
  rw [blk, det_submatrix_equiv_self]; simp [det_kronecker, mul_pow]

theorem blk_mul_inv {G H : ι → Matrix (Fin N) (Fin N) R} (hG : ∀ i, IsUnit (G i).det) (hH : ∀ i, IsUnit (H i).det) :
    blk G H * blk (fun i => (G i)⁻¹) (fun i => (H i)⁻¹) = 1 := by
  rw [blk, blk, submatrix_mul_equiv, ← blockDiagonal_mul]
  simp only [← mul_kronecker_mul, ← transpose_mul, mul_nonsing_inv _ (hG _), nonsing_inv_mul _ (hH _), transpose_one,
    one_kronecker_one, ← Pi.one_def, blockDiagonal_one, submatrix_one_equiv]

abbrev at' (σ : Emb p K) (g : GL (Fin N) K) : Matrix (Fin N) (Fin N) ℂ_[p] := g.1.map (embIn ℂ_[p] σ)

theorem det_at (σ : Emb p K) (g : GL (Fin N) K) : (at' σ g).det = embIn ℂ_[p] σ g.det := (RingHom.map_det _ _).symm

theorem det_at_ne (σ : Emb p K) (g : GL (Fin N) K) : (at' σ g).det ≠ 0 :=
  det_at σ g ▸ (map_ne_zero _).2 (Units.ne_zero _)

theorem indep_emb : LinearIndependent ℂ_[p] fun σ : Emb p K => ⇑(embIn ℂ_[p] σ) :=
  (linearIndependent_monoidHom K ℂ_[p]).comp (fun σ : Emb p K => (embIn ℂ_[p] σ).toMonoidHom) fun _ _ e =>
    AlgHom.ext fun x => (algebraMap (PadicAlgCl p) ℂ_[p]).injective (DFunLike.congr_fun e x)

theorem indep [Fintype V] (le : Q2 p ≤ K) {b : ι → K} (hb : ∀ k, ∃ c : ι → Q2 p, ∑ i, inclusion le (c i) * b i = k)
    {e : V → Emb p K} (he : Injective e) {s} (hs : ∀ a, side (e a) = s) :
    LinearIndependent ℂ_[p] fun a j => embIn ℂ_[p] (e a) (b j) := by
  choose c hc using hb
  refine .of_comp (mulVecLin (.of fun k j => e2 s (c k j))) ?_
  convert indep_emb.comp e he using 1
  ext a k
  refine Eq.trans ?_ (congrArg (embIn ℂ_[p] (e a)) (hc k))
  simp only [map_sum, map_mul, embIn_inclusion, hs]; rfl

theorem exists_repr {k Q L : Type} [Field k] [Field Q] [Field L] [Algebra k Q] [Algebra k L] [FiniteDimensional k L]
    (f : Q →ₐ[k] L) : ∃ (m : ℕ) (b : Fin (m + 1) → L) (r : L ≃ₗ[k] Fin (m + 1) → Q),
      (∀ x, ∑ i, f (r x i) * b i = x) ∧ Module.finrank k L = Module.finrank k Q * (m + 1) := by
  algebraize [f.toRingHom]
  have := FiniteDimensional.right k Q L
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (Module.finrank_pos (R := Q) (M := L))
  have b := Module.finBasisOfFinrankEq Q L hm
  exact ⟨m, b, b.equivFun.restrictScalars k, b.sum_equivFun, by rw [← hm, Module.finrank_mul_finrank]⟩

variable (𝔈) in
theorem nonempty (le : Q2 p ≤ K) : Nonempty (Model 𝔈 K) := by
  obtain ⟨m, b, r, hr, rank⟩ := exists_repr (inclusion le)
  have h (s) : Fintype.card {σ : Emb p K // side σ = s} ≤ m + 1 := by
    simpa using (indep (V := {σ : Emb p K // side σ = s}) le (fun k => ⟨_, hr k⟩) Subtype.val_injective
      Subtype.prop).fintype_card_le_finrank
  have tot := Fintype.card_congr (Equiv.sigmaFiberEquiv fun σ : Emb p K => side σ)
  rw [Fintype.card_sigma, Fintype.sum_bool, AlgHom.card, rank, finrank_unramifiedQuadratic] at tot
  have e (s) : Fin (m + 1) ≃ {σ : Emb p K // side σ = s} :=
    (Fintype.equivFinOfCardEq (by have := h true; have := h false; cases s <;> omega)).symm
  exact ⟨le, m, b, r, hr, (Equiv.sigmaEquivProd _ _).symm.trans ((Equiv.sigmaCongrRight e).trans (.sigmaFiberEquiv _)),
    fun s i => (e s i).2⟩

end LocalModelProperties

namespace Model
open LocalModelProperties
variable (F : Model 𝔈 K) (s : Bool)

theorem finrank_eq : Module.finrank ℚ_[p] K = 2 * F.a := by simpa using (Fintype.card_congr F.emb).symm

theorem repr_eq_iff {k c} : F.repr k = c ↔ ∑ i, inclusion F.le (c i) * F.b i = k := by
  obtain ⟨k', rfl⟩ := F.repr.surjective c
  rw [F.sum_repr, F.repr.injective.eq_iff, eq_comm]

theorem repr_inclusion_mul (c k) : F.repr (inclusion F.le c * k) = fun i => c * F.repr k i :=
  F.repr_eq_iff.2 (by simp only [map_mul, mul_assoc, ← Finset.mul_sum, F.sum_repr])

theorem repr_b (j) : F.repr (F.b j) = fun i => if i = j then 1 else 0 := F.repr_eq_iff.2 (by simp)

theorem sum_embIn_repr (σ : Emb p K) (k) : ∑ i, embIn ℂ_[p] σ (F.b i) * e2 (side σ) (F.repr k i) = embIn ℂ_[p] σ k := by
  simpa only [map_sum, map_mul, embIn_inclusion, mul_comm] using congrArg (embIn ℂ_[p] σ) (F.sum_repr k)

def vecHomeo : Matrix (Fin N) (Fin N) K ≃ₜ (F.Idx N → Q2 p) where
  toFun := F.vec
  invFun x := .of fun r c => F.repr.symm fun i => x (i, r, c)
  left_inv k := Matrix.ext fun r c => F.repr.symm_apply_apply (k r c)
  right_inv _ := funext fun i => congrFun (F.repr.apply_symm_apply _) i.1
  continuous_toFun := continuous_pi fun i =>
    (continuous_apply i.1).comp (F.repr.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.matrix_elem _ _))
  continuous_invFun := continuous_matrix fun _ _ =>
    F.repr.symm.toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop)

theorem vec_bijective : Bijective (F.vec (N := N)) := F.vecHomeo.bijective

theorem mulMat_vec (g h k : Matrix (Fin N) (Fin N) K) : (F.mulMat g h).mulVec (F.vec k) = F.vec (g * k * h) := by
  funext ⟨i, r, c⟩
  simp only [mulVec, dotProduct, mulMat, vec, of_apply, Fintype.sum_prod_type_right, Matrix.mul_apply, Finset.sum_mul,
    map_sum, Finset.sum_apply]
  refine Fintype.sum_congr _ _ fun c' => Fintype.sum_congr _ _ fun r' => ?_
  conv_rhs => rw [← F.sum_repr (k r' c'), Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_apply]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [mul_left_comm, mul_assoc (inclusion _ _), repr_inclusion_mul, mul_comm]

theorem mulMat_one : F.mulMat (N := N) 1 1 = 1 :=
  ext_iff_mulVec.2 (F.vec_bijective.2.forall.2 fun k => by simp [mulMat_vec])

theorem mulMat_mul (g g' h h' : Matrix (Fin N) (Fin N) K) : F.mulMat g h * F.mulMat g' h' = F.mulMat (g * g') (h' * h) :=
  ext_iff_mulVec.2 (F.vec_bijective.2.forall.2 fun k => by simp only [← mulVec_mulVec, mulMat_vec, mul_assoc])

def mulGL (g h : GL (Fin N) K) : GL (F.Idx N) (Q2 p) :=
  ⟨F.mulMat g.1 h.1, F.mulMat g⁻¹.1 h⁻¹.1, by rw [mulMat_mul, g.mul_inv, h.inv_mul, mulMat_one],
    by rw [mulMat_mul, g.inv_mul, h.mul_inv, mulMat_one]⟩

theorem isUnit_mulMat (g h : GL (Fin N) K) : IsUnit (F.mulMat g.1 h.1) := (F.mulGL g h).isUnit

theorem continuous_mulGL : Continuous fun g : GL (Fin N) K × GL (Fin N) K => F.mulGL g.1 g.2 := by
  have c {g h : GL (Fin N) K × GL (Fin N) K → GL (Fin N) K} (hg : Continuous g) (hh : Continuous h) :
      Continuous fun x => F.mulMat (g x).1 (h x).1 := continuous_matrix fun i j => (continuous_apply i.1).comp <|
    F.repr.toLinearMap.continuous_of_finiteDimensional.comp <|
      (((Units.continuous_val.comp hg).matrix_elem _ _).mul continuous_const).mul ((Units.continuous_val.comp hh).matrix_elem _ _)
  exact Units.continuous_iff.2 ⟨c continuous_fst continuous_snd, c continuous_fst.inv continuous_snd.inv⟩

theorem mulMat_smul (c : K) (g h : Matrix (Fin N) (Fin N) K) : F.mulMat (c • g) h = F.mulMat g (c • h) :=
  Matrix.ext fun i j => congrArg (F.repr · i.1) (by simp only [Matrix.smul_apply, smul_eq_mul]; ring)

theorem mulMat_zpow (n : ℤ) : F.mulMat (N := N) ((p : K) ^ n • 1) 1 = .diagonal fun _ => (p : Q2 p) ^ n :=
  ext_iff_mulVec.2 (F.vec_bijective.2.forall.2 fun k => funext fun i => by
    rw [mulMat_vec, mulVec_diagonal]
    simpa [vec] using congrFun (F.repr_inclusion_mul (p ^ n) (k i.2.1 i.2.2)) i.1)

theorem coord_lin (σ : Emb p K) (g h : Matrix (Fin N) (Fin N) K) (x) :
    F.coord s σ (𝔈.lin (F.mulMat g h) x) = g.map (embIn ℂ_[p] σ) * F.coord s σ x * h.map (embIn ℂ_[p] σ) := by
  ext r c
  have : F.l σ (fun i => 𝔈.lin (F.mulMat g h) x (i, r, c)) =
      ∑ j : F.Idx N, embIn ℂ_[p] σ (g r j.2.1 * F.b j.1 * h j.2.2 c) * 𝔈.q (side σ) (x j) := by
    simp only [l, Curve.lin, map_sum, 𝔈.q_smul, Finset.mul_sum, mulMat, of_apply]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, sum_embIn_repr]
  rw [coord, of_apply, this]
  simp only [coord, l, of_apply, Fintype.sum_prod_type_right, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, map_mul,
    Matrix.map_apply]
  exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring

theorem coord_eq_sum (σ : Emb p K) (x) (r c : Fin N) :
    F.coord s σ x r c = ∑ i, embIn ℂ_[p] σ (F.b i) * 𝔈.coord s (side σ) (x (i, r, c)) := by
  simp only [coord, l, of_apply, Curve.coord, Finset.mul_sum, mul_left_comm]

theorem coord_pt (σ : Emb p K) (k : Matrix (Fin N) (Fin N) K) :
    F.coord s σ (F.pt s k) = if side σ = s then 0 else k.map (embIn ℂ_[p] σ) := by
  ext r c
  simp only [coord_eq_sum, pt, Curve.pt, Curve.coord_smul_ξ, vec]
  split_ifs <;> simp [sum_embIn_repr]

theorem coord_mem (σ : Emb p K) (r c : Fin N) : (fun x => F.coord s σ x r c) ∈ (𝔈.disc (F.Idx N)).hol := by
  simp only [coord_eq_sum]
  rw [← Finset.sum_fn]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (Disc.const_mem (Subring.mem_top _)) (𝔈.coord_mem s _ (i, r, c))

theorem pull_one : F.pull (N := N) 1 1 = 1 := by rw [pull, Units.val_one, mulMat_one, 𝔈.pull_one]

theorem pull_pull (g g' h h' : GL (Fin N) K) (α) : F.pull g' h' (F.pull g h α) = F.pull (g * g') (h' * h) α := by
  simp only [pull, Units.val_mul, ← mulMat_mul, 𝔈.pull_mul (F.isUnit_mulMat g h) (F.isUnit_mulMat g' h')]; rfl

theorem continuous_pull (α : M p (F.Idx N)) : Continuous fun g : GL (Fin N) K × GL (Fin N) K => F.pull g.1 g.2 α :=
  ((𝔈.continuous_pull α).comp F.continuous_mulGL :)

def jac (N : ℕ) : Matrix (F.Idx N) (F.Idx N) ℂ_[p] :=
  .of fun i j => if i.2 = j.2 then embIn ℂ_[p] (F.emb (s, i.1)) (F.b j.1) else 0

theorem det_jac_ne_zero : (F.jac s N).det ≠ 0 := by
  have u : IsUnit (Matrix.of fun i j => embIn ℂ_[p] (F.emb (s, i)) (F.b j)) := linearIndependent_rows_iff_isUnit.1
    (indep F.le (fun k => ⟨_, F.sum_repr k⟩) (F.emb.injective.comp (Prod.mk_right_injective s)) (F.side_emb s))
  rw [show F.jac s N = blockDiagonal fun _ => .of fun i j => embIn ℂ_[p] (F.emb (s, i)) (F.b j) from rfl, det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.2 fun _ _ => ((isUnit_iff_isUnit_det _).1 u).ne_zero

theorem coord_eq_jac : (fun (i : F.Idx N) x => F.coord s (F.emb (s, i.1)) x i.2.1 i.2.2) =
    fun i => ∑ j, F.jac s N i j • fun x : F.Idx N → 𝔈.X => 𝔈.coord s s (x j) := by
  ext i x
  rw [Fintype.sum_prod_type]; simp [coord_eq_sum, jac]

theorem isZeros : (𝔈.disc (F.Idx N)).IsZeros (fun i x => F.coord s (F.emb (s, i.1)) x i.2.1 i.2.2) (F.pt s) := by
  rw [coord_eq_jac]
  exact (isZeros_lin (𝔈.isZeros s) (F.det_jac_ne_zero s)).comp F.vecHomeo

abbrev Ok (Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]) (g : (F.Idx N → 𝔈.X) → ℂ_[p]) : Prop :=
  (𝔈.disc (F.Idx N)).IsRationalFractionData (fun i x => F.coord s (F.emb (s, i.1)) x i.2.1 i.2.2) (F.pt s) Ψ g

variable {F s}

theorem cls_eq {Ψ g} (h : 𝔈.Ok s Ψ g) (P : MvPolynomial (F.Idx N) ℂ_[p]) :
    F.cls s (Ψ ∘ F.vec) g P = (F.jac s N).det⁻¹ • 𝔈.cls s Ψ g (linSubst (F.jac s N)⁻¹.transpose P) := by
  have d := F.det_jac_ne_zero (N := N) s
  rw [Curve.cls, ← h.dfrac_linSubst _ d, inv_smul_smul₀ d, linSubst_cancel (mul_nonsing_inv _ d.isUnit),
    ← dfrac_comp _ _ _ _ _ F.vec_bijective.2, cls, coord_eq_jac]; rfl

theorem lin_mulMat_pt (g h k : Matrix (Fin N) (Fin N) K) : 𝔈.lin (F.mulMat g h) (F.pt s k) = F.pt s (g * k * h) := by
  rw [pt, 𝔈.lin_pt, mulMat_vec, pt]

theorem ok_comp_mulMat {Ψ w} (ok : F.Ok s Ψ w) (g h : GL (Fin N) K) :
    F.Ok s (fun k => Ψ (g.1 * k * h.1)) (w ∘ 𝔈.lin (F.mulMat g.1 h.1)) := by
  let e : Matrix (Fin N) (Fin N) K ≃ₜ Matrix (Fin N) (Fin N) K := ⟨g.mulLeft.trans h.mulRight,
    (continuous_const.mul continuous_id).mul continuous_const, continuous_const.mul (continuous_id.mul continuous_const)⟩
  refine ⟨ok.zeros, ok.smooth.comp_continuous e.continuous, ok.compact.comp_homeomorph e,
    Disc.ratOn_mono ?_ ((𝔈.isAdic_lin (F.isUnit_mulMat g h)).1.comp_mem_ratOn ok.rat)⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨_, hk, (lin_mulMat_pt ..).symm⟩

theorem pull_cls {Ψ w} (ok : F.Ok s Ψ w) (g h : GL (Fin N) K) (P) :
    letI B := blk (fun i => (at' (F.emb (s, i)) g)⁻¹) fun i => (at' (F.emb (s, i)) h)⁻¹
    F.pull g h (F.cls s Ψ w P) =
      B.det • F.cls s (fun k => Ψ (g.1 * k * h.1)) (w ∘ 𝔈.lin (F.mulMat g.1 h.1)) (linSubst Bᵀ P) := by
  have inv := blk_mul_inv (fun i => (det_at_ne (F.emb (s, i)) g).isUnit) fun i => (det_at_ne (F.emb (s, i)) h).isUnit
  have d := det_ne_zero_of_right_inverse inv
  have ok' := ok_comp_mulMat ok g h
  have e : (fun i : F.Idx N => (fun x => F.coord s (F.emb (s, i.1)) x i.2.1 i.2.2) ∘ 𝔈.lin (F.mulMat g.1 h.1)) =
      fun i => ∑ j, blk (fun i => at' (F.emb (s, i)) g) (fun i => at' (F.emb (s, i)) h) i j •
        fun x => F.coord s (F.emb (s, j.1)) x j.2.1 j.2.2 := by
    ext i x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [sum_blk _ _ fun j => F.coord s (F.emb (s, j)) x, coord_lin]
  rw [cls, cls, ← ok'.dfrac_linSubst _ d, smul_smul, mul_comm, ← det_mul, inv, det_one, one_smul, linSubst_cancel inv, ← e]
  exact ok.pull_dfrac P (s := fun k => g.1 * k * h.1) (𝔈.isAdic_lin (F.isUnit_mulMat g h)) (funext (lin_mulMat_pt _ _))
    ⟨by rw [e]; exact isZeros_lin ok.zeros d, ok'.smooth, ok'.compact, ok'.rat⟩

end Model
end ArtinSoluble.L.Loc
