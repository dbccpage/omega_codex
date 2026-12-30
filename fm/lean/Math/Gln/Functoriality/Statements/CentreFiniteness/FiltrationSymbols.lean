import Gln.Functoriality.Statements.CentreFiniteness.Defs
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.A
open AutomorphicRepresentation AutomorphicRepComparison.Z
section alg
variable {B : Type} [Ring B] [Algebra ℂ B] {ι : Type} (e : ι → B)
abbrev Sp : Submodule ℂ B := Submodule.span ℂ (Set.range e)
theorem low_mono {i j : ℕ} (h : i ≤ j) : Low e i ≤ Low e j :=
  iSup₂_le fun k hk => le_iSup₂_of_le (f := fun k (_ : k < j) => Sp e ^ k) k (lt_of_lt_of_le hk h) le_rfl
theorem pow_le_low {k d : ℕ} (h : k < d) : Sp e ^ k ≤ Low e d :=
  le_iSup₂_of_le (f := fun k (_ : k < d) => Sp e ^ k) k h le_rfl
theorem low_zero : Low e 0 = ⊥ := by simp [Low]
theorem low_mul (i j : ℕ) : Low e i * Low e (j + 1) ≤ Low e (i + j) := by
  unfold Low
  simp only [Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun k => iSup_le fun hk => iSup_le fun l => iSup_le fun hl => ?_
  rw [← pow_add]
  exact pow_le_low e (by omega)
theorem low_mul' (i j : ℕ) : Low e (i + 1) * Low e j ≤ Low e (i + j) := by
  unfold Low
  simp only [Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun k => iSup_le fun hk => iSup_le fun l => iSup_le fun hl => ?_
  rw [← pow_add]
  exact pow_le_low e (by omega)
theorem low_succ {d : ℕ} {b : B} (h : b ∈ Low e (d + 1)) : ∃ l ∈ Low e d, ∃ v ∈ Sp e ^ d, l + v = b := by
  have : Low e (d + 1) ≤ Low e d ⊔ Sp e ^ d := iSup₂_le fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with l | l
    · exact le_sup_of_le_left (pow_le_low e l)
    · rw [l]; exact le_sup_right
  exact Submodule.mem_sup.1 (this h)
theorem adj_low {b : B} (h : b ∈ Algebra.adjoin ℂ (Set.range e)) : ∃ d, b ∈ Low e d := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨2, pow_le_low e (k := 1) (by omega) ?_⟩
    rw [pow_one]
    exact Submodule.subset_span hx
  | algebraMap c =>
    refine ⟨1, pow_le_low e (k := 0) (by omega) ?_⟩
    rw [pow_zero]
    exact Submodule.algebraMap_mem c
  | add x y _ _ hx hy =>
    obtain ⟨i, a⟩ := hx
    obtain ⟨j, b⟩ := hy
    exact ⟨i + j, add_mem (low_mono e (by omega) a) (low_mono e (by omega) b)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, a⟩ := hx
    obtain ⟨j, b⟩ := hy
    exact ⟨i + j, low_mul e i j (Submodule.mul_mem_mul a (low_mono e (by omega) b))⟩
theorem sp_eq : (GeneratorSymbolSpan e).map (AlgHom.fst ℂ B (MvPolynomial ι ℂ)).toLinearMap = Sp e := by
  rw [GeneratorSymbolSpan, Submodule.map_span, ← Set.range_comp]
  rfl
theorem ex_sym {d : ℕ} {b : B} (h : b ∈ Sp e ^ d) : ∃ p, (b, p) ∈ GeneratorSymbolSpan e ^ d := by
  rw [← sp_eq, ← Submodule.map_pow] at h
  obtain ⟨⟨x, p⟩, hx, rfl⟩ := h
  exact ⟨p, hx⟩
theorem fst_mem {d : ℕ} {x : B × MvPolynomial ι ℂ} (h : x ∈ GeneratorSymbolSpan e ^ d) : x.1 ∈ Sp e ^ d := by
  rw [← sp_eq, ← Submodule.map_pow]
  exact ⟨x, h, rfl⟩
theorem fst_mem1 {x : B × MvPolynomial ι ℂ} (h : x ∈ GeneratorSymbolSpan e) : x.1 ∈ Sp e := by
  rw [← sp_eq]
  exact ⟨x, h, rfl⟩
theorem sym_one {x : B × MvPolynomial ι ℂ} (h : x ∈ GeneratorSymbolSpan e) : x.2.IsHomogeneous 1 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact isHomogeneous_X ℂ i
  | zero => exact isHomogeneous_zero _ _ _
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact (homogeneousSubmodule ι ℂ 1).smul_mem c hx
theorem sym_hom (d : ℕ) : ∀ x ∈ GeneratorSymbolSpan e ^ d, x.2.IsHomogeneous d := by
  induction d with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨c, rfl⟩ := hx
    exact isHomogeneous_C _ c
  | succ d ih =>
    intro x hx
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn => exact (ih m hm).mul (sym_one e hn)
    | add x _ y _ hx hy => exact hx.add hy
theorem isHomogeneous_of_symbol {d : ℕ} {b : B} {p} (h : HasSymbol₂ e d b p) : p.IsHomogeneous d := by
  obtain ⟨b', h, -⟩ := h
  exact sym_hom e d _ h
theorem exists_symbol_of_mem_filtration {d : ℕ} {b : B} (h : b ∈ Low e (d + 1)) : ∃ p, HasSymbol₂ e d b p := by
  obtain ⟨l, hl, v, hv, rfl⟩ := low_succ e h
  obtain ⟨p, hp⟩ := ex_sym e hv
  exact ⟨p, v, hp, by simpa using hl⟩
theorem mem_filtration_of_symbol {d : ℕ} {b : B} {p} (h : HasSymbol₂ e d b p) : b ∈ Low e (d + 1) := by
  obtain ⟨b', h, l⟩ := h
  have a := pow_le_low e (Nat.lt_succ_self d) (fst_mem e h)
  have := add_mem (low_mono e (Nat.le_succ d) l) a
  simpa using this
theorem symbol_zero₂ (d : ℕ) : HasSymbol₂ e d (0 : B) 0 := ⟨0, zero_mem (GeneratorSymbolSpan e ^ d), by simp⟩
theorem filtration_symbol_add {d : ℕ} {b c : B} {p q} (h : HasSymbol₂ e d b p) (k : HasSymbol₂ e d c q) : HasSymbol₂ e d (b + c) (p + q) := by
  obtain ⟨b', h, l⟩ := h
  obtain ⟨c', k, m⟩ := k
  refine ⟨b' + c', add_mem h k, ?_⟩
  have := add_mem l m
  rwa [show b - b' + (c - c') = b + c - (b' + c') by abel] at this
theorem filtration_symbol_smul {d : ℕ} {b : B} {p} (t : ℂ) (h : HasSymbol₂ e d b p) : HasSymbol₂ e d (t • b) (t • p) := by
  obtain ⟨b', h, l⟩ := h
  refine ⟨t • b', (GeneratorSymbolSpan e ^ d).smul_mem t h, ?_⟩
  rw [← smul_sub]
  exact (Low e d).smul_mem t l
theorem filtration_symbol_one : HasSymbol₂ e 0 (1 : B) 1 :=
  ⟨1, by rw [pow_zero]; exact Submodule.one_le.1 le_rfl, by simp⟩
theorem filtration_symbol_mul {i j : ℕ} {b c : B} {p q} (h : HasSymbol₂ e i b p) (k : HasSymbol₂ e j c q) : HasSymbol₂ e (i + j) (b * c) (p * q) := by
  have hc := mem_filtration_of_symbol e k
  obtain ⟨b', h, l⟩ := h
  obtain ⟨c', k, m⟩ := k
  refine ⟨b' * c', ?_, ?_⟩
  · rw [pow_add]
    exact Submodule.mul_mem_mul h k
  · have a := low_mul e i j (Submodule.mul_mem_mul l hc)
    have b2 := low_mul' e i j (Submodule.mul_mem_mul (pow_le_low e (Nat.lt_succ_self i) (fst_mem e h)) m)
    have := add_mem a b2
    rwa [show (b - b') * c + (b', q).1 * (c - c') = b * c - b' * c' by simp only [sub_mul, mul_sub]; abel] at this
theorem pow_stable {R : Type} [Ring R] [Algebra ℂ R] (W : Submodule ℂ R) (Φ : R →ₐ[ℂ] R) (h : ∀ x ∈ W, Φ x ∈ W)
    (d : ℕ) {x : R} (hx : x ∈ W ^ d) : Φ x ∈ W ^ d := by
  have a : W.map Φ.toLinearMap ≤ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have b : (W ^ d).map Φ.toLinearMap ≤ W ^ d := by
    rw [Submodule.map_pow]
    exact pow_le_pow_left' a d
  exact b ⟨x, hx, rfl⟩
theorem low_map (φ : B →ₐ[ℂ] B) (h : ∀ x ∈ Sp e, φ x ∈ Sp e) (d : ℕ) {x : B} (hx : x ∈ Low e d) : φ x ∈ Low e d := by
  have : Low e d ≤ (Low e d).comap φ.toLinearMap := iSup₂_le fun k hk y hy =>
    pow_le_low e hk (pow_stable _ φ h k hy)
  exact this hx
theorem inv_sym (F : IsSymbolFaithful e) (φ : B →ₐ[ℂ] B) (ψ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ)
    (hv : ∀ i, (φ (e i), ψ (X i)) ∈ GeneratorSymbolSpan e) {d : ℕ} {b : B} {p} (hs : HasSymbol₂ e d b p) (hb : φ b = b) : ψ p = p := by
  obtain ⟨b', h1, h2⟩ := hs
  have st : ∀ x ∈ GeneratorSymbolSpan e, (φ.prodMap ψ) x ∈ GeneratorSymbolSpan e := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hv i
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul c x _ hx => simpa using (GeneratorSymbolSpan e).smul_mem c hx
  have sv : ∀ x ∈ Sp e, φ x ∈ Sp e := by
    intro x hx
    rw [← sp_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact fst_mem1 e (st y hy)
  have h3 := pow_stable _ _ st d h1
  have h4 := sub_mem h1 h3
  have l := sub_mem (low_map e φ sv d h2) h2
  have : (p - ψ p) = 0 := F d (b' - φ b') (p - ψ p) h4 (by
    rw [map_sub, hb] at l
    rwa [show b - φ b' - (b - b') = b' - φ b' by abel] at l)
  exact (sub_eq_zero.1 this).symm
end alg
end AutomorphicRepComparison.Z.A
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.A
open AutomorphicRepresentation AutomorphicRepComparison.Z
section cd
variable {B : Type} [Ring B] [Algebra ℂ B] {n : ℕ}
def cj (r s : B) (h1 : r * s = 1) (h2 : s * r = 1) : B →ₐ[ℂ] B where
  toFun x := r * x * s
  map_one' := by simpa using h1
  map_mul' x y := by
    calc r * (x * y) * s = r * x * 1 * y * s := by simp only [mul_one, mul_assoc]
      _ = r * x * s * (r * y * s) := by rw [← h2]; simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' c := by
    rw [← Algebra.commutes, mul_assoc, h1, mul_one]
theorem innerConjugation_apply (r s : B) (h1 : r * s = 1) (h2 : s * r = 1) (x : B) : cj r s h1 h2 x = r * x * s := rfl
theorem map_capelliDet (f : B →ₐ[ℂ] B) (E : Fin n → Fin n → B) (u : ℂ) :
    f (RamanujanSelberg.capelliColumnDet E u) = RamanujanSelberg.capelliColumnDet (fun a b => f (E a b)) u := by
  rw [RamanujanSelberg.capelliColumnDet, map_sum, RamanujanSelberg.capelliColumnDet]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp, map_add]
  split_ifs <;> simp
theorem cpol_coeff_mem_of_cdet_mem (E : Fin n → Fin n → B) (N : Submodule ℂ B) (h : ∀ u, RamanujanSelberg.capelliColumnDet E u ∈ N) (i : ℕ) :
    (Cen.capelliPolynomial E).coeff i ∈ N := by
  refine Cen.coef_mem N ((Cen.capelliPolynomial E).natDegree + i + 1) (fun i => (Cen.capelliPolynomial E).coeff i) (fun u => ?_) (by omega)
  have := h u
  rw [Cen.cdet_eq_eval_cpol, Polynomial.eval₂_eq_sum_range' _ (n := (Cen.capelliPolynomial E).natDegree + i + 1) (by omega)] at this
  convert this using 2 with j
  rw [← map_pow, RingHom.id_apply, ← Algebra.commutes, ← Algebra.smul_def]
end cd
section act
variable {T : Type} {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A]
def tr (h : GL (Fin n) A) : GL (Fin n) A where
  val := h.val.transpose
  inv := h⁻¹.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
theorem tr_inv (h : GL (Fin n) A) : (tr h)⁻¹.val = h⁻¹.val.transpose := rfl
def psi (χ : T → A →ₐ[ℝ] ℂ) (h : GL (Fin n) A) : MvPolynomial (MatrixTupleIndex T n) ℂ →ₐ[ℂ] MvPolynomial (MatrixTupleIndex T n) ℂ :=
  aeval fun i => ∑ c, ∑ d, (χ i.1 (h.val c i.2.1) * χ i.1 (h⁻¹.val i.2.2 d)) • X (i.1, c, d)
theorem eval_aeval_mvPolynomial₂ {ι κ : Type} (f : κ → ℂ) (g : ι → MvPolynomial κ ℂ) (p : MvPolynomial ι ℂ) :
    eval f (aeval g p) = eval (fun i => eval f (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]
theorem matrixEval_conjugation (χ : T → A →ₐ[ℝ] ℂ) (h : GL (Fin n) A) (p : MvPolynomial (MatrixTupleIndex T n) ℂ) (ξ : T → Matrix (Fin n) (Fin n) ℂ) :
    evalMatrixTuple (psi χ (tr h) p) ξ = evalMatrixTuple p fun τ => (GeneralLinearGroup.map (χ τ : A →+* ℂ) h).val * ξ τ *
      (GeneralLinearGroup.map (χ τ : A →+* ℂ) h)⁻¹.val := by
  rw [evalMatrixTuple, psi, eval_aeval_mvPolynomial₂, evalMatrixTuple]
  congr 2
  funext i
  obtain ⟨τ, a, b⟩ := i
  simp only [map_sum, smul_eval, eval_X, Matrix.mul_apply, tr_inv, Finset.sum_mul, ← map_inv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp [tr, GeneralLinearGroup.map]
  ring
end act
end AutomorphicRepComparison.Z.A
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.A
open AutomorphicRepresentation AutomorphicRepComparison.Z
section sym
variable {B : Type} [Ring B] [Algebra ℂ B] {ι : Type}
def SymbolsOfOrder (e : ι → B) (C : Subalgebra ℂ B) (d : ℕ) : Submodule ℂ (MvPolynomial ι ℂ) where
  carrier := {p | ∃ c ∈ C, HasSymbol₂ e d c p}
  add_mem' := by
    rintro p q ⟨b, hb, h⟩ ⟨c, hc, k⟩
    exact ⟨b + c, add_mem hb hc, filtration_symbol_add e h k⟩
  zero_mem' := ⟨0, zero_mem _, symbol_zero₂ e d⟩
  smul_mem' := by
    rintro t p ⟨b, hb, h⟩
    exact ⟨t • b, C.smul_mem hb t, filtration_symbol_smul e t h⟩
def rc {G : Type} [Group G] (ρ : G →* B) (h : G) : B →ₐ[ℂ] B :=
  cj (ρ h) (ρ h⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])
theorem rc_apply {G : Type} [Group G] (ρ : G →* B) (h : G) (x : B) : rc ρ h x = ρ h * x * ρ h⁻¹ := rfl
theorem rc_fix {G : Type} [Group G] (ρ : G →* B) (h : G) {x : B} (c : ρ h * x = x * ρ h) : rc ρ h x = x := by
  rw [rc_apply, c, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
theorem comm_of_fix {G : Type} [Group G] (ρ : G →* B) (h : G) {x : B} (c : rc ρ h x = x) : ρ h * x = x * ρ h := by
  conv_rhs => rw [← c]
  rw [rc_apply, mul_assoc (ρ h * x), ← map_mul, inv_mul_cancel, map_one, mul_one]
end sym
section main
variable {B : Type} [Ring B] [Algebra ℂ B] {T : Type} {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A]
  {χ : T → A →ₐ[ℝ] ℂ} {E : T → Fin n → Fin n → B} {ρ : GL (Fin n) A →* B}
theorem rc_E {h : GL (Fin n) A} (cn : Conj χ E h (ρ h)) (τ : T) (a b : Fin n) :
    rc ρ h (E τ a b) = ∑ c, ∑ d, (χ τ (h.val c a) * χ τ (h⁻¹.val b d)) • E τ c d := by
  rw [rc_apply, cn τ a b, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
theorem commute_capelliDet_of_conj (gl : ∀ τ, UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations (E τ)) (cn : ∀ h, Conj χ E h (ρ h)) (τ : T) (u : ℂ) (h : GL (Fin n) A) :
    ρ h * RamanujanSelberg.capelliColumnDet (E τ) u = RamanujanSelberg.capelliColumnDet (E τ) u * ρ h := by
  refine comm_of_fix ρ h ?_
  rw [map_capelliDet]
  have := (RamanujanSelberg.capAlg n B (E τ) u (gl τ)).2 (GeneralLinearGroup.map (χ τ : A →+* ℂ) h)
  rw [← this]
  congr 1
  funext a b
  rw [rc_E (cn h)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp [GeneralLinearGroup.map]
theorem rc_psi {h : GL (Fin n) A} (cn : Conj χ E h (ρ h)) (i : MatrixTupleIndex T n) :
    (rc ρ h (unc E i), psi χ h (X i)) ∈ GeneratorSymbolSpan (unc E) := by
  obtain ⟨τ, a, b⟩ := i
  have : (rc ρ h (unc E (τ, a, b)), psi χ h (X (τ, a, b))) = ∑ c, ∑ d, (χ τ (h.val c a) * χ τ (h⁻¹.val b d)) •
      ((unc E (τ, c, d), X (τ, c, d)) : B × MvPolynomial (MatrixTupleIndex T n) ℂ) := by
    have e : unc E (τ, a, b) = E τ a b := rfl
    rw [e, rc_E cn, psi, aeval_X]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, unc]
    · simp [Prod.snd_sum]
  rw [this]
  exact sum_mem fun c _ => sum_mem fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end main
theorem zA : AlgebraicCentreImplication := by
  intro z1 z2 z3a z3c B _ _ T _ n A _ _ χ E ρ sp gl br fa cn
  have p1 := commute_capelliDet_of_conj gl cn
  refine ⟨p1, ?_⟩
  intro b hb hcomm
  let C := Algebra.adjoin ℂ {c | ∃ τ u, c = RamanujanSelberg.capelliColumnDet (E τ) u}
  have Cc : ∀ c ∈ C, ∀ h, ρ h * c = c * ρ h := by
    intro c hc h
    have : C ≤ Subalgebra.centralizer ℂ (Set.range ρ) := Algebra.adjoin_le (by
      rintro _ ⟨τ, u, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ ⟨h, rfl⟩
      exact p1 τ u h)
    exact (Subalgebra.mem_centralizer_iff ℂ).1 (this hc) _ ⟨h, rfl⟩
  have hch : ∀ τ k, k ≤ n → chp n τ k ∈ SymbolsOfOrder (unc E) C k := fun τ k hk =>
    ⟨_, cpol_coeff_mem_of_cdet_mem (E τ) (Subalgebra.toSubmodule C) (fun u => Algebra.subset_adjoin ⟨τ, u, rfl⟩) _, z3c B T n E τ k hk⟩
  have hall : ∀ d p, p.IsHomogeneous d → (∀ g, InvAt p g) → p ∈ SymbolsOfOrder (unc E) C d :=
    z1 T n (SymbolsOfOrder (unc E) C) ⟨1, one_mem _, filtration_symbol_one _⟩
      (fun i j p ⟨b, hb, h⟩ q ⟨c, hc, k⟩ => ⟨b * c, mul_mem hb hc, filtration_symbol_mul _ h k⟩)
      (fun d p ⟨b, hb, h⟩ => isHomogeneous_of_symbol _ h) hch
  have ind : ∀ d b, b ∈ Low (unc E) d → (∀ h, ρ h * b = b * ρ h) → b ∈ C := by
    intro d
    induction d with
    | zero =>
      intro b hb _
      rw [low_zero, Submodule.mem_bot] at hb
      rw [hb]
      exact zero_mem _
    | succ d ih =>
      intro b hb hc
      obtain ⟨p, hp⟩ := exists_symbol_of_mem_filtration _ hb
      have inv : ∀ h : GL (Fin n) A, InvAt p fun τ => GeneralLinearGroup.map (χ τ : A →+* ℂ) h := by
        intro h ξ
        rw [← matrixEval_conjugation, inv_sym _ fa (rc ρ (tr h)) (psi χ (tr h)) (rc_psi (cn _)) hp (rc_fix ρ _ (hc _))]
      have hg := z2 T n A χ sp d p (isHomogeneous_of_symbol _ hp) inv
      obtain ⟨c, cC, hc'⟩ := hall d p (isHomogeneous_of_symbol _ hp) hg
      obtain ⟨b', h1, h2⟩ := hp
      obtain ⟨c', k1, k2⟩ := hc'
      have h3 : b' - c' ∈ Low (unc E) d := z3a B (MatrixTupleIndex T n) (unc E) br d _ (by simpa using sub_mem h1 k1)
      have h4 : b - c ∈ Low (unc E) d := by
        have := add_mem (sub_mem h2 k2) h3
        rwa [show b - b' - (c - c') + (b' - c') = b - c by abel] at this
      have := ih (b - c) h4 fun h => by rw [mul_sub, sub_mul, hc h, Cc c cC h]
      simpa using add_mem this cC
  obtain ⟨d, hd⟩ := adj_low _ hb
  exact ind d b hd hcomm
end AutomorphicRepComparison.Z.A
namespace AutomorphicRepComparison.Z
theorem zA : AlgebraicCentreImplication := A.zA
end AutomorphicRepComparison.Z
end
end
