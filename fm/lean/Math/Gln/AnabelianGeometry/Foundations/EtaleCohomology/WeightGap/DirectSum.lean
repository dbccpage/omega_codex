import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.TopModulusRoots
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.SchurLemma
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Traces.CharpolyRootsAnnihilate
noncomputable section
open Classical Matrix Kronecker
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution PushforwardCyclotomicCharacter
variable {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
def M (X : LadicGaloisSystem l A) : FractionFieldGaloisGroup A →* Matrix (Fin X.d) (Fin X.d) (PadicAlgCl l) := (Units.coeHom _).comp X.ρ
theorem M_eq (X : LadicGaloisSystem l A) (g) : (X.ρ g).val = M X g := rfl
theorem M_one {X : LadicGaloisSystem l A} {g} : X.ρ g = 1 ↔ M X g = 1 := Units.ext_iff
def rt (X : LadicGaloisSystem l A) (g : FractionFieldGaloisGroup A) : Multiset (PadicAlgCl l) := (M X g).charpoly.roots
theorem powerSum_eigenvalues_eq_trace_pow (X : LadicGaloisSystem l A) (g) (j : ℕ) : ps (rt X g) j = (M X (g ^ j)).trace := by rw [map_pow, TracePowersEigenvalues.mat_trace_pow]; rfl
theorem det_eq_prod_rt (X : LadicGaloisSystem l A) (g) : (M X g).det = (rt X g).prod := det_eq_prod_roots_charpoly _
theorem zero_notMem_system_eigenvalues (X : LadicGaloisSystem l A) (g) : 0 ∉ rt X g := fun h => (isUnits_det_units (X.ρ g)).ne_zero ((det_eq_prod_rt X g).trans (Multiset.prod_eq_zero h))
theorem card_system_eigenvalues (X : LadicGaloisSystem l A) (g) : (rt X g).card = X.d := by
  have := powerSum_eigenvalues_eq_trace_pow X g 0
  simpa [ps] using this
theorem system_eigenvalues_pow (X : LadicGaloisSystem l A) (g) (k : ℕ) : rt X (g ^ k) = (rt X g).map (· ^ k) :=
  ps_inj (zero_notMem_system_eigenvalues _ _) (by simp [zero_notMem_system_eigenvalues]) 0 fun n _ => by rw [ps_pow, powerSum_eigenvalues_eq_trace_pow, powerSum_eigenvalues_eq_trace_pow, pow_mul]
def HasGoodMatrixEntries {m n : Type} (f : FractionFieldGaloisGroup A → Matrix m n (PadicAlgCl l)) : Prop := ∀ i j, (fun g => f g i j) ∈ Gd l (FractionFieldGaloisGroup A)
theorem gm (X : LadicGaloisSystem l A) : HasGoodMatrixEntries (M X) := fun i j => ⟨X.cont i j, X.fin.imp fun _ h => ⟨h.1, fun g => h.2 g i j⟩⟩
theorem HasGoodMatrixEntries.const {m n : Type} (Y : Matrix m n (PadicAlgCl l)) : HasGoodMatrixEntries fun _ : FractionFieldGaloisGroup A => Y := fun i j => (Gd l (FractionFieldGaloisGroup A)).algebraMap_mem (Y i j)
theorem HasGoodMatrixEntries.mul {m n k : Type} [Fintype n] {f : FractionFieldGaloisGroup A → Matrix m n (PadicAlgCl l)} {f' : FractionFieldGaloisGroup A → Matrix n k (PadicAlgCl l)} (h : HasGoodMatrixEntries f) (h' : HasGoodMatrixEntries f') :
    HasGoodMatrixEntries fun g => f g * f' g := fun i j => by
  have := (Gd l (FractionFieldGaloisGroup A)).sum_mem (t := Finset.univ) fun s _ => mul_mem (h i s) (h' s j)
  convert this using 1; ext g; simp [mul_apply]
def mk {d : ℕ} (σ : FractionFieldGaloisGroup A →* Matrix (Fin d) (Fin d) (PadicAlgCl l)) (h : HasGoodMatrixEntries σ) : LadicGaloisSystem l A :=
  ⟨d, σ.toHomUnits, fun i j => (h i j).1, by
    choose E h1 h2 using fun p : Fin d × Fin d => (h p.1 p.2).2
    exact ⟨⨆ p, E p, inferInstance, fun g i j => le_iSup E (i, j) (h2 (i, j) g)⟩⟩
def pull (X : LadicGaloisSystem l A) (r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A) (h : Continuous r) : LadicGaloisSystem l B := ⟨X.d, X.ρ.comp r, fun i j => (X.cont i j).comp h, X.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
def dual (X : LadicGaloisSystem l A) : LadicGaloisSystem l A := mk ⟨⟨fun g => (M X g⁻¹)ᵀ, by simp⟩, fun a b => by simp⟩ fun i j => finiteExtensionValued_comp (gm X j i) continuous_inv
theorem M_dual (X : LadicGaloisSystem l A) (g) : M (dual X) g = (M X g⁻¹)ᵀ := rfl
theorem system_eigenvalues_dual (X : LadicGaloisSystem l A) (g) : rt (dual X) g = rt X g⁻¹ := congrArg Polynomial.roots (charpoly_transpose (M X g⁻¹))
theorem system_eigenvalues_inv (X : LadicGaloisSystem l A) (g) : rt X g⁻¹ = (rt X g).map (·⁻¹) := by
  have h : M X g⁻¹ = (M X g)⁻¹ := (inv_eq_left_inv (by rw [← map_mul]; simp)).symm
  have hu : IsUnit (M X g) := (X.ρ g).isUnit
  have hs := (IsAlgClosed.splits (M X g).charpoly).eq_prod_roots_of_monic (charpoly_monic _)
  have h2 : ∀ s : Multiset (PadicAlgCl l), 0 ∉ s → (s.map fun x => Polynomial.X - Polynomial.C x).prod.reverse.roots = s.map (·⁻¹) := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp [show (1 : Polynomial (PadicAlgCl l)).reverse = 1 from Polynomial.reverse_C 1]
    | cons x s ih =>
      intro h0
      have hx : x ≠ 0 := fun e => h0 (by simp [e])
      have e : (Polynomial.X - Polynomial.C x).reverse = Polynomial.C (-x) * (Polynomial.X - Polynomial.C x⁻¹) := by
        rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.reverse_add_C, mul_sub, ← Polynomial.C_mul]
        simp [hx, Polynomial.reverse]; ring
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, Polynomial.roots_mul, ih fun h => h0 (by simp [h]), e, Polynomial.roots_C_mul _ (neg_ne_zero.2 hx)]
      · simp
      · exact mul_ne_zero (by simpa using Polynomial.X_sub_C_ne_zero x) (by simpa using (Polynomial.monic_multisetProd_X_sub_C s).ne_zero)
  rw [rt, h, charpoly_inv _ hu, ← reverse_charpoly, ← h2 _ (zero_notMem_system_eigenvalues X g), rt, ← hs, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.roots_C_mul]
  simpa using ((isUnit_iff_isUnit_det _).1 hu).ne_zero
section
variable {E : Type} [Field E] {a b c d e f : ℕ}
def kr (X : Matrix (Fin a) (Fin b) E) (Y : Matrix (Fin c) (Fin d) E) : Matrix (Fin (a * c)) (Fin (b * d)) E := (X ⊗ₖ Y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
theorem finKronecker_mul₄ (X : Matrix (Fin a) (Fin b) E) (Y : Matrix (Fin c) (Fin d) E) (X' : Matrix (Fin b) (Fin e) E) (Y' : Matrix (Fin d) (Fin f) E) :
    kr X Y * kr X' Y' = kr (X * X') (Y * Y') := by rw [kr, kr, kr, submatrix_mul_equiv, mul_kronecker_mul]
theorem finKronecker_one₄ : kr (1 : Matrix (Fin a) (Fin a) E) (1 : Matrix (Fin b) (Fin b) E) = 1 := by rw [kr, one_kronecker_one, submatrix_one_equiv]
theorem finKronecker_add (X : Matrix (Fin a) (Fin b) E) (Y Y' : Matrix (Fin c) (Fin d) E) : kr X Y + kr X Y' = kr X (Y + Y') := by ext; simp [kr, mul_add]
theorem add_finKronecker (X X' : Matrix (Fin a) (Fin b) E) (Y : Matrix (Fin c) (Fin d) E) : kr X Y + kr X' Y = kr (X + X') Y := by ext; simp [kr, add_mul]
theorem trace_finKronecker (X : Matrix (Fin a) (Fin a) E) (Y : Matrix (Fin c) (Fin c) E) : (kr X Y).trace = X.trace * Y.trace := by
  rw [← trace_kronecker]; exact Equiv.sum_comp finProdFinEquiv.symm fun i => (X ⊗ₖ Y) i i
end
def tensorSystem (X Y : LadicGaloisSystem l A) : LadicGaloisSystem l A := mk ⟨⟨fun g => kr (M X g) (M Y g), by simp [finKronecker_one₄]⟩, fun a b => by simp [finKronecker_mul₄]⟩ fun _ _ => mul_mem (gm X _ _) (gm Y _ _)
theorem M_ten_eq_kr (X Y : LadicGaloisSystem l A) (g) : M (tensorSystem X Y) g = kr (M X g) (M Y g) := rfl
theorem trace_tensorSystem₂ (X Y : LadicGaloisSystem l A) (g) : (M (tensorSystem X Y) g).trace = (M X g).trace * (M Y g).trace := trace_finKronecker _ _
theorem eigenvalues_tensorSystem (X Y : LadicGaloisSystem l A) (g) : rt (tensorSystem X Y) g = mm (rt X g) (rt Y g) :=
  ps_inj (zero_notMem_system_eigenvalues _ _) (fun h => by
    obtain ⟨x, hx, y, hy, e⟩ := mem_pairwiseMul.1 h
    rcases mul_eq_zero.1 e with rfl | rfl; exacts [zero_notMem_system_eigenvalues _ _ hx, zero_notMem_system_eigenvalues _ _ hy]) 0 fun n _ => by rw [powerSum_pairwiseMul, powerSum_eigenvalues_eq_trace_pow, powerSum_eigenvalues_eq_trace_pow, powerSum_eigenvalues_eq_trace_pow, trace_tensorSystem₂]
theorem M_unit (g : FractionFieldGaloisGroup A) : M (one l A) g = 1 := rfl
theorem tr_unit (g : FractionFieldGaloisGroup A) : (M (one l A) g).trace = 1 := by rw [M_unit, trace_one]; simp; rfl
theorem rt_one_eq_singleton (g : FractionFieldGaloisGroup A) : rt (one l A) g = {1} := ps_inj (zero_notMem_system_eigenvalues _ _) (by simp) 0 fun n _ => by rw [powerSum_eigenvalues_eq_trace_pow, tr_unit]; simp
def Ker (X Y : LadicGaloisSystem l A) : Prop := ∀ g, M X g = 1 → M Y g = 1
theorem Ker.ker_tensor₂ {S X Y : LadicGaloisSystem l A} (h : Ker S X) (h' : Ker S Y) : Ker S (tensorSystem X Y) := fun g e => by rw [M_ten_eq_kr, h g e, h' g e]; exact finKronecker_one₄
theorem Ker.dual {X : LadicGaloisSystem l A} : Ker X (dual X) := fun g e => by
  rw [M_dual, M_one.1 (show X.ρ g⁻¹ = 1 by rw [map_inv, M_one.2 e, inv_one])]; exact transpose_one
theorem exists_determinant_system (X : LadicGaloisSystem l A) : ∃ Y : LadicGaloisSystem l A, Y.d = 1 ∧ Ker X Y ∧ ∀ g, (M Y g).det = (M X g).det := by
  refine ⟨mk (d := 1) ((scalar (Fin 1)).toMonoidHom.comp (detMonoidHom.comp (M X))) fun i j => ?_, rfl, fun g e => ?_, fun g => ?_⟩
  · have := (Gd l (FractionFieldGaloisGroup A)).sum_mem (t := Finset.univ) fun (σ : Equiv.Perm (Fin X.d)) _ => (Gd l (FractionFieldGaloisGroup A)).smul_mem
      ((Gd l (FractionFieldGaloisGroup A)).prod_mem (t := Finset.univ) fun i _ => gm X (σ i) i) (Equiv.Perm.sign σ : ℤ)
    convert this using 1; ext g; simp [Subsingleton.elim i j, det_apply', Matrix.sum_apply]
  · change scalar (Fin 1) (M X g).det = 1; simp [e]
  · change (scalar (Fin 1) (M X g).det).det = _; simp
theorem exists_system_ker_eq_iInter_ker {ι : Type} [Fintype ι] (X : ι → LadicGaloisSystem l A) : ∃ S : LadicGaloisSystem l A, ∀ g, M S g = 1 ↔ ∀ i, M (X i) g = 1 := by
  let e := Fintype.equivFin (Σ i, Fin (X i).d)
  refine ⟨mk ⟨⟨fun g => (blockDiagonal' fun i => M (X i) g).submatrix e.symm e.symm, ?_⟩, fun a b => ?_⟩ fun i j => ?_, fun g => ?_⟩
  · simp only [map_one]; exact (congrArg (submatrix · _ _) blockDiagonal'_one).trans (submatrix_one_equiv _)
  · simp only [map_mul, blockDiagonal'_mul, submatrix_mul_equiv]
  · change (fun g => blockDiagonal' (fun i => M (X i) g) (e.symm i) (e.symm j)) ∈ _
    simp only [blockDiagonal'_apply]
    split_ifs; exacts [gm _ _ _, zero_mem _]
  · change reindex e e (blockDiagonal' fun i => M (X i) g) = 1 ↔ _
    rw [← submatrix_one_equiv e.symm, ← reindex_apply, EmbeddingLike.apply_eq_iff_eq, ← blockDiagonal'_one, blockDiagonal'_inj, funext_iff]; rfl
end PadicSections.G.FunctionFieldLanglands.GenericPurity
