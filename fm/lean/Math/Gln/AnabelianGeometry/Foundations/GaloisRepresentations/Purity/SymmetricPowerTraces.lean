import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.CuspidalEigensystems
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CharpolyRootsInverse
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ExteriorPowerEigenvalues.Triangularization
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ExteriorPowerEigenvalues.Minors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.SymmetricPowerTraces
open FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots
theorem eqv {α β γ : Type} [Fintype α] [Fintype β] (f : α → γ) (g : β → γ) (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := g) fun c => Fintype.equivOfCardEq ?_, fun a => Equiv.ofFiberEquiv_map _ a⟩
  have := congrArg (Multiset.count c) h
  rw [Multiset.count_map, Multiset.count_map] at this
  simp only [Fintype.card_subtype, eq_comm (b := c)]
  exact this
variable {r k : ℕ} {R : Type} [CommRing R]
def cl (f : Fin k → Fin r) : Sym (Fin r) k := ⟨Finset.univ.val.map f, by simp⟩
theorem cl_surj : Function.Surjective (cl (r := r) (k := k)) := by
  rintro ⟨m, hm⟩
  induction m using Quotient.inductionOn with
  | h L =>
    obtain rfl : L.length = k := hm
    exact ⟨L.get, Subtype.ext (by simp [cl])⟩
theorem cl_perm (f : Fin k → Fin r) (e : Fin k ≃ Fin k) : cl (f ∘ e) = cl f := Subtype.ext (by
  simp only [cl]; rw [← Multiset.map_map, Multiset.map_univ_val_equiv])
def symPowerRowCoeff (M : Matrix (Fin r) (Fin r) R) (f : Fin k → Fin r) (t : Sym (Fin r) k) : R := ∑ g, if cl g = t then ∏ i, M (f i) (g i) else 0
theorem rw_cl (M : Matrix (Fin r) (Fin r) R) {f f' : Fin k → Fin r} (h : cl f = cl f') : symPowerRowCoeff M f = symPowerRowCoeff M f' := by
  obtain ⟨e, he⟩ := eqv f f' (congrArg Subtype.val h)
  funext t
  refine (Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ fun g => ?_).symm
  have : (e.symm.arrowCongr (Equiv.refl (Fin r))) g = g ∘ e := rfl
  rw [this, cl_perm, ← e.prod_comp]
  simp only [he, Function.comp]
def ou (s : Sym (Fin r) k) : Fin k → Fin r := Function.surjInv cl_surj s
theorem sym_class_representative (s : Sym (Fin r) k) : cl (ou s) = s := Function.surjInv_eq _ s
variable (k) in
def MatrixSymmetricPowerHom : Matrix (Fin r) (Fin r) R →* Matrix (Sym (Fin r) k) (Sym (Fin r) k) R where
  toFun M := Matrix.of fun s => symPowerRowCoeff M (ou s)
  map_one' := by
    ext s t
    rw [Matrix.of_apply, symPowerRowCoeff, Finset.sum_eq_single (ou s)]
    · simp [sym_class_representative, Matrix.one_apply]
    · intro g _ h
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ite_eq_right_iff.2 fun _ => Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi.symm)
    · simp
  map_mul' M N := by
    ext s t
    have : ∀ u, symPowerRowCoeff M (ou s) u * symPowerRowCoeff N (ou u) t = ∑ g, if cl g = u then (∏ i, M (ou s i) (g i)) * symPowerRowCoeff N g t else 0 := fun u => by
      rw [symPowerRowCoeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs with h
      · rw [rw_cl N (h.trans (sym_class_representative u).symm)]
      · simp
    simp only [Matrix.mul_apply, Matrix.of_apply, this]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, symPowerRowCoeff, Finset.mul_sum, Matrix.mul_apply, Fintype.prod_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp [Finset.prod_mul_distrib]
theorem sy_apply (M : Matrix (Fin r) (Fin r) R) (s t) : MatrixSymmetricPowerHom k M s t = ∑ g, if cl g = t then ∏ i, M (ou s i) (g i) else 0 := rfl
theorem sy_diag_of_blockTriangular {T : Matrix (Fin r) (Fin r) R} (h : T.BlockTriangular id) (s) : MatrixSymmetricPowerHom k T s s = (s.1.map fun a => T a a).prod := by
  rw [sy_apply, Finset.sum_eq_single (ou s)]
  · rw [if_pos (sym_class_representative s)]
    conv_rhs => rw [← sym_class_representative s]
    simp only [cl, Multiset.map_map]; rfl
  · intro g _ hg
    split_ifs with e
    · by_contra n
      have le : ∀ i, (ou s i : ℕ) ≤ g i := fun i => not_lt.1 fun q => n (Finset.prod_eq_zero (Finset.mem_univ i) (h q))
      have sm : ∑ i, (ou s i : ℕ) = ∑ i, (g i : ℕ) := by
        have := congrArg (fun s : Sym (Fin r) k => (s.1.map Fin.val).sum) ((sym_class_representative s).trans e.symm)
        simp only [cl, Multiset.map_map] at this
        exact this
      exact hg (funext fun i => Fin.ext ((Finset.sum_eq_sum_iff_of_le fun i _ => le i).1 sm i (Finset.mem_univ _)).symm)
    · rfl
  · simp
theorem tri_pow {T : Matrix (Fin r) (Fin r) R} (h : T.BlockTriangular id) (n : ℕ) : (T ^ n).BlockTriangular id ∧ ∀ a, (T ^ n) a a = T a a ^ n := by
  induction n with
  | zero => exact ⟨by simpa using Matrix.blockTriangular_one, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    refine ⟨ih.1.mul h, fun a => ?_⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single a, ih.2, pow_succ]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with l | l
      · rw [ih.1 (show id b < id a from l), zero_mul]
      · rw [h (show id a < id b from l), mul_zero]
    · simp
variable {l : ℕ} [Fact l.Prime]
theorem sym_eq (d : Fin r → LadicAlgebraicClosure₂ l) : sym k (Finset.univ.val.map d) = (Finset.univ : Finset (Sym (Fin r) k)).val.map fun s => (s.1.map d).prod := by
  generalize ha : Finset.univ.val.map d = a
  obtain ⟨e, he⟩ := eqv a.toList.get d (by rw [ha, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList])
  rw [sym, ← Multiset.map_univ_val_equiv (Sym.equivCongr (n := k) e), Multiset.map_map]
  refine Multiset.map_congr rfl fun m _ => ?_
  have : ((Sym.equivCongr (n := k) e) m).1 = m.1.map e := rfl
  simp only [Function.comp, this, Multiset.map_map, he]
theorem tri (M : Matrix (Fin r) (Fin r) (LadicAlgebraicClosure₂ l)) : ∃ Q Q' T : Matrix (Fin r) (Fin r) (LadicAlgebraicClosure₂ l), T.BlockTriangular id ∧ Q' * Q = 1 ∧ (∀ n : ℕ, M ^ n = Q * (T ^ n * Q')) ∧
    M.charpoly.roots = Finset.univ.val.map fun a => T a a := by
  obtain ⟨k, c, hc⟩ := EndomorphismTriangularization.tri _ _ (Matrix.toLin' M)
  obtain rfl : k = r := by simpa using (Module.finrank_eq_card_basis c).symm
  have t : (LinearMap.toMatrix c c (Matrix.toLin' M)).BlockTriangular id := fun a b h => by rw [LinearMap.toMatrix_apply]; exact hc a b h
  refine ⟨(Pi.basisFun _ _).toMatrix c, c.toMatrix (Pi.basisFun _ _), _, t, c.toMatrix_mul_toMatrix_flip _, fun n => ?_, ?_⟩
  · rw [LinearMap.toMatrix_pow, ← Matrix.mul_assoc, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, ← Matrix.toLin'_pow, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  · rw [← Matrix.charpoly_toLin' M, ← LinearMap.charpoly_toMatrix _ c, Matrix.charpoly_of_isUpperTriangular _ t, ExteriorPowerRoots.roots_prod_sub]
theorem trace_sy_pow_eq_sum_sym_roots (M : Matrix (Fin r) (Fin r) (LadicAlgebraicClosure₂ l)) : (0 ∉ M.charpoly.roots → 0 ∉ sym k M.charpoly.roots) ∧
    ∀ n : ℕ, (MatrixSymmetricPowerHom k (M ^ n)).trace = ((sym k M.charpoly.roots).map (· ^ n)).sum := by
  obtain ⟨Q, Q', T, t, q, a, b⟩ := tri M
  rw [b, sym_eq]
  refine ⟨fun h h' => h ?_, fun n => ?_⟩
  · obtain ⟨s, -, e⟩ := Multiset.mem_map.1 h'
    obtain ⟨x, -, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e)
    exact Multiset.mem_map.2 ⟨x, Finset.mem_univ x, e⟩
  · rw [a, map_mul, Matrix.trace_mul_comm, ← map_mul, mul_assoc, q, mul_one, Multiset.map_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.diag_apply, sy_diag_of_blockTriangular (tri_pow t n).1]
    simp only [(tri_pow t n).2, Multiset.prod_map_pow, Function.comp]
end PadicSections.G.PurityGeneralLinear.SymmetricPowerTraces
