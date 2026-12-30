import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.PlacesAndPoints.FixedIsomorphism
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.EigenvalueDuality
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.ArtinSchreierRoot
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.ExceptionalDescent
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.FibreDuality
open HE FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution InertiaValues ExceptionalParameters EigenvalueDuality ArtinSchreierRoot₂ ExceptionalDescent
theorem rt {F : Type} [Field F] {d : ℕ} {a x : F} (ha : a ≠ 0) {M : Matrix (Fin d) (Fin d) F} (h : x ∈ (a • M).charpoly.roots) : x / a ∈ M.charpoly.roots := by
  rw [mem_roots (Matrix.charpoly_monic _).ne_zero, IsRoot, Matrix.eval_charpoly] at h ⊢
  rw [show Matrix.scalar (Fin d) x - a • M = a • (Matrix.scalar (Fin d) (x / a) - M) by
    rw [smul_sub]; congr 1; ext i j; simp [Matrix.diagonal_apply, mul_div_cancel₀ _ ha], Matrix.det_smul] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ ha)
variable {ka k kb A D : Type} [Field ka] [Finite ka] [Field k] [Algebra ka k] [FiniteDimensional ka k] {l : ℕ} [Fact l.Prime]
  [Field kb] [Algebra ka kb] [Algebra k kb] [IsScalarTower ka k kb]
  [CommRing A] [IsDomain A] [Algebra ka A] [CommRing D] [IsDomain D] [Algebra ka D] [Algebra k D] [IsScalarTower ka k D]
theorem fib (hP : Pts) (hR : Rst) (u0 : U0) (wg : LFunctionRootPoleBounds) (ws : CompleteLFunctionSymmetry) (φ : A →ₐ[ka] D) (hφ : Function.Injective φ)
    (hg : ∀ S : Subring D, (∀ c, algebraMap k D c ∈ S) → (∀ x, φ x ∈ S) → ∀ x, x ∈ S) (hz : ∀ z : A →ₐ[ka] kb, ∃ z' : D →ₐ[k] kb, (z'.restrictScalars ka).comp φ = z)
    (hB : Base ka kb l) (hB' : Base k kb l) (hA : Nice ka A 1) (hD : Nice k D 1) (hK : B.IsFunField k (FractionRing D)) {e : ℕ} (he : 1 ≤ e) (hc : Nat.card k = Nat.card ka ^ e)
    (R : LadicGaloisSystem l A) (f : A) (ψ : AddChar kb (LadicAlgebraicClosure₂ l)) (io : LadicAlgebraicClosure₂ l →+* ℂ) (un : R.Unr kb ka 1) (pu : R.Pure kb ka 1 io 0) (τ : k) :
    ∃ B B' : Multiset (LadicAlgebraicClosure₂ l), 0 ∉ B ∧ (∀ b ∈ B, ‖io b‖ < Nat.card k) ∧ (∀ b ∈ B', ‖io b‖ = Nat.card k) ∧
      (∀ j, 1 ≤ j → TraceFourierTransform ka R f ψ (e * j) (algebraMap k kb τ) = psm B' j - psm B j) ∧
      ((¬ ∃ V : P ka (FractionRing A), (¬ ∀ x : A, algebraMap A _ x ∈ V.1) ∧ ∃ s' τ', below s' = V.1 ∧
        Bad R.ρ (ψ.compAddMonoidHom (algebraMap ka kb).toAddMonoidHom) (algebraMap A _ f) s' τ' ∧ minpoly ka τ' = minpoly ka τ) →
        B' = 0 ∧ B.map io = B.map fun b => ((Nat.card k : ℝ) : ℂ) / star (io b)) := by
  have := hB'.1
  obtain ⟨⟨E, hE⟩, h⟩ := hR ka kb A D φ hφ
  obtain ⟨r, rc, hr, h, -⟩ := h E hE
  set ψ' := ψ.compAddMonoidHom (algebraMap ka kb).toAddMonoidHom
  obtain ⟨y, hy⟩ := exy (ka := ka) (algebraMap D (FractionFieldClosure D) (algebraMap k D τ * φ f))
  have sh : ∀ g : FractionFieldGaloisGroup D, ∃ c : ka, g y = y + algebraMap ka _ c := fun g => shift (by rw [← map_pow, ← map_sub, hy]; exact g.commutes _)
  obtain ⟨σ, hσ⟩ := ArtinSchreierRoot₂.tw (d := R.d) ψ' (⟨R.ρ.comp r, continuous_matrix fun i j => (R.cont i j).comp rc, R.fin.imp fun _ x => ⟨x.1, fun g => x.2 _⟩⟩ : PadicSections.G.PurityGeneralLinear.Gal _ l R.d) sh
  replace hσ : ∀ g c, g y = y + algebraMap ka _ c → (σ.ρ g).val = ψ' (-c) • (R.ρ (r g)).val := hσ
  let R' : LadicGaloisSystem l D := ⟨R.d, σ.ρ, fun i j => σ.cont.matrix_elem i j, σ.fin⟩
  have f1 : ∀ {z : D →ₐ[k] kb} {j g}, Frb z j g → Frb (z.restrictScalars ka) (e * j) g := fun ⟨ph, a, b⟩ => ⟨ph, a, fun x y c => by rw [b x y c, hc, ← pow_mul]⟩
  have f2 : ∀ {z : D →ₐ[k] kb} {j g}, Frb z j g → Frb ((z.restrictScalars ka).comp φ) (e * j) (r g) := fun {z j g} a => ((h g).2 _).2 _ (f1 a)
  have u' : R'.Unr kb k 1 := fun z _ g a => Units.ext (by
    obtain ⟨c, b⟩ := sh g
    obtain rfl : c = 0 := by simpa using ArtinSchreierRoot₂.fr hy (f1 a) b
    rw [show (R'.ρ g).val = _ from hσ g 0 b, un _ (by simp) _ (f2 a)]; simp)
  have ev : ∀ {z : D →ₐ[k] kb} {j g}, Frb z j g → ∃ (c : ka) (M : Matrix (Fin R.d) (Fin R.d) (LadicAlgebraicClosure₂ l)), R.ev (e * j) ((z.restrictScalars ka).comp φ) = M.charpoly.roots ∧
      R'.ev j z = (ψ' c • M).charpoly.roots ∧ algebraMap ka kb c = ∑ i ∈ Finset.range (e * j), (algebraMap k kb τ * z (φ f)) ^ Nat.card ka ^ i := fun {z j g} a => by
    obtain ⟨c, b⟩ := sh g
    refine ⟨c, _, (((hP ka kb l A hB hA.2.1).2.2 1 _ hA _ ⟨by simp, rational_point_of_frobenius (f2 a)⟩).2 _ R (f2 a) un).2, ?_, by simpa using ArtinSchreierRoot₂.fr hy (f1 a) b⟩
    rw [(((hP k kb l D hB' hD.2.1).2.2 1 _ hD _ ⟨by simp, rational_point_of_frobenius a⟩).2 _ R' a u').2, show (R'.ρ g⁻¹).val = _ from hσ g⁻¹ (-c) (g.injective (by
      rw [map_add, b, show g (algebraMap ka _ (-c)) = _ from (g.restrictScalars ka).commutes _]; simp [AlgEquiv.aut_inv])), neg_neg, map_inv]
  obtain ⟨S, s0, hS, -, H⟩ := sn_eq_finsum_points_trace hP k kb l D (FractionRing D) 1 hB' hD hK (.refl _) (.refl _) (fun _ => rfl) fun _ _ => rfl
  obtain ⟨H1, H2⟩ := H R' σ fun _ => rfl
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card k : LadicAlgebraicClosure₂ l) two_pos
  choose! C hC using fun V v => ((u0 k _ l sq R.d hK hB'.2.2 hsq σ).1 V (H1.1 u' V v)).exists
  obtain ⟨H2, H3⟩ := H2 C hC
  have p' : R'.Pure kb k 1 io 0 := fun j hj z _ x hx => by
    obtain ⟨g, a⟩ : ∃ g, Frb z j g := by_contra fun c => by simp [LadicGaloisSystem.ev, dif_neg c] at hx
    obtain ⟨c, M, e1, e2, -⟩ := ev a
    have n := ArtinSchreierRoot₂.nrm ψ' io c
    have := pu _ (Nat.mul_pos he hj) _ (by simp) _ (e1 ▸ rt (fun z => by simp [z] at n) (e2 ▸ hx))
    simpa [n] using this
  obtain ⟨B, B', b1, b2, b3, b4⟩ := EigenvalueDuality.cv wg ws hK hB'.2.2 σ S C io ⟨s0, fun V v => ⟨hC V v, (H2 io).1 p' V v⟩⟩
  refine ⟨B, B', b1.1, b2, b3, fun j hj => ?_, fun n => b4 fun V v s hs w hw => by_contra fun w0 => n ?_⟩
  · rw [← b1.2 j hj, H3 j hj, TraceFourierTransform]
    refine (finsum_mem_eq_of_bijOn (t := RationalPointsOfBasicOpen ka kb (1 : A) (e * j)) (fun z : D →ₐ[k] kb => (z.restrictScalars ka).comp φ) ⟨fun z a => ⟨by simp, fun x => ?_⟩, fun z _ z' _ a => ?_, fun z a => ?_⟩ fun z a => ?_).symm
    · rw [pow_mul, ← hc]; exact a.2 _
    · exact AlgHom.ext (hg (z.toRingHom.eqLocus z'.toRingHom) (fun c => (z.commutes c).trans (z'.commutes c).symm) (DFunLike.congr_fun a))
    · obtain ⟨z, rfl⟩ := hz z
      have := Fintype.ofFinite k
      let w := (FiniteField.frobeniusAlgHom k kb ^ j).comp z
      have hw : ∀ x, w x = z x ^ Nat.card k ^ j := fun x => by simp [w, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
      refine ⟨z, ⟨by simp, fun x => (hw x).symm.trans (hg (w.toRingHom.eqLocus z.toRingHom) (fun c => (w.commutes c).trans (z.commutes c).symm) (fun x => (hw _).trans ?_) x)⟩, rfl⟩
      rw [hc, ← pow_mul]; exact a.2 x
    · obtain ⟨g, b⟩ := ((hP k kb l D hB' hD.2.1).2.2 1 _ hD _ a).1
      obtain ⟨c, M, e1, e2, e3⟩ := ev b
      rw [LadicGaloisSystem.tr, LadicGaloisSystem.tr, e1, e2, ← Matrix.trace_eq_sum_roots_charpoly, ← Matrix.trace_eq_sum_roots_charpoly, Matrix.trace_smul, smul_eq_mul, mul_comm]
      exact congrArg (fun x => _ * ψ x) e3
  · exact ExceptionalDescent.bad φ hg E hE r hr R.ρ ψ' f τ hy (fun x => (hS V).2 ⟨hs ▸ x, by simp⟩ v) w0 fun g c a b => hσ g c b ▸ hw g a
end PadicSections.G.PurityGeneralLinear.FibreDuality
