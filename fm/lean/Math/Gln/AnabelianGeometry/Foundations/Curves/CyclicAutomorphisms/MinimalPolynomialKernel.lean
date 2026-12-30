import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.MatrixRingMap
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.CommonEigenvalue
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.CyclotomicDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.ConjugationRelation
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.LtL_MC_H
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels PadicSections.G.LtL_MC_A PadicSections.G.LtL_MC_B

variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)

theorem autAction_congr (s t : ConstantPreservingAut₃ Ω F) (h : t.σ = s.σ) : T.m t = T.m s := by
  unfold PicardTorsionBasis.m; rw [EquivariantMatrixRingMap.push_eq s t h]

theorem autAction_mul (s s' t : ConstantPreservingAut₃ Ω F) (h : t.σ = s.σ * s'.σ) : T.m t = T.m s * T.m s' := by
  unfold PicardTorsionBasis.m; rw [pic_push_of_eq_mul s s' t h, mt_comp]

theorem autAction_one (s : ConstantPreservingAut₃ Ω F) (h : s.σ = 1) : T.m s = 1 := by
  unfold PicardTorsionBasis.m; rw [pic_push_of_eq_one s h, mt_id₂]

theorem autAction_pow (ζ : ConstantPreservingAut₃ Ω F) (n : ℕ) : ∀ t : ConstantPreservingAut₃ Ω F, t.σ = ζ.σ ^ n → T.m t = T.m ζ ^ n := by
  induction n with
  | zero => intro t h; rw [pow_zero]; exact autAction_one T t (by rw [h, pow_zero])
  | succ n ih =>
    intro t h
    obtain ⟨u, hu, -⟩ := EquivariantMatrixRingMap.pow_ex T ζ n
    rw [autAction_mul T ζ u t (by rw [h, hu, pow_succ']), ih u hu, pow_succ']

omit T in
theorem pic_pow (T : PicardTorsionBasis l Ω F) (ζ : ConstantPreservingAut₃ Ω F) (n : ℕ) : ∀ t : ConstantPreservingAut₃ Ω F, t.σ = ζ.σ ^ n →
    ((Pic.push t).toIntLinearMap : Module.End ℤ (Pic Ω F)) = ((Pic.push ζ).toIntLinearMap : Module.End ℤ _) ^ n := by
  induction n with
  | zero =>
    intro t h; rw [pow_zero, pic_push_of_eq_one t (by rw [h, pow_zero])]; rfl
  | succ n ih =>
    intro t h
    obtain ⟨u, hu, -⟩ := EquivariantMatrixRingMap.pow_ex T ζ n
    rw [pic_push_of_eq_mul ζ u t (by rw [h, hu, pow_succ']), pow_succ', ← ih u hu]
    rfl

theorem autAction_inv_mul (t : ConstantPreservingAut₃ Ω F) : T.m t.inv * T.m t = 1 := by
  rw [← autAction_mul T t.inv t (constAutMul t.inv t) rfl]
  apply autAction_one
  ext x
  show t.σ.symm (t.σ x) = x
  simp

theorem num {N c : ℕ} (hN : 0 < N) {η ξ : ℂ_[l]} (hη : IsPrimitiveRoot η N) (hξ : IsPrimitiveRoot ξ N)
    (h : η ^ c = η ∨ η ^ c * η = 1) : ξ ^ c = ξ ∨ ξ ^ c * ξ = 1 := by
  have h1 : ξ * ξ ^ (N - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hN, hξ.pow_eq_one]
  rcases h with h | h
  · left
    have e : η ^ (c + (N - 1)) = 1 := by
      rw [pow_add, h, ← pow_succ', Nat.sub_add_cancel hN, hη.pow_eq_one]
    have e2 := (hξ.pow_eq_one_iff_dvd _).2 ((hη.pow_eq_one_iff_dvd _).1 e)
    rw [pow_add] at e2
    have hne : ξ ^ (N - 1) ≠ 0 := pow_ne_zero _ (hξ.ne_zero hN.ne')
    exact mul_right_cancel₀ hne (e2.trans h1.symm)
  · right
    rw [← pow_succ] at h ⊢
    exact (hξ.pow_eq_one_iff_dvd _).2 ((hη.pow_eq_one_iff_dvd _).1 h)

theorem exists_aeval_minpoly_mulVec_eq_zero_of_Vp_ne_bot (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) (hV : Vp T φ θ ≠ ⊥) :
    ∃ u : Fin T.w → ℂ_[l], u ≠ 0 ∧ aeval (T.mt φ) (minpoly ℚ_[l] θ) *ᵥ u = 0 := by
  obtain ⟨u₀, hu₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hk : aeval (mq T φ) (minpoly ℚ_[l] θ) u₀ = 0 := LinearMap.mem_ker.1 hu₀
  set E := LinearMap.toMatrix' (mq T φ)
  have hmt : T.mt φ = E.map (algebraMap ℚ_[l] ℂ_[l]) := by
    show Matrix.map _ _ = Matrix.map (LinearMap.toMatrix' (Matrix.toLin' _)) _
    rw [LinearMap.toMatrix'_toLin']
  have haeval : aeval (E.map (algebraMap ℚ_[l] ℂ_[l])) (minpoly ℚ_[l] θ) =
      (aeval E (minpoly ℚ_[l] θ)).map (algebraMap ℚ_[l] ℂ_[l]) := by
    have := Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId ℚ_[l] ℂ_[l]) (m := Fin T.w)) E (minpoly ℚ_[l] θ)
    simp only [AlgHom.mapMatrix_apply] at this
    exact this
  have hE : (aeval E (minpoly ℚ_[l] θ)) *ᵥ u₀ = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℚ_[l]) (n := Fin T.w)).toAlgHom E (minpoly ℚ_[l] θ)
    have h2 : (Matrix.toLinAlgEquiv' (R := ℚ_[l]) (n := Fin T.w)).toAlgHom E = mq T φ := by
      show Matrix.toLin' E = _; exact Matrix.toLin'_toMatrix' _
    rw [h2] at h1
    have h3 := congrArg (fun f : Module.End ℚ_[l] (Fin T.w → ℚ_[l]) => f u₀) h1
    simp only [hk] at h3
    rw [← Matrix.toLin'_apply]
    exact h3.symm
  refine ⟨fun i => algebraMap ℚ_[l] ℂ_[l] (u₀ i), fun h0 => hne (funext fun i => ?_), ?_⟩
  · have := congrFun h0 i
    simpa using this
  · rw [hmt, haeval]
    funext i
    have := RingHom.map_mulVec (algebraMap ℚ_[l] ℂ_[l]) (aeval E (minpoly ℚ_[l] θ)) u₀ i
    rw [hE] at this
    simpa [Function.comp_def] using this.symm

end PadicSections.G.LtL_MC_H
