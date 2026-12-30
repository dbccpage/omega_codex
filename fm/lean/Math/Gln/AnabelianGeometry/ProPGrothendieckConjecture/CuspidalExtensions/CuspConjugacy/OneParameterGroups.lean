import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspConjugacy.BracketTranspose

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)

def conjOneParameterGroup₂ (f : P) (z : Multiplicative ℤ_[p] →ₜ* P) : Multiplicative ℤ_[p] →ₜ* P :=
  ⟨(MulAut.conj f).toMonoidHom.comp z.toMonoidHom, (continuous_const.mul z.continuous_toFun).mul continuous_const⟩
theorem conjOneParameterGroup_apply (f : P) (z : Multiplicative ℤ_[p] →ₜ* P) (t) : conjOneParameterGroup₂ f z t = f * z t * f⁻¹ := rfl

theorem k2_ind (σ : P →* P) (u : ℤ_[p]) (τ : F → F) (en : A.MovesKernelCusps σ u τ) (d : P)
    (st : ∀ z : Multiplicative ℤ_[p] →ₜ* P, ∀ κ ∈ A.N, σ (z (ofAdd 1)) = κ * z (ofAdd u) * κ⁻¹ → ∀ j, z (ofAdd 1) * d⁻¹ ∈ Λ.H (j + 2) →
      ∃ f ∈ A.N, f * z (ofAdd 1) * f⁻¹ * d⁻¹ ∈ Λ.H (j + 3))
    (z : Multiplicative ℤ_[p] →ₜ* P) (κ : P) (hκ : κ ∈ A.N) (e : σ (z (ofAdd 1)) = κ * z (ofAdd u) * κ⁻¹)
    (h : ∃ f ∈ A.N, f * z (ofAdd 1) * f⁻¹ * d⁻¹ ∈ Λ.H 2) : ∃ f ∈ A.N, z (ofAdd 1) = f * d * f⁻¹ := by
  have key : ∀ j, ∃ f ∈ A.N, f * z (ofAdd 1) * f⁻¹ * d⁻¹ ∈ Λ.H (j + 2) := fun j => by
    induction j with
    | zero => exact h
    | succ j ih =>
      obtain ⟨f, f1, f2⟩ := ih
      have f3 : σ f ∈ A.N := k2_N Λ 1 (Λ.en _ _ _ en 1 f (Λ.one ▸ f1)).1
      obtain ⟨f', g1, g2⟩ := st (conjOneParameterGroup₂ f z) (σ f * κ * f⁻¹) (mul_mem (mul_mem f3 hκ) (inv_mem f1))
        (by rw [conjOneParameterGroup_apply, conjOneParameterGroup_apply, map_mul, map_mul, map_inv, e]; group) j f2
      refine ⟨f' * f, mul_mem g1 f1, ?_⟩
      convert g2 using 1
      rw [conjOneParameterGroup_apply]; group
  refine k2_lim Λ _ _ fun j => ?_
  obtain ⟨f, f1, f2⟩ := key j
  exact ⟨f, f1, filtration_antitone₂ Λ (by omega) f2⟩
end

theorem K2_of : FiltrationBracketsExactImage → SurfaceGroupPairLemma → TupleFunctionalLemma → HyperbolicSurfaceCuspLemma → K2 := by
  intro fj lx cl cu p _ g n P F _ _ _ _ _ _ A i y β q z hβ hu e h ea
  obtain ⟨Λ, h1, h2, -⟩ := fj p g n P F A
  obtain ⟨S, -, -, Sc⟩ := quotientRelation_QS_holds p g n P F A
  have nN : A.N.Normal := Λ.one ▸ Λ.no 1
  revert h ea
  refine Fin.lastCases (fun h ea => ?_) (fun i h ea => ?_) i
  · have c1 : A.φ (y * A.c 1 * y⁻¹) = 1 := by simp [map_lastCusp_eq_one]
    have a1 : conjOneParameterGroup₂ y⁻¹ z (ofAdd 1) * (A.c 1)⁻¹ ∈ Λ.H 2 := by
      convert (Λ.no 2).conj_mem _ (k2_new1 Λ lx _ _ (h.trans c1) c1 ea) y⁻¹ using 1
      rw [conjOneParameterGroup_apply]; group
    have a2 : y⁻¹ * q * β.1 y * β.1 (conjOneParameterGroup₂ y⁻¹ z (ofAdd 1)) * (y⁻¹ * q * β.1 y)⁻¹ = conjOneParameterGroup₂ y⁻¹ z (ofAdd (β.2.2 : ℤ_[p])) := by
      simp only [conjOneParameterGroup_apply, map_mul, map_inv, ← e]; group
    obtain ⟨f, f1, f2⟩ := k2_ind Λ _ _ _ (En_lastCuspAutGroup A ⟨β, hβ⟩) (A.c 1)
      (fun z κ hκ e j h => exists_conj_mul_cusp_inv_mem_filtration_succ Λ cl h1 h2 j _ h (leadingMeasure_eq_zero_of_snoc_eq_cons Λ cl h2 S z ⟨β, hβ⟩ hu κ hκ e j h)) (conjOneParameterGroup₂ y⁻¹ z) _
      (inv_mem (mem_kernel_of_conj_aut_oneParameter_eq Λ _ ⟨β, hβ⟩ _ a2 a1)) (by change β.1 _ = _; rw [← a2]; group) ⟨1, one_mem _, by simpa using a1⟩
    refine ⟨y * f * y⁻¹, nN.conj_mem _ f1 y, ?_⟩
    rw [conjOneParameterGroup_apply] at f2
    change _ = _ * (_ * A.c 1 * _) * _
    rw [show z (ofAdd 1) = y * (y⁻¹ * z (ofAdd 1) * y⁻¹⁻¹) * y⁻¹ by group, f2]; group
  have hb := continuous_lastCuspAutGroup_induced A ⟨β, hβ⟩
  obtain ⟨β, b, u⟩ := β
  obtain ⟨b1, b2, b3, s, b4⟩ := hβ
  dsimp only at b1 b2 b3 b4 hu e hb
  obtain ⟨c1, c2, c3⟩ := (cu p g n F S A.hyp).2.2 i
  obtain ⟨r, hr⟩ := isConj_iff.1 (b4 i.castSucc)
  let c := conjOneParameterGroup₂ y (A.T.c i.castSucc)
  have hz : ∀ t, A.φ (z t) = A.φ y * S.c i t * (A.φ y)⁻¹ := fun t => by
    rw [Sc, ← map_inv, ← map_mul, ← map_mul]
    exact DFunLike.congr_fun (continuous_hom_padicInt_ext_one (A.φ.comp z).toMonoidHom (A.φ.comp c).toMonoidHom (A.φ.comp z).continuous_toFun (A.φ.comp c).continuous_toFun h) t
  have e' : β (z (ofAdd 1)) = q⁻¹ * z (ofAdd (u : ℤ_[p])) * q⁻¹⁻¹ := by rw [← e]; group
  have p1 : β (z _) = _ := map_apply_ofAdd_eq_conj_of_one z z β.toMonoidHom b1 u _ e' (u⁻¹ : ℤ_[p]ˣ)
  have p2 : β (A.T.c i.castSucc _) = _ := map_apply_ofAdd_eq_conj_of_one _ _ β.toMonoidHom b1 u _ hr.symm (u⁻¹ : ℤ_[p]ˣ)
  rw [Units.mul_inv] at p1 p2
  have p3 : A.φ (y⁻¹ * q * β y * r) * A.φ (A.T.c (s i.castSucc) (ofAdd 1)) * (A.φ (y⁻¹ * q * β y * r))⁻¹ = S.c i (ofAdd 1) := by
    have q1 := congrArg A.φ p1
    have q2 := congrArg A.φ p2
    simp only [b2, hz, map_mul, map_inv, ← Sc] at q1 q2 ⊢
    rw [q2] at q1
    rw [show S.c i (ofAdd 1) = (A.φ y)⁻¹ * A.φ q * ((A.φ q)⁻¹ * (A.φ y * S.c i (ofAdd 1) * (A.φ y)⁻¹) * (A.φ q)⁻¹⁻¹) * (A.φ q)⁻¹ * A.φ y by group, ← q1]; group
  have h6 : s i.castSucc = i.castSucc := by
    have h5 := isConj_iff.2 ⟨_, p3⟩
    generalize s i.castSucc = l at h5
    revert h5
    refine Fin.lastCases (fun h5 => ?_) (fun l h5 => ?_) l
    · rw [show A.φ (A.T.c (Fin.last n) (ofAdd 1)) = 1 from map_lastCusp_eq_one A 1, isConj_one_right] at h5
      have : (1 : ℤ_[p]) = 0 := c1 (h5.trans (map_one _).symm)
      exact absurd this one_ne_zero
    · rw [← Sc] at h5
      rw [(c3 l 1 h5).1]
  rw [h6] at p3 hr
  rw [← Sc] at p3
  obtain ⟨t, ht⟩ := c2 _ (mul_inv_eq_iff_eq_mul.1 p3)
  let κ := y * A.T.c i.castSucc t * (q * β y * r)⁻¹
  have hκ : A.φ κ = 1 := by
    simp only [κ]
    rw [map_mul, map_mul, ← Sc, ← ht]
    simp only [map_mul, map_inv]; group
  let σ : P →* P := (MulAut.conj (κ * q)).toMonoidHom.comp β.toMonoidHom
  have hσ : ∀ x, σ x = κ * q * β x * (κ * q)⁻¹ := fun _ => rfl
  have en : A.MovesKernelCusps σ u fun x => A.φ q * b x := ⟨(continuous_const.mul b1).mul continuous_const, fun x => ⟨κ * q * β x, by simp [hκ, b2], by
    rw [hσ, map_mul, map_mul, map_inv, b3, mul_one]; group⟩⟩
  have hc : Function.Injective (A.φ.comp c) := fun a a' H => c1 (by
    have H : A.φ (y * _ * y⁻¹) = A.φ (y * _ * y⁻¹) := H
    simpa [← Sc] using H)
  have e1 : σ (c (ofAdd 1)) = c (ofAdd (u : ℤ_[p])) := by
    have : A.T.c i.castSucc (ofAdd (u : ℤ_[p])) = A.T.c i.castSucc t * A.T.c i.castSucc (ofAdd (u : ℤ_[p])) * (A.T.c i.castSucc t)⁻¹ := by
      rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
    rw [hσ, conjOneParameterGroup_apply, conjOneParameterGroup_apply, map_mul, map_mul, map_inv, this, ← hr]
    simp only [κ]; group
  have e2 : b (A.φ (c (ofAdd 1))) = (A.φ q)⁻¹ * A.φ (c (ofAdd (u : ℤ_[p]))) * (A.φ q)⁻¹⁻¹ := by
    rw [← e1, hσ, ← b2]
    simp only [map_mul, map_inv, hκ]; group
  have h0 : z (ofAdd 1) * (c (ofAdd 1))⁻¹ ∈ Λ.H 1 := by
    rw [Λ.one]
    change A.φ _ = 1
    rw [map_mul, map_inv, h]; exact mul_inv_cancel _
  exact k2_ind Λ σ u _ en (c (ofAdd 1))
    (fun z κ hκ e j h => k2_fix Λ h1 c hc (j + 1) _ h (leadingMeasure_add_two_eq_zero_of_smul_invariant Λ S c z hc σ u _ b hb hu en e1 e2 κ hκ e j h)) z κ hκ
    (by rw [hσ, ← e]; group) (k2_fix Λ h1 c hc 0 _ h0 (leadingMeasure_one_eq_zero_of_powersAgreeOnCharacters Λ lx i.pos _ _ h ea))
end ProPGrothendieck.CuspidalExtension
