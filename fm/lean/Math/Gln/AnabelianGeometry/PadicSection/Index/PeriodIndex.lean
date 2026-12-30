import Gln.AnabelianGeometry.PadicSection.Index.Action
import Gln.AnabelianGeometry.PadicSection.Index.Hilbert90

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

private theorem exists_cocycle_pow {G K L : Type} [Group G] [TopologicalSpace G] [Field K] [Field L]
    [Algebra K L] (τ : G → K →+* K) (ρ : G →* RingAut L)
    (hτ : ∀ γ a, ρ γ (algebraMap K L a) = algebraMap K L (τ γ a))
    (hρ : ∀ x, IsLocallyConstant fun γ => ρ γ x) (f : G → L) (hf : IsLocallyConstant f)
    (h0 : ∀ γ, f γ ≠ 0) (hc : ∀ γ δ, ∃ c : K, f γ * ρ γ (f δ) = algebraMap K L c * f (γ * δ))
    (W : Submodule K L) [FiniteDimensional K W] (hW : ∀ γ, ∀ x ∈ W, f γ * ρ γ x ∈ W) :
    ∃ u : G → L, IsLocallyConstant u ∧ (∀ γ δ, u (γ * δ) = u γ * ρ γ (u δ)) ∧
      ∀ γ, ∃ d : K, d ≠ 0 ∧ u γ = d • f γ ^ Module.finrank K W := by
  choose c hc using hc
  have hc0 (γ δ : G) : c γ δ ≠ 0 := fun e => by simpa [e, h0] using hc γ δ
  let b := Module.finBasis K W
  let T (γ : G) : W →ₛₗ[τ γ] W :=
    { toFun x := ⟨f γ * ρ γ x, hW γ x x.2⟩
      map_add' x y := Subtype.ext (by simp [mul_add])
      map_smul' a x := Subtype.ext (by simp [Algebra.smul_def, hτ, mul_left_comm]) }
  have hT (γ δ : G) (x : W) : T γ (T δ x) = c γ δ • T (γ * δ) x := Subtype.ext <| by
    change f γ * ρ γ (f δ * ρ δ x) = c γ δ • (f (γ * δ) * ρ (γ * δ) x)
    rw [map_mul, ← mul_assoc, hc, Algebra.smul_def, mul_assoc, map_mul ρ]
    rfl
  let A (γ : G) := b.toMatrix fun j => T γ (b j)
  have hA (γ δ : G) : A γ * (τ γ).mapMatrix (A δ) = c γ δ • A (γ * δ) := by
    ext i j
    have := congrArg (fun x => b.repr x i) (hT γ δ (b j))
    rw [← b.sum_repr (T δ (b j)), map_sum] at this
    simp only [map_sum, map_smulₛₗ, Finsupp.finsetSum_apply, Finsupp.smul_apply] at this
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this
  have hdet (γ δ : G) :
      (A γ).det * τ γ (A δ).det = c γ δ ^ Module.finrank K W * (A (γ * δ)).det := by
    rw [RingHom.map_det, ← Matrix.det_mul, hA, Matrix.det_smul, Fintype.card_fin]
  have hA1 : A 1 = c 1 1 • 1 := by
    have hf1 : f 1 = algebraMap K L (c 1 1) := by simpa [h0] using hc 1 1
    have (x : W) : T 1 x = c 1 1 • x := Subtype.ext (by simp [T, hf1, Algebra.smul_def])
    ext i j
    simp [A, b.toMatrix_apply, this, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hA0 (γ : G) : (A γ).det ≠ 0 := fun e => by simpa [e, hA1, hc0] using hdet γ γ⁻¹
  have hAc : IsLocallyConstant A := (IsLocallyConstant.iff_eventually_eq _).2 fun γ =>
    (Filter.eventually_all.2 fun j => (hf.mul (hρ (b j))).eventually_eq γ).mono fun δ hδ =>
      congrArg b.toMatrix (funext fun j => Subtype.ext (hδ j))
  refine ⟨fun γ => (A γ).det⁻¹ • f γ ^ Module.finrank K W,
    hAc.comp₂ hf fun a x => a.det⁻¹ • x ^ Module.finrank K W, fun γ δ => ?_,
    fun γ => ⟨_, inv_ne_zero (hA0 γ), rfl⟩⟩
  have hs (a : K) (x : L) : ρ γ (a • x) = τ γ a • ρ γ x := by simp [Algebra.smul_def, hτ]
  simp only [hs]
  rw [smul_mul_smul_comm, map_pow, ← mul_pow, hc, ← Algebra.smul_def, smul_pow, smul_smul, map_inv₀,
    ← mul_inv, hdet, mul_inv_rev, inv_mul_cancel_right₀ (pow_ne_zero _ (hc0 γ δ))]

private theorem exists_multiple {n : ℕ} (hn : n.Prime) (h2 : n ≠ 2) {e : ℤ} (he : ¬ (n : ℤ) ∣ e)
    (g : ℕ) : ∃ m : ℤ, 2 * g ≤ m * e ∧ ¬ (n : ℤ) ∣ (m * e + 1 - g) * (m * e) := by
  have hp : Prime (n : ℤ) := Nat.prime_iff_prime_int.1 hn
  have h3 : 2 < (n : ℤ) := by have := hn.two_le; omega
  have hee : ¬ (n : ℤ) ∣ e * e := hp.not_dvd_mul he he
  obtain ⟨s, hs0, hs2, hs⟩ : ∃ s : ℤ, 0 < s ∧ s ≤ 2 ∧ ¬ (n : ℤ) ∣ (n * g + s) * (e * e) + 1 - g := by
    by_contra! h
    exact hee (((h 2 two_pos le_rfl).sub (h 1 one_pos one_le_two)).trans (dvd_of_eq (by ring)))
  have hpos : 0 < e * e := mul_self_pos.2 fun h => he (h ▸ dvd_zero _)
  refine ⟨(n * g + s) * e, ?_, ?_⟩ <;> rw [mul_assoc _ e e]
  · exact le_trans (by nlinarith) (le_mul_of_one_le_right (by positivity) hpos)
  · refine hp.not_dvd_mul hs (hp.not_dvd_mul (fun h => ?_) hee)
    have := Int.le_of_dvd hs0 ((dvd_add_right (dvd_mul_right _ _)).1 h)
    omega

namespace GaloisModel
variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} (M : GaloisModel Y)

theorem exists_finrank_smul_sub_mem {E : Dv (PadicAlgCl p) Y.F} (hE : ∀ γ, M.act γ E - E ∈ PrincipalDivisors₂ Y) :
    ∃ u : Y.F,
      (Module.finrank (PadicAlgCl p) (RiemannRochSubspace₄ E) : ℤ) • E - dv (PadicAlgCl p) u ∈ M.rationalDivisors := by
  obtain ⟨f, hf, hdiv⟩ : ∃ f : M.Γ → Y.F, IsLocallyConstant f ∧ ∀ γ, IsDiv Y (f γ) (M.act γ E - E) := by
    choose! φ hφ using fun D => (mem_Pr_iff_exists_isDiv (X := Y) D).1
    exact ⟨_, (M.isLocallyConstant_act E).comp fun D => φ (D - E), fun γ => hφ _ (hE γ)⟩
  have h0 (γ : M.Γ) : f γ ≠ 0 := (hdiv γ).1
  have hord (γ : M.Γ) (V) : ord (M.actPlace γ V) (f γ) = E V - E (M.actPlace γ V) := by
    rw [← (hdiv γ).2, Finsupp.sub_apply, act_actPlace]
  have hc (γ δ : M.Γ) : ∃ c, f γ * M.ρ γ (f δ) = algebraMap (PadicAlgCl p) Y.F c * f (γ * δ) := by
    have h := isDiv_mul_add (isDiv_mul_add (hdiv γ) (M.isDiv_act γ (hdiv δ)))
      (isDiv_inv_neg (hdiv (γ * δ)))
    rw [map_sub, act_mul, sub_add_sub_cancel', add_neg_cancel] at h
    obtain ⟨c, hc⟩ := const_of_regular fun V => (h.2 V).le
    exact ⟨c, by rw [← hc, inv_mul_cancel_right₀ (h0 _)]⟩
  have hW (γ : M.Γ) (x : Y.F) (hx : x ∈ RiemannRochSubspace₄ E) : f γ * M.ρ γ x ∈ RiemannRochSubspace₄ E := by
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    refine (mem_riemannRochSpace_iff₆ _ _).2 (.inr ((M.actPlace_bijective γ).2.forall.2 fun V => ?_))
    have := ((mem_riemannRochSpace_iff₆ _ _).1 hx).resolve_left hx0 V
    rw [ord_mul _ (h0 γ) ((map_ne_zero _).2 hx0), hord, ord_actPlace]
    omega
  have := riemannRochSpace_finiteDimensional E
  obtain ⟨c, hloc, hmul, hd⟩ := exists_cocycle_pow (fun γ : M.Γ => γ.1.toRingEquiv.toRingHom) M.ρ
    M.map_algebraMap M.isLocallyConstant_apply f hf h0 hc (RiemannRochSubspace₄ E) hW
  choose d hd0 hd using hd
  have hc0 (γ : M.Γ) : c γ ≠ 0 := hd γ ▸ smul_ne_zero (hd0 γ) (pow_ne_zero _ (h0 γ))
  obtain ⟨u, hu0, hu⟩ := M.hilbert90 c hloc hc0 hmul
  refine ⟨u, fun γ => Finsupp.ext ((M.actPlace_bijective γ).2.forall.2 fun V => ?_)⟩
  have h := M.ord_actPlace γ V u
  rw [hu, ord_mul _ (hc0 γ) hu0, hd, ord_smul _ (hd0 γ), ord_pow, hord] at h
  simp only [act_actPlace, Finsupp.sub_apply, Finsupp.smul_apply, principal_divisor_apply_eq_ord, smul_eq_mul]
  linear_combination h

theorem exists_rationalDivisor_of_class {n : ℕ} (hn : n.Prime) (h2 : n ≠ 2)
    {E : Dv (PadicAlgCl p) Y.F} (hE : ∀ γ, M.act γ E - E ∈ PrincipalDivisors₂ Y) (hd : ¬ (n : ℤ) ∣ deg E) :
    ∃ D ∈ M.rationalDivisors, ¬ (n : ℤ) ∣ deg D := by
  obtain ⟨m, hg, hm⟩ := exists_multiple hn h2 hd (gen (PadicAlgCl p) Y.F)
  rw [← deg_smul] at hg hm
  obtain ⟨u, hu⟩ := M.exists_finrank_smul_sub_mem (E := m • E) fun γ => by
    rw [map_zsmul, ← smul_sub]
    exact zsmul_mem (hE γ) m
  refine ⟨_, hu, ?_⟩
  rwa [deg_sub, deg_principal_divisor_eq_zero₂, sub_zero, deg_smul, ← dim_eq_finrank_riemannRochSpace, (riemann_roch_of_large_deg (by omega)).2]

end GaloisModel
end MainClauses.AnabelianReciprocity.PadicSection.Index
