import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open Module Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem hasEigenvalue_inv_of_scaled_form {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (A : End k V) (ω : V →ₗ[k] V →ₗ[k] k) (u α : k)
    (h : ∀ l m, u * ω (A l) (A m) = ω l m) (nd : ∀ l, l ≠ 0 → ∃ m, ω l m ≠ 0) (ha : A.HasEigenvalue α) : u * α ≠ 0 ∧ A.HasEigenvalue (u * α)⁻¹ := by
  obtain ⟨l, hl⟩ := ha.exists_hasEigenvector
  obtain ⟨m₀, hm₀⟩ := nd l hl.2
  have e : ∀ m, ω l m = u * α * ω l (A m) := fun m => by rw [← h, hl.apply_eq_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  have n0 : u * α ≠ 0 := fun z => hm₀ (by rw [e, z, zero_mul])
  refine ⟨n0, by_contra fun c => hm₀ ?_⟩
  rw [End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff, not_not, End.isUnit_iff] at c
  obtain ⟨m, rfl⟩ := c.2 m₀
  rw [LinearMap.sub_apply, map_sub, Module.algebraMap_end_apply, map_smul, smul_eq_mul, e m, ← mul_assoc, inv_mul_cancel₀ n0, one_mul, sub_self]
variable {p : ℕ} [Fact p.Prime] {h k : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
theorem exists_algebraic_eigenvalue_pair_mul_eq_one (T : CuspidalExtension.ProPSurfaceGroup p (h + 1) (k + 1) Q) (H : Submodule ℂ_[p] (Q → ℂ_[p])) (hH : ∀ l, l ∈ H ↔ Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ b, l (T.c b (ofAdd 1)) = 0)
    (A : End ℂ_[p] H) (σ : Q →* Q) (cσ : Continuous σ) (sσ : Surjective σ) (hA : ∀ (l : H) x, (A l).1 (σ x) = l.1 x) (u : ℤ_[p]ˣ)
    (hσ : ∀ b, ∃ t, σ (T.c b (ofAdd 1)) = t * T.c b (ofAdd (u : ℤ_[p])) * t⁻¹) :
    ∃ α α' : PadicAlgCl p, A.HasEigenvalue (α : ℂ_[p]) ∧ A.HasEigenvalue (α' : ℂ_[p]) ∧ algebraMap ℚ_[p] (PadicAlgCl p) (u : ℤ_[p]) * α * α' = 1 := by
  classical
  choose l l1 l2 l3 using fun i => CuspidalExtension.exists_padic_character_trivial_on_cusps T (Pi.single i 1) 0
  choose m m1 m2 m3 using fun i => CuspidalExtension.exists_padic_character_trivial_on_cusps T 0 (Pi.single i 1)
  let lam : Fin (h + 1) ⊕ Fin (h + 1) → Q →ₜ* Multiplicative ℤ_[p] := Sum.elim l m
  let x : Fin (h + 1) ⊕ Fin (h + 1) → Q := Sum.elim T.a T.b
  have dl : ∀ i j, toAdd (lam i (x j)) = if i = j then 1 else 0 := by
    rintro (i | i) (j | j) <;> simp [lam, x, l1, l2, m1, m2, Pi.single_apply, eq_comm]
  have z := (SurfaceActionWeightCriterion.isometry_zC (p := p)).continuous
  let β : Fin (h + 1) ⊕ Fin (h + 1) → H := fun i => ⟨fun q => zC p (toAdd (lam i q)), (hH _).2 ⟨by fun_prop, fun a b => by simp, fun b => by
    rcases i with i | i <;> simp [lam, l3, m3]⟩⟩
  have ext : ∀ φ ψ : H, (∀ i, φ.1 (x i) = ψ.1 (x i)) → φ = ψ := fun φ ψ e => by
    obtain ⟨a1, a2, a3⟩ := (hH _).1 φ.2
    obtain ⟨b1, b2, b3⟩ := (hH _).1 ψ.2
    have := MeasureValuedCocycles.continuous_hom_ext_of_topological_generators T.dense (.mk' (fun q => ofAdd (φ.1 q)) fun a b => congrArg ofAdd (a2 a b)) (.mk' (fun q => ofAdd (ψ.1 q)) fun a b => congrArg ofAdd (b2 a b)) (continuous_ofAdd.comp a1) (continuous_ofAdd.comp b1) (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact congrArg ofAdd (e (.inl i))
      · exact congrArg ofAdd (e (.inr i))
      · exact congrArg ofAdd ((a3 i).trans (b3 i).symm))
    exact Subtype.ext (funext fun q => congrArg toAdd (DFunLike.congr_fun this q))
  have ev : ∀ (c : Fin (h + 1) ⊕ Fin (h + 1) → ℂ_[p]) j, (∑ i, c i • β i).1 (x j) = c j := fun c j => by
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single j (fun i _ n => by simp [β, dl, n]) (fun n => absurd (Finset.mem_univ _) n)]
    simp [β, dl]
  have ex : ∀ φ : H, ∑ i, φ.1 (x i) • β i = φ := fun φ => ext _ _ fun j => ev _ j
  have : FiniteDimensional ℂ_[p] H := Module.Finite.of_surjective (Fintype.linearCombination ℂ_[p] β) fun φ => ⟨_, (Fintype.linearCombination_apply _ _ _).trans (ex φ)⟩
  choose τ hτ using sσ
  have Ab : ∀ (φ : H) q, (A φ).1 q = φ.1 (τ q) := fun φ q => by have := hA φ (τ q); rwa [hτ] at this
  let M : Matrix (Fin (h + 1) ⊕ Fin (h + 1)) (Fin (h + 1) ⊕ Fin (h + 1)) (PadicAlgCl p) := fun j i => algebraMap ℚ_[p] (PadicAlgCl p) (toAdd (lam i (τ (x j))) : ℤ_[p])
  obtain ⟨α, hα⟩ := End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  have mv : ∀ j, ∑ i, M j i * v i = α * v j := fun j => congrFun ((Matrix.toLin'_apply M v).symm.trans hv.apply_eq_smul) j
  have e1 : A.HasEigenvalue (algebraMap (PadicAlgCl p) ℂ_[p] α) := End.hasEigenvalue_of_hasEigenvector (x := ∑ i, algebraMap (PadicAlgCl p) ℂ_[p] (v i) • β i) ⟨End.mem_eigenspace_iff.2 (ext _ _ fun j => by
    rw [Ab, Submodule.coe_smul, Pi.smul_apply, ev, smul_eq_mul, ← map_mul, ← mv, map_sum, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, mul_comm]
      exact congrArg (_ * ·) (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] _)), fun o => hv.2 (funext fun j => (map_eq_zero (algebraMap (PadicAlgCl p) ℂ_[p])).1 ((ev _ j).symm.trans (by rw [o])))⟩
  choose t ht using hσ
  have ho : ∀ φ : H, SurfaceGroupOuterActions.C.IsZeroExtendedHom ⊤ φ.1 := fun φ => let ⟨a1, a2, _⟩ := (hH _).1 φ.2; ⟨a1, fun q n => absurd trivial n, fun a _ b _ => a2 a b⟩
  obtain ⟨n0, e2⟩ := hasEigenvalue_inv_of_scaled_form A ((MarkedSurfaceGroups.rvB T.a T.b).compl₁₂ H.subtype H.subtype) (zC p u) _ (fun φ ψ => by
    have := W.hf_of p (h + 1) k Q T σ u t (A ψ).1 (A φ).1 cσ ht (ho _) (ho _) ((hH _).1 (A φ).2).2.2
    simp only [hA, ((hH _).1 (A ψ).2).2.2, mul_zero, Finset.sum_const_zero, sub_zero] at this
    exact this.symm) (fun φ n => by
    obtain ⟨j, hj⟩ : ∃ j, φ.1 (x j) ≠ 0 := by_contra fun c => n (ext _ _ fun j => not_not.1 (not_exists.1 c j))
    rcases j with j | j
    · refine ⟨β (.inr j), ?_⟩
      have : ∀ i, φ.1 (T.a i) * (β (.inr j)).1 (T.b i) - φ.1 (T.b i) * (β (.inr j)).1 (T.a i) = if j = i then φ.1 (T.a i) else 0 := fun i => by
        have a := dl (.inr j) (.inr i); have b := dl (.inr j) (.inl i)
        simp only [x, Sum.elim_inr, Sum.elim_inl, Sum.inr.injEq, reduceCtorEq, if_false] at a b
        simp only [β, a, b]; split_ifs <;> simp
      simpa [MarkedSurfaceGroups.handle_bilinForm_eq_sum, this] using (show φ.1 (T.a j) ≠ 0 from hj)
    · refine ⟨β (.inl j), ?_⟩
      have : ∀ i, φ.1 (T.a i) * (β (.inl j)).1 (T.b i) - φ.1 (T.b i) * (β (.inl j)).1 (T.a i) = if j = i then -φ.1 (T.b i) else 0 := fun i => by
        have a := dl (.inl j) (.inr i); have b := dl (.inl j) (.inl i)
        simp only [x, Sum.elim_inr, Sum.elim_inl, Sum.inl.injEq, reduceCtorEq, if_false] at a b
        simp only [β, a, b]; split_ifs <;> simp
      simpa [MarkedSurfaceGroups.handle_bilinForm_eq_sum, this] using (show φ.1 (T.b j) ≠ 0 from hj)) e1
  have zc : zC p u = algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) (u : ℤ_[p])) := IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] _
  rw [zc, ← map_mul] at n0 e2
  rw [← map_inv₀] at e2
  exact ⟨α, _, e1, e2, mul_inv_cancel₀ fun o => n0 (by rw [o, map_zero])⟩
end ProPGrothendieck.MotivicMarkedExtensions.X
