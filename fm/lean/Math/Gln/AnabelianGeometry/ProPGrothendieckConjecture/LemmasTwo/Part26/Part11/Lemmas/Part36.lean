import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem exists_padic_hom_map_generators {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P] {g : ℕ} {a b : Fin g → P} (pa : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P)) (hg : 2 ≤ g) (u v : Fin g → ℤ_[p]) :
    ∃ l : P →* Multiplicative ℤ_[p], Continuous l ∧ (∀ i, l (a i) = ofAdd (u i)) ∧ ∀ i, l (b i) = ofAdd (v i) := by
  have sf := isProPSurfaceGroup_of_presentation pa hg p
  have := normal_sInf_pcS (p := p) (V := P)
  have := totallyDisconnected_quotient_sInf_pcS (p := p) (V := P)
  have : MeasureValuedCocycles.Pf (P ⧸ sInf (pcS p P)) := {}
  have sf' := sf_quotient_sInf_pcS sf
  let S : CuspidalExtension.ProPSurfaceGroup p g 0 (P ⧸ sInf (pcS p P)) := ⟨QuotientGroup.mk' (sInf (pcS p P)) ∘ a, QuotientGroup.mk' (sInf (pcS p P)) ∘ b, Fin.elim0, index_eq_prime_pow_quotient_sInf_pcS, by simpa [CuspidalExtension.rel, rel] using sf'.2.1, fun D _ _ o x y z r => by simpa [funext_iff] using sf'.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩
  obtain ⟨l, l1, l2, -⟩ := CuspidalExtension.exists_padic_character_trivial_on_cusps S u v
  exact ⟨l.toMonoidHom.comp (QuotientGroup.mk' _), l.continuous.comp QuotientGroup.continuous_mk, l1, l2⟩
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q]
theorem exists_algebraic_eigenvalues_mul_eq_one (a b : Fin (h + 1) → Q) (gen : ∀ V : Subgroup Q, IsClosed (V : Set Q) → (∀ i, a i ∈ V) → (∀ i, b i ∈ V) → ∀ y, y ∈ V)
    (du : ∀ u v : Fin (h + 1) → ℤ_[p], ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧ (∀ i, l (a i) = ofAdd (u i)) ∧ ∀ i, l (b i) = ofAdd (v i))
    (H : Submodule ℂ_[p] (Q → ℂ_[p])) (hH : ∀ l, l ∈ H ↔ Continuous l ∧ ∀ x y, l (x * y) = l x + l y)
    (A : End ℂ_[p] H) (σ τ : Q →* Q) (cτ : Continuous τ) (στ : ∀ x, σ (τ x) = x) (τσ : ∀ x, τ (σ x) = x) (hA : ∀ (l : H) x, (A l).1 (σ x) = l.1 x) (u : ℤ_[p]ˣ)
    (hσ : ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (σ ∘ a) (σ ∘ b) l m = (u : ℤ_[p]) * om p a b l m) :
    H ≠ ⊥ ∧ ∃ α α' : PadicAlgCl p, A.HasEigenvalue (α : ℂ_[p]) ∧ A.HasEigenvalue (α' : ℂ_[p]) ∧ algebraMap ℚ_[p] (PadicAlgCl p) (u : ℤ_[p]) * α * α' = 1 := by
  classical
  choose l l0 l1 l2 using fun i => du (Pi.single i 1) 0
  choose m m0 m1 m2 using fun i => du 0 (Pi.single i 1)
  let lam : Fin (h + 1) ⊕ Fin (h + 1) → Q →* Multiplicative ℤ_[p] := Sum.elim l m
  have cl : ∀ i, Continuous (lam i) := by rintro (i | i); exacts [l0 i, m0 i]
  let x : Fin (h + 1) ⊕ Fin (h + 1) → Q := Sum.elim a b
  have dl : ∀ i j, toAdd (lam i (x j)) = if i = j then 1 else 0 := by
    rintro (i | i) (j | j) <;> simp [lam, x, l1, l2, m1, m2, Pi.single_apply, eq_comm]
  have z := (SurfaceActionWeightCriterion.isometry_zC (p := p)).continuous
  let β : Fin (h + 1) ⊕ Fin (h + 1) → H := fun i => ⟨fun q => zC p (toAdd (lam i q)), (hH _).2 ⟨by have := cl i; fun_prop, fun a b => by simp⟩⟩
  have ext : ∀ φ ψ : H, (∀ i, φ.1 (x i) = ψ.1 (x i)) → φ = ψ := fun φ ψ e => by
    obtain ⟨a1, a2⟩ := (hH _).1 φ.2
    obtain ⟨b1, b2⟩ := (hH _).1 ψ.2
    let f : Q →* Multiplicative ℂ_[p] := .mk' (fun q => ofAdd (φ.1 q)) fun a b => congrArg ofAdd (a2 a b)
    let f' : Q →* Multiplicative ℂ_[p] := .mk' (fun q => ofAdd (ψ.1 q)) fun a b => congrArg ofAdd (b2 a b)
    have := gen (f.eqLocus f') (isClosed_eq (continuous_ofAdd.comp a1) (continuous_ofAdd.comp b1)) (fun i => congrArg ofAdd (e (.inl i))) (fun i => congrArg ofAdd (e (.inr i)))
    exact Subtype.ext (funext fun q => congrArg toAdd (this q))
  have ev : ∀ (c : Fin (h + 1) ⊕ Fin (h + 1) → ℂ_[p]) j, (∑ i, c i • β i).1 (x j) = c j := fun c j => by
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single j (fun i _ n => by simp [β, dl, n]) (fun n => absurd (Finset.mem_univ _) n)]
    simp [β, dl]
  have ex : ∀ φ : H, ∑ i, φ.1 (x i) • β i = φ := fun φ => ext _ _ fun j => ev _ j
  have : FiniteDimensional ℂ_[p] H := Module.Finite.of_surjective (Fintype.linearCombination ℂ_[p] β) fun φ => ⟨_, (Fintype.linearCombination_apply _ _ _).trans (ex φ)⟩
  have Ab : ∀ (φ : H) q, (A φ).1 q = φ.1 (τ q) := fun φ q => by have := hA φ (τ q); rwa [στ] at this
  let M : Matrix (Fin (h + 1) ⊕ Fin (h + 1)) (Fin (h + 1) ⊕ Fin (h + 1)) (PadicAlgCl p) := fun j i => algebraMap ℚ_[p] (PadicAlgCl p) (toAdd (lam i (τ (x j))) : ℤ_[p])
  obtain ⟨α, hα⟩ := End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  have mv : ∀ j, ∑ i, M j i * v i = α * v j := fun j => congrFun ((Matrix.toLin'_apply M v).symm.trans hv.apply_eq_smul) j
  have e1 : A.HasEigenvalue (algebraMap (PadicAlgCl p) ℂ_[p] α) := End.hasEigenvalue_of_hasEigenvector (x := ∑ i, algebraMap (PadicAlgCl p) ℂ_[p] (v i) • β i) ⟨End.mem_eigenspace_iff.2 (ext _ _ fun j => by
    rw [Ab, Submodule.coe_smul, Pi.smul_apply, ev, smul_eq_mul, ← map_mul, ← mv, map_sum, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, mul_comm]
      exact congrArg (_ * ·) (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] _)), fun o => hv.2 (funext fun j => (map_eq_zero (algebraMap (PadicAlgCl p) ℂ_[p])).1 ((ev _ j).symm.trans (by rw [o])))⟩
  have key : ∀ i j, zC p u * MarkedSurfaceGroups.rvB a b (A (β i)).1 (A (β j)).1 = MarkedSurfaceGroups.rvB a b (β i).1 (β j).1 := fun i j => by
    have t := congrArg (zC p) (hσ ((lam i).comp τ) ((lam j).comp τ) ((cl i).comp cτ) ((cl j).comp cτ))
    simp only [om, Function.comp, MonoidHom.comp_apply, τσ, map_sum, map_mul, map_sub] at t
    rw [MarkedSurfaceGroups.handle_bilinForm_eq_sum, MarkedSurfaceGroups.handle_bilinForm_eq_sum]
    simp only [Ab, β]
    exact t.symm
  obtain ⟨n0, e2⟩ := X.hasEigenvalue_inv_of_scaled_form A ((MarkedSurfaceGroups.rvB a b).compl₁₂ H.subtype H.subtype) (zC p u) _ (fun φ ψ => by
    obtain ⟨c, rfl⟩ : ∃ c : Fin (h + 1) ⊕ Fin (h + 1) → ℂ_[p], φ = ∑ i, c i • β i := ⟨_, (ex φ).symm⟩
    obtain ⟨d, rfl⟩ : ∃ d : Fin (h + 1) ⊕ Fin (h + 1) → ℂ_[p], ψ = ∑ i, d i • β i := ⟨_, (ex ψ).symm⟩
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := key j i
    simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply] at this ⊢
    rw [← this]; ring) (fun φ n => by
    obtain ⟨j, hj⟩ : ∃ j, φ.1 (x j) ≠ 0 := by_contra fun c => n (ext _ _ fun j => not_not.1 (not_exists.1 c j))
    rcases j with j | j
    · refine ⟨β (.inr j), ?_⟩
      have : ∀ i, φ.1 (a i) * (β (.inr j)).1 (b i) - φ.1 (b i) * (β (.inr j)).1 (a i) = if j = i then φ.1 (a i) else 0 := fun i => by
        have a := dl (.inr j) (.inr i); have b := dl (.inr j) (.inl i)
        simp only [x, Sum.elim_inr, Sum.elim_inl, Sum.inr.injEq, reduceCtorEq, if_false] at a b
        simp only [β, a, b]; split_ifs <;> simp
      simpa [MarkedSurfaceGroups.handle_bilinForm_eq_sum, this] using (show φ.1 (a j) ≠ 0 from hj)
    · refine ⟨β (.inl j), ?_⟩
      have : ∀ i, φ.1 (a i) * (β (.inl j)).1 (b i) - φ.1 (b i) * (β (.inl j)).1 (a i) = if j = i then -φ.1 (b i) else 0 := fun i => by
        have a := dl (.inl j) (.inr i); have b := dl (.inl j) (.inl i)
        simp only [x, Sum.elim_inr, Sum.elim_inl, Sum.inl.injEq, reduceCtorEq, if_false] at a b
        simp only [β, a, b]; split_ifs <;> simp
      simpa [MarkedSurfaceGroups.handle_bilinForm_eq_sum, this] using (show φ.1 (b j) ≠ 0 from hj)) e1
  have zc : zC p u = algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) (u : ℤ_[p])) := IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] _
  rw [zc, ← map_mul] at n0 e2
  rw [← map_inv₀] at e2
  refine ⟨fun o => ?_, α, _, e1, e2, mul_inv_cancel₀ fun o => n0 (by rw [o, map_zero])⟩
  have := congrFun (congrArg Subtype.val (Subsingleton.elim (h := (Submodule.subsingleton_iff_eq_bot.2 o)) (β (.inl 0)) 0)) (x (.inl 0))
  simp [β, dl] at this
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
