import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CyclicCocycles
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CocycleAnnihilation.Coboundary
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CocycleAnnihilation.CyclotomicCocycle
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CocycleAnnihilation.Telescoping
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryPrimes.UniformChoice
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ}

theorem eventually_detect_unif {R₀ 𝔤 : Type} [CommRing R₀] [IsCNL R₀] [Algebra ℤ_[p] R₀] [AddCommGroup 𝔤] [Module R₀ 𝔤] [Module.Finite R₀ 𝔤]
    (S₀ : A.Level) (Ad : Representation R₀ D.K.G 𝔤) (hAk : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → Ad x = 1)
    (hAc : ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U → ∀ a,
      Ad (g * u) a - Ad g a ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ 𝔤))
    (R : Set D.K.G) (hRo : IsOpen R) (hRc : ∀ g ∈ R, ∀ h, h * g * h⁻¹ ∈ R)
    (hRk : ∀ g ∈ R, ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → g * x ∈ R)
    (W : D.K.G → Submodule R₀ 𝔤) (hWi : ∀ g ∈ R, D.K.ε g = 1 → ∀ a ∈ W g, Ad g a = a)
    (hWc : ∀ g ∈ R, ∀ h, W (h * g * h⁻¹) = (W g).map (Ad h))
    (hWl : ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g ∈ R, ∀ u : D.K.G, (u : 𝔾 p) ∈ U →
      W (g * u) ⊔ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ 𝔤) = W g ⊔ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ 𝔤))
    (hWk : ∀ g ∈ R, ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → W (g * x) = W g) :
    ∀ᶠ S in far A, ∀ (E : Type) [AddCommGroup E] [Module R₀ E] [Module ℤ_[p] E] [IsScalarTower ℤ_[p] R₀ E] [Finite E]
      (y : D.K.G → 𝔤 →ₗ[R₀] E), (∀ g h a, y (g * h) a = y g a + (D.K.ε g : ℤ_[p]) • y h (Ad g⁻¹ a)) →
      (∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U → y (g * u) = y g) →
      (∀ w ∉ S₀.1.set, ∀ g : D.K.G, (g : 𝔾 p) ∈ w.I → y g = 0) →
      (∀ w ∈ S.primes \ S₀.1.primes, frob w ∈ R → ∀ a ∈ W (frob w), y (frob w) a = 0) →
      ∀ g ∈ R, D.K.ε g = 1 → ∀ a ∈ W g, y g a = 0 :=
  (UniformAuxiliaryPrimes.detect S₀ Ad hAk R hRo hRc hRk W hWi hWc hWl hWk).mono
    fun _ H E _ _ _ _ _ y mul cont unr hw => H { E := E, y := y, mul := mul, cont := cont, unr := unr } hw

theorem lemma52 {R₀ E : Type} [CommRing R₀] [Algebra ℤ_[p] R₀] [AddCommGroup E] [Module R₀ E] [Module ℤ_[p] E] [IsScalarTower ℤ_[p] R₀ E]
    (X : D.K.G →* MatrixVectorAlgebra n R₀) (lam : R₀)
    (hs : ∀ Y : Mat n R₀, ∃ b ∈ Submodule.span R₀ (Set.range fun g : D.K.ε.ker => X g), b.y = lam • Y)
    (y : D.K.G → MatrixVectorAlgebra n R₀ →ₗ[R₀] E) (hy : ∀ g h a, y (g * h) a = y g a + (D.K.ε g : ℤ_[p]) • y h (X g⁻¹ * a * X g))
    (hc : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U → y (g * u) = y g)
    (hz : ∀ g : D.K.G, D.K.ε g = 1 → ∀ j, y g (MatrixVectorAlgebra.z j) = 0) (hx : ∀ g : D.K.G, D.K.ε g = 1 → y g (X g) = 0) :
    ∃ (φ : MatrixVectorAlgebra n R₀ →ₗ[R₀] E) (e : Fin (n + 1) → E), ∀ g a, lam ^ 6 • y g a =
      ((D.K.ε g : ℤ_[p]) • φ (X g⁻¹ * a * X g) - φ a) +
        D.K.dε g • ∑ j : Fin (n + 1), (∑ i : Fin (n + 1) with j.1 ≤ i.1, a.y i i) • e j := by
  classical
  have comm : ∀ (r : R₀) (t : ℤ_[p]) (v : E), r • t • v = t • r • v := fun r t v => by
    rw [← algebraMap_smul R₀ t v, ← algebraMap_smul R₀ t (r • v), smul_smul, smul_smul, mul_comm]
  have Xinv : ∀ g : D.K.G, X g⁻¹ * X g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have conj_mul : ∀ g h : D.K.G, ∀ a, X (g * h)⁻¹ * a * X (g * h) = X h⁻¹ * (X g⁻¹ * a * X g) * X h := fun g h a => by
    rw [mul_inv_rev, map_mul, map_mul]; simp only [mul_assoc]
  obtain ⟨ψ, hψ⟩ := ArtinAllFieldsProofs.CyclotomicCocycle.gam (X.comp D.K.ε.ker.subtype) lam hs (fun g => y g)
    (fun g h a => by
      have := hy g h a
      rwa [show D.K.ε g = 1 from g.2, Units.val_one, one_smul] at this)
    (fun g j => hz g g.2 j) (fun g => hx g g.2)
  have hψ' : ∀ g : D.K.G, D.K.ε g = 1 → ∀ a, lam ^ 4 • y g a = ψ (X g⁻¹ * a * X g) - ψ a := fun g hg a => hψ ⟨g, hg⟩ a
  let zL : D.K.G → MatrixVectorAlgebra n R₀ →ₗ[R₀] E := fun g =>
    { toFun a := lam ^ 4 • y g a - ((D.K.ε g : ℤ_[p]) • ψ (X g⁻¹ * a * X g) - ψ a)
      map_add' a a' := by simp only [map_add, smul_add, mul_add, add_mul]; abel
      map_smul' r a := by
        simp only [map_smul, smul_mul_assoc, mul_smul_comm, RingHom.id_apply, smul_sub, comm r]
        rw [smul_comm r (lam ^ 4)] }
  have zL_eq_mul_mul_transpose : ∀ g a, zL g a = lam ^ 4 • y g a - ((D.K.ε g : ℤ_[p]) • ψ (X g⁻¹ * a * X g) - ψ a) := fun g a => rfl
  have zΓ : ∀ g, D.K.ε g = 1 → ∀ a, zL g a = 0 := fun g hg a => by
    rw [zL_eq_mul_mul_transpose, hψ' g hg, hg, Units.val_one, one_smul, sub_self]
  have zco : ∀ g h a, zL (g * h) a = zL g a + (D.K.ε g : ℤ_[p]) • zL h (X g⁻¹ * a * X g) := fun g h a => by
    rw [zL_eq_mul_mul_transpose, zL_eq_mul_mul_transpose, zL_eq_mul_mul_transpose, hy g h a, conj_mul, map_mul D.K.ε, Units.val_mul, mul_smul, smul_add, smul_sub,
      smul_sub, comm]
    abel
  have zinv : ∀ g γ : D.K.G, D.K.ε γ = 1 → ∀ a, zL g (X γ⁻¹ * a * X γ) = zL g a := fun g γ hγ a => by
    have h1 := zco γ g a
    rw [zΓ γ hγ, hγ, Units.val_one, one_smul, zero_add] at h1
    have hγ' : D.K.ε (g⁻¹ * γ * g) = 1 := by simp [map_mul, hγ]
    have h2 := zco g (g⁻¹ * γ * g) a
    rw [zΓ _ hγ', smul_zero, add_zero, show g * (g⁻¹ * γ * g) = γ * g by group] at h2
    exact h1.symm.trans h2
  have zcomm : ∀ g, ∀ b ∈ Submodule.span R₀ (Set.range fun g : D.K.ε.ker => X g), ∀ a, zL g (b * a) = zL g (a * b) := by
    intro g b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨γ, rfl⟩ := hb
      intro a
      have := zinv g γ γ.2 (X γ * a)
      rw [← mul_assoc (X _), Xinv, one_mul] at this
      exact this.symm
    | zero => intro a; simp
    | add b b' _ _ ih ih' => intro a; simp only [add_mul, mul_add, map_add, ih, ih']
    | smul r b _ ih => intro a; simp only [smul_mul_assoc, mul_smul_comm, map_smul, ih]
  have kill1 : ∀ g (i k : Fin (n + 1)), i ≠ k → lam • zL g (MatrixVectorAlgebra.e i k) = 0 := fun g i k hik => by
    obtain ⟨b, hb, hby⟩ := hs (Matrix.single i i 1)
    have hw : (b - lam • MatrixVectorAlgebra.e i i).y = 0 := by simp [hby, MatrixVectorAlgebra.e]
    have := zcomm g b hb (MatrixVectorAlgebra.e i k)
    rw [show b = lam • MatrixVectorAlgebra.e i i + (b - lam • MatrixVectorAlgebra.e i i) by abel, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      MatrixVectorAlgebra.e_left, MatrixVectorAlgebra.e_mul_ne (Ne.symm hik), smul_zero, zero_add, MatrixVectorAlgebra.central hw, map_add, map_smul] at this
    exact add_eq_right.1 this
  have kill2 : ∀ g (j : Fin n), lam • zL g (MatrixVectorAlgebra.z j) = 0 := fun g j => by
    obtain ⟨b, hb, hby⟩ := hs (Matrix.single j.succ j.castSucc 1)
    have hw : (b - lam • MatrixVectorAlgebra.e j.succ j.castSucc).y = 0 := by simp [hby, MatrixVectorAlgebra.e]
    have := zcomm g b hb (MatrixVectorAlgebra.e j.castSucc j.succ)
    rw [show b = lam • MatrixVectorAlgebra.e j.succ j.castSucc + (b - lam • MatrixVectorAlgebra.e j.succ j.castSucc) by abel, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, MatrixVectorAlgebra.central hw, map_add, map_add, map_smul, map_smul, add_left_inj, ← sub_eq_zero,
      ← smul_sub, ← map_sub, ← MatrixVectorAlgebra.z_eq] at this
    exact this
  have diag : ∀ g a, lam • zL g a = ∑ i, a.y i i • (lam • zL g (MatrixVectorAlgebra.e i i)) := fun g a => by
    conv_lhs => rw [MatrixVectorAlgebra.eq_sum a]
    rw [map_add, map_sum, map_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
    have hz0 : ∑ j, lam • zL g (a.u j • MatrixVectorAlgebra.z j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [map_smul, smul_comm, kill2, smul_zero]
    rw [hz0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.smul_sum, Fintype.sum_eq_single i fun l hl => by
      rw [map_smul, smul_comm, kill1 g i l (Ne.symm hl), smul_zero]]
    rw [map_smul, smul_comm]
  have dentry : ∀ g (i k : Fin (n + 1)), (X g⁻¹ * MatrixVectorAlgebra.e i i * X g).y k k = if k = i then 1 else 0 := fun g i k => by
    rw [MatrixVectorAlgebra.mul_y, MatrixVectorAlgebra.mul_y, triangularAlgebraMul_zero_apply_diag, triangularAlgebraMul_zero_apply_diag]
    by_cases h : k = i
    · subst h
      have h1 : (X g⁻¹).y k k * (X g).y k k = 1 := by
        have := congrArg (fun x : MatrixVectorAlgebra n R₀ => x.y k k) (Xinv g)
        simpa [MatrixVectorAlgebra.mul_y, triangularAlgebraMul_zero_apply_diag] using this
      simp [MatrixVectorAlgebra.e, h1]
    · simp [MatrixVectorAlgebra.e, Matrix.single_apply, Ne.symm h, h]
  have Mco : ∀ i g h, lam • zL (g * h) (MatrixVectorAlgebra.e i i) = lam • zL g (MatrixVectorAlgebra.e i i) + (D.K.ε g : ℤ_[p]) • lam • zL h (MatrixVectorAlgebra.e i i) :=
    fun i g h => by
      rw [zco, smul_add, comm, diag h, Finset.sum_congr rfl fun k _ => by rw [dentry]]
      simp [ite_smul]
  have MΓ : ∀ i g, D.K.ε g = 1 → lam • zL g (MatrixVectorAlgebra.e i i) = 0 := fun i g hg => by rw [zΓ g hg, smul_zero]
  choose m hm using fun i => ArtinAllFieldsProofs.CyclotomicCocycle.cyc D.K (fun g => lam • zL g (MatrixVectorAlgebra.e i i)) (Mco i) (MΓ i)
  refine ⟨lam ^ 2 • ψ, fun j => lam • ArtinAllFieldsProofs.CyclotomicCocycle.dif m j, fun g a => ?_⟩
  have h4 : lam ^ 4 • y g a = zL g a + ((D.K.ε g : ℤ_[p]) • ψ (X g⁻¹ * a * X g) - ψ a) := by rw [zL_eq_mul_mul_transpose]; abel
  have hd : lam • zL g a = ∑ i, a.y i i • (D.K.dε g • m i) := by rw [diag]; simp_rw [hm]
  have ht : ∑ j : Fin (n + 1), (∑ i : Fin (n + 1) with j.1 ≤ i.1, a.y i i) • (lam • ArtinAllFieldsProofs.CyclotomicCocycle.dif m j) =
      lam • ∑ i, a.y i i • m i := by
    rw [← ArtinAllFieldsProofs.CyclotomicCocycle.sum_tail_smul_diff_eq_sum_smul (fun i => a.y i i) m, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [show lam ^ 6 = lam * (lam * lam ^ 4) by ring, mul_smul, mul_smul, h4, smul_add, smul_add, hd, ht]
  simp only [LinearMap.smul_apply, smul_sub, pow_two, mul_smul, comm, ← Finset.smul_sum]
  abel

end ArtinAllFieldsProofs.BasePointObstruction
