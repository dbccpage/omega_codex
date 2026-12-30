import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.TameCharacterRoots
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Main
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace DerivedPatching.InertiaDiagonalization

theorem exists_place_over_prime (F : Fld) [NumberField F] (l : ℕ) (hp : l.Prime) : ∃ w : Pl F, w ∈ UnitaryTraceFormula.ovP F l := by
  have : Fact l.Prime := ⟨hp⟩
  have hm : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 F) (Ideal.span {(l : ℤ)}) (by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap ℤ (𝓞 F))).1 (FaithfulSMul.algebraMap_injective _ _)]
    exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩, ?_⟩
  have h : (l : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 F)) := e ▸ Ideal.mem_span_singleton_self _
  show (l : 𝓞 F) ∈ Q
  simpa using h

theorem conj_mem_inertia_inf_gal (F : Fld) (P : Ideal Zb) (g i : G) (hg : g ∈ loc F P) (hi : i ∈ Ine P ⊓ Gal F) :
    g⁻¹ * i * g ∈ Ine P ⊓ Gal F := by
  have e : g • P = P := hg.1
  have e2 : g ∈ Gal F := hg.2
  have e3 : i ∈ Gal F := hi.2
  exact ⟨DworkFamily.R.Z.conj_mem_inertia_of_mem_smul (e.symm ▸ hi.1), (mul_mem (mul_mem (inv_mem e2) e3) e2 : g⁻¹ * i * g ∈ Gal F)⟩

theorem diagonal_mul_diagonal_entries {K : Type} [CommRing K] {A B : Matrix (Fin 4) (Fin 4) K} (hA : ∀ a b, a ≠ b → A a b = 0)
    (hB : ∀ a b, a ≠ b → B a b = 0) : (∀ a b, a ≠ b → (A * B) a b = 0) ∧ ∀ k, (A * B) k k = A k k * B k k := by
  obtain ⟨d, rfl⟩ : ∃ d, A = Matrix.diagonal d :=
    ⟨fun k => A k k, by ext a b; by_cases h : a = b <;> simp [h, hA a b]⟩
  obtain ⟨e, rfl⟩ : ∃ e, B = Matrix.diagonal e :=
    ⟨fun k => B k k, by ext a b; by_cases h : a = b <;> simp [h, hB a b]⟩
  rw [Matrix.diagonal_mul_diagonal]
  exact ⟨fun a b h => Matrix.diagonal_apply_ne _ h, fun k => by simp⟩

variable {l : ℕ} [Fact l.Prime]

theorem diagonal_entries_integral_residue (F : Fld) (r : Rep 4 (Ol l)) (X : GL (Fin 4) (Ql l)) (φ : G) (I : Subgroup G)
    (hr : IsHom (Gal F) r) (hφ : φ ∈ Gal F) (hI : I ≤ Gal F)
    (h1 : ∀ a b, a ≠ b → (cj X (gen r) φ).val a b = 0)
    (h2 : ∀ g ∈ I, ∀ a b, a ≠ b → (cj X (gen r) g).val a b = 0) :
    ∃ x : Fin 4 → G → kl l, (∀ k, x k 1 = 1) ∧
    (∀ k, ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∀ h ∈ Submonoid.closure (insert φ (I : Set G)),
      x k (g * h) = x k g * x k h) ∧
    (∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∑ k, x k g = residue (Ol l) (r g).val.trace) ∧
    ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∀ k, ∃ a : Ol l, (a : Ql l) = (cj X (gen r) g).val k k ∧
      x k g = residue (Ol l) a := by
  have hc : IsHom (Gal F) (cj X (gen r)) := Crystallinity.InterpolationAveraging.isHom_conjugate (PolarisedDeformation.hu.hom_gen hr) X
  have h1' : (cj X (gen r) 1).val = 1 := by rw [Crystallinity.InterpolationAveraging.hom_one hc]; rfl
  have hS : ∀ g ∈ Submonoid.closure (insert φ (I : Set G)),
      g ∈ Gal F ∧ ∀ a b, a ≠ b → (cj X (gen r) g).val a b = 0 := fun g hg => by
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨hφ, h1⟩
      · exact ⟨hI hx, h2 x hx⟩
    | one => exact ⟨one_mem _, fun a b h => by rw [h1']; exact Matrix.one_apply_ne h⟩
    | mul x y _ _ hx hy =>
      refine ⟨mul_mem hx.1 hy.1, ?_⟩
      rw [hc x hx.1 y hy.1, Units.val_mul]
      exact (diagonal_mul_diagonal_entries hx.2 hy.2).1
  have hint : ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∀ k, (cj X (gen r) g).val k k ∈ Ol l :=
    fun g hg k => LocalGlobalTorsion.T.local_galois_integral_holds l r X g (fun a b h => (hS g hg).2 a b (ne_of_gt h)) k
  let A : Fin 4 → G → Ol l := fun k g =>
    if h : (cj X (gen r) g).val k k ∈ Ol l then ⟨_, h⟩ else 0
  have hA : ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∀ k, (A k g : Ql l) = (cj X (gen r) g).val k k :=
    fun g hg k => by simp only [A, dif_pos (hint g hg k)]
  have hone : (1 : G) ∈ Submonoid.closure (insert φ (I : Set G)) := one_mem _
  refine ⟨fun k g => residue (Ol l) (A k g), fun k => ?_, fun k g hg h hh => ?_, fun g hg => ?_,
    fun g hg k => ⟨A k g, hA g hg k, rfl⟩⟩
  · have : A k 1 = 1 := Subtype.ext (by rw [hA 1 hone, h1']; simp)
    simp only [this, map_one]
  · have : A k (g * h) = A k g * A k h := Subtype.ext (by
      rw [hA _ (mul_mem hg hh), hc g (hS g hg).1 h (hS h hh).1, Units.val_mul, (diagonal_mul_diagonal_entries (hS g hg).2 (hS h hh).2).2 k,
        ← hA g hg, ← hA h hh]; rfl)
    simp only [this, map_mul]
  · have e1 : (cj X (gen r) g).val = X.val * ((r g).val.map (algebraMap (Ol l) (Ql l))) * (X⁻¹).val := by
      simp only [cj, Units.val_mul]; rfl
    have : ∑ k, A k g = (r g).val.trace := Subtype.ext (by
      have e2 : ∑ k, (cj X (gen r) g).val k k = algebraMap (Ol l) (Ql l) (r g).val.trace := by
        have := Matrix.trace_units_conj X ((r g).val.map (algebraMap (Ol l) (Ql l)))
        rw [← e1] at this
        simpa [Matrix.trace, map_sum] using this
      have e3 : ((∑ k, A k g : Ol l) : Ql l) = ∑ k, (A k g : Ql l) := map_sum (algebraMap (Ol l) (Ql l)) (fun k => A k g) Finset.univ
      rw [e3, Finset.sum_congr rfl fun k _ => hA g hg k, e2]; rfl)
    rw [← this, map_sum]

end DerivedPatching.InertiaDiagonalization
end
end
section

theorem LocalGlobalTorsion.T.place_over_prime_holds : LocalGlobalTorsion.T.PlaceOverExists := fun F _ l hp => DerivedPatching.InertiaDiagonalization.exists_place_over_prime F l hp
theorem LocalGlobalTorsion.T.inertia_normal_holds : LocalGlobalTorsion.T.InertiaNormal := DerivedPatching.InertiaDiagonalization.conj_mem_inertia_inf_gal
theorem LocalGlobalTorsion.T.diagonal_entries_holds : LocalGlobalTorsion.T.ResidualDiagonalCharacters := fun _ _ F r X φ I hr hφ hI h1 h2 => DerivedPatching.InertiaDiagonalization.diagonal_entries_integral_residue F r X φ I hr hφ hI h1 h2

end
