import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.CharacterExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.FrobeniusOrder
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

theorem isNilpotent_nilradical_of_finite (R : Type) [CommRing R] [Finite R] : IsNilpotent (nilradical R) := IsArtinianRing.isNilpotent_nilradical

theorem localWeightNilpotent_of_characterOfNorm : E0 → ClosureApproximationDescent → FiniteRingCharacterChartFact → NormCharacterCoordinates := by
  intro _ _ hQ ka K _ _ _ C _ S T hO hT k x N c i J Θ r b hi hJ hc _ hcm hΘ hb
  have : Finite ka := hO.2.2.1
  let A := Algebra.adjoin ka (Set.range b)
  letI : CommRing A := Algebra.adjoinCommRingOfComm ka (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ -; exact hcm _ (hb u) _ (hb v))
  have hint : ∀ y ∈ c, y ∈ BoundedValuationMatrices k x 1 := fun y hy a a' => (x.1.valuation_le_one_iff _).2 ((hJ y (hc hy)).1 a a')
  have hA : ∀ a ∈ A, a ∈ BoundedValuationMatrices k x 1 ∧ ∀ y ∈ c, a * y ∈ c := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨u, rfl⟩ := ha; exact ⟨hint _ (hb u), fun y hy => mul_mem (hb u) hy⟩
    | algebraMap d =>
      exact ⟨by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (one_mem_boundedValuationMatrices x),
        fun y hy => by rw [← Algebra.smul_def]; exact SMulMemClass.smul_mem _ hy⟩
    | add a a' _ _ h h' => exact ⟨add_mem h.1 h'.1, fun y hy => by rw [add_mul]; exact add_mem (h.2 y hy) (h'.2 y hy)⟩
    | mul a a' _ _ h h' => exact ⟨by simpa using mul_mem_boundedValuationMatrices h.1 h'.1, fun y hy => by rw [mul_assoc]; exact h.2 _ (h'.2 y hy)⟩
  let cA : Ideal A :=
    { carrier := {a | a.1 ∈ c}
      add_mem' := fun h h' => c.add_mem' h h'
      zero_mem' := zero_mem c
      smul_mem' := fun a y hy => (hA a.1 a.2).2 _ hy }
  let I : Ideal A :=
    { carrier := {a | ∀ t, B.IsUnif x t → a.1 ∈ BoundedValuationMatrices k x (x.1.valuation t ^ N)}
      add_mem' := fun h h' t ht => add_mem (h t ht) (h' t ht)
      zero_mem' := fun t _ => zero_mem _
      smul_mem' := fun a y hy t ht => by
        have := mul_mem_boundedValuationMatrices (hA a.1 a.2).1 (hy t ht)
        rwa [one_mul] at this }
  let π := Ideal.Quotient.mkₐ ka I
  have hnil : ∀ y ∈ cA, IsNilpotent (π y) := fun y hy => ⟨k * N.toNat, by
    rw [← map_pow]
    refine Ideal.Quotient.eq_zero_iff_mem.2 fun t ht => ?_
    have := pow_mem_boundedValuationMatrices (V := x) (y := y.1 ^ k) (g := x.1.valuation t) (fun a a' => ht.2 _ ((hJ _ (hc hy)).2 a a')) N.toNat
    rwa [← pow_mul, ← zpow_natCast, Int.toNat_of_nonneg (zero_le_one.trans hi.1)] at this⟩
  let b' : Fin r → A := fun u => ⟨b u, Algebra.subset_adjoin ⟨u, rfl⟩⟩
  have hfin : Finite (A ⧸ I) := by
    have h1 : Module.Finite ka (Algebra.adjoin ka (Set.range fun u => π (b' u))) :=
      Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by
        rintro _ ⟨u, rfl⟩
        obtain ⟨m, hm⟩ := hnil (b' u) (hb u)
        exact ⟨X ^ m, monic_X_pow m, by simpa using hm⟩)
    have h2 : ∀ a (ha : a ∈ A), π ⟨a, ha⟩ ∈ Algebra.adjoin ka (Set.range fun u => π (b' u)) := fun a ha => by
      induction ha using Algebra.adjoin_induction with
      | mem a ha => obtain ⟨u, rfl⟩ := ha; exact Algebra.subset_adjoin ⟨u, rfl⟩
      | algebraMap d => exact Subalgebra.algebraMap_mem _ d
      | add a a' _ _ h h' => exact add_mem h h'
      | mul a a' _ _ h h' => exact mul_mem h h'
    have := Module.finite_of_finite ka (M := Algebra.adjoin ka (Set.range fun u => π (b' u)))
    refine Finite.of_surjective (Subalgebra.val (Algebra.adjoin ka (Set.range fun u => π (b' u)))) fun z => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨⟨_, h2 a.1 a.2⟩, rfl⟩
  have hg : ∀ y : A, ∃ g : GL (Fin k) K, y ∈ cA → g ∈ Kx k x ∧ g.val = 1 + y.1 ∧ g ∈ OnePlusExtendedSubalgebra (one ka K) J := fun y => by
    by_cases hy : y ∈ cA
    · obtain ⟨g, h1, h2⟩ := exists_mem_Kx_eq_one_add_of_pow_valuation_lt_one (V := x) (hint _ hy) (hJ _ (hc hy)).2
      exact ⟨g, fun _ => ⟨h1, h2, mem_onePlusExtendedSubalgebra_one_of_sub_one_mem (by rw [h2, add_sub_cancel_left]; exact hc hy)⟩⟩
    · exact ⟨1, fun h => (hy h).elim⟩
  choose g hg using hg
  obtain ⟨Θ', hΘ'⟩ := exists_units_character_extending_one_add (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective cA (fun y => Θ (g y))
    (hΘ.1 _ ⟨(hg 0 cA.zero_mem).1, fun t _ a a' => by simp [(hg 0 cA.zero_mem).2.1]⟩)
    (fun y hy z hz => by
      rw [← hΘ.2.1 _ (hg y hy).2.2 _ (hg z hz).2.2]
      congr 1
      refine Units.ext ?_
      rw [(hg _ (add_mem (add_mem hy hz) (cA.mul_mem_left _ hz))).2.1, Units.val_mul, (hg y hy).2.1, (hg z hz).2.1]
      change 1 + (y.1 + z.1 + y.1 * z.1) = _
      noncomm_ring)
    (fun y hy z hz e => by
      have h1 := hΘ.2.1 _ (hg z hz).2.2 _ (mul_mem (inv_mem (hg z hz).2.2) (hg y hy).2.2)
      rw [mul_inv_cancel_left, hΘ.1 ((g z)⁻¹ * g y) ⟨mul_mem (inv_mem (hg z hz).1) (hg y hy).1, fun t ht => ?_⟩, mul_one] at h1
      · exact h1
      have h2 := mul_mem_boundedValuationMatrices (mem_boundedValuationMatrices_one_of_mem_Kx (inv_mem (hg z hz).1)) (Ideal.Quotient.eq.1 e t ht)
      have h3 : ((y - z : A) : Matrix (Fin k) (Fin k) K) = (g y).val - (g z).val := by
        rw [(hg y hy).2.1, (hg z hz).2.1, add_sub_add_left_eq_sub]; rfl
      rw [one_mul, h3, mul_sub, Units.inv_mul] at h2
      exact h2)
  have hN : IsNilpotent (nilradical (A ⧸ I)) := isNilpotent_nilradical_of_finite _
  obtain ⟨h, hR, hh⟩ := hQ ka K C S T hO hT (A ⧸ I) _ Θ' r (fun u => π (b' u)) hN fun u => hnil _ (hb u)
  refine ⟨h, hR, fun X ι a g' γ hX e1 e2 => ?_⟩
  have := hX.1
  have := Fintype.ofFinite ka
  let s := FiniteField.frobeniusAlgEquivOfAlgebraic ka X.kb
  have hs : ∀ d, s d = d ^ Nat.card ka := fun d => by rw [Nat.card_eq_fintype_card]; rfl
  obtain ⟨γ0, h0⟩ := exists_nm_frobenius_eq_one_tmul (A := A) (s : X.kb →ₐ[ka] X.kb) hs (1 + ∑ u, a u ⊗ₜ[ka] b' u)
  rw [hX.2.2.2.1] at h0
  have hm := sub_one_mem_of_nm_one_add_sum_tmul_eq _ cA hb h0
  have hu : IsUnit (π γ0) := by simpa using (hnil _ hm).isUnit_add_one
  rw [hh X ι a s hu.unit hX hs (nm_one_add_sum_tmul_map_eq_one_tmul _ π h0), hΘ' _ hm _ (by simp [π])]
  congr 1
  refine Units.ext ?_
  rw [(hg _ hm).2.1]
  change 1 + (γ0.1 - 1) = _
  rw [add_sub_cancel]
  obtain ⟨ψ, hψ⟩ := exists_tensorProduct_ringHom_tmul_eq_mul (F := ka) (algebraMap X.kb (Matrix (Fin k) (Fin k) X.L)) ((MatrixBaseChangeHom X).comp A.val.toRingHom)
    Algebra.commutes fun d => by
      change _ = MatrixBaseChangeHom X (algebraMap ka _ d)
      rw [Algebra.algebraMap_eq_smul_one d (A := Matrix _ _ K), matrixBaseChangeHom_smul hX, map_one, Algebra.algebraMap_eq_smul_one]
  have hψ' : ∀ (d : X.kb) (y : A), ψ (d ⊗ₜ y) = d • MatrixBaseChangeHom X y.1 := fun d y => by rw [hψ, Algebra.smul_def]; rfl
  have h1 := monoidHom_map_nm_of_semiconj ψ.toMonoidHom (Algebra.TensorProduct.map (s : X.kb →ₐ[ka] X.kb) (AlgHom.id ka A)) (MatrixTwistHom X) (fun z => by
    change ψ _ = MatrixTwistHom X (ψ z)
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul d y => rw [Algebra.TensorProduct.map_tmul, hψ', hψ', matrixTwistHom_smul hX, matrixTwistHom_matrixBaseChangeHom, ← hs]; rfl) X.n (1 + ∑ u, a u ⊗ₜ[ka] b' u)
  have h2 := monoidHom_map_nm_of_semiconj (Units.coeHom _) (tg X) (MatrixTwistHom X) (fun _ => rfl) X.n g'
  have h3 : ψ (1 + ∑ u, a u ⊗ₜ[ka] b' u) = g'.val := by
    rw [e1, map_add, map_one, map_sum]; simp only [hψ']; rfl
  change ψ _ = nm _ _ (ψ _) at h1
  rw [h0, h3, hψ', one_smul] at h1
  exact matrixBaseChangeHom_injective (X := X) (h1.trans (h2.symm.trans (congrArg Units.val e2)))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
