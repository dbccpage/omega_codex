import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.IntertwiningMaps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_alg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

open Module

theorem finrank_le_pow_add_mul {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A] {r j : ℕ} (hj : 0 < j) (u : Fin r → A) (hu : Algebra.adjoin ℂ (Set.range u) = ⊤) (p : Fin r → ℂ[X])
    (hp : ∀ i, (p i).Monic ∧ (p i).natDegree ≤ j) (b : ℕ) (hb : ∀ i, finrank ℂ (LinearMap.range (LinearMap.mul ℂ A (aeval (u i) (p i)))) ≤ b) : finrank ℂ A ≤ j ^ r + r * b := by
  rw [← finrank_top, ← gens hj u hu p hp]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
  · exact (finrank_range_le_card _).trans (by simp)
  · have := fr_sup Finset.univ _ b hb
    rwa [Finset.card_univ, Fintype.card_fin, iSup_congr fun i => iSup_pos (Finset.mem_univ i)] at this

theorem main : FiniteTemperedness.St_alg := by
  intro r I
  refine ⟨2 * I ^ 2 * (2 * r * I ^ 2 + 1) ^ r, fun E _ _ _ U κ hc hs => ?_⟩
  set j := 2 * r * I ^ 2 + 1 with hj
  set d := finrank ℂ E with hd
  have j0 : 0 < j := by omega
  let A := Algebra.adjoin ℂ (Set.range U)
  let : CommRing A := Algebra.adjoinCommRingOfComm ℂ (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -; exact hc a b)
  have : FiniteDimensional ℂ A := inferInstanceAs (FiniteDimensional ℂ (Subalgebra.toSubmodule A))
  let u : Fin r → A := fun i => ⟨U i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  choose p h1 h2 h3 using fun i => peel (U i) (d / j) j
  have h4 : ∀ i z, finrank ℂ ↥(LinearMap.range (aeval (U i) (p i)) ⊓ (U i).eigenspace z) ≤ d / j := fun i => (h3 i).resolve_right fun h => by
    have := Nat.lt_mul_div_succ d j0
    omega
  have hA : finrank ℂ A ≤ j ^ r + r * (d / j * d) := finrank_le_pow_add_mul j0 u (by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]; rfl) p (fun i => ⟨h1 i, h2 i⟩) _ fun i => by
      refine le_trans ?_ (finrank_intertwinersInto_le (U i) _ _ (h4 i) d E (U i) rfl)
      rw [(Submodule.equivMapOfInjective A.val.toLinearMap Subtype.val_injective _).finrank_eq]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      have e : (aeval (u i) (p i) : A).1 = aeval (U i) (p i) := (aeval_algHom_apply A.val (u i) (p i)).symm
      refine ⟨fun x => ⟨a.1 x, ?_⟩, fun x => ?_⟩
      · rw [← e]; rfl
      · exact LinearMap.congr_fun (congrArg Subtype.val (mul_comm (aeval (u i) (p i) * a) (u i))) x
  let L : (Fin I × Fin I → A) →ₗ[ℂ] End ℂ E := ∑ c : Fin I × Fin I, (LinearMap.mulLeftRight ℂ (κ c.1, κ c.2)).comp (A.val.toLinearMap.comp (LinearMap.proj c))
  have hL : LinearMap.range L = ⊤ := by
    rw [eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨a, b, x, hx, rfl⟩
    refine ⟨Pi.single (a, b) ⟨x, hx⟩, ?_⟩
    simp only [L, LinearMap.sum_apply]
    rw [Finset.sum_eq_single (a, b) (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]
    simp
  have h5 := L.finrank_range_le
  rw [hL, finrank_top, finrank_linearMap, finrank_pi_fintype, ← hd] at h5
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h5
  have h6 : d / j * j ≤ d := Nat.div_mul_le_self d j
  have h7 : d * d ≤ I * I * (j ^ r + r * (d / j * d)) := h5.trans (Nat.mul_le_mul_left _ hA)
  have h8 : 2 * (I * I * r * (d / j)) ≤ d := by
    refine le_trans ?_ h6
    generalize d / j = s
    rw [hj]; nlinarith [Nat.zero_le s]
  have h9 : d * d ≤ 2 * I ^ 2 * j ^ r := by nlinarith [Nat.mul_le_mul_right d h8]
  exact (Nat.le_mul_self d).trans h9

end GeneralLinearForms.Proofs₂.FiniteTemperedness_alg
