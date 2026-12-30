import Gln.AbelianVarieties.MumfordTate.ThetaModels.SpecialPointConjugation
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.IntegerMatrices.CharpolyCongruence
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.CayleyTransform

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

open Abc.Galois

theorem baire_exists_conjugation_commute_mod_level {T : Type} [Countable T] {y : (Fin (g + g) → ℝ) → ℂ}
    (py : ∀ l, tr (zr (2 • l)) y = y) {α : Mat ℤ (g + g)} (F : T → (Fin (g + g) → ℝ) → ℂ)
    (α' U₀ : T → Mat ℤ (g + g))
    (h : ∀ σ : ℂ ≃+* ℂ, ∃ t, (∀ l, tr (zr (2 • l)) (F t) = F t) ∧ ∀ N : ℕ, N ≠ 0 → ∃ U χ,
      Conj σ N y (F t) U χ ∧ (∀ i j, (32 : ℤ) ∣ (U - U₀ t) i j) ∧
        ∀ i j, (N : ℤ) ∣ (U * α - α' t * U) i j) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) →
      ∀ N : ℕ, N ≠ 0 → ∃ U χ, Conj σ N y y U χ ∧ (∀ i j, (32 : ℤ) ∣ (U - 1) i j) ∧
        ∀ i j, (N : ℤ) ∣ (U * α - α * U) i j := by
  classical
  let e : AlgNumbers →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have rng : ∀ x : ℂ, IsAlgebraic ℚ x → ∃ z, e z = x := fun x hx => by
    letI := (e : AlgNumbers →+* ℂ).toAlgebra
    haveI : IsScalarTower ℚ AlgNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    exact mem_range_of_isAlgebraic (e : AlgNumbers →+* ℂ) (hx.tower_top _)
  have alg : ∀ (N : ℕ) m, N ≠ 0 → ∃ z, e z = y (rr N m) := fun N m N0 => rng _
    (isAlgebraic_of_countable_orbit ((Set.countable_range
      fun p : T × (Fin (g + g) → ℤ) => F p.1 (rr N p.2)).mono (by
        rintro _ ⟨σ, rfl⟩
        obtain ⟨t, -, q⟩ := h σ
        obtain ⟨U, χ, a, -⟩ := q N N0
        exact ⟨(t, U *ᵥ m), (a.1 m).symm⟩)))
  have fin : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgNumbers, ∀ σ σ' : ℂ ≃+* ℂ,
      (∀ z ∈ S, σ (e z) = σ' (e z)) → ∀ G U χ, Conj σ N y G U χ → Conj σ' N y G U χ := fun N N0 => by
    choose z hz using fun m => alg N m N0
    obtain ⟨w, hw⟩ := rng (ee (1 / (2 * N ^ 2))) (by
      have := ((sm_ee (1 / (2 * N ^ 2))).1.tower_top (A := ℚ)).isAlgebraic
      push_cast at this
      exact this)
    have p : (0 : ℤ) < 2 * (2 : ℕ) * N ^ 2 := by positivity
    refine ⟨insert w ((Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) (2 * (2 : ℕ) * N ^ 2)).image z),
      fun σ σ' q G U χ a => ⟨fun m => ?_, ?_, a.2.2⟩⟩
    · rw [← a.1 m, apply_ratVector_eq_of_periodic py N0 (m' := fun i => m i % (2 * (2 : ℕ) * N ^ 2))
        fun i => Int.dvd_self_sub_emod, ← hz]
      refine (q _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))).symm
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2
        ⟨Int.emod_nonneg _ p.ne', (Int.emod_lt_of_pos _ p).le⟩
    · rw [← a.2.1, ← hw]
      exact (q _ (Finset.mem_insert_self _ _)).symm
  haveI : NumberField (⊥ : AlgNumberField) := ⟨⟩
  obtain ⟨t, γ₀, S, -, k⟩ := exists_open_subset_of_countable_cover (M := ⊥) (ι := T) ∅
    (fun t => {γ | (∀ l, tr (zr (2 • l)) (F t) = F t) ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z, σ (e z) = e (γ.1 z)) →
      ∀ N : ℕ, N ≠ 0 → ∃ U χ, Conj σ N y (F t) U χ ∧ (∀ i j, (32 : ℤ) ∣ (U - U₀ t) i j) ∧
        ∀ i j, (N : ℤ) ∣ (U * α - α' t * U) i j})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := exists_ringAut_complex_over (e : AlgNumbers →+* ℂ) γ.1
      obtain ⟨t, p, q⟩ := h σ₀
      refine ⟨t, p, fun σ hσ N N0 => ?_⟩
      obtain ⟨S, hS⟩ := fin N N0
      obtain ⟨U, χ, a, b⟩ := q N N0
      exact ⟨U, χ, hS σ₀ σ (fun z _ => (h₀ z).trans (hσ z).symm) _ _ _ a, b⟩)
    fun t γ _ q => by
      by_contra n
      refine q ⟨?_, fun σ hσ N N0 => ?_⟩
      · by_contra p
        exact n ⟨∅, fun γ' _ _ r => p r.1⟩
      · by_contra p
        obtain ⟨S, hS⟩ := fin N N0
        refine n ⟨S, fun γ' _ h₂ r => p ?_⟩
        obtain ⟨σ', h'⟩ := exists_ringAut_complex_over (e : AlgNumbers →+* ℂ) γ'.1
        obtain ⟨U, χ, a, b⟩ := r.2 σ' h' N N0
        exact ⟨U, χ, hS σ' σ (fun z hz => (h' z).trans (by rw [h₂ z hz]; exact (hσ z).symm))
          _ _ _ a, b⟩
  refine ⟨IntermediateField.adjoin ℚ (S.image e : Set ℂ),
    IntermediateField.finiteDimensional_adjoin fun x hx => ?_, fun σ hσ N N0 => ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
    exact (Algebra.IsIntegral.isIntegral z).map e
  obtain ⟨γ, hγ⟩ : ∃ γ : RingAut AlgNumbers, ∀ z, σ (e z) = e (γ z) := by
    choose f hf using fun z => rng (σ (e z))
      ((((Algebra.IsIntegral.isIntegral (R := ℚ) z).map e).map
        (σ : ℂ →+* ℂ).toRatAlgHom).isAlgebraic)
    have inj : Function.Injective e := (e : AlgNumbers →+* ℂ).injective
    let f' : AlgNumbers →+* AlgNumbers :=
      { toFun := f
        map_one' := inj (by simp [hf])
        map_mul' := fun a b => inj (by simp [hf])
        map_zero' := inj (by simp [hf])
        map_add' := fun a b => inj (by simp [hf]) }
    exact ⟨RingEquiv.ofBijective f' (Algebra.IsAlgebraic.algHom_bijective f'.toRatAlgHom),
      fun z => (hf z).symm⟩
  have mem : γ ∈ AbsGalois ⊥ := fun z hz => by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
    exact map_ratCast γ r
  obtain ⟨σ₀, h₀⟩ := exists_ringAut_complex_over (e : AlgNumbers →+* ℂ) γ₀.1
  obtain ⟨p, e1⟩ := k γ₀ (by simp) fun _ _ => rfl
  obtain ⟨-, e2⟩ := k (γ₀ * ⟨γ, mem⟩) (by simp) fun z hz => congrArg γ₀.1
    (show γ z = z from (e : AlgNumbers →+* ℂ).injective ((hγ z).symm.trans (hσ _
      (IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem _ hz)))))
  obtain ⟨U, χ, a, b, c⟩ := e1 σ₀ h₀ N N0
  obtain ⟨U', χ', a', b', c'⟩ := e2 (σ.trans σ₀) (fun z => (congrArg σ₀ (hγ z)).trans (h₀ _)) N N0
  exact Conj.div N0 p a a' b b' c c'

theorem thetaGaloisLaw_of_special (hg : 0 < g) {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) (h : Special k) :
    ∃ α : Mat ℤ (g + g), (zq α).charpoly.Separable ∧ qr (zq α) * FrameComplexStructure₅ k = FrameComplexStructure₅ k * qr (zq α) ∧
      ThetaGaloisLaw (per (cx k)) fun _ N U => ∀ i j, (N : ℤ) ∣ (U * α - α * U) i j := by
  obtain ⟨v, D, α, hv, hD, hα, sep, hJ⟩ := h.exists_unitary hk
  have s : Sieg (per (cx k)) := InU.sieg ⟨k, hk, Sim.refl _⟩
  have a : qr (zq α) = (D : ℝ) • qr v := by
    rw [hα]; ext; simp [qr]
  refine ⟨α, sep, by rw [a, smul_mul_assoc, mul_smul_comm, hJ], ?_⟩
  obtain ⟨β, hβ⟩ := (facts g).nz _ s 0
  rw [zero_add, characteristic_eq_rationalPoint_four] at hβ
  let S : Set (Mat ℂ g) := ⋃ A : {A : Mat ℤ (g + g) // (zq A).charpoly.Separable},
    {Ω | ∃ k : Mat ℝ (g + g), IsSymplecticMatrix k ∧ per (cx k) = Ω ∧ qr (zq A.1) * FrameComplexStructure₅ k = FrameComplexStructure₅ k * qr (zq A.1)}
  haveI : Countable (Mat ℤ (g + g)) := inferInstanceAs (Countable (_ → _ → ℤ))
  haveI : Countable S := (Set.countable_iUnion fun A => (finite_points A.2).countable).to_subtype
  obtain ⟨K, fK, law⟩ := baire_exists_conjugation_commute_mod_level (T := S × (Fin (g + g) → ℤ) × Mat ℤ (g + g) × Mat ℤ (g + g))
    (y := (thetaConstantWithChar (per (cx k)) (rr 4 (nz4 β)))⁻¹ • thetaConstantWithChar (per (cx k))) (α := α)
    (fun l => by rw [translate_const_smul, translate_two_smul_theta (facts g) s])
    (fun t => (tr (rr 2 t.2.1) (thetaConstantWithChar t.1.1) (rr 4 (t.2.2.2 *ᵥ nz4 β)))⁻¹ • tr (rr 2 t.2.1) (thetaConstantWithChar t.1.1))
    (fun t => t.2.2.1) (fun t => t.2.2.2) fun σ => by
      obtain ⟨k', c, u, α', U₀, hk', com, p, q⟩ := exists_conjugation_intertwining_mod_level hk hv hD hα hJ σ
      have ch : (zq α).charpoly = (zq α').charpoly := charpoly_eq_of_congr fun N N0 => by
        obtain ⟨U, χ, a, -, b⟩ := q N N0
        exact ⟨U, (a.coprime N0).2.of_mul_right_right, b⟩
      have val : σ (thetaConstantWithChar (per (cx k)) (rr 4 (nz4 β))) =
          c * tr (rr 2 u) (thetaConstantWithChar (per (cx k'))) (rr 4 (U₀ *ᵥ nz4 β)) := by
        obtain ⟨U, χ, a, b, -⟩ := q 4 (by norm_num)
        rw [a.1, Pi.smul_apply, smul_eq_mul,
          apply_ratVector_eq_of_periodic p (by norm_num) fun i => by simpa using dvd_mulVec_sub_mulVec_of_dvd_sub b (nz4 β) i]
      have c0 : c ≠ 0 := left_ne_zero_of_mul (val ▸ (map_ne_zero σ).2 hβ)
      refine ⟨(⟨_, Set.mem_iUnion.2 ⟨⟨α', ch ▸ sep⟩, k', hk', rfl, com⟩⟩, u, α', U₀),
        fun l => by rw [translate_const_smul, p], fun N N0 => ?_⟩
      obtain ⟨U, χ, a, b, d⟩ := q N N0
      refine ⟨U, χ, ⟨fun m => ?_, a.2⟩, fun i j => Dvd.dvd.trans (by norm_num) (b i j), d⟩
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, val, a.1 m]
      rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ c0, one_mul]
  exact ⟨K, _, fK, inv_ne_zero hβ, law⟩

end MumfordTateTateForms
