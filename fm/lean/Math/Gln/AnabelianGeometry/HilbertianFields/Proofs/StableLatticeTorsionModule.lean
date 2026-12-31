import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open Filter Topology Matrix

theorem encard_torsion_quotient_lattice_le {n ℓ : ℕ} [hℓ : Fact ℓ.Prime] (Λ : Submodule ℤ_[ℓ] (Fin n → ℚ_[ℓ]))
    (ι : (Fin n → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin n → ℚ_[ℓ])) (h : Λ ≤ LinearMap.range ι) :
    {P : (Fin n → ℚ_[ℓ]) ⧸ Λ | ℓ • P = 0}.encard ≤ ℓ ^ n := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ_[ℓ] (Fin n)) (Λ.comap ι)
  have hr : r ≤ n := by
    have h1 := Submodule.finrank_le (Λ.comap ι)
    rwa [Module.finrank_eq_card_basis b, Fintype.card_fin, Module.finrank_fin_fun] at h1
  have l0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  let j : Λ.comap ι →ₗ[ℤ_[ℓ]] (Fin n → ℚ_[ℓ]) := ι.comp (Λ.comap ι).subtype
  let f : (Fin r → Fin ℓ) → (Fin n → ℚ_[ℓ]) ⧸ Λ := fun c => Λ.mkQ ((ℓ : ℚ_[ℓ])⁻¹ • j (∑ i, ((c i : ℕ) : ℤ_[ℓ]) • b i))
  have hs : {P : (Fin n → ℚ_[ℓ]) ⧸ Λ | ℓ • P = 0} ⊆ f '' Set.univ := by
    intro P hP
    obtain ⟨v, rfl⟩ := Λ.mkQ_surjective P
    have h1 : ℓ • v ∈ Λ := by
      have h2 : Λ.mkQ (ℓ • v) = 0 := (map_nsmul Λ.mkQ ℓ v).trans hP
      exact (Submodule.Quotient.mk_eq_zero Λ).mp h2
    obtain ⟨w, hw⟩ := h h1
    let w' : Λ.comap ι := ⟨w, by rw [Submodule.mem_comap, hw]; exact h1⟩
    have hy : ∀ i, ∃ y : ℤ_[ℓ], y * ℓ = b.repr w' i - (PadicInt.zmodRepr (b.repr w' i) : ℕ) := fun i => by
      have h3 := PadicInt.sub_zmodRepr_mem (b.repr w' i)
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h3
    choose y hy using hy
    refine ⟨fun i => ⟨PadicInt.zmodRepr (b.repr w' i), PadicInt.zmodRepr_lt_p _⟩, trivial, ?_⟩
    have e1 : w' = ∑ i, ((PadicInt.zmodRepr (b.repr w' i) : ℕ) : ℤ_[ℓ]) • b i + ℓ • ∑ i, y i • b i := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Finset.smul_sum, ← Finset.sum_add_distrib]
      refine (b.sum_repr w').symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [smul_smul, ← add_smul, mul_comm, hy i, add_sub_cancel]
    have e2 : ℓ • v = j (∑ i, ((PadicInt.zmodRepr (b.repr w' i) : ℕ) : ℤ_[ℓ]) • b i) + ℓ • j (∑ i, y i • b i) := by
      rw [← map_nsmul, ← map_add, ← e1]
      exact hw.symm
    rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ], ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], ← sub_eq_iff_eq_add, ← smul_sub] at e2
    change Λ.mkQ ((ℓ : ℚ_[ℓ])⁻¹ • j (∑ i, ((PadicInt.zmodRepr (b.repr w' i) : ℕ) : ℤ_[ℓ]) • b i)) = Λ.mkQ v
    have e3 : Λ.mkQ (j (∑ i, y i • b i)) = 0 := (Submodule.Quotient.mk_eq_zero Λ).mpr (∑ i, y i • b i).2
    rw [← e2, inv_smul_smul₀ l0, map_sub, e3, sub_zero]
  refine (Set.encard_le_encard hs).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast Nat.pow_le_pow_right hℓ.out.pos hr

theorem stable_lattice_torsion_module : HilbertianFields.StableLatticeTorsionModule := by
  intro G _ _ _ _ n ℓ hℓ ρ hρ
  have l1 : ‖(ℓ : ℚ_[ℓ])‖ < 1 := Padic.norm_p_lt_one
  have l0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  let ι : (Fin n → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin n → ℚ_[ℓ]) := (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft (Fin n)
  have hι : ∀ v, v ∈ LinearMap.range ι ↔ ∀ i, ‖v i‖ ≤ 1 := fun v =>
    ⟨by rintro ⟨w, rfl⟩ i; exact (w i).2, fun h => ⟨fun i => ⟨v i, h i⟩, rfl⟩⟩
  let L : G → (Fin n → ℚ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin n → ℚ_[ℓ]) := fun g => (Matrix.mulVecLin (ρ g).val).restrictScalars ℤ_[ℓ]
  have L0 : ∀ g v, L g v = (ρ g).val *ᵥ v := fun _ _ => rfl
  have L1 : ∀ v, L 1 v = v := fun v => by rw [L0, map_one, Units.val_one, Matrix.one_mulVec]
  have L2 : ∀ g h v, L (g * h) v = L g (L h v) := fun g h v => by
    rw [L0, L0, L0, map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  have Lc : Continuous fun z : (Fin n → ℚ_[ℓ]) × G => L z.2 z.1 :=
    Continuous.matrix_mulVec ((Units.continuous_val.comp hρ).comp continuous_snd) continuous_fst
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Submodule ℤ_[ℓ] (Fin n → ℚ_[ℓ]), ∀ v, v ∈ Λ ↔ ∀ g, L g v ∈ LinearMap.range ι :=
    ⟨⨅ g, (LinearMap.range ι).comap (L g), fun v => by simp only [Submodule.mem_iInf, Submodule.mem_comap]⟩
  have hle : Λ ≤ LinearMap.range ι := fun v hv => L1 v ▸ (hΛ v).mp hv 1
  have hL : ∀ g, Λ ≤ Λ.comap (L g) := fun g v hv => (hΛ _).mpr fun h => L2 h g v ▸ (hΛ v).mp hv (h * g)
  have hn : ∀ᶠ v in 𝓝 (0 : Fin n → ℚ_[ℓ]), v ∈ Λ := by
    refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun v g => ‖L g v‖ < 1) fun g _ => ?_).mono
      fun v hv => (hΛ v).mpr fun g => (hι _).mpr fun i => (norm_le_pi_norm _ i).trans (hv g trivial).le
    refine (isOpen_lt Lc.norm continuous_const).mem_nhds ?_
    change ‖L g 0‖ < 1
    rw [map_zero, norm_zero]
    exact one_pos
  have ho : IsOpen (Λ : Set (Fin n → ℚ_[ℓ])) := AddSubgroup.isOpen_of_mem_nhds Λ.toAddSubgroup hn
  let act : DistribMulAction G ((Fin n → ℚ_[ℓ]) ⧸ Λ) :=
    { smul := fun g P => Λ.mapQ Λ (L g) (hL g) P
      one_smul := fun P => by
        obtain ⟨v, rfl⟩ := Λ.mkQ_surjective P
        exact congrArg Λ.mkQ (L1 v)
      mul_smul := fun g h P => by
        obtain ⟨v, rfl⟩ := Λ.mkQ_surjective P
        exact congrArg Λ.mkQ (L2 g h v)
      smul_zero := fun g => map_zero (Λ.mapQ Λ (L g) (hL g))
      smul_add := fun g => map_add (Λ.mapQ Λ (L g) (hL g)) }
  have fx : ∀ (g : G) v, g • Λ.mkQ v = Λ.mkQ v ↔ L g v - v ∈ Λ := fun g v => Submodule.Quotient.eq Λ
  refine ⟨(Fin n → ℚ_[ℓ]) ⧸ Λ, inferInstance, act, fun P => ?_, encard_torsion_quotient_lattice_le Λ ι hle, fun P => ?_, fun a ha => ?_⟩
  · obtain ⟨v, rfl⟩ := Λ.mkQ_surjective P
    have h1 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one l1).smul_const v
    rw [zero_smul] at h1
    obtain ⟨e, he⟩ := (h1.eventually hn).exists
    refine ⟨e, (map_nsmul Λ.mkQ _ v).symm.trans ((Submodule.Quotient.mk_eq_zero Λ).mpr ?_)⟩
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Nat.cast_pow]
  · obtain ⟨v, rfl⟩ := Λ.mkQ_surjective P
    have h1 : Continuous fun g : G => L g v - v := (Lc.comp (Continuous.prodMk_right v)).sub continuous_const
    have h2 : (MulAction.stabilizer G (Λ.mkQ v) : Set G) = (fun g : G => L g v - v) ⁻¹' Λ := Set.ext fun g => fx g v
    rw [h2]
    exact ho.preimage h1
  · have h1 : ∀ v, (ρ a).val *ᵥ v = v := by
      intro v
      funext i
      by_contra hne
      have h0 := sub_ne_zero.mpr hne
      have h2 := (hι _).mp (hle ((fx a (((ℓ : ℚ_[ℓ]) * (((ρ a).val *ᵥ v) i - v i))⁻¹ • v)).mp (ha _))) i
      rw [L0, Matrix.mulVec_smul, ← smul_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_inv, mul_assoc,
        inv_mul_cancel₀ h0, mul_one, norm_inv] at h2
      exact absurd l1 (not_lt.mpr ((inv_le_one₀ (norm_pos_iff.mpr l0)).mp h2))
    refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h1, Units.val_one, Matrix.one_mulVec]

end HilbertianFields.HilbertianProofs
