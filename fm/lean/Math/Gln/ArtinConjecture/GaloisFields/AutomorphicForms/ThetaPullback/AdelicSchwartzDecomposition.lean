import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.IntegralPeriods
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem apply_eq_of_sub_mem_scaledIntegralMatrixLattice (ψ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) (D : ℕ)
    (hQ : ∀ z : Matrix (Fin N) (Fin N) (𝓞 K), (D • z).map (algebraMap (𝓞 K) (FiniteAdeles₈ K)) ∈ IntegralAdelicPeriods ψ)
    (m k : Matrix (Fin N) (Fin N) K) (h : m - k ∈ ScaledIntegralMatrixLattice D) :
    ψ (m.map (algebraMap K (FiniteAdeles₈ K))) = ψ (k.map (algebraMap K (FiniteAdeles₈ K))) := by
  obtain ⟨z, hz⟩ := h
  have e : m = k + (m - k) := by abel
  rw [e, Matrix.map_add _ (map_add _), hz, map_smul_map_algebraMap_finiteAdele]
  exact (hQ z).2 _

theorem fin_cls (D : ℕ) (hD : 0 < D) (m₀ : Matrix (Fin N) (Fin N) K) :
    (Set.range fun z : Matrix (Fin N) (Fin N) (𝓞 K) =>
      (QuotientAddGroup.mk (m₀ + z.map (algebraMap (𝓞 K) K)) : Matrix (Fin N) (Fin N) K ⧸ ScaledIntegralMatrixLattice D)).Finite := by
  set I : Ideal (𝓞 K) := Ideal.span {(D : 𝓞 K)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hD.ne'
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  set sec := Function.surjInv (Ideal.Quotient.mk_surjective (I := I))
  refine (Set.finite_range fun q : Matrix (Fin N) (Fin N) (𝓞 K ⧸ I) =>
    (QuotientAddGroup.mk (m₀ + (q.map sec).map (algebraMap (𝓞 K) K)) : Matrix (Fin N) (Fin N) K ⧸ ScaledIntegralMatrixLattice D)).subset ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨z.map (Ideal.Quotient.mk I), ?_⟩
  simp only
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have hw : ∀ a b, ∃ w : 𝓞 K, w * (D : 𝓞 K) = sec (Ideal.Quotient.mk I (z a b)) - z a b := fun a b => by
    rw [← Ideal.mem_span_singleton', ← Ideal.Quotient.eq]
    exact Function.surjInv_eq _ _
  choose w hw using hw
  refine ⟨Matrix.of w, Matrix.ext fun a b => ?_⟩
  show m₀ a b + algebraMap (𝓞 K) K (sec (Ideal.Quotient.mk I (z a b))) - (m₀ a b + algebraMap (𝓞 K) K (z a b)) =
    (D : K) * algebraMap (𝓞 K) K (w a b)
  rw [add_sub_add_left_eq_sub, ← map_sub, ← hw a b, map_mul, map_natCast, mul_comm]

theorem fin_T (ψ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) (h1 : IsLocallyConstant ψ) (h2 : HasCompactSupport ψ)
    (D : ℕ) (hD : 0 < D) :
    (QuotientAddGroup.mk '' {m : Matrix (Fin N) (Fin N) K | ψ (m.map (algebraMap K (FiniteAdeles₈ K))) ≠ 0} :
      Set (Matrix (Fin N) (Fin N) K ⧸ ScaledIntegralMatrixLattice D)).Finite := by
  have hC : IsCompact (tsupport ψ) := h2
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : tsupport ψ => {y | y - c.1 ∈ IntegralAdelicPeriods ψ})
    (fun c => (isOpen_integralAdelicPeriods ψ h1 h2).preimage (continuous_id.sub continuous_const))
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, by simp only [Set.mem_ofPred_eq, sub_self]; exact zero_mem _⟩)
  have key : ∀ c : tsupport ψ, (QuotientAddGroup.mk '' {m : Matrix (Fin N) (Fin N) K |
      m.map (algebraMap K (FiniteAdeles₈ K)) - c.1 ∈ IntegralAdelicPeriods ψ} : Set (Matrix (Fin N) (Fin N) K ⧸ ScaledIntegralMatrixLattice D)).Finite := by
    intro c
    by_cases hne : ∃ m₀ : Matrix (Fin N) (Fin N) K, m₀.map (algebraMap K (FiniteAdeles₈ K)) - c.1 ∈ IntegralAdelicPeriods ψ
    · obtain ⟨m₀, hm₀⟩ := hne
      refine (fin_cls D hD m₀).subset ?_
      rintro _ ⟨m, hm, rfl⟩
      have hd : (m - m₀).map (algebraMap K (FiniteAdeles₈ K)) ∈ IntegralAdelicPeriods ψ := by
        have := sub_mem hm hm₀
        rw [sub_sub_sub_cancel_right, ← Matrix.map_sub _ (map_sub _)] at this
        exact this
      have hz : ∀ a b, ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = (m - m₀) a b := fun a b => int_of _ (hd.1 a b)
      choose z hz using hz
      refine ⟨Matrix.of z, ?_⟩
      simp only
      congr 1
      refine Matrix.ext fun a b => ?_
      show m₀ a b + algebraMap (𝓞 K) K (z a b) = m a b
      rw [hz a b, Matrix.sub_apply, add_sub_cancel]
    · refine Set.finite_empty.subset ?_
      rintro _ ⟨m, hm, rfl⟩
      exact (hne ⟨m, hm⟩).elim
  refine (t.finite_toSet.biUnion fun c _ => key c).subset ?_
  rintro _ ⟨m, hm, rfl⟩
  have hs : m.map (algebraMap K (FiniteAdeles₈ K)) ∈ tsupport ψ := subset_tsupport _ hm
  obtain ⟨c, hc, hmc⟩ := Set.mem_iUnion₂.mp (ht hs)
  exact Set.mem_biUnion hc ⟨m, hmc, rfl⟩

theorem adP_holds : AdP := by
  intro K _ _ N φ a a' hφ1 hφ2
  set ψ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ := fun y => φ (a⁻¹.val * y * a'.val)
  have hc : Continuous fun y : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) => a⁻¹.val * y * a'.val :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h1 : IsLocallyConstant ψ := hφ1.comp_continuous hc
  have h2 : HasCompactSupport ψ := by
    let e : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) ≃ₜ Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) :=
      { toFun := fun y => a⁻¹.val * y * a'.val
        invFun := fun y => a.val * y * a'⁻¹.val
        left_inv := fun y => by
          simp only [← Matrix.mul_assoc]
          rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        right_inv := fun y => by
          simp only [← Matrix.mul_assoc]
          rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        continuous_toFun := hc
        continuous_invFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
    exact hφ2.comp_isClosedEmbedding e.isClosedEmbedding
  obtain ⟨D, hD, hQ⟩ := exists_D ψ h1 h2
  have hT := fin_T ψ h1 h2 D hD
  set s := hT.toFinset
  set rep := Function.surjInv (QuotientAddGroup.mk_surjective (s := ScaledIntegralMatrixLattice (N := N) (K := K) D))
  refine ⟨D, hD, s.card, fun i => rep (s.equivFin.symm i).1,
    fun i => ψ ((rep (s.equivFin.symm i).1).map (algebraMap K (FiniteAdeles₈ K))), fun m => ?_⟩
  show ψ (m.map (algebraMap K (FiniteAdeles₈ K))) = _
  have hrep : ∀ q, (QuotientAddGroup.mk (rep q) : Matrix (Fin N) (Fin N) K ⧸ ScaledIntegralMatrixLattice D) = q :=
    Function.surjInv_eq _
  by_cases h0 : ψ (m.map (algebraMap K (FiniteAdeles₈ K))) = 0
  · rw [h0]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · beta_reduce
      rw [← apply_eq_of_sub_mem_scaledIntegralMatrixLattice ψ D hQ m _ hi, h0]
    · rfl
  · have hmem : (QuotientAddGroup.mk m : Matrix (Fin N) (Fin N) K ⧸ ScaledIntegralMatrixLattice D) ∈ s :=
      hT.mem_toFinset.mpr ⟨m, h0, rfl⟩
    set i₀ := s.equivFin ⟨_, hmem⟩
    have hi₀ : (s.equivFin.symm i₀).1 = QuotientAddGroup.mk m := by simp [i₀]
    rw [Finset.sum_eq_single i₀]
    · have hk : m - rep (s.equivFin.symm i₀).1 ∈ ScaledIntegralMatrixLattice D := by
        rw [← QuotientAddGroup.eq_iff_sub_mem, hrep, hi₀]
      split_ifs with hc
      · exact apply_eq_of_sub_mem_scaledIntegralMatrixLattice ψ D hQ m _ hk
      · exact absurd hk hc
    · intro i _ hi
      rw [if_neg]
      intro hc
      apply hi
      have h3 : (QuotientAddGroup.mk m : Matrix (Fin N) (Fin N) K ⧸ ScaledIntegralMatrixLattice D) = (s.equivFin.symm i).1 := by
        rw [QuotientAddGroup.eq_iff_sub_mem.mpr hc, hrep]
      apply s.equivFin.symm.injective
      apply Subtype.ext
      rw [hi₀, h3]
    · intro h; exact absurd (Finset.mem_univ _) h

end ArtinGaloisProofs.z6pull
