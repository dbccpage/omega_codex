import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.Pullback
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
theorem xu_of_if_gx_ci_rl_hi : TwoFibresIsomorphic → ExactImageCompactModel → NoInvariantFunctional → SurfaceGroupFunctionalLemma → FixedClassVanishing → MovingCuspUnique := by
  intro hIF hGX hCI hRL hHI p _ g n B F E P E' P' E₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ M H A A₀ hy hχ ⟨y, hy1, hy2⟩
  have : CompactSpace (H.comap M.π.toMonoidHom) := A.N.surj.compactSpace A.N.π.continuous
  have : Pf (H.comap M.π.toMonoidHom) := {}
  obtain ⟨y, rfl⟩ := M.surj y
  obtain ⟨E'', _, _, _, A', hφ, hE⟩ := exists_pullback_ev_iff A A₀ continuous_subtype_val
  suffices ∃ α, IsAddedCuspEquivariantIso A A' id ⊤ α by
    obtain ⟨α, hα⟩ := this
    refine ⟨α, (hE α).1 hα, fun β hβ => ?_⟩
    rw [← hφ]
    exact Ev_unique_up_to_conj A A' unitriangular_CU_holds addedCuspUniqueness_GS_holds levelOfFunction_FY_holds hy ⟨y, hy1⟩ hy2 α β hα ((hE β).2 hβ)
  obtain ⟨C, Γ, _, _, hC, hI, c1, c2, c3, c4, c5, c6⟩ := hGX p g n P' F (FilledGroupOfAddedCusp A' hy)
  obtain ⟨Q, _, _, _, π, la, ac, Γ', hs, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := exists_filtration_quotient_leadingTerm Γ c2 (fun f => by
    obtain ⟨q, rfl⟩ := A'.onto f
    exact (A'.φ.continuous.comp (c1.comp (Continuous.prodMk_left q))).congr fun b => ((hC _).1 b.2).2.1 q) c3 c5 c6
  let i : F →* H.comap M.π.toMonoidHom := M.j.toMonoidHom.codRestrict _ fun f => by
    change M.π (M.j f) ∈ H
    rw [Mx_proj_comp_j]; exact one_mem _
  have loc : ∀ σ : H.comap M.π.toMonoidHom →* Q, Continuous σ → (∀ x, ∃ b : C, π b = σ x ∧ b.1.2 = (KernelConj M x.1, χ (M.π x.1))) →
      isInnerSection la ac (σ.comp i) ∧ ∀ x, (la (σ x) = χ (M.π x.1) ∧ ac (σ x) = KernelConj M x.1) ∧ sectionConjAction ac (σ x) (σ.comp i) = σ.comp i := fun σ h1 h2 => by
    have h3 : ∀ x, la (σ x) = χ (M.π x.1) ∧ ac (σ x) = KernelConj M x.1 := fun x => by
      obtain ⟨b, hb, hb'⟩ := h2 x
      rw [← hb, q2, q3]
      exact ⟨congrArg Prod.snd hb', congrArg Prod.fst hb'⟩
    refine ⟨⟨h1.comp (M.j.continuous.subtype_mk _), fun f => (h3 _).1.trans ?_, fun f => (h3 _).2.trans (kernelConj_j_eq_conj M f)⟩, fun x => ⟨h3 _, ?_⟩⟩
    · change χ (M.π (M.j f)) = 1
      rw [Mx_proj_comp_j, map_one]
    · ext f
      obtain ⟨f, rfl⟩ := (ac (σ x)).surjective f
      rw [sectionConjAction_apply_act, (h3 _).2]
      change _ * σ _ * _ = σ _
      rw [← map_inv, ← map_mul, ← map_mul]
      exact congrArg σ (Subtype.ext (j_kernelConj M x.1 f).symm)
  obtain ⟨α₀, h0⟩ := hIF p g n B F E _ P E' _ P' E'' χ M _ _ A A' hy
  obtain ⟨α, hα⟩ := exists_isNormalisedIsoOverBases A A' α₀ h0
  obtain ⟨σ, s1, s2⟩ := exists_continuous_hom_lifting_kernelConj A A' unitriangular_CU_holds hy continuous_subtype_val hχ α hα C hC c4 π fun b t hb => q1 b ((hI b).2 ⟨t, hb⟩)
  obtain ⟨τ, t1, t2⟩ := exists_continuous_hom_lifting_kernelConj A' A' unitriangular_CU_holds hy continuous_subtype_val hχ _ (filledGroup_N_refl A') C hC c4 π fun b t hb => q1 b ((hI b).2 ⟨t, hb⟩)
  obtain ⟨s3, s4⟩ := loc σ s1 fun x => by
    obtain ⟨e, he, rfl⟩ := exists_mem_subgroupD_proj_eq A x
    obtain ⟨b, h1, h2⟩ := s2 e he
    exact ⟨b, h1, congrArg Prod.snd h2⟩
  obtain ⟨t3, t4⟩ := loc τ t1 fun x => by
    obtain ⟨e, he, rfl⟩ := exists_mem_subgroupD_proj_eq A' x
    obtain ⟨b, h1, h2⟩ := t2 e he
    exact ⟨b, h1, congrArg Prod.snd h2⟩
  obtain ⟨a, ha, key⟩ := exists_conj_congr_of_fixed_sections Γ' M hCI hRL hHI hy hχ q6 q7 q8 q9 s3 t3 Subtype.val σ τ s4 t4 ⟨y, hy1⟩ hy2
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨a1, a2⟩ := mem_filtration_one_iff.1 ((q4 _ _).1 ha)
  obtain ⟨b1, b2, b3, s, b4⟩ := (hC _).1 a.2
  change a.1.2.2 = 1 at a1
  change a.1.2.1 = 1 at a2
  rw [a2] at b2
  rw [a1] at b3 b4
  change ∀ q, A'.φ (a.1.1 q) = A'.φ q at b2
  have b5 : ∀ k, IsConj (A'.N.S.c k (ofAdd 1)) (a.1.1 (A'.N.S.c k (ofAdd 1))) := fun k => by
    have h1 := cusp_index_eq_of_isConj A' A' unitriangular_CU_holds hy k (s k) (by rw [← b2 (A'.N.S.c k _)]; exact A'.φ.toMonoidHom.map_isConj (b4 k))
    have h2 := b4 k
    rwa [h1] at h2
  have hN : IsNormalisedCuspidalIso A A' (α.trans a.1.1) := by
    refine ⟨b1.comp hα.1, hα.2.1.comp ((hC _).1 a⁻¹.2).1, fun q => (b2 _).trans (hα.2.2.1 q), fun k t => ?_, fun t => ?_⟩
    · exact (isConj_map_ofAdd_of_isConj_one a.1.1.toMonoidHom b1 _ _ (b5 k) t).trans (a.1.1.toMonoidHom.map_isConj (hα.2.2.2.1 k t))
    · change a.1.1 (α _) = _
      rw [hα.2.2.2.2]
      exact (b3 t).trans (by rw [Units.val_one, one_mul]; rfl)
  refine ⟨⟨α.trans a.1.1, hN.1, hN.2.1⟩, hN.2.2.1, fun k => hN.2.2.2.1 k 1, ⟨1, map_one _, (hN.2.2.2.2 1).trans (by simp)⟩,
    (conjEquivariant_iff_exists_lift A A' ⊤ _).1 (filledGroup_E_top_of_conj_lastCusp A A' _ hN ?_)⟩
  rintro ⟨⟨e, e'⟩, ⟨h1, h2⟩, h3⟩
  obtain ⟨b, k1, k2⟩ := s2 e h1
  obtain ⟨b', k3, k4⟩ := t2 e' h2
  change A.N.π e = A'.N.π e' at h3
  obtain ⟨t, ht⟩ := (hI (b' * (a * b * a⁻¹)⁻¹)).1 fun j => (q4 j _).1 (by
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, k1, k3, h3]; exact key _ j)
  refine ⟨t, Eq.trans ?_ (congrArg Prod.fst ht)⟩
  change _ = b'.1.1 * (a.1.1 * b.1.1 * a.1.1⁻¹)⁻¹
  rw [k2, k4]
  rfl
end ProPGrothendieck.CuspidalExtension
