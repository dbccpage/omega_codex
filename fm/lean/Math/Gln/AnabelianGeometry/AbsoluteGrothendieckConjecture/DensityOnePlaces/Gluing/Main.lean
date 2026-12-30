import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Gluing.UnitPowersOfBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.ValuesAndResidues

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.MarkedGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Geo Eps Imm uu Pre0 IsCyclotomicMarking Full)
open AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.ProLQuotientsDensityOne.CanonicalGeneratorTwist

theorem gl_main (hDens : ∀ (l : ℕ) [Fact l.Prime], DecompositionElementsDense l) : GluingLocalExponents := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x P p hε hc hs hPre hMk hP hF l _ Ω _ _ _ _ _ ι ho
  have hp : Function.Injective p := by
    obtain ⟨v, hv⟩ := (DegreeOnePrimeRigidity.DirichletDensity₂.th_den DegreeOnePrimeRigidity.Z.z_main k P hP).2.nonempty
    obtain ⟨K, _, _, -, y, -, -, hy, -, -, -, hu⟩ := hF v hv
    intro i j hij
    have h1 : uu y 0 i = uu y 0 j := by rw [hu, hu, hij]
    have h2 : y 1 - y 0 ≠ 0 := sub_ne_zero.2 fun e => absurd (hy e) (by simp)
    exact hy (sub_left_inj.1 ((div_left_inj' h2).1 h1))
  obtain ⟨hN, _, _, pr₁, z, hpr, hz, hMX, hFre⟩ := largest_pro_l_quotient_holds l k E pr m x hc hs hPre hMk
  obtain ⟨E', _, _, _, _, _, _, pr', z', π', hMX', hFre', hMp', hs', hk'⟩ := line_group_exists_holds l k Ω ι ε m p hε ho hp
  have := co_cpt hMX'.1
  have loc : ∀ v ∈ P, ∃ D : Subgroup (AbsGaloisGroup₂ k), (∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (w : Valuation K (WithZero (Multiplicative ℤ))) (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (ι : Kb k →+* Ω),
      Imm v K w ∧ IsEmbeddingOverBase K ι ∧ D = EmbeddingDecompositionGroup K ι) ∧ ∀ σ ∈ D, Gen l (chi l k) (Ideal.absNorm v.asIdeal) σ →
      ∃ θ : pr'.ker ≃* pr₁.ker, Iso (Subgroup.zpowers σ) pr₁ pr' z z' θ ∧
      ∃ (ν : Ω ≃ₐ[RatFunc k] Ω) (f' : pr'.ker), CanI k (fun M : ℕ+ => ι (ε M)) ν ∧ (f' : E') = π' ν ∧ ∃ f ∈ pr.ker,
        (θ f' : E ⧸ ProLResidual l pr.ker) = ((f * x (Fin.last (m + 2)) * f⁻¹ : E) : E ⧸ ProLResidual l pr.ker) := by
    intro v hv
    obtain ⟨K, _, _, w, y, ε', hI, hy, hε', ⟨Ω', _, _, _, _, _, ι', π, f1, f2, f3, f4, f5, νI, fI, i1, i2, i3⟩,
      hM1, hu⟩ := hF v hv
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    refine ⟨EmbeddingDecompositionGroup K ι', ⟨_, _, _, _, Ω', _, _, ι', hI, f1, rfl⟩, fun σ hσ hG => ?_⟩
    obtain ⟨π'', h'', hI'⟩ := constantExtensionAtInfinity_holds k Ω ι K Ω' ι' E' pr' ε m z' p y π' hε ho f1 hy hu hMp'
    have hM : IsMarkedMap pr₁ ε' z K y ι' ((QuotientGroup.mk' (ProLResidual l pr.ker)).comp π) := by
      refine ⟨QuotientGroup.continuous_mk.comp f2, fun γ s => ?_, fun γ h => ?_, fun c => ?_⟩
      · rw [← f3, ← hpr]; rfl
      · rw [MonoidHom.comp_apply, f4 γ h, map_one]
      · obtain ⟨ν, f, h2, h3, h5⟩ := f5 c
        refine ⟨ν, ⟨(f : E ⧸ ProLResidual l pr.ker), by rw [MonoidHom.mem_ker, hpr]; exact h2⟩, h3, ?_⟩
        rw [MonoidHom.comp_apply, h5, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hz]; rfl
    have z1 : ∀ M : ℕ+, IsPrimitiveRoot (ι' (ε M)) (M : ℕ) := fun M => (hε.1 M).map_of_injective ι'.injective
    have z2 : ∀ M N : ℕ+, ι' (ε (M * N)) ^ (N : ℕ) = ι' (ε M) := fun M N => by rw [← map_pow, hε.2]
    have z3 : ∀ M : ℕ+, IsPrimitiveRoot (ι' (ε' M)) (M : ℕ) := fun M => (hε'.1 M).map_of_injective ι'.injective
    have z4 : ∀ M N : ℕ+, ι' (ε' (M * N)) ^ (N : ℕ) = ι' (ε' M) := fun M N => by rw [← map_pow, hε'.2]
    obtain ⟨h, hr⟩ := tw_rel l z1 z2 z3 z4
    have pw := fun ν : Geo K Ω' => exists_canonicalGenerator_padicPow l hr z1 z3 z4 (co_geo f1 h''.2.1) ν hFre'.1
      (continuous_induced_rng.2 (h''.1.comp continuous_subtype_val))
    have ex : ∀ c : Fin (m + 2), ∃ u : pr'.ker, IsPadicPower₂ l (z' c) (h : ℤ_[l]) u ∧ ∃ (ν : Ω' ≃ₐ[RatFunc K] Ω') (f : pr'.ker),
        Can K (fun M : ℕ+ => ι' (ε' M)) (algebraMap K Ω' (y c)) ν ∧ π'' ν = ((f * u * f⁻¹ : pr'.ker) : E') := by
      intro c
      obtain ⟨ν, f, a1, a2⟩ := h''.2.2.2 c
      have a3 := a1
      obtain ⟨O, -, a4, -⟩ := a3
      obtain ⟨ν', b1, b2⟩ := (pw ⟨ν, a4.1⟩).1 _ a1
      have b3 := gl_conj l f⁻¹ b2
      rw [show co_geo f1 h''.2.1 ⟨ν, a4.1⟩ = f * z' c * f⁻¹ from Subtype.ext a2,
        show f⁻¹ * (f * z' c * f⁻¹) * f⁻¹⁻¹ = z' c by group] at b3
      exact ⟨_, b3, ν', f, b1, by
        rw [show f * (f⁻¹ * co_geo f1 h''.2.1 ν' * f⁻¹⁻¹) * f⁻¹ = co_geo f1 h''.2.1 ν' by group]; rfl⟩
    choose z'' hz1 hz2 using ex
    obtain ⟨θ, t1, t2⟩ := co_loc2 l (hopfian_holds l) (unramified_kernel_holds l) canonical_generators_holds genusZeroProLGluing_embeddingDecompositionGroup k K Ω' ι' _ E' pr₁ pr' ε' (m + 2)
      z z'' y _ π'' hε' f1 hMX.1 hMX'.1 hy hFre (fre_of_unit_powers l hFre' hz1) hM ⟨h''.1, h''.2.1, h''.2.2.1, hz2⟩
    have hq := LocalLinesDensityOne.DensityOnePoint.two_le_absNorm_asIdeal₂ v
    obtain ⟨e, he, hθ⟩ := tw_ex l (χ := chi l k) (cyclotomicCharacter.continuous l k (Kb k)) hMX' hz1 t2 hσ
      (hG h fun a ha => tw_one l hr z2 z4 a ⟨Ideal.absNorm v.asIdeal - 1, by omega⟩ ha
        (congrArg ι' (hM1 _ (by simp only [PNat.mk_coe]; omega))))
    have i2' := i2
    obtain ⟨O, o0, o1, o2, -⟩ := i2'
    obtain ⟨ν0, n1, n2⟩ := LocalLinesDensityOne.LineInertia.exists_canonical_generator_at_infinity K Ω' O _ ⟨o0, o1⟩ z1 z2
    obtain ⟨ν', b1, b2⟩ := (pw ⟨ν0, n1.1⟩).2 ⟨O, o0, o1, n1, n2⟩
    obtain ⟨g, hg, hgν⟩ := generatorsAtInfinityConjugate_holds K Ω' _ z3 z4 _ _ i2 b1
    obtain ⟨ν, c1, c2⟩ := hI' ν0 ⟨O, o0, o1, n1, n2⟩
    obtain ⟨τ, rfl⟩ := hs' e
    obtain ⟨g1, d1⟩ := conj_generatorAtInfinity_cyclotomic_pow_geometric l hε ho hMX'.1 hFre'.1 hMp'.1 hMp'.2.1 τ ν c1 (co_geo f1 h''.2.1 ⟨ν0, n1.1⟩) c2
    rw [he] at d1
    obtain ⟨u, u1, u2, u3⟩ := b2
    have d2 := (eq_one_parameter_of_pw d1 u u1 u2).trans u3.symm
    obtain ⟨f', t3, t4⟩ := t1 ν' ν'.2
    have d3 : f' = co_geo f1 h''.2.1 ν' := Subtype.ext t3
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (θ g1 : E ⧸ ProLResidual l pr.ker)
    have ha1 : pr a = 1 := by rw [← hpr, ha]; exact (θ g1).2
    have hg1 : pr (π g) = 1 := proj_eq_of_embedding_eq f3 fun s => (hg _ (co_alg f1 s)).symm
    refine ⟨_, hθ, ν, co_geo f1 h''.2.1 ⟨ν0, n1.1⟩, c1, c2, a⁻¹ * π g * fI, pr.ker.mul_mem (pr.ker.mul_mem (pr.ker.inv_mem ha1) hg1) i1, ?_⟩
    have d4 : MulAut.conjNormal (π' τ) (co_geo f1 h''.2.1 ⟨ν0, n1.1⟩) = g1⁻¹ * f' * g1 := by rw [d3, ← d2]; group
    rw [MulEquiv.trans_apply, d4, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      t4, ← ha, hgν, MonoidHom.comp_apply, map_mul π, map_mul π, map_inv π, i3, QuotientGroup.mk'_apply,
      ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1; group
  choose! D hD1 hD2 using loc
  obtain ⟨G', hcov⟩ := hDens l k P D hP hD1
  obtain ⟨D₀, hD₀⟩ := co_ne l hcov
  have hD₀' := hD₀
  obtain ⟨v₀, hv₀, σ₀, s1, rfl, -, -, s2⟩ := hD₀'
  obtain ⟨θ₀, h₀, νI, fI', i1, i2, fI, i3, i4⟩ := hD2 v₀ hv₀ σ₀ s1 s2
  obtain ⟨Φ, c0, ⟨c1, c2, c3⟩, -⟩ := exists_markedIso_extending l (freeGroupLocalToGlobal_holds l) (centralisers_holds l) (AbsGaloisGroup₂ k) (chi l k) _ E' pr₁ pr' (m + 2) m z z'
    id G' _ (cyclotomicCharacter.continuous l k (Kb k)) hFre hMX hMX' hcov
    (by rintro _ ⟨v, hv, σ, s1, rfl, -, -, s2⟩; exact (hD2 v hv σ s1 s2).imp fun θ h => h.1) _ hD₀ θ₀ h₀
  have hgeo : ∀ g ∈ Geo k Ω, pr' (π' g) = 1 := fun g hg => proj_eq_of_embedding_eq hMp'.2.1 fun s => (hg _ (co_alg ho s)).symm
  have hζ := fun c : Fin (m + 2) => canonical_generators_holds k Ω (fun M : ℕ+ => ι (ε M)) (p c)
    (fun M => (hε.1 M).map_of_injective ι.injective) (fun M N => by rw [← map_pow, hε.2])
  refine ⟨hN, Φ.toMonoidHom.comp π', c1.comp hMp'.1, Φ.surjective.comp hs', fun γ e he s => ?_, fun γ => ?_,
    fun c => ⟨(hζ c).1, fun ν hν => ?_⟩, ⟨νI, i1⟩, fun ν hν => ?_⟩
  · have he' : Φ (π' γ) = e := he
    rw [← hpr, ← he', c2, hMp'.2.1]
  · rw [← hk']
    exact map_eq_one_iff Φ Φ.injective
  · obtain ⟨ν₀, f, h1, h2⟩ := hMp'.2.2.2 c
    obtain ⟨g, hg, rfl⟩ := (hζ c).2 ν₀ ν h1 hν
    obtain ⟨t, ht, h3⟩ := c3 c
    obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (Φ (π' g) * Φ f * t)
    have hg1 := hgeo g hg
    refine ⟨e, ?_, ?_⟩
    · rw [MonoidHom.mem_ker, ← hpr, he, map_mul, map_mul, c2, c2, hg1, f.2, ht, one_mul, one_mul]
    · show Φ (π' (g * ν₀ * g⁻¹)) = _
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he, ← hz, map_mul π', map_mul π', map_inv, h2,
        Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      simp only [map_mul, map_inv]
      rw [h3]; group
  · obtain ⟨g, hg, rfl⟩ := generatorsAtInfinityConjugate_holds k Ω (fun M : ℕ+ => ι (ε M))
      (fun M => (hε.1 M).map_of_injective ι.injective) (fun M N => by rw [← map_pow, hε.2]) νI ν i1 hν
    obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (Φ (π' g))
    refine ⟨e * fI, pr.ker.mul_mem ?_ i3, ?_⟩
    · rw [MonoidHom.mem_ker, ← hpr, he, c2, hgeo g hg]
    · show Φ (π' (g * νI * g⁻¹)) = _
      rw [map_mul π', map_mul π', map_inv, map_mul, map_mul, map_inv, ← i2, c0, i4, ← he, ← QuotientGroup.mk_inv,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1; group

end AbsoluteGrothendieck.ProLQuotientsDensityOne.MarkedGluing
