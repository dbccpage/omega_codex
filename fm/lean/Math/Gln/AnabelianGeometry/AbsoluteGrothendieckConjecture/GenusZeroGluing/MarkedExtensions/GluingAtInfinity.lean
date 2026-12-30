import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkAtInfinityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.LocallyIsomorphic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.TwoMarkedMaps

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Geo Eps Imm uu Pre0 IsCyclotomicMarking Full)

theorem co_gi (hTH : AbsoluteGrothendieck.DegreeOnePrimeRigidity.TH_Cut) (hImm : AbsoluteGrothendieck.LocalLinesDensityOne.CompletionIsImmediate) (hCan : Can_Cut) (hCanI : GeneratorsAtInfinityConjugate) (hBC : ConstantExtensionAtInfinity)
    (hDcp : Dcp_Cut) (l : ℕ) [Fact l.Prime] (hNG : FreeGroupLocalToGlobal l) (hCen : Cen_Cut l) (hDens : DecompositionGroupsDensityOne l)
    (hQuo : Quo_Cut l) (hEx : Ex_Cut l) (hHopf : Hopf_Cut l) (hKer : Ker_Cut l)
    (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (P : Set (HeightOneSpectrum (𝓞 k))) (p : Fin (m + 2) → k)
    (hε : Eps ε) (hc : Continuous pr) (hs : Function.Surjective pr) (hPre : Pre0 pr.ker x) (hMk : IsCyclotomicMarking pr x)
    (hP : NumberField.Set.HasDirichletDensity P 1)
    (hF : ∀ v ∈ P, ∃ y : Fin (m + 2) → v.adicCompletion k, Function.Injective y ∧
      IsMarkedMapWithInfinity pr ε x (v.adicCompletion k) y ∧ ∀ j : Fin (m + 2), uu y 0 j = algebraMap k (v.adicCompletion k) (p j))
    (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω) (ho : IsEmbeddingOverBase k ι) : IsLineGroupMarkedAtInfinity l pr ε x p ι := by
  have hp : Function.Injective p := by
    obtain ⟨v, hv⟩ := (hTH k P hP).2.nonempty
    obtain ⟨y, hy, -, hu⟩ := hF v hv
    intro i j hij
    have h1 : uu y 0 i = uu y 0 j := by rw [hu, hu, hij]
    have h2 : y 1 - y 0 ≠ 0 := sub_ne_zero.2 fun e => absurd (hy e) (by simp)
    exact hy (sub_left_inj.1 ((div_left_inj' h2).1 h1))
  obtain ⟨hN, _, _, pr₁, z, hpr, hz, hMX, hFre⟩ := hQuo k E pr m x hc hs hPre hMk
  obtain ⟨E', _, _, _, _, _, _, pr', z', π', hMX', hFre', hMp', hs', hk'⟩ := hEx k Ω ι ε m p hε ho hp
  have loc : ∀ v ∈ P, ∃ D : Subgroup (AbsGaloisGroup₂ k), (∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (w : Valuation K (WithZero (Multiplicative ℤ))) (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (ι : Kb k →+* Ω),
      Imm v K w ∧ IsEmbeddingOverBase K ι ∧ D = EmbeddingDecompositionGroup K ι) ∧ ∃ θ : pr'.ker ≃* pr₁.ker, Iso D pr₁ pr' z z' θ ∧
      ∃ (ν : Ω ≃ₐ[RatFunc k] Ω) (f' : pr'.ker), CanI k (fun M : ℕ+ => ι (ε M)) ν ∧ (f' : E') = π' ν ∧ ∃ f ∈ pr.ker,
        (θ f' : E ⧸ ProLResidual l pr.ker) = ((f * x (Fin.last (m + 2)) * f⁻¹ : E) : E ⧸ ProLResidual l pr.ker) := by
    intro v hv
    obtain ⟨y, hy, ⟨Ω', _, _, _, _, _, ι', π, f1, f2, f3, f4, f5, νI, fI, i1, i2, i3⟩, hu⟩ := hF v hv
    refine ⟨EmbeddingDecompositionGroup (v.adicCompletion k) ι', ⟨_, _, _, _, Ω', _, _, ι', hImm k v, f1, rfl⟩, ?_⟩
    obtain ⟨π'', h'', hI⟩ := hBC k Ω ι (v.adicCompletion k) Ω' ι' E' pr' ε m z' p y π' hε ho f1 hy hu hMp'
    have hM : IsMarkedMap pr₁ ε z (v.adicCompletion k) y ι' ((QuotientGroup.mk' (ProLResidual l pr.ker)).comp π) := by
      refine ⟨QuotientGroup.continuous_mk.comp f2, fun γ s => ?_, fun γ h => ?_, fun c => ?_⟩
      · rw [← f3, ← hpr]; rfl
      · rw [MonoidHom.comp_apply, f4 γ h, map_one]
      · obtain ⟨ν, f, h2, h3, h5⟩ := f5 c
        refine ⟨ν, ⟨(f : E ⧸ ProLResidual l pr.ker), by rw [MonoidHom.mem_ker, hpr]; exact h2⟩, h3, ?_⟩
        rw [MonoidHom.comp_apply, h5, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hz]; rfl
    obtain ⟨θ, t1, t2⟩ := co_loc2 l hHopf hKer hCan hDcp k (v.adicCompletion k) Ω' ι' _ E' pr₁ pr' ε (m + 2) z z' y
      _ π'' hε f1 hMX.1 hMX'.1 hy hFre hFre' hM h''
    obtain ⟨ν, n1, n2⟩ := hI νI i2
    obtain ⟨O, -, -, o1, -⟩ := i2
    obtain ⟨f', t3, t4⟩ := t1 νI o1.1
    exact ⟨θ, t2, ν, f', n1, t3.trans n2, fI, i1, by rw [t4, MonoidHom.comp_apply, i3]; rfl⟩
  choose! D hD1 hD2 using loc
  obtain ⟨hχ, hcov⟩ := hDens k P D hP hD1
  obtain ⟨D₀, hD₀⟩ := co_ne l hcov
  have hD₀' := hD₀
  obtain ⟨v₀, hv₀, -, rfl⟩ := hD₀'
  obtain ⟨θ₀, h₀, νI, fI', i1, i2, fI, i3, i4⟩ := hD2 v₀ hv₀
  obtain ⟨Φ, c0, ⟨c1, c2, c3⟩, -⟩ := exists_markedIso_extending l hNG hCen (AbsGaloisGroup₂ k) (chi l k) _ E' pr₁ pr' (m + 2) m z z' id ⊤ _ hχ hFre
    hMX hMX' hcov (by rintro _ ⟨v, hv, -, rfl⟩; exact (hD2 v hv).imp fun θ h => h.1) _ hD₀ θ₀ h₀
  have hgeo : ∀ g ∈ Geo k Ω, pr' (π' g) = 1 := fun g hg => proj_eq_of_embedding_eq hMp'.2.1 fun s => (hg _ (co_alg ho s)).symm
  have hζ := fun c : Fin (m + 2) => hCan k Ω (fun M : ℕ+ => ι (ε M)) (p c)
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
  · obtain ⟨g, hg, rfl⟩ := hCanI k Ω (fun M : ℕ+ => ι (ε M))
      (fun M => (hε.1 M).map_of_injective ι.injective) (fun M N => by rw [← map_pow, hε.2]) νI ν i1 hν
    obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (Φ (π' g))
    refine ⟨e * fI, pr.ker.mul_mem ?_ i3, ?_⟩
    · rw [MonoidHom.mem_ker, ← hpr, he, c2, hgeo g hg]
    · show Φ (π' (g * νI * g⁻¹)) = _
      rw [map_mul π', map_mul π', map_inv, map_mul, map_mul, map_inv, ← i2, c0, i4, ← he, ← QuotientGroup.mk_inv,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1; group

theorem co_full {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k} {m : ℕ} {x : Fin (m + 3) → E} {K : Type} [Field K] [Algebra k K]
    {y : Fin (m + 2) → K} (h : IsMarkedMapWithInfinity pr ε x K y) : Full pr ε x K y := by
  obtain ⟨Ω, _, _, _, _, _, ι, π, f1, f2, f3, f4, f5, -⟩ := h
  refine ⟨Ω, _, _, _, inferInstance, inferInstance, ι, π, f1, f2, f3, fun O a h1 h2 γ h3 => f4 γ ⟨O, a, h1, h2, h3⟩,
    fun c => ?_⟩
  obtain ⟨ν, f, h1, ⟨O, h2, h3, h4⟩, h5⟩ := f5 c
  exact ⟨O, f, ν, h2, h1, h3, h4, h5⟩

theorem globalLineOfDensityOneAllMarks_of_hyps (hD : AbsoluteGrothendieck.LocalLinesDensityOne.DensityOneLinesFirstHalf) (hTH : AbsoluteGrothendieck.DegreeOnePrimeRigidity.TH_Cut) (hImm : AbsoluteGrothendieck.LocalLinesDensityOne.CompletionIsImmediate) (hCan : Can_Cut)
    (hCanI : GeneratorsAtInfinityConjugate) (hBC : ConstantExtensionAtInfinity) (hDcp : Dcp_Cut) (h : ∀ (l : ℕ) [Fact l.Prime], FreeGroupLocalToGlobal l ∧ Cen_Cut l ∧
      DecompositionGroupsDensityOne l ∧ Quo_Cut l ∧ Ex_Cut l ∧ Hopf_Cut l ∧ Ker_Cut l) : GlobalLineOfDensityOneAllMarks := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x e P d h1 h2 hε hc hs hPre hMk hd hV hP hF
  obtain ⟨p, p0, p1, pi, pe, pu⟩ := (hD k E pr ε m x e P h1 h2 hε hc hs hPre hMk).2 d hd hV hP
    fun v hv => (hF v hv).imp fun y hy => ⟨hy.1, co_full hy.2⟩
  refine ⟨p, p0, p1, pi, pe, fun l _ Ω _ _ _ _ _ ι ho => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h l
  exact co_gi hTH hImm hCan hCanI hBC hDcp l a1 a2 a3 a4 a5 a6 a7 k E pr ε m x P p hε hc hs hPre hMk hP
    (fun v hv => (hF v hv).imp fun y hy => ⟨hy.1, hy.2, pu v y hy.1 (co_full hy.2)⟩) Ω ι ho

end AbsoluteGrothendieck.GenusZeroProLGluing
