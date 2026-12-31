import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.MarkedExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.LocalGlobalComparison

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Geo Gam)
open AbsoluteGrothendieck.L0 (Qb)
variable {l : ℕ} [Fact l.Prime]

set_option maxHeartbeats 800000 in
theorem thricePuncturedLine_markedExtension_rigidity {k : Type} [Field k] [NumberField k] [Algebra k ℚ_[l]] {ι : Kb k →+* Qb l} (hι : IsEmbeddingOverBase ℚ_[l] ι)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {x : Fin 3 → pr.ker} {ε : ℕ+ → Kb k} {h : ℤ_[l]ˣ}
    {ρ : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut pr.ker} {D : Subgroup (AbsGaloisGroup₂ k)} (hε : Eps ε) (hp : Continuous pr)
    (hF : Fre l fun c : Fin 2 => x c.castSucc) (hL : IsLocalThreePointLineQuotient l ρ x (fun M => ι (ε M)) h)
    (hρ : ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ e : E, (e, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι ∧ ρ σ = MulAut.conjNormal e)
    (hD : ∀ σ ∈ D, ∃ τ : padicAbsGaloisGroup l, ∀ z : Kb k, ι (σ z) = τ (ι z))
    (hE : ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
      [TotallyDisconnectedSpace E'] (pr' : E' →* AbsGaloisGroup₂ k) (x' : Fin 2 → pr'.ker) (θ : pr'.ker ≃* pr.ker),
      IsMarkedExtension₂ l (chi l k) pr' x' → Iso D pr pr' (fun c : Fin 2 => x c.castSucc) x' θ →
      ∃ Φ : E' ≃* E, Continuous Φ ∧ (∀ e' : E', pr (Φ e') = pr' e') ∧ ∀ f : pr'.ker, Φ (f : E') = (θ f : E)) :
    IsProLTripodExtension l pr x ε h := by
  intro Ω _ _ _ _ _ ι₀ ho
  have := co_cpt hp
  have hy : Function.Injective (![0, 1] : Fin 2 → k) := fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨E', _, _, _, _, _, _, pr', z', π', hMX', hFre', hMp', hs', hk'⟩ := line_group_exists_holds l k Ω ι₀ ε 0 ![0, 1] hε ho hy
  have := co_cpt hMX'.1
  obtain ⟨θ, t1, t2, ⟨νI, fI', fI, yI, i1, i2, i3, i4⟩, t3⟩ := exists_ker_mulEquiv_localGroup l constantExtensionAtInfinity_holds k hι hε hF hL ho hMX'.1 hFre' hMp'
  choose e' he' he1 using fun c : Fin 2 => AbsoluteGrothendieck.PuncturedLineInertia.proPPadicPowers_holds₂ l pr'.ker (z' c) hFre'.1
  have hz : z' = fun c => e' c (Multiplicative.ofAdd 1) := funext fun c => (he1 c).symm
  obtain ⟨Φ, c1, c2, c0⟩ := hE E' pr' _ θ (markedExtension_ofAdd_padicInt he' (hz ▸ hMX') ((h⁻¹ : ℤ_[l]ˣ) : ℤ_[l])) ⟨t1, fun c => by
      obtain ⟨f, y, h1, h2⟩ := t2 c
      exact (isConj_iff.2 ⟨f, (map_padicPow_inv_eq_conj θ.toMonoidHom t1 (e' c) (he' c) h1 (by rw [he1]; exact h2)).symm⟩).symm,
    fun a ha => by
      obtain ⟨τ, hτ⟩ := hD _ ha
      obtain ⟨e, h1, h2⟩ := hρ ⟨τ, Subgroup.mem_top τ⟩
      obtain ⟨a', h3, h4⟩ := t3 ⟨τ, Subgroup.mem_top τ⟩
      have p1 : pr e = pr' a := AlgEquiv.ext fun s => ι.injective ((h1 s).trans (hτ s).symm)
      have p2 : pr' a = pr' a' := AlgEquiv.ext fun s => ι.injective ((hτ s).trans (h3 s).symm)
      obtain ⟨v, hv⟩ := co_fib p2
      refine ⟨(θ v : E) * e, by rw [map_mul, (θ v).2, one_mul, p1], fun f => ?_⟩
      rw [conjNormal_ker_mul, hv, map_mul, map_mul, map_inv, h4, h2]⟩
  have hgeo : ∀ g ∈ Geo k Ω, pr (Φ (π' g)) = 1 := fun g hg =>
    (c2 _).trans (proj_eq_of_embedding_eq hMp'.2.1 fun s => (hg _ (co_alg ho s)).symm)
  have z1 : ∀ M : ℕ+, IsPrimitiveRoot (ι₀ (ε M)) (M : ℕ) := fun M => (hε.1 M).map_of_injective ι₀.injective
  have z2 : ∀ M N : ℕ+, ι₀ (ε (M * N)) ^ (N : ℕ) = ι₀ (ε M) := fun M N => by rw [← map_pow, hε.2]
  refine ⟨Φ.toMonoidHom.comp π', c1.comp hMp'.1, Φ.surjective.comp hs', fun γ s => ?_, fun γ => ?_,
    fun c => ⟨(canonical_generators_exist_conj k Ω _ _ z1 z2).1, fun ν hν => ?_⟩, ⟨νI, i1⟩, fun ν hν => ?_⟩
  · show ι₀ (pr (Φ (π' γ)) s) = _
    rw [c2, hMp'.2.1]
  · rw [← hk']
    exact map_eq_one_iff Φ Φ.injective
  · obtain ⟨ν₀, f, h1, h2⟩ := hMp'.2.2.2 c
    obtain ⟨g, hg, rfl⟩ := (canonical_generators_exist_conj k Ω _ _ z1 z2).2 ν₀ ν h1 hν
    obtain ⟨t, y, h3, h4⟩ := t2 c
    refine ⟨⟨_, hgeo g hg⟩ * θ f * t, y, h3, ?_⟩
    show Φ (π' (g * ν₀ * g⁻¹)) = _
    have k1 : θ (f * z' c * f⁻¹) = θ f * (t * y * t⁻¹) * (θ f)⁻¹ := by rw [map_mul, map_mul, map_inv, ← h4]
    have k2 : Φ (π' ν₀) = ((θ f * (t * y * t⁻¹) * (θ f)⁻¹ : pr.ker) : E) :=
      (congrArg Φ h2).trans ((c0 _).trans (congrArg Subtype.val k1))
    rw [map_mul π', map_mul π', map_inv, map_mul Φ, map_mul Φ, map_inv Φ, k2]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  · obtain ⟨g, hg, rfl⟩ := generators_at_infinity_conj k Ω _ z1 z2 νI ν i1 hν
    refine ⟨⟨_, hgeo g hg⟩ * fI, yI, i3, ?_⟩
    show Φ (π' (g * νI * g⁻¹)) = _
    rw [map_mul π', map_mul π', map_inv, map_mul Φ, map_mul Φ, map_inv Φ, ← i2, c0 fI', i4]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group

theorem ovr_padic_of_embedding (ι : Kb ℚ →+* Qb l) : IsEmbeddingOverBase ℚ_[l] ι := fun c =>
  DFunLike.congr_fun (Subsingleton.elim (ι.comp (algebraMap ℚ (Kb ℚ)))
    ((algebraMap ℚ_[l] (Qb l)).comp (algebraMap ℚ ℚ_[l]))) c

theorem regularPrimeTheorem_of_inputs (hT : Tame_Cut l) (hO : DecompositionGroupSurjects l) (hS : Stab_Cut l) (hA : LocalRestrictionTheorem l) (hB : MobiusThreePointNormalization l) : RegularPrimeTheorem l := by
  intro hl hR E _ _ _ _ _ _ pr α β x ι hP hM hx hG ε hε
  have := co_cpt hx.1
  have hF := pro_l_freeness l pr.ker 2 α β x hP hM
  obtain ⟨ρ, h1, h2⟩ := hA hl E pr α β x ι hP hM hx hG
  obtain ⟨h, hL⟩ := hB pr.ker ρ x (fun M => ι (ε M)) h1 (fun M => (hε.1 M).map_of_injective ι.injective)
    fun M N => by rw [← map_pow, hε.2]
  obtain ⟨O, o1, o2⟩ := hS ι
  exact ⟨h, thricePuncturedLine_markedExtension_rigidity (D := Dec O) (ovr_padic_of_embedding ι) hε hx.1 hF hL h2 (fun σ hσ => (o2 σ hσ).imp fun τ h => h.1)
    fun E' _ _ _ _ _ _ pr' x' θ m1 m2 => exists_mulEquiv_of_iso_decomposition hT hO hR o1 hF ⟨hx.1, hx.2.1, fun e c => hx.2.2 e _⟩ m1 m2⟩

end AbsoluteGrothendieck.ThricePuncturedLine
