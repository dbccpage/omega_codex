import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.TowersAtSplitPlaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T U : F.Lev}

theorem intCast_pow_p {Ω : Type} [Field Ω] [CharP Ω p] (n : ℤ) : (n : Ω) ^ p = n := by
  rw [← map_intCast (ZMod.castHom dvd_rfl Ω) n, ← map_pow, ZMod.pow_card]

theorem eq_zero_of_scale {Ω : Type} [Field Ω] [CharP Ω p] {β v C : Ω} (hβ : β ^ p ≠ β) {n m : ℤ}
    (e : v + C * n = 0) (e' : β * v + C * m = 0) : v = 0 := by
  by_contra hv
  have hCn : C * (n : Ω) ≠ 0 := fun h => hv (by linear_combination e - h)
  have hn : (n : Ω) ≠ 0 := right_ne_zero_of_mul hCn
  have hC : C ≠ 0 := left_ne_zero_of_mul hCn
  have hb : β = (m : Ω) / n := by
    rw [eq_div_iff hn]
    refine mul_left_cancel₀ hC ?_
    linear_combination β * e - e'
  exact hβ (by rw [hb, div_pow, intCast_pow_p, intCast_pow_p])

theorem smooth_spec (hT : T.Full) {𝔮 : Ideal T.Λ} (h : T.IsLink 𝔮) : ∃ s : Finset F.G, (∀ x ∈ s, x ∈ comm₂ T) ∧
    ∀ (U : F.Lev) (le : T ≤ U), Spares T U 𝔮 → ∀ 𝓔 : Set (F.G → ℤ_[p]),
      (∀ x ∈ s, ∃ q q' η, IsPair T x q q' η ∧ q.w ∈ U ∧ q'.w ∈ U ∧ η ∈ 𝓔) → SmoothOn U (𝔮.comap (down le)) 𝓔 := by
  classical
  have := h.prime
  have := charP_res h.p_mem
  obtain ⟨ω, hω⟩ := exists_form₂ hT h
  obtain ⟨β, hβ, hsc⟩ := hω.scale
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (Res T 𝔮) (ω '' comm₂ T)
  have hbfin : b.Finite := hli.setFinite
  choose pre hpre hpre' using hb
  choose sc hsc₁ hsc₂ using hsc
  have : Fintype b := hbfin.fintype
  let s₀ : Finset F.G := Finset.univ.image fun v : b => pre v.2
  refine ⟨s₀ ∪ Finset.univ.image (fun v : b => sc (pre v.2) (hpre v.2)), fun x hx => ?_, fun U le hs 𝓔 hE a c d k => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx <;> obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exacts [hpre v.2, hsc₁ _ _]
  obtain ⟨M, -, hM⟩ := hω.level U le ((ker_point T 𝔮).symm ▸ hs)
  let χ : U.Λ →+* Res T 𝔮 := (point T 𝔮).comp (down le)
  let L : (Fin 2 → Res T 𝔮) →ₗ[Res T 𝔮] Res T 𝔮 := ((χ a • LinearMap.proj 0 + χ c • LinearMap.proj 1 : (Fin 2 → Res T 𝔮) →ₗ[Res T 𝔮] Res T 𝔮)).comp M.toLinearMap
  have key : ∀ x ∈ s₀ ∪ Finset.univ.image (fun v : b => sc (pre v.2) (hpre v.2)), ∃ n : ℤ, L (ω x) + χ d * n = 0 := fun x hx => by
    obtain ⟨q, q', η, pr, h1, h2, hη⟩ := hE x hx
    obtain ⟨n, hn⟩ := k η hη
    refine ⟨n, ?_⟩
    rw [Ideal.mem_comap, ← point_eq_zero] at hn
    have e := hM x q q' η pr h1 h2
    have : χ a * χ (U.zetaMul η) + χ c * χ (U.zetaMul (F.dε * η)) + χ d * n = 0 := by
      simpa [χ] using hn
    simpa [L, ← e, jet, χ, Algebra.smul_def] using this
  have zero : L = 0 := by
    refine LinearMap.ext_on (hspan.trans hω.span) fun v hv => ?_
    obtain ⟨n, e⟩ := key _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun v : b => pre v.2) (Finset.mem_univ ⟨v, hv⟩)))
    obtain ⟨m, e'⟩ := key _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun v : b => sc (pre v.2) (hpre v.2)) (Finset.mem_univ ⟨v, hv⟩)))
    rw [hsc₂, hpre', map_smul, smul_eq_mul] at e'
    rw [hpre'] at e
    exact eq_zero_of_scale (p := p) (by simpa using hβ 1 one_pos) e e'
  have ha := LinearMap.congr_fun zero (M.symm ![1, 0])
  have hc := LinearMap.congr_fun zero (M.symm ![0, 1])
  simp [L, χ] at ha hc
  exact ⟨Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 ha), Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 hc)⟩

theorem phase5 (hS : S ≤ T) (hT : T.Full) {ψ ξ φ₀ : F.G → ℤ_[p]} (tw : IsTowers T ψ ξ) (hl : Lines T ψ φ₀) {𝓝 : Set (Ideal S.Λ)}
    {g : F.G} (hg : F.ε g = 1 ∧ ψ g = 0 ∧ ξ g = 0 ∧ bar φ₀ g ≠ 0 ∧ ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl g) - 1 ∉ 𝔭)
    {𝓛 : Set (Ideal S.Λ)} (hf : 𝓛.Finite) (sub : 𝓛 ⊆ 𝓝) (hlk : ∀ 𝔭 ∈ 𝓛, T.IsLink (𝔭.comap (down hS))) :
    ∃ U : F.Lev, ∃ le : T ≤ U, (∀ w ∈ U, w ∉ T → GoodSplit S ψ ξ φ₀ 𝓝 w) ∧ IsTowers U ψ ξ ∧
      ∀ 𝔭 ∈ 𝓛, SmoothOn U (𝔭.comap (down (hS.trans le))) {η | ∃ (S₀ : F.Lev) (h : _) (q q' : _), S₀ ≤ U ∧ IsTowers S₀ ψ ξ ∧
        (∀ w ∈ U, w ∉ S₀ → Van ψ w) ∧ q.w ∈ U ∧ q'.w ∈ U ∧ IsPair S₀ h q q' η} := by
  classical
  have : Finite 𝓛 := hf
  have : Fintype 𝓛 := Fintype.ofFinite _
  choose sf hsf hsm using fun l : 𝓛 => smooth_spec hT (hlk l.1 l.2)
  obtain ⟨U, le, hnew, hcov⟩ := exists_pairs S T hS tw.hom tw.hom' hl.hom₀ 𝓝 hg (Finset.univ.biUnion sf) fun h hh => by
    obtain ⟨l, -, hh⟩ := Finset.mem_biUnion.1 hh
    exact hsf l h hh
  refine ⟨U, le, hnew, towers_up le tw hl hnew, fun 𝔭 h𝔭 => ?_⟩
  have hs : Spares T U (𝔭.comap (down hS)) := fun w hw hn c => (hnew w hw hn).free 𝔭 (sub h𝔭) ((collides_down hS).1 c)
  have := hsm ⟨𝔭, h𝔭⟩ U le hs _ fun x hx => by
    obtain ⟨q, q', η, pr, h1, h2⟩ := hcov x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    exact ⟨q, q', η, pr, h1, h2, (show η ∈ {η | ∃ (S₀ : F.Lev) (h : _) (q q' : _), S₀ ≤ U ∧ IsTowers S₀ ψ ξ ∧
        (∀ w ∈ U, w ∉ S₀ → Van ψ w) ∧ q.w ∈ U ∧ q'.w ∈ U ∧ IsPair S₀ h q q' η} from
      ⟨T, x, q, q', le, tw, fun w hw hn => (hnew w hw hn).van, h1, h2, pr⟩)⟩
  rwa [Ideal.comap_comap, down_down] at this

end ArtinAllFieldsProofs.TowerMarkedPrimes
