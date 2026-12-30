import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.JetDeterminant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T U : F.Lev}

theorem ker_ge_ramKer {P : Type} [Group P] {f : F.G →* P} (ho : IsOpen (f.ker : Set F.G)) (hk : ∀ g ∈ inertiaOff F.G T.set, f g = 1)
    {g : F.G} (h : (g : 𝔾 p) ∈ ramKer F.G T.set) : f g = 1 := by
  have cl : IsClosed ((f.ker.map F.G.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]
    exact F.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (OpenSubgroup.isClosed ⟨f.ker, ho⟩)
  have le : ramKer F.G T.set ≤ f.ker.map F.G.subtype := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) cl
    rintro _ ⟨w, hw, a, ha, x, ⟨hx, hxK⟩, rfl⟩
    refine ⟨⟨a, ha⟩ * ⟨x, hxK⟩ * ⟨a, ha⟩⁻¹, ?_, rfl⟩
    have : f ⟨x, hxK⟩ = 1 := hk ⟨x, hxK⟩ ⟨w, hw, hx⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, this, mul_one, map_inv, mul_inv_cancel]
  obtain ⟨y, hy, e⟩ := le h
  rw [← Subtype.ext e]; exact hy

theorem twin_up {ψ ξ φ₀ : F.G → ℤ_[p]} {𝓝 : Set (Ideal S.Λ)} (le : T ≤ U) (tw : IsTwin T ψ ξ) (hl : Lines T ψ φ₀)
    (hnew : ∀ w ∈ U, w ∉ T → GoodSplit S ψ ξ φ₀ 𝓝 w) : IsTwin U ψ ξ ∧ Lines U ψ φ₀ := by
  refine ⟨⟨homs_mono _ le tw.hom, homs_mono _ le tw.hom', fun w hw v => ?_, fun w hw => ?_, fun w hw nv a b => ?_, tw.witness, ?_⟩, hl.mono le fun w hw hn _ => ⟨(hnew w hw hn).van, (hnew w hw hn).move⟩⟩
  · by_cases h : w ∈ T
    exacts [tw.split w h v, (hnew w hw h).van']
  · by_cases h : w ∈ T
    exacts [tw.shallow w h, .inr (.inr (hnew w hw h).deep)]
  · by_cases h : w ∈ T
    exacts [tw.onto w h nv a b, absurd (hnew w hw h).van nv]
  · obtain ⟨w, hw, x, y⟩ := tw.v₀
    exact ⟨w, le hw, x, y⟩

theorem towers_up {ψ ξ φ₀ : F.G → ℤ_[p]} {𝓝 : Set (Ideal S.Λ)} (le : T ≤ U) (tw : IsTowers T ψ ξ) (hl : Lines T ψ φ₀)
    (hnew : ∀ w ∈ U, w ∉ T → GoodSplit S ψ ξ φ₀ 𝓝 w) : IsTowers U ψ ξ := by
  obtain ⟨t, l⟩ := twin_up le tw.toIsTwin hl hnew
  refine ⟨t, ⟨φ₀, l⟩, fun P _ f hP ho hk hsp => tw.generate P f hP ho (fun g hg => ?_) fun w hw => hsp w (le hw)⟩
  obtain ⟨w, hw, hg⟩ := hg
  by_cases h : w ∈ U
  · exact hsp w h (hnew w h hw).deep (hnew w h hw).van g (w.I_le_D hg)
  · exact hk g ⟨w, h, hg⟩

theorem phase4 (hS : S ≤ T) {ψ ξ φ₀ : F.G → ℤ_[p]} (tw : IsTwin T ψ ξ) (hl : Lines T ψ φ₀) {𝓝 : Set (Ideal S.Λ)} (hf : 𝓝.Finite)
    (h𝓝 : ∀ 𝔭 ∈ 𝓝, IsPlain S 𝔭) {g : F.G}
    (hg : F.ε g = 1 ∧ ψ g = 0 ∧ ξ g = 0 ∧ bar φ₀ g ≠ 0 ∧ ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl g) - 1 ∉ 𝔭) :
    ∃ U : F.Lev, T ≤ U ∧ (∀ w ∈ U, w ∉ T → GoodSplit S ψ ξ φ₀ 𝓝 w) ∧ IsTowers U ψ ξ ∧ Lines U ψ φ₀ := by
  classical
  obtain ⟨he, h1, h2, h3, h4⟩ := hg
  obtain ⟨s, hs, gen⟩ := exists_gen T tw.hom tw.hom'
  choose k hk using fun x : F.G => exists_good (S := S) (bar_add hl.hom₀) hf (fun 𝔭 h => ⟨(h𝓝 𝔭 h).prime, (h𝓝 𝔭 h).p_mem⟩) h3 h4 x
  have hgk : ∀ j : ℕ, F.ε (g ^ j) = 1 ∧ ψ (g ^ j) = 0 ∧ ξ (g ^ j) = 0 := fun j => by
    refine ⟨by rw [map_pow, he, one_pow], ?_, ?_⟩
    · rw [hom_pow tw.hom.1, h1]; simp
    · rw [hom_pow tw.hom'.1, h2]; simp
  let s' : Finset F.G := s.image (fun x => x * g ^ k x) ∪ s.image (fun x => g ^ k x)
  obtain ⟨U, le, hnew, hcov⟩ := exists_splits S T hS tw.hom tw.hom' hl.hom₀ 𝓝 s' fun y hy => by
    rcases Finset.mem_union.1 hy with hy | hy <;> obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    · obtain ⟨⟨u, v⟩, -, -⟩ := hk x
      obtain ⟨a, b, c⟩ := hgk (k x)
      obtain ⟨a', b', c'⟩ := hs x hx
      exact ⟨by rw [map_mul, a, a', one_mul], by rw [tw.hom.1, b, b', add_zero], by rw [tw.hom'.1, c, c', add_zero], u, v⟩
    · obtain ⟨-, u, v⟩ := hk x
      obtain ⟨a, b, c⟩ := hgk (k x)
      exact ⟨a, b, c, u, v⟩
  obtain ⟨t, l⟩ := twin_up le tw hl hnew
  refine ⟨U, le, hnew, ⟨t, ⟨φ₀, l⟩, fun P _ f hP ho hkil hsp => ?_⟩, l⟩
  have hkT : ∀ y ∈ inertiaOff F.G T.set, f y = 1 := by
    rintro y ⟨w, hw, hy⟩
    by_cases h : w ∈ U
    · exact hsp w h (hnew w h hw).deep (hnew w h hw).van y (w.I_le_D hy)
    · exact hkil y ⟨w, h, hy⟩
  have kill : ∀ y ∈ s', f y = 1 := fun y hy => by
    obtain ⟨q, hq, hqU, r⟩ := hcov y hy
    have e := hsp q.w hqU (hnew q.w hqU hq.notMem).deep (hnew q.w hqU hq.notMem).van (deepPrimeFrobenius hq.deep) (deepPrimeFrobenius_mem_decomposition hq.deep)
    have := ker_ge_ramKer ho hkT (g := y⁻¹ * deepPrimeFrobenius hq.deep) (by simpa [deepPrimeFrobenius] using r)
    rw [map_mul, map_inv, e, mul_one, inv_eq_one] at this
    exact this
  refine gen P f hP ho hkT fun x hx => ?_
  have a := kill (x * g ^ k x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have b := kill (g ^ k x) (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => g ^ k x) hx))
  rwa [map_mul, b, mul_one] at a

end ArtinAllFieldsProofs.TowerMarkedPrimes
