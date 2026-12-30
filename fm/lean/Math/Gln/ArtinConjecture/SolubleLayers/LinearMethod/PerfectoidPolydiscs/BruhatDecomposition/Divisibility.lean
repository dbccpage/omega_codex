import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Sections
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}
variable (𝔅 : FarguesFontaineRing Λ)

theorem exists_coprime {M₀ : ℝ} (h : 0 < M₀) : ∃ M, ∀ (Ω : Geo p) (y : Fin F.a → 𝔅.B Ω), ∀ b ∈ 𝔅.W Ω, ‖b‖ ≤ M₀ →
    (∀ j, y j ∈ 𝔅.W Ω ∧ M₀⁻¹ ≤ ‖y j‖ ∧ ‖y j‖ ≤ M₀ ∧ ∀ k : K, M₀⁻¹ ≤ ‖b - k • y j‖) → Coprime 𝔅 M b (∏ j, y j) := by
  obtain ⟨M, -, H⟩ := HoledPerfectoidDisc.bezout 𝔅 h F.a
  refine ⟨max M M₀, fun Ω y b hb le hy => ⟨hb, le_max_of_le_right le, fun x hx => ?_, fun j x r hr e => ?_⟩⟩
  · obtain ⟨v, m, bd, e⟩ := H Ω y b hb le hy x hx
    exact ⟨v, m, bd.trans (by grw [← le_max_left]), e⟩
  have ne {x : 𝔅.B Ω} (k : M₀⁻¹ ≤ ‖x‖) : x ≠ 0 := norm_pos_iff.1 ((inv_pos.2 h).trans_le k)
  have b0 : b ≠ 0 := by simpa using ne ((hy 0).2.2.2 0)
  obtain ⟨θ, z, d, D⟩ := HoledPerfectoidDisc.prime hb b0
  have := congrArg θ e
  simp only [map_mul, z, zero_mul, zero_eq_mul, map_prod, Finset.prod_eq_zero_iff] at this
  obtain ⟨r, m, rfl⟩ := D j r hr (this.resolve_left fun ⟨j, _, e⟩ => by
    obtain ⟨k, e⟩ := d _ (hy j).1 e
    exact ne ((hy j).2.2.2 k⁻¹) (by rw [e, inv_smul_smul₀ (left_ne_zero_of_smul (e ▸ ne (hy j).2.1)), sub_self]))
  exact ⟨r, m, mul_left_cancel₀ b0 (e.trans (mul_left_comm ..))⟩

theorem closedCond_dvd {Z : Set (Pt p R)} (hZ : IsSpace Z) {b b' : Hol Λ.B1.D →ₐ[ℂ_[p]] R} {c v v' : Hol (EntryDisc F) →ₐ[ℂ_[p]] R}
    (hb : Set.MapsTo (Pt.comap b) Z (spec _)) (hb' : Set.MapsTo (Pt.comap b') Z (spec _)) (hc : Set.MapsTo (Pt.comap c) Z (spec _))
    (hv : Set.MapsTo (Pt.comap v) Z (spec _)) (hv' : Set.MapsTo (Pt.comap v') Z (spec _))
    (ne : ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → 𝔅.ent (φ.comp c) ≠ 0) : ClosedCond Z fun Ω φ => ∃ r ∈ 𝔅.W Ω,
      𝔅.one (φ.comp b) * 𝔅.ent (φ.comp v) - 𝔅.one (φ.comp b') * 𝔅.ent (φ.comp v') = 𝔅.ent (φ.comp c) * r :=
  HoledPerfectoidDisc.closed_dvd hZ (.sub (.mul (.one b hb) (.ent v hv)) (.mul (.one b' hb') (.ent v' hv'))) (.ent c hc) (j := F.a) fun Ω φ m => ⟨ne Ω φ m, by
    rw [pow_succ' _ F.a]
    apply Submodule.sub_mem <;> refine Submodule.mul_mem_mul ((𝔅.isSec_one Ω).bij.1 ?_) ((𝔅.isSec_ent Ω).bij.1 ?_)
    exacts [hb m, hv m, hb' m, hv' m]⟩
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
