import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.LegProduct
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Sections
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc 
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}
variable {q q' : Pt p (Hol (LegDisc Λ (Fin F.a)))} {Ω : Geo p} {φ : Hol (EntryDisc F) →ₐ[ℂ_[p]] Ω}

theorem comp_mulMap {ψ : Hol (LegDisc Λ (Fin F.a)) →ₐ[ℂ_[p]] Ω} (hφ : .of φ ∈ spec _) (hψ : .of ψ ∈ spec _) :
    ψ.comp (mulMap Λ) = φ ↔ ∏ i, 𝔅.legs ψ i = 𝔅.ent φ := by
  rw [← (𝔅.isSec_ent Ω).bij.injOn.eq_iff (x := ψ.comp (mulMap Λ)) (mu_spec hψ) hφ, mulMap, 𝔅.ent_prod ψ hψ]; rfl

theorem exists_over (hφ : .of φ ∈ spec _) : ∃ ψ : Hol (LegDisc Λ (Fin F.a)) →ₐ[ℂ_[p]] Ω, .of ψ ∈ spec _ ∧ ψ.comp (mulMap Λ) = φ ∧
    ∀ i, ‖𝔅.legs ψ i‖ ≤ max ‖𝔅.ent φ‖ p := by
  obtain ⟨y, hy, e⟩ := 𝔅.exists_factor (J := Fin F.a) (c := 𝔅.ent φ) (by rw [Fintype.card_fin]; exact (𝔅.isSec_ent Ω).bij.1 hφ)
  obtain ⟨ψ, hψ, rfl⟩ := 𝔅.exists_legs y fun j => (hy j).1
  exact ⟨ψ, hψ, (comp_mulMap 𝔅 hφ hψ).2 e, fun j => (hy j).2⟩

include 𝔅
theorem mu_fibre (h : q ∈ spec _) (n : ∀ i, ∃ τ, leg i q (lE Λ τ) ≠ 0) (h' : q' ∈ spec _) (e : mu q' = mu q) :
    ∃ u w, ∏ i, u i = 1 ∧ q'.comap (monomialPullback Λ u w) = q := by
  obtain ⟨Ω, ψ, ψ', rfl, rfl, E⟩ : ∃ (Ω : Geo p) (ψ ψ' : Hol (LegDisc Λ (Fin F.a)) →ₐ[ℂ_[p]] Ω), .of ψ = q ∧ .of ψ' = q' ∧ ψ'.comp (mulMap Λ) = ψ.comp (mulMap Λ) := by
    obtain ⟨Ω, ψ, rfl⟩ := q.exists_geo
    obtain ⟨Ω', i, ψ', hi, a, b⟩ := Pt.exists_lift (ψ.comp (mulMap Λ)) q' e
    exact ⟨Ω', i.comp ψ, ψ', Pt.ext fun _ => hi _, a, b⟩
  replace E : ∏ i, 𝔅.legs ψ' i = ∏ i, 𝔅.legs ψ i := ((comp_mulMap 𝔅 (φ := ψ.comp _) (mu_spec h) h').1 E).trans (𝔅.ent_prod ψ h)
  have z : ∏ i, 𝔅.legs ψ' i ≠ 0 := E ▸ Finset.prod_ne_zero_iff.2 fun i _ z => (n i).elim fun τ k => k (by simp [leg, ← 𝔅.l_legs h, z])
  obtain ⟨u, w, k⟩ := 𝔅.legs_unique (𝔅.legs_mem h') (𝔅.legs_mem h) (fun j => Finset.prod_ne_zero_iff.1 z j (by simp)) E.symm.dvd
  refine ⟨u, w, Units.ext (smul_left_injective K z ?_), congrArg Pt.of
    (𝔅.legs_inj (PerfectoidCovers.comp_mem (mapsTo_comap_actP u w) h') h (funext fun j => by rw [𝔅.legs_comp_actP h', k]))⟩
  simp only [k, Finset.prod_smul, Equiv.prod_comp] at E
  simpa using E.symm

theorem exists_over_eq (h : q ∈ spec _) (n : ∀ i, ∃ τ, leg i q (lE Λ τ) ≠ 0) (e : mu q = .of φ) :
    ∃ ψ : Hol (LegDisc Λ (Fin F.a)) →ₐ[ℂ_[p]] Ω, .of ψ = q ∧ ∏ i, 𝔅.legs ψ i = 𝔅.ent φ := by
  have hφ : .of φ ∈ spec _ := e ▸ mu_spec h
  obtain ⟨ψ, hψ, rfl, -⟩ := exists_over 𝔅 hφ
  obtain ⟨u, w, hu, rfl⟩ := mu_fibre 𝔅 h n hψ e.symm
  exact ⟨ψ.comp (monomialPullback Λ u w), rfl, (comp_mulMap 𝔅 (ψ := ψ.comp (monomialPullback Λ u w)) hφ h).1 (by rw [AlgHom.comp_assoc, actP_comp_mulMap hu])⟩

theorem mu_open (h : q ∈ spec _) (n : ∀ i, ∃ τ, leg i q (lE Λ τ) ≠ 0) {O} (hO : ∀ᶠ q' in 𝓝 q, q' ∈ spec _ → q' ∈ O) :
    ∀ᶠ x in 𝓝 (mu q), x ∈ spec _ → x ∈ mu (Λ := Λ) '' O := by
  have P : 𝔅.IsPoly (spec (EntryDisc F)) fun _ φ => 𝔅.ent φ := 𝔅.isPoly_ent (x := .id _ _) fun _ h => h
  obtain ⟨M, hM⟩ := exists_gt (𝔅.nrm (fun _ φ => 𝔅.ent φ) (mu q))
  obtain ⟨ρ₀, h1, bdd⟩ := 𝔅.bdd_one (max M p)
  obtain ⟨ρ, hρ, le⟩ := PerfectoidCovers.exists_rad (Ioo_mem_nhdsLT h1)
  have c := (((isCompact_ball (LegDisc Λ (Fin F.a)) hρ.2).diff (isOpen_interior (s := {y | y ∈ spec _ → mu y ∈ mu '' O}))).image continuous_mu).isClosed
  filter_upwards [eventually_nhdsWithin_iff.1 ((P.continuousOn _ (mu_spec h)).eventually_le_const hM), c.compl_mem_nhds (x := mu q) (by
    rintro ⟨q', ⟨b, k⟩, e⟩
    obtain ⟨u, w, hu, rfl⟩ := mu_fibre 𝔅 h n ((mem_ball_iff _ hρ).1 b).1 e
    exact k (mem_interior_iff_mem_nhds.2 ((((Pt.continuous_comap _).tendsto q').eventually hO).mono fun y hy m => ⟨_, hy (mapsTo_comap_actP _ _ m), mu_act hu w⟩)))] with x a b hx
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  obtain ⟨ψ, hψ, rfl, l⟩ := exists_over 𝔅 hx
  by_contra k
  refine b ⟨.of ψ, ⟨(mem_ball_iff _ hρ).2 ⟨hψ, fun i => ?_⟩, fun m => k (interior_subset m hψ)⟩, rfl⟩
  simpa using (PerfectoidCovers.coord_le (bdd _ (PerfectoidCovers.comp_mem (mapsTo_legAt i) hψ) ((l i).trans (max_le_max ((P.nrm_of hx).ge.trans (a hx)) le_rfl))) 0).trans le.1.le
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
