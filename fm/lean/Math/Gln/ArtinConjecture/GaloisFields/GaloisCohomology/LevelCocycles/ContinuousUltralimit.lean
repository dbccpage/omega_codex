import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuityTransfer
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation

set_option autoImplicit false
open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.ContinuousUltralimit

theorem cont_of_loc {p : ℕ} [Fact p.Prime] {F : Fld} {E : Cf p} (z : G → Matrix (Fin p) (Fin p) E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal F, ∀ u ∈ Gal F ⊓ Gal N, ∀ i j,
      ‖((z (g * u) i j : E) : Ql p) - ((z g i j : E) : Ql p)‖ < ε) :
    ContinuousOn (fun g => (z g).map fun x : E => (x : Ql p)) (Gal F) := by
  change ContinuousOn (fun g : G => fun i j => ((z g i j : E) : Ql p)) (Gal F : Set G)
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j c hc
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN, hloc⟩ := h ε hε
  have hO : IsOpen (Gal N : Set G) := IntermediateField.fixingSubgroup_isOpen N
  have hopen : IsOpen ((fun x => c⁻¹ * x) ⁻¹' (Gal N : Set G)) :=
    hO.preimage (continuous_const.mul continuous_id)
  have hcmem : c ∈ (fun x => c⁻¹ * x) ⁻¹' (Gal N : Set G) := by
    simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
    exact one_mem _
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hcmem), self_mem_nhdsWithin] with x hx hxF
  have hu : c⁻¹ * x ∈ Gal F ⊓ Gal N := Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hc) hxF, hx⟩
  have := hloc c hc _ hu i j
  rw [mul_inv_cancel_left] at this
  simpa [Matrix.map_apply, dist_eq_norm] using this

theorem pin {p : ℕ} [Fact p.Prime] {F : Fld} (hF : FiniteDimensional ℚ F) (hFin : ArtinGaloisProofs.RigidityModEta.FiniteContinuousCocycles) {E : Cf p}
    (z : G → Matrix (Fin p) (Fin p) E) (ε : ℝ) (Xf : Type) [AddCommGroup Xf] [Finite Xf] (a : G → Xf → Xf)
    (π : Matrix (Fin p) (Fin p) E → Xf) (ha : C1S F (fun P => (p : Zb) ∈ P) a)
    (hπ : ∀ c ∈ Gal F, ∀ c' ∈ Gal F, π (z c) = π (z c') → ∀ i j,
      ‖((z c i j : E) : Ql p) - ((z c' i j : E) : Ql p)‖ < ε)
    (w : ℕ → G → Xf)
    (hw : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), Z1 (Gal F) a (w n) ∧
      C1S F (fun P => (p : Zb) ∈ P) (w n) ∧ ∀ g ∉ Gal F, w n g = 0)
    (hwz : ∀ c ∈ Gal F, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), w n c = π (z c)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal F, ∀ u ∈ Gal F ⊓ Gal N, ∀ i j,
      ‖((z (g * u) i j : E) : Ql p) - ((z g i j : E) : Ql p)‖ < ε := by
  have hΦ := hFin p F Xf a hF ha
  obtain ⟨φ, hφΦ, hφ⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := Filter.hyperfilter ℕ)
    (s := fun φ => {n | w n = φ}) hΦ).1
    (Filter.mem_of_superset hw fun n hn => Set.mem_biUnion hn rfl)
  have hzφ : ∀ c ∈ Gal F, π (z c) = φ c := by
    intro c hc
    obtain ⟨n, h1, h2⟩ := ((hwz c hc).and (Ultrafilter.mem_coe.2 hφ)).exists
    rw [← h1, show w n = φ from h2]
  obtain ⟨N, hLev, hFac⟩ := hφΦ.2.1
  refine ⟨N, hLev.1, fun g hg u hu i j => hπ _ (mul_mem hg (Subgroup.mem_inf.1 hu).1) g hg ?_ i j⟩
  rw [hzφ _ (mul_mem hg (Subgroup.mem_inf.1 hu).1), hzφ g hg]
  exact hFac g hg u hu

end ArtinGaloisProofs.ContinuousUltralimit

open ArtinGaloisProofs.EtaPartContinuity ArtinGaloisProofs.ContinuousUltralimit in
theorem ArtinGaloisProofs.EtaPartContinuity.levelJ_holds : ArtinGaloisProofs.EtaPartContinuity.LevelJ := by
  unfold ArtinGaloisProofs.EtaPartContinuity.LevelJ ArtinGaloisProofs.EtaPartContinuity.EtaPartContinuous
  intro hL hFin C hPr p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hCd hEmb
  obtain ⟨E₀, hfd, h⟩ := hL C hPr p d1 d2 d3 d4 d5 d6 d7 d8 d9 hCd hEmb
  refine ⟨E₀, hfd, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQ hOk hFull A _ _ _ hJ d hd ρ ρ' hT hT' η hη0 hηm hηk X hM z hz
  apply cont_of_loc
  intro ε hε
  obtain ⟨Xf, _, _, a, π, ha, hπ, w, hw, hwz⟩ :=
    h d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQ hOk hFull A hJ d hd ρ ρ' hT hT' η hη0 hηm hηk X hM z hz ε hε
  exact pin (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2 hFin z ε Xf a π ha hπ w hw hwz
