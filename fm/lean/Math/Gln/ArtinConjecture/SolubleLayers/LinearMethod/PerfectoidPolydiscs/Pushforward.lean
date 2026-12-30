import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.RadialClass
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
variable {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ}
variable [NeZero N] {U : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {T : Set (Pt p (Hol (MatrixDisc F N)))} {β : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ (LegIndex F N)))}

variable (Λ) in
theorem exists_legSheet (hε : ∀ k, IsLocallyConstant (ε k)) (hϑ : IsLocallyConstant ϑ) (σ u o) :
    ∀ᶠ t in 𝓝[>] 0, ∃ U V, IsEigenclassSheet U V ε ϑ (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) :=
  (SheetPushforward.isLegSheet Λ hε hϑ σ u o).mono fun _ h => ⟨_, _, h⟩

section
variable {𝔅} {e e' : AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N))} {h h' : AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))} (hU : IsEigenclassSheet U V ε ϑ β)
include hU
theorem IsEigenclassSheet.exists_push (he : 𝔅.IsEigen V ε e) : ∃ h, 𝔅.IsPush U .univ ϑ β e h := SheetPushforward.exists_push hU he
theorem IsEigenclassSheet.restrict (H : 𝔅.IsPush U .univ ϑ β e h) : 𝔅.IsPush U (Tri F N) ϑ β e h :=
  have k : ClosedIn (InvertibleLocus F N ∩ Tri F N) (InvertibleLocus F N ∩ .univ) := ⟨_, isClosed_tri, by simp⟩
  let ⟨g, a, b, n, H⟩ := H
  ⟨g, a.restrict k, b.restrict k, fun x m => n x ⟨⟨m.1.1, trivial⟩, m.2⟩,
    fun c => (H c).restrict ⟨_, isClosed_tri.preimage (Pt.continuous_comap (prY Λ N)), by simp [above]⟩⟩
theorem IsEigenclassSheet.add (H : 𝔅.IsPush U T ϑ β e h) (H' : 𝔅.IsPush U T ϑ β e' h') : 𝔅.IsPush U T ϑ β (e + e') (h + h') :=
  let ⟨g, a, b, n, H⟩ := H; let ⟨g', a', b', n', H'⟩ := H'
  ⟨_, a.add a', by rw [add_sub_add_comm]; exact b.add b', fun x m => add_mem (n x m) (n' x m),
    fun c => by rw [mul_add, map_add, smul_add, add_sub_add_comm]; exact (H c).add (H' c)⟩
theorem IsEigenclassSheet.smul (H : 𝔅.IsPush U T ϑ β e h) (c : ℂ_[p]) : 𝔅.IsPush U T ϑ β (c • e) (c • h) :=
  let ⟨g, a, b, n, H⟩ := H
  ⟨_, a.smul c, by rw [← smul_sub]; exact b.smul c, fun x m => AlexanderSpanierDeRhamCochain.null_smul (n x m) c,
    fun d => by rw [mul_smul_comm, map_smul, smul_comm _ c, ← smul_sub]; exact (H d).smul c⟩
theorem IsEigenclassSheet.push_iff (hT : IsClosed T) (he : deRhamComplex.Exact (above (prY Λ N) (𝔅.X .univ V) T) (dimSubLegCount F N) e) :
    𝔅.IsPush U T ϑ β e h ↔ deRhamComplex.Exact (InvertibleLocus F N ∩ T) (dimY F N) h := by
  refine ⟨fun ⟨g, a, b, n, H⟩ => ?_, fun k => ⟨0, .zero, k.sub .zero, fun _ _ => zero_mem _, fun c => ?_⟩⟩
  · have o := SheetPushforward.openIn_inter (SheetPushforward.openIn_image 𝔅 hU .univ) T
    have n' : deRhamComplex.NullOn ((InvertibleLocus F N ∩ T) \ (Pt.comap (prY Λ N) '' 𝔅.X .univ U ∩ T)) g := fun x m => n x ⟨m.1, fun k => m.2 ⟨k, m.1.2⟩⟩
    rw [← sub_add_cancel h g]
    exact b.add (isSoft_deRham.exact_extend o (SheetPushforward.exact_image hU .univ hT he (SheetPushforward.closed_open isSoft_deRham o a n') H) n')
  · rw [map_zero, smul_zero, sub_zero, ← Set.univ_inter (ϑ ⁻¹' {c})]
    exact SheetPushforward.exact_inter hU (SheetPushforward.beta_mul_exact hU he) (hU.smooth.isClosed_fiber c)
theorem IsEigenclassSheet.act (H : 𝔅.IsPush U T ϑ β e h) (γ γ' : GL (Fin N) K) (hT : ∀ x ∈ spec _, x.comap (twoSidedMulPullback F γ γ') ∈ T ↔ x ∈ T) :
    𝔅.IsPush U T ϑ β (AlexanderSpanierDeRhamCochain.map (actMatrixFactor Λ γ γ') e) ((ϑ (γ.det * γ'.det) : ℂ_[p]) • AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F γ γ') h) := by
  obtain ⟨g, a, b, n, H⟩ := H
  have inv (x : Pt p _) : (x.comap (twoSidedMulPullback F γ γ')).comap (twoSidedMulPullback F γ⁻¹ γ'⁻¹) = x := by
    rw [Pt.comap_comap, actY_comp, inv_mul_cancel, mul_inv_cancel, actY_one]; rfl
  have pr : IsProper (twoSidedMulPullback F γ γ') (InvertibleLocus F N ∩ T) (InvertibleLocus F N ∩ T) := .of_bijective (actY_bijective ..) fun x =>
    (and_congr_left' ⟨fun m => inv x ▸ mapsTo_invertibleLocus γ⁻¹ γ'⁻¹ m, fun m : x ∈ InvertibleLocus F N => mapsTo_invertibleLocus γ γ' m⟩).trans (and_congr_right fun m => hT x m.1)
  refine ⟨_, (a.map pr).smul (ϑ (γ.det * γ'.det)), by rw [← smul_sub, ← map_sub]; exact (b.map pr).smul _,
    fun x m => AlexanderSpanierDeRhamCochain.null_smul (AlexanderSpanierDeRhamCochain.null_map (n _ ⟨pr.maps m.1, fun ⟨z, k, e⟩ => m.2 ⟨_, (𝔅.comap_actMatrixFactor_mem_iff γ⁻¹ γ'⁻¹).2 k, ?_⟩⟩)) _, fun c => ?_⟩
  · rw [Pt.comap_comap, actMatrixFactor_comp_prY, ← Pt.comap_comap, e, inv]
  have := (H (c * ϑ (γ.det * γ'.det))).map (Z' := above (prY Λ N) (𝔅.X (ϑ ⁻¹' {c}) U) T) (.of_bijective (actMatrixFactor_bijective γ γ') fun z => by
    have (d : Kˣ) : (d * ·) ⁻¹' (ϑ ⁻¹' {c * ϑ d}) = ϑ ⁻¹' {c} := by ext; simp [mul_comm c]
    rw [above, Set.mem_inter_iff, 𝔅.comap_actMatrixFactor_mem_iff, this, Set.mem_preimage, Pt.comap_comap, actMatrixFactor_comp_prY]
    exact and_congr_right fun m => hT _ (mapsTo_comap_prY m.1.1))
  rwa [map_sub, map_mul (AlexanderSpanierDeRhamCochain.map _), map_smul, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map, actMatrixFactor_comp_prP, actMatrixFactor_comp_prY, ← AlexanderSpanierDeRhamCochain.map_map, Units.val_mul, mul_smul, ← map_smul (AlexanderSpanierDeRhamCochain.map (prY Λ N))] at this
end
end ArtinSoluble.L.BerkovichSpaces
