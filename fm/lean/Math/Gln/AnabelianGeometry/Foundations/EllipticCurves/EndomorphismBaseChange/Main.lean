import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.EndomorphismBaseChange.Transfer
noncomputable section
open Classical
namespace PadicSections.G.LtL_T1_G
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T1_A PadicSections.G.LtL_T1_B PadicSections.G.LtL_T1_C PadicSections.G.LtL_T1_D
  PadicSections.G.LtL_T1_E PadicSections.G.LtL_T1_F
open WeierstrassCurve.Affine

theorem supersingular_algebraMap {l : ℕ} {ε : ℤˣ} {κ K : Type} [Field κ] [Field K] [Algebra κ K] {a : κ} (hS : IsSupersingularParameter l ε a) :
    IsSupersingularParameter l ε (algebraMap κ K a) := by
  refine ⟨admissible_parameter_algebraMap hS.1, by rw [← map_pow, hS.2.1], fun L' _ _ P x y h => ?_⟩
  letI : Algebra κ L' := ((algebraMap K L').comp (algebraMap κ K)).toAlgebra
  exact hS.2.2 L' P x y h

theorem re_nsmul (hT0 : T0) {K : Type} [Field K] [IsAlgClosed K] {a : K} (ha : IsLegendreParameter a) {δ : AddMonoid.End (Pt a)}
    (hδ : IsRationalEndomorphism a ((⊤ : Subfield K) : Set K) δ) (n : ℕ) : IsRationalEndomorphism a ((⊤ : Subfield K) : Set K) (n • δ) := by
  have hT := (hT0 K a ⊤ ha (Subfield.mem_top a)).2
  induction n with
  | zero => left; simp
  | succ n ih =>
    have h1 := (hT 0 δ (Or.inl rfl) hδ).1
    have h2 := (hT (n • δ) (0 - δ) ih h1).1
    have e : (n + 1) • δ = n • δ - (0 - δ) := by rw [succ_nsmul]; abel
    rw [e]; exact h2

theorem _root_.PadicSections.G.LocalCurveModels.T1_of (hTR : SupersingularPointTraceStatement) (hKE : GenericPointStatement₄) (hIz : PointMapFibreStatement) (hX1 : X1) (hT0 : T0) (hE2 : E2) (hE3 : E3) :
    T1 := by
  intro l κ F K L _ _ _ _ _ _ _ _ hXt a ε hS u hu
  have hX1' := hX1 l κ F K L hXt
  obtain ⟨hl, hch, hκ, -, hK, hF, hL, -, hc⟩ := hXt
  haveI := hκ
  haveI := hK
  have ha : IsLegendreParameter a := hS.1
  have ha' : IsLegendreParameter (algebraMap κ K a) := admissible_parameter_algebraMap ha
  refine ⟨fun v hv hNv => ?_, fun δ hδ => part2 hKE hIz hE2 hE3 hL hc ha' u hu δ hδ⟩
  obtain ⟨φ, -, hφ⟩ := hX1'.1
  have hup : ∀ W : HPlace κ F, ∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1 := fun W => (hφ W).1
  have hunif : ∀ (W : HPlace κ F) (W' : HPlace K L), W'.1.comap (algebraMap F L) = W.1 → ∀ t, IsUnif W t →
      IsUnif W' (algebraMap F L t) := fun W W' h => ((hφ W).2 W' h).1
  obtain ⟨uF, huF⟩ := desc (algebraMap F L) (hc a) hu
  obtain ⟨vF, hvF⟩ := desc (algebraMap F L) (hc a) hv
  subst huF hvF
  have hNcF : IsNonconstantPoint a vF := by
    rintro ⟨P, hP⟩
    apply hNv
    exact ⟨(ct a P : PtL a K), by rw [← im_ct_eq_ct_ct hc P, hP]⟩
  have hchK : CharP K l := charP_of_injective_algebraMap (algebraMap κ K).injective l
  obtain ⟨r1, hr1⟩ := G_re hKE hIz hE2 hE3 hTR hl hch hF hS uF vF hNcF
  obtain ⟨r2, hr2⟩ := G_re hKE hIz hE2 hE3 hTR hl hchK hL (supersingular_algebraMap hS) _ _ hNv
  refine ⟨r1 + r2, transfer hKE hT0 ha ha' _ (l ^ (r1 + r2) • (pu a uF).comp (pl a vF)) ?_ ?_ ?_⟩
  · rw [pow_add, mul_smul]; exact re_nsmul hT0 ha' hr2 _
  · rw [Nat.add_comm r1 r2, pow_add, mul_smul]; exact re_nsmul hT0 ha hr1 _
  · intro P
    show l ^ (r1 + r2) • pu _ _ (pl _ _ (ct a P : PtL a K)) = ct a (l ^ (r1 + r2) • pu a uF (pl a vF P))
    rw [compare hE2 hE3 hc hF hL ha ha' hup hunif uF vF hNcF hNv P]
    exact (map_nsmul (bcH (algebraMap κ K) (b1 := a) rfl) _ _).symm

end PadicSections.G.LtL_T1_G
