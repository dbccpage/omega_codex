import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChangeOfModel.ParameterEquality
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.InertiaInvariants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def PointTransport₂ {K : Type} [Field K] {c c' : K} (h : c = c') : Pt c ≃+ Pt c' := by subst h; exact AddEquiv.refl _

theorem tc_pointTransport {K : Type} [Field K] {c c' : K} (h : c = c') (p : Pt c) : tc (PointTransport₂ h p) = tc p := by
  subst h; rfl

theorem pointTransport_mem_Eb_iff {S : Type} [NormedField S] {c c' : S} (h : c = c') (δ : ℝ) (p : Pt c) :
    PointTransport₂ h p ∈ NearOriginSubgroup c' δ ↔ p ∈ NearOriginSubgroup c δ := by
  subst h; rfl

def AdicSystemMap {l : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B] (ψ : A →+ B) : CompatibleDivisionSequences l A →+ CompatibleDivisionSequences l B where
  toFun z := ⟨fun n => ψ (z.1 n), by
    have hz := z.2
    simp only [CompatibleDivisionSequences, AddMonoidHom.mem_ker] at hz ⊢
    funext n
    have h1 := congrFun hz n
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply] at h1 ⊢
    rw [← map_nsmul, ← map_sub, h1, map_zero]⟩
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem adicSystemMap_at {l : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B] (ψ : A →+ B) (z : CompatibleDivisionSequences l A) (n : ℕ) :
    (AdicSystemMap ψ z).1 n = ψ (z.1 n) := rfl

section CHEt
variable {l : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} {ρ ρ' : ℝ} {f f' : ℕ} {R R' : Type} [NormedCommRing R] [NormedCommRing R']
  {P : HeightTwoPeriodRing k ρ f R} {P' : HeightTwoPeriodRing k' ρ' f' R'} {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

def FiltrationClassOfPoint (E' : El P' b a ε) (y : Pt E'.la.1) : E'.C.toCe.Q :=
  if h : ∃ g ∈ E'.C.toCe.G 1, E'.γ g = y then h.choose else 0

theorem supersingularLift_filtration_le_one (E : El P b a ε) {δ : ℝ} (hδ : δ ≤ 1) : E.C.toCe.G δ ≤ E.C.toCe.G 1 := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
  exact ⟨u, ⟨hu1, hu2.trans hδ⟩, rfl⟩

theorem filtrationClassOfPoint_spec (E' : El P' b a ε) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) {y : Pt E'.la.1} (hy : y ∈ NearOriginSubgroup E'.la.1 δ) :
    FiltrationClassOfPoint E' y ∈ E'.C.toCe.G δ ∧ E'.γ (FiltrationClassOfPoint E' y) = y := by
  have hGa : ReadsClassesAsPointsNearZero E'.C E'.la.1 E'.γ := E'.ok.2.2.2.2.2.2
  have himg := hGa.2.2.1 δ hδ0
  have hy' : y ∈ (NearOriginSubgroup E'.la.1 δ : Set (Pt E'.la.1)) := hy
  rw [← himg] at hy'
  obtain ⟨g, hg, rfl⟩ := hy'
  have hg1 : g ∈ E'.C.toCe.G 1 := supersingularLift_filtration_le_one E' hδ hg
  have hex : ∃ g' ∈ E'.C.toCe.G 1, E'.γ g' = E'.γ g := ⟨g, hg1, rfl⟩
  have hc := hex.choose_spec
  have heq : hex.choose = g := hGa.1 hc.1 hg1 hc.2
  unfold FiltrationClassOfPoint
  rw [dif_pos hex, heq]
  exact ⟨hg, rfl⟩

theorem filtrationClassOfPoint_eq (E' : El P' b a ε) {g : E'.C.toCe.Q} (hg : g ∈ E'.C.toCe.G 1) : FiltrationClassOfPoint E' (E'.γ g) = g := by
  have hGa : ReadsClassesAsPointsNearZero E'.C E'.la.1 E'.γ := E'.ok.2.2.2.2.2.2
  have hy : E'.γ g ∈ NearOriginSubgroup E'.la.1 1 := by
    have : E'.γ g ∈ (NearOriginSubgroup E'.la.1 1 : Set (Pt E'.la.1)) := by rw [← hGa.2.2.1 1 zero_le_one]; exact ⟨g, hg, rfl⟩
    exact this
  obtain ⟨h1, h2⟩ := filtrationClassOfPoint_spec E' zero_le_one le_rfl hy
  exact hGa.1 h1 hg h2

theorem pointTransport₂_tr {K : Type} [Field K] {c c' : K} (h : c = c') (h' : c' = c) (p : Pt c) : PointTransport₂ h' (PointTransport₂ h p) = p := by
  subst h; rfl

theorem pointTransport_gamma_mem_nearOriginSubgroup (E : El P b a ε) (E' : El P' b a ε) (g : E.C.toCe.G 1) :
    PointTransport₂ (supersingularLift_la_eq E E') (E.γ g.1) ∈ NearOriginSubgroup E'.la.1 1 := by
  have hGa : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
  rw [pointTransport_mem_Eb_iff]
  have : E.γ g.1 ∈ (NearOriginSubgroup E.la.1 1 : Set (Pt E.la.1)) := by rw [← hGa.2.2.1 1 zero_le_one]; exact ⟨g.1, g.2, rfl⟩
  exact this

theorem filtrationClassOfPoint_add (E' : El P' b a ε) {y y' : Pt E'.la.1} (hy : y ∈ NearOriginSubgroup E'.la.1 1) (hy' : y' ∈ NearOriginSubgroup E'.la.1 1) :
    FiltrationClassOfPoint E' (y + y') = FiltrationClassOfPoint E' y + FiltrationClassOfPoint E' y' := by
  have hGa : ReadsClassesAsPointsNearZero E'.C E'.la.1 E'.γ := E'.ok.2.2.2.2.2.2
  obtain ⟨h1, h2⟩ := filtrationClassOfPoint_spec E' zero_le_one le_rfl hy
  obtain ⟨h1', h2'⟩ := filtrationClassOfPoint_spec E' zero_le_one le_rfl hy'
  have hs : E'.γ (FiltrationClassOfPoint E' y + FiltrationClassOfPoint E' y') = y + y' := by rw [hGa.2.1 _ h1 _ h1', h2, h2']
  rw [← hs, filtrationClassOfPoint_eq E' (AddSubgroup.add_mem _ h1 h1')]

def FiltrationComparisonHom (E : El P b a ε) (E' : El P' b a ε) : E.C.toCe.G 1 →+ E'.C.toCe.G 1 :=
  AddMonoidHom.mk' (fun g => ⟨FiltrationClassOfPoint E' (PointTransport₂ (supersingularLift_la_eq E E') (E.γ g.1)),
    (filtrationClassOfPoint_spec E' zero_le_one le_rfl (pointTransport_gamma_mem_nearOriginSubgroup E E' g)).1⟩) (by
    intro g g'
    apply Subtype.ext
    have hGa : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
    simp only [AddSubgroup.coe_add]
    rw [hGa.2.1 _ g.2 _ g'.2, map_add, filtrationClassOfPoint_add E' (pointTransport_gamma_mem_nearOriginSubgroup E E' g) (pointTransport_gamma_mem_nearOriginSubgroup E E' g')])

theorem filtrationComparisonHom_val (E : El P b a ε) (E' : El P' b a ε) (g : E.C.toCe.G 1) :
    ((FiltrationComparisonHom E E' g : E'.C.toCe.G 1) : E'.C.toCe.Q) = FiltrationClassOfPoint E' (PointTransport₂ (supersingularLift_la_eq E E') (E.γ g.1)) := rfl

theorem gamma_filtrationComparisonHom (E : El P b a ε) (E' : El P' b a ε) (g : E.C.toCe.G 1) :
    E'.γ (FiltrationComparisonHom E E' g : E'.C.toCe.G 1) = PointTransport₂ (supersingularLift_la_eq E E') (E.γ g.1) :=
  (filtrationClassOfPoint_spec E' zero_le_one le_rfl (pointTransport_gamma_mem_nearOriginSubgroup E E' g)).2

theorem filtrationComparisonHom_ps (E : El P b a ε) (E' : El P' b a ε) (g : E.C.toCe.G 1) : FiltrationComparisonHom E' E (FiltrationComparisonHom E E' g) = g := by
  apply Subtype.ext
  rw [filtrationComparisonHom_val, gamma_filtrationComparisonHom, pointTransport₂_tr, filtrationClassOfPoint_eq E g.2]

def AdicSystemEquiv (E : El P b a ε) (E' : El P' b a ε) : E.toSv.Z ≃+ E'.toSv.Z where
  toFun := AdicSystemMap (FiltrationComparisonHom E E')
  invFun := AdicSystemMap (FiltrationComparisonHom E' E)
  left_inv z := by apply Subtype.ext; funext n; exact filtrationComparisonHom_ps E E' (z.1 n)
  right_inv z := by apply Subtype.ext; funext n; exact filtrationComparisonHom_ps E' E (z.1 n)
  map_add' := map_add _

theorem gamma_at_adicSystemEquiv (E : El P b a ε) (E' : El P' b a ε) (z : E.toSv.Z) (n : ℕ) :
    E'.γ (E'.toSv.at (AdicSystemEquiv E E' z) n) = PointTransport₂ (supersingularLift_la_eq E E') (E.γ (E.toSv.at z n)) :=
  gamma_filtrationComparisonHom E E' (z.1 n)

theorem ct_adicSystemEquiv (E : El P b a ε) (E' : El P' b a ε) :
    E.C.toCe.IsRadiusContinuous E'.C.toCe (AdicSystemEquiv E E').toAddMonoidHom := by
  refine ⟨1 / 2, by norm_num, 1 / 2, by norm_num, fun x n hx => ?_⟩
  have hGa : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
  have h1 : E.γ (E.C.toCe.at x n) ∈ NearOriginSubgroup E.la.1 (1 / 2) := by
    have : E.γ (E.C.toCe.at x n) ∈ (NearOriginSubgroup E.la.1 (1 / 2) : Set (Pt E.la.1)) := by
      rw [← hGa.2.2.1 (1 / 2) (by norm_num)]; exact ⟨_, hx, rfl⟩
    exact this
  have h2 := (pointTransport_mem_Eb_iff (supersingularLift_la_eq E E') (1 / 2) _).2 h1
  exact (filtrationClassOfPoint_spec E' (by norm_num) (by norm_num) h2).1

theorem exists_linearEquiv_gamma_at_eq_pointTransport (hN4 : N4) (E : El P b a ε) (E' : El P' b a ε) : ∃ η : E.toSv.Z ≃ₗ[ℚ_[l]] E'.toSv.Z,
    ∀ z n, E'.γ (E'.toSv.at (η z) n) = PointTransport₂ (supersingularLift_la_eq E E') (E.γ (E.toSv.at z n)) := by
  have hlin : ∀ (c : ℚ_[l]) (x : E.toSv.Z), AdicSystemEquiv E E' (c • x) = c • AdicSystemEquiv E E' x := by
    have h := ((hN4 l E.K E.C.toCe (ck_norm_prime_lt_one E.C)).2 E'.K E'.C.toCe (ck_norm_prime_lt_one E'.C)).2
    exact h (AdicSystemEquiv E E').toAddMonoidHom E.toSv.V.md.2.1 E'.toSv.V.md.2.1 (ct_adicSystemEquiv E E')
  exact ⟨(AdicSystemEquiv E E').toLinearEquiv hlin, fun z n => gamma_at_adicSystemEquiv E E' z n⟩
end CHEt
end PadicSections.G.LocalCurveModels
