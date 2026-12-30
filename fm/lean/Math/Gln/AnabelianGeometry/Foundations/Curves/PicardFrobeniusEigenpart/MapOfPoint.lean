import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.InfinitelyManyValues
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ActionOnCover
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.SeparatingElements
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.GaloisFixedPlaces
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem nsmul_coverLevel_succ (x : S.Z) (m : ℕ) : l • S.at x (m + 1) = S.at x m := by
  have hx := x.2
  have := congrArg (fun g => g m) hx
  have h1 : l • (x.1 (m + 1)) = x.1 m := by simpa [CompatibleDivisionSequences, sub_eq_zero] using this
  have := congrArg Subtype.val h1
  rw [AddSubgroup.coe_nsmul] at this
  exact this

theorem mem_Sy_of_nsmul_succ_eq {G : Type} [AddCommGroup G] (y : ℕ → G) (h : ∀ m, l • y (m + 1) = y m) : y ∈ CompatibleDivisionSequences l G := by
  rw [CompatibleDivisionSequences, AddMonoidHom.mem_ker]
  funext m
  simp [h m]

theorem pow_nsmul_coverLevel_eq_level_zero (x : S.Z) : ∀ n, l ^ n • S.at x n = S.at x 0 := by
  have hx := x.2
  have h1 : ∀ m, l • (x.1 (m + 1)) = x.1 m := by
    intro m
    have := congrArg (fun g => g m) hx
    simpa [CompatibleDivisionSequences, sub_eq_zero] using this
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, pow_succ, mul_smul]
    congr 1
    have := congrArg Subtype.val (h1 n)
    rw [AddSubgroup.coe_nsmul] at this
    exact this

theorem pushLift_unique_of_level_zero (hD2 : D2) (hK1 : K1) {B : Type} [NormedField B] [Algebra κ B] (E : El P b a ε) (Y : TiltedEllipticCover E B)
    (X : ModelInDiscsAtInfinity M τ S.C) (hSr : M.ActsWithinComponentClasses k τ) (s : ConstantPreservingAut₃ Ω F)
    (hs : ∀ c, ∃ c', s.σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O)) (ht : s.σ M.t = M.t)
    (T T' : Module.End ℚ_[l] S.Z) (hT : ∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push s ∘ y) (T x))
    (hT' : ∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push s ∘ y) (T' x)) (x : S.Z) (hx : S.at x 0 = 0) :
    T x = T' x ∧ S.at (T x) 0 = 0 := by
  have hD := (hD2 l Ω κ F b M k r S.D S.K τ S.C X).1
  have hio : ∀ n, S.at x n ∈ X.io.range := by
    intro n
    obtain ⟨δ, -, hδ⟩ := hD n
    refine (hδ _ (x.1 n).2 ?_).2
    change l ^ n • S.at x n = 0
    rw [pow_nsmul_coverLevel_eq_level_zero x n, hx]
  choose yP hyP using hio
  set y : ℕ → Pic Ω F := fun n => (yP n).1 with hy
  have hIn : X.PicardSequenceMapsTo y x := fun n => ⟨(yP n).2, by rw [← hyP n]⟩
  have hinj := X.cls.1
  have hyl : ∀ m, l • y (m + 1) = y m := by
    intro m
    have e1 : X.io (l • yP (m + 1)) = X.io (yP m) := by rw [map_nsmul, hyP (m + 1), hyP m, nsmul_coverLevel_succ x m]
    have := congrArg Subtype.val (hinj e1)
    rw [AddSubgroup.coe_nsmul] at this
    exact this
  have hyp530 : ∀ n, y n ∈ M.SameDiscClasses := fun n => (yP n).2
  have hsy : Pic.push s ∘ y ∈ CompatibleDivisionSequences l (Pic Ω F) := mem_Sy_of_nsmul_succ_eq _ fun m => by
    simp only [Function.comp_apply]; rw [← map_nsmul, hyl m]
  have hpushMem : ∀ n, (Pic.push s ∘ y) n ∈ M.SameDiscClasses := fun n => semilinearAutPreservesPicSubgroup_holds l Ω κ F b M s hs ht (y n) (hyp530 n)
  have hK := (hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hSr).2.1 (Pic.push s ∘ y) hsy hpushMem
  refine ⟨hK.unique (hT y x hIn) (hT' y x hIn), ?_⟩
  have hy0 : yP 0 = 0 := hinj (by rw [hyP 0, hx, map_zero])
  obtain ⟨h0, e0⟩ := hT y x hIn 0
  rw [e0]
  have : (⟨(Pic.push s ∘ y) 0, h0⟩ : M.SameDiscClasses) = 0 := Subtype.ext (by
    simp only [Function.comp_apply, hy, hy0, ZeroMemClass.coe_zero, map_zero])
  rw [this, map_zero]

theorem red_add₂ (i : Fin M.n) (x m : F) (hx : x ∈ M.V i) (hm : m ∈ M.V i) :
    M.red i (x + m) = M.red i x + M.red i m := by
  unfold GaussModel.red
  rw [dif_pos (add_mem hx hm), dif_pos hx, dif_pos hm, ← map_add]; rfl

theorem eq_sourceComponent_of_symm_add_mem (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (i i' : Fin M.n) (x : F) (hx : x ∈ M.V i)
    (h : ∀ m ∈ M.V i, M.red i m = 0 → s.σ.symm (x + m) ∈ M.V i') (h0 : s.σ.symm x ∈ M.V i') :
    i' = SourceComponent M s.σ he i := by
  set π := SourceComponent M s.σ he i
  have hπ := sourceComponent_spec M s.σ he i
  by_contra hne
  obtain ⟨w0, hw1, hw2⟩ := exists_separating_two_gaussPlaces M hne
  have hw0 : w0 ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact absurd hw1 (by simp)
  have hmV : s.σ w0 ∈ M.V i := (hπ _).2 (by rw [RingEquiv.symm_apply_apply]; exact (ValuationSubring.valuation_le_one_iff _ _).1 hw2.le)
  have hmr : M.red i (s.σ w0) = 0 := by
    unfold GaussModel.red
    rw [dif_pos hmV]
    by_contra hR
    have := (M.rd i).2.1
    have hu : IsUnit (⟨s.σ w0, hmV⟩ : M.V i) := isUnit_of_map_unit (M.R i) _ (Ne.isUnit hR)
    have hinv := ((GaloisFixesSpecialFibrePoles.unit_iff _ _).1 hu).2
    have h3 : w0⁻¹ ∈ M.V π := by
      have := (hπ _).1 hinv
      rwa [map_inv₀, RingEquiv.symm_apply_apply] at this
    have h4 := (ValuationSubring.valuation_le_one_iff _ _).2 h3
    rw [map_inv₀] at h4
    have h5 : (M.V π).valuation w0 ≠ 0 := by simpa using hw0
    have h6 : 1 ≤ (M.V π).valuation w0 := (inv_le_one₀ (zero_lt_iff.2 h5)).1 h4
    exact absurd hw2 (not_lt.2 h6)
  have h1 := h _ hmV hmr
  rw [map_add, RingEquiv.symm_apply_apply] at h1
  have h2 : w0 ∈ M.V i' := by
    have := sub_mem h1 h0
    simpa using this
  exact absurd ((ValuationSubring.valuation_le_one_iff _ _).2 h2) (not_le.2 hw1)

theorem isInducedByPoint_transport_comp_comm (hU5 : U5) (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) {B : Type} [NormedField B] [Algebra κ B]
    (E : El P b a ε) (Y : TiltedEllipticCover E B) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l)
    (w : (Module.End ℚ_[l] E.toSv.Z)ˣ) (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c)) (hW : IsInverseFrobeniusPowerLift k σ 0)
    (ht : s.σ M.t = M.t) (hL : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ 0) ρ w.1.toAddMonoidHom)
    (he : PreservesIntegralConstants b M.t s.σ) (hκ : ∀ c c' : b.O, s.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c') :
    ∃ s' : Module.End ℚ_[l] S.Z, (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) ∧
      ∀ (p : Σ i, PtL a (M.Fb i)) (J J' : CoverHom E S), IsInducedByPoint X E p.1 p.2 J →
        IsInducedByPoint X E (ComponentPointTransport M a s he hκ p).1 (ComponentPointTransport M a s he hκ p).2 J' → w.1 ∘ₗ J' = J ∘ₗ s' := by
  obtain ⟨s', hIn, -, hU⟩ := hU5 l f r k ρ R Ω κ F B P b a ε E Y M τ S X s g σ 0 w.1 hs hg hW ht hL
  refine ⟨s', hIn, fun p J J' hJ hJ' => ?_⟩
  rcases p with ⟨i, u⟩
  cases u with
  | zero =>
    have h0 : J = 0 := Uc_unique hG3 hY0 hU0 X E i hJ (Uc_zero_zero hG3 hY0 hU0 hE2 X E i)
    have htr : (ComponentPointTransport M a s he hκ ⟨i, 0⟩).2 = 0 := LtL_E2_E.mp_zero a _
    have h0' : J' = 0 := by
      change IsInducedByPoint X E _ (ComponentPointTransport M a s he hκ ⟨i, 0⟩).2 J' at hJ'
      rw [htr] at hJ'
      exact Uc_unique hG3 hY0 hU0 X E _ hJ' (Uc_zero_zero hG3 hY0 hU0 hE2 X E _)
    subst h0; subst h0'
    ext z; simp
  | some x₀ y₀ h =>
    obtain ⟨⟨x, hxV⟩, hxr⟩ := (M.rd i).2.2.1 x₀
    obtain ⟨⟨y, hyV⟩, hyr⟩ := (M.rd i).2.2.1 y₀
    have hrx : M.red i x = x₀ := by unfold GaussModel.red; rw [dif_pos hxV]; exact hxr
    have hry : M.red i y = y₀ := by unfold GaussModel.red; rw [dif_pos hyV]; exact hyr
    have hCo : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x₀ y₀ h : PtL a (M.Fb i)) (M.red i x) (M.red i y) := by
      rw [hrx, hry]; exact ⟨h, rfl⟩
    obtain ⟨i', u', j', hUc', hcomp, hco⟩ := hU i _ J hJ
    have hco' := hco x hxV y hyV hCo
    have hpin : i' = SourceComponent M s.σ he i := eq_sourceComponent_of_symm_add_mem s he i i' x hxV
      (fun m hm hm0 => (hco (x + m) (add_mem hxV hm) y hyV
        (by rw [red_add₂ i x m hxV hm, hm0, add_zero]; exact hCo)).2) hco'.2
    subst hpin
    have hπ := sourceComponent_spec M s.σ he i
    have hred : ∀ z ∈ M.V i, (ComponentResidueAlgEquiv M s.σ he hκ _ i hπ).symm (M.red i z) =
        M.red (SourceComponent M s.σ he i) (s.σ.symm z) := by
      intro z _
      rw [AlgEquiv.symm_apply_eq]
      have := red_map_eq_componentResidueFieldEquiv M s.σ _ i hπ (s.σ.symm z)
      rw [RingEquiv.apply_symm_apply] at this
      rw [componentResidueAlgEquiv_apply, ← this]
    obtain ⟨hh1, e1⟩ := LtL_E2_E.mp_some a (ComponentResidueAlgEquiv M s.σ he hκ _ i hπ).symm.toAlgHom h
    obtain ⟨hh2, rfl⟩ := hco'.1
    have hu' : (WeierstrassCurve.Affine.Point.some _ _ hh2 : PtL a (M.Fb (SourceComponent M s.σ he i))) =
        (ComponentPointTransport M a s he hκ ⟨i, WeierstrassCurve.Affine.Point.some x₀ y₀ h⟩).2 := by
      change _ = H.mp a (ComponentResidueAlgEquiv M s.σ he hκ _ i hπ).symm.toAlgHom _
      rw [e1]
      refine LegendreNegation.some_eq _ _ ?_ ?_
      · simp only [pow_zero, pow_one]; rw [← hrx]; exact (hred x hxV).symm
      · simp only [pow_zero, pow_one]; rw [← hry]; exact (hred y hyV).symm
    rw [hu'] at hUc'
    have hJJ : J' = j' := Uc_unique hG3 hY0 hU0 X E _ hJ' hUc'
    rw [hJJ, hcomp, pow_zero, one_smul]

def CoverHomOfPoint (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (p : Σ i, PtL a (M.Fb i)) : CoverHom E S :=
  (existsUnique_Uc hG3 hY0 hU0 X E p.1 p.2).exists.choose

theorem isInducedByPoint_coverHomOfPoint (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (p : Σ i, PtL a (M.Fb i)) :
    IsInducedByPoint X E p.1 p.2 (CoverHomOfPoint hG3 hY0 hU0 X E p) :=
  (existsUnique_Uc hG3 hY0 hU0 X E p.1 p.2).exists.choose_spec

theorem comp_pow_eq_pow_comp_iterate {Z : Type} [AddCommGroup Z] [Module ℚ_[l] Z] {W : Type} [AddCommGroup W] [Module ℚ_[l] W]
    (Jm : (Σ i, PtL a (M.Fb i)) → (Z →ₗ[ℚ_[l]] W)) (tr : (Σ i, PtL a (M.Fb i)) → (Σ i, PtL a (M.Fb i)))
    (s' : Module.End ℚ_[l] Z) (w : Module.End ℚ_[l] W) (h : ∀ p, w ∘ₗ Jm (tr p) = Jm p ∘ₗ s') :
    ∀ (k : ℕ) p, Jm p ∘ₗ (s' ^ k) = (w ^ k) ∘ₗ Jm (tr^[k] p) := by
  intro k
  induction k with
  | zero => intro p; ext z; simp
  | succ k ih =>
    intro p
    rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← h p, LinearMap.comp_assoc, ih (tr p),
      ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← pow_succ', Function.iterate_succ_apply]
end E
end PadicSections.G.LocalCurveModels
