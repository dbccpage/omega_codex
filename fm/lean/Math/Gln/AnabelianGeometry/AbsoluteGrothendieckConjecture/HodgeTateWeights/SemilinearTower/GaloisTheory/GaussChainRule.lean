import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.DerivationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.BoundedDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.Generators

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n)

theorem gaussField_le_of_genOver₃ {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) :
    G.FF ≤ L := fun _ ha => coe_FF0_subset_FF (G.ext hL) ha

theorem isAlgebraicOverSubfield_of_genOver₄ {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {s : G.CC} (hs : s ∈ L) : isAlgebraicOverSubfield G.FF s :=
  GaussFieldAbelConverse.KummerKrasner.isAlgebraicOverSubfield_FF0_of_FF (G.ext hL) (isAlgebraicOverSubfield_of_mem hs)

theorem theta_mem_gaussField₆ (j : Fin n) : G.θ j ∈ G.FF := by
  have : G.θ j ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))
  exact this

theorem logDerivations_unique {L L' : Subfield G.CC} {x0 x1 : G.CC} {F F' : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F') {D D' : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D)
    (hD' : isLogDerivations (G.ext hL') D') (k : Fin n) (s : G.CC) (hs : s ∈ L) (hs' : s ∈ L') : D' k s = D k s := by
  have h : IsDerivationAlong₂ (RingHom.id G.CC) (L ⊓ L') fun a => D' k a - D k a := by
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · have h1 : D k (a + b) = _ := (hD k).2.1 a ha.1 b hb.1
      have h2 : D' k (a + b) = _ := (hD' k).2.1 a ha.2 b hb.2
      simp only [h1, h2]; ring
    · have h1 : D k (a * b) = _ := (hD k).2.2.1 a ha.1 b hb.1
      have h2 : D' k (a * b) = _ := (hD' k).2.2.1 a ha.2 b hb.2
      simp only [h1, h2, RingHom.id_apply]; ring
  have hA : ∀ a ∈ G.FF, a ∈ L ⊓ L' := fun a ha => ⟨gaussField_le_of_genOver₃ G hL ha, gaussField_le_of_genOver₃ G hL' ha⟩
  have h0 : Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) ≤ derivationAlongKernel h := by
    rw [Subfield.closure_le]
    rintro a (ha | ⟨j, rfl⟩)
    · refine ⟨hA a (mem_gaussField_of_mem_constants₃ G ha), ?_⟩
      have h1 : D k a = 0 := (hD k).2.2.2.1 a ha
      have h2 : D' k a = 0 := (hD' k).2.2.2.1 a ha
      simp only [h1, h2, sub_self]
    · refine ⟨hA _ (theta_mem_gaussField₆ G j), ?_⟩
      have h1 : D k (G.θ j) = if k = j then G.θ j else 0 := (hD k).2.2.2.2.1 j
      have h2 : D' k (G.θ j) = if k = j then G.θ j else 0 := (hD' k).2.2.2.2.1 j
      simp only [h1, h2, sub_self]
  obtain ⟨M, hM0, hM⟩ := GaussFieldAbelConverse.ArithmeticForms₂.ho_D_lip (G.ext hL) hD k
  obtain ⟨M', hM0', hM'⟩ := GaussFieldAbelConverse.ArithmeticForms₂.ho_D_lip (G.ext hL') hD' k
  have hF : ∀ a : G.FF, algebraMap G.FF G.CC a ∈ derivationAlongKernel h := by
    rintro ⟨a, ha⟩
    refine ⟨hA a ha, ?_⟩
    show D' k a - D k a = 0
    by_contra hne
    have hpos : 0 < ‖D' k a - D k a‖ := norm_pos_iff.mpr hne
    have hcl : a ∈ closure (Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) : Set G.CC) := G.FF_eq ▸ ha
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp hcl (‖D' k a - D k a‖ / (M + M' + 1)) (by positivity)
    have hbF : b ∈ G.FF := by
      have : b ∈ (G.FF : Set G.CC) := by rw [G.FF_eq]; exact subset_closure hb
      exact this
    have hab' : a - b ∈ G.FF := G.FF.sub_mem ha hbF
    have h1 := h.1 (a - b) (hA _ hab') b (hA _ hbF)
    have h2 : D' k b - D k b = 0 := (h0 hb).2
    simp only [sub_add_cancel, h2, add_zero] at h1
    have h3 : ‖D k (a - b)‖ ≤ M * ‖a - b‖ := hM _ hab'
    have h4 : ‖D' k (a - b)‖ ≤ M' * ‖a - b‖ := hM' _ hab'
    have h5 := norm_sub_le (D' k (a - b)) (D k (a - b))
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hab
    rw [← h1] at h5
    nlinarith [norm_nonneg (a - b)]
  exact sub_eq_zero.mp (derivationAlong_eq_zero_of_isIntegral₂ h hF ⟨hs, hs'⟩ (isAlgebraicOverSubfield_iff_isIntegral.mp (isAlgebraicOverSubfield_of_genOver₄ G hL hs)))

variable {X : Ctx p} {A : Arith X} (T : Pre0 A)

theorem pn_towerIntegral (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨V, hV, hz⟩ := exists_isOpen_mem_fixedField₃ T z
  have := finiteDimensional_fixedField_of_isOpen₆ T hV
  exact (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : T.M V))).mp (IsIntegral.of_finite _ _)

theorem logDerivation_embedding_chain_rule (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {D : Fin n → G.CC → G.CC} (hx : io T.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (z : T.KK) (hz : io z ∈ L) (k : Fin n) :
    D k (io z) = io (Dx z) * D k (io T.x) := by
  have h : IsDerivationAlong₂ io (L.comap io) fun a => D k (io a) - io (Dx a) * D k (io T.x) := by
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · have h1 : D k (io a + io b) = _ := (hD k).2.1 _ ha _ hb
      simp only [map_add, h1]; ring
    · have h1 : D k (io a * io b) = _ := (hD k).2.2.1 _ ha _ hb
      simp only [map_mul, h1, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hR : ∀ r : RatFunc (Qb p), algebraMap (RatFunc (Qb p)) T.KK r ∈ derivationAlongKernel h := by
    refine map_ratFunc_mem_subfield _ _ (fun c => ?_) ⟨hx, ?_⟩
    · rw [← IsScalarTower.algebraMap_apply]
      have hc : io (algebraMap (Qb p) T.KK c) ∈ G.C' := by rw [hio]; exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
      refine ⟨gaussField_le_of_genOver₃ G hL (mem_gaussField_of_mem_constants₃ G hc), ?_⟩
      have h1 : D k (io (algebraMap (Qb p) T.KK c)) = 0 := (hD k).2.2.2.1 _ hc
      simp only [h1, Derivation.map_algebraMap, map_zero, zero_mul, sub_self]
    · show D k (io T.x) - io (Dx T.x) * D k (io T.x) = 0
      rw [hDx, map_one, one_mul, sub_self]
  exact sub_eq_zero.mp (derivationAlong_eq_zero_of_isIntegral₂ h hR hz (pn_towerIntegral T z))

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
