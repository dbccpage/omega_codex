import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalConjugation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.ProductLevelLocalAction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem notP_of {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : ¬ D.LiesAbovePlaceSet₂ D.P w := by
  obtain ⟨v, hv, h⟩ := hw
  rintro ⟨v', hv', h'⟩
  exact hv.2 (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ (D := D) h h' ▸ hv')

theorem notRn_of {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := by
  obtain ⟨v, hv, h⟩ := hw
  rintro ⟨v', hv', h'⟩
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split at hv'
  · exact hv'
  · obtain ⟨i, rfl⟩ := hv'
    have e : v = D.q i n := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ (D := D) h h'
    exact D.qS i n (e ▸ hv.1)

theorem inLocalLevelSubgroup_iff {cc : ℕ} (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    InLocalLevelSubgroup D n cc w g ↔ (∀ i j, g.val i j ∈ ArtinGaloisProofs.LevelSubgroupCompactOpen.LevelEntrySet D n cc w i j) ∧ ∀ i j, Valued.v (g⁻¹.val i j) ≤ 1 := by
  rw [← ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc, ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem, ArtinGaloisProofs.LevelSubgroupCompactOpen.mem_set]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have := h1 i j w
      rw [← ArtinGaloisProofs.LevelSubgroupCompactOpen.ent, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
      exact this
    · have := h2 i j w
      rw [← ArtinGaloisProofs.LevelSubgroupCompactOpen.ent', ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
      exact this
  · rintro ⟨h1, h2⟩
    have h0 := (ArtinGaloisProofs.LevelSubgroupCompactOpen.mem_set n cc (1 : FiniteAdelicGL₁₁ D)).1 ((ArtinGaloisProofs.LevelSubgroupCompactOpen.Mon D n cc).one_mem)
    refine ⟨fun i j u => ?_, fun i j u => ?_⟩
    · rw [← ArtinGaloisProofs.LevelSubgroupCompactOpen.ent]
      by_cases hu : u = w
      · subst hu; rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact h1 i j
      · have := h0.1 i j u
        rw [← ArtinGaloisProofs.LevelSubgroupCompactOpen.ent, map_one] at this
        rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu]; exact this
    · rw [← ArtinGaloisProofs.LevelSubgroupCompactOpen.ent']
      by_cases hu : u = w
      · subst hu; rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact h2 i j
      · have := h0.2 i j u
        rw [← ArtinGaloisProofs.LevelSubgroupCompactOpen.ent', map_one] at this
        rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu]; exact this

theorem isOpen_isCompact_inLocalLevelSubgroup {cc : ℕ} (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) :
    IsOpen {g | InLocalLevelSubgroup D n cc w g} ∧ IsCompact {g | InLocalLevelSubgroup D n cc w g} := by
  have hO : ∀ y : w.adicCompletion D.K, Valued.v y ≤ 1 ↔ y ∈ (w.adicCompletionIntegers D.K : Set _) := fun y =>
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).symm
  have hY := ArtinGaloisProofs.LevelSubgroupCompactOpen.mat_pi (N := Fin D.N) (A := w.adicCompletion D.K)
    (fun _ _ => (w.adicCompletionIntegers D.K : Set (w.adicCompletion D.K)))
    (fun _ _ => Valued.isOpen_valuationSubring _) (fun _ _ => ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact w)
  have hX := ArtinGaloisProofs.LevelSubgroupCompactOpen.mat_pi (N := Fin D.N) (A := w.adicCompletion D.K) (fun i j => ArtinGaloisProofs.LevelSubgroupCompactOpen.LevelEntrySet D n cc w i j)
    (fun i j => (ArtinGaloisProofs.LevelSubgroupCompactOpen.isClopen_Cset n cc w i j).2) (fun i j => (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact w).of_isClosed_subset
      (ArtinGaloisProofs.LevelSubgroupCompactOpen.isClopen_Cset n cc w i j).1 fun y hy => (hO y).1 hy.1.1.1)
  have h := ArtinGaloisProofs.LevelSubgroupCompactOpen.gl_pair hX.1 hX.2 hY.1 hY.2
  convert h using 2 <;>
  · ext g
    rw [Set.mem_setOf_eq, inLocalLevelSubgroup_iff hcc]
    simp only [hO, Set.mem_setOf_eq, SetLike.mem_coe]

theorem eventually_valuation_lowerBlockDet_sub_one_le (w : RamanujanSelberg.Pl D.K) (k : ℕ) (m : ℤ) :
    ∀ᶠ g : GL (Fin D.N) (w.adicCompletion D.K) in 𝓝 1, Valued.v (lowerBlockDet D k g - 1) ≤ WithZero.exp m := by
  have hc : Continuous fun g : GL (Fin D.N) (w.adicCompletion D.K) => lowerBlockDet D k g - 1 := by
    unfold lowerBlockDet
    refine Continuous.sub (Continuous.matrix_det ?_) continuous_const
    exact continuous_matrix fun i j => (Units.continuous_val.matrix_elem i.1 j.1)
  have h1 : lowerBlockDet D k (1 : GL (Fin D.N) (w.adicCompletion D.K)) - 1 = 0 := by
    unfold lowerBlockDet
    rw [sub_eq_zero, ← Matrix.det_one (n := {i : Fin D.N // k ≤ i.val})]
    congr 1
    ext i j
    simp [Matrix.one_apply, Subtype.ext_iff]
  exact ((ArtinGaloisProofs.LevelSubgroupCompactOpen.clopen_le w m).2.preimage hc).mem_nhds (by
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [h1, map_zero]; exact zero_le')

theorem logD_loc_eq_one (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K))
    (hg : Valued.v (lowerBlockDet D (B.b + 1) g - 1) < 1) : logLowerBlockDet D n (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := by
  rw [ArtinGaloisProofs.NebentypusDeterminant.logDet_eq_finprod_local_factors]
  refine finprod_mem_eq_one_of_forall_eq_one fun u _ => ?_
  by_cases h : ∃ i : Fin D.r, PlaceLiesAbove u (D.q i n)
  · rw [ArtinGaloisProofs.NebentypusDeterminant.fac_eq n u _ h]
    have hd : Valued.v (lowerBlockDet D (B.b + 1) (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g)) - 1) < 1 := by
      by_cases hu : u = w
      · subst hu; rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact hg
      · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu]
        have h1 : lowerBlockDet D (B.b + 1) (1 : GL (Fin D.N) (u.adicCompletion D.K)) = 1 := by
          unfold lowerBlockDet
          rw [← Matrix.det_one (n := {i : Fin D.N // B.b + 1 ≤ i.val})]
          congr 1
          ext i j
          simp [Matrix.one_apply, Subtype.ext_iff]
        rw [h1, sub_self, map_zero]; exact zero_lt_one
    have hv1 : Valued.v (lowerBlockDet D (B.b + 1) (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g))) = 1 := by
      have := Valuation.map_eq_of_sub_lt Valued.v (x := (1 : u.adicCompletion D.K)) (by rw [map_one]; exact hd)
      rwa [map_one] at this
    have hw1 : ArtinGaloisProofs.NebentypusDeterminant.IsResidueClassOf u (D.q h.choose n) (lowerBlockDet D (B.b + 1) (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g)))
        (1 : (𝓞 D.F ⧸ (D.q h.choose n).asIdeal)ˣ) := by
      refine ⟨1, by simp, ?_⟩
      simpa [baseToCompletion] using hd
    rw [ArtinGaloisProofs.NebentypusDeterminant.isResidueClassOf_unique h.choose_spec
      (Classical.epsilon_spec (ArtinGaloisProofs.NebentypusDeterminant.exists_isResidueClassOf h.choose n h.choose_spec hv1)) hw1]
    simp
  · unfold ArtinGaloisProofs.NebentypusDeterminant.fac; rw [dif_neg h]

theorem invNebentypusAtPoint_near {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hfin : IsOfFinOrder χ.μ)
    (hE : EvF n χ φ f) (w : RamanujanSelberg.Pl D.K) :
    ∀ᶠ g : GL (Fin D.N) (w.adicCompletion D.K) in 𝓝 1, invNebentypusAtPoint f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := by
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.NebentypusLocalLevels.ker_open χ hfin
  have hLN := ArtinGalois.Fam.locNorm_holds
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (x : (w.adicCompletionIntegers D.K)ˣ)
      (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U := by
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.weightGroup_mem_nhds_of_congr_one U h.choose
      obtain ⟨_, _, hc3⟩ := hLN B D h.choose.1 w h.choose.2 h.choose_spec
      obtain ⟨m, hm⟩ := hc3 k
      exact ⟨m, fun _ x y h1 h2 => hk y (hm x y h1 h2)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  filter_upwards [eventually_valuation_lowerBlockDet_sub_one_le w (D.N - 1) (-(m : ℤ)), eventually_valuation_lowerBlockDet_sub_one_le w (D.N - 1) (-1), eventually_valuation_lowerBlockDet_sub_one_le w (B.b + 1) (-1)] with g h1 h1' h2
  have hlt : (WithZero.exp (-1 : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  rw [ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_eq hE, logD_loc_eq_one w g (lt_of_le_of_lt h2 hlt), inv_one, map_one, mul_one]
  have hin : normDetCharacter D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) ∈ U.toSubgroup := by
    rw [ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq]
    apply ArtinGaloisProofs.NebentypusWeightPart.fp_mem
    intro u hu
    have hh : ∃ v : D.P, PlaceLiesAbove u v.1 := ⟨⟨_, hu.choose_spec.1⟩, hu.choose_spec.2⟩
    rw [dif_pos hh]
    unfold ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor
    refine U.toSubgroup.zpow_mem ?_ _
    have key : ∀ (x : u.adicCompletion D.K), lowerBlockDet D (D.N - 1) (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g)) = x →
        Valued.v x = 1 → (∀ z : (u.adicCompletionIntegers D.K)ˣ, ((z : u.adicCompletionIntegers D.K) : u.adicCompletion D.K) = x →
          ∀ y : (hh.choose.1.adicCompletionIntegers D.F)ˣ, IsNorm (D := D) x
            ((y : hh.choose.1.adicCompletionIntegers D.F) : hh.choose.1.adicCompletion D.F) →
          (QuotientGroup.mk (atv hh.choose y) : WeightGroup D) ∈ U) →
        (QuotientGroup.mk (atv hh.choose (ArtinGaloisProofs.NebentypusWeightPart.yE hh (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g)))) : WeightGroup D) ∈ U := by
      intro x hx hv hy
      obtain ⟨_, hex, _⟩ := hLN B D hh.choose.1 u hh.choose.2 hh.choose_spec
      obtain ⟨y0, hy0⟩ := hex (ArtinGaloisProofs.NebentypusWeightPart.toUnit _ hv)
      have := Classical.epsilon_spec (p := fun y : (hh.choose.1.adicCompletionIntegers D.F)ˣ =>
        IsNorm (D := D) (lowerBlockDet D (D.N - 1) (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g)))
          ((y : hh.choose.1.adicCompletionIntegers D.F) : hh.choose.1.adicCompletion D.F))
        ⟨y0, by rw [hx]; exact hy0⟩
      exact hy (ArtinGaloisProofs.NebentypusWeightPart.toUnit _ hv) rfl _ (hx ▸ this)
    by_cases huw : u = w
    · subst huw
      refine key _ (by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]) ?_ fun z hz y hy => hm hh z y (hz ▸ h1) (hz ▸ hy)
      have := Valuation.map_eq_of_sub_lt Valued.v (x := (1 : u.adicCompletion D.K))
        (by rw [map_one]; exact lt_of_le_of_lt h1' hlt)
      rwa [map_one] at this
    · refine key 1 ?_ (map_one _) fun z hz y hy => ?_
      · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne huw]
        unfold lowerBlockDet
        rw [← Matrix.det_one (n := {i : Fin D.N // D.N - 1 ≤ i.val})]
        congr 1
        ext i j
        simp [Matrix.one_apply, Subtype.ext_iff]
      · obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.weightGroup_mem_nhds_of_congr_one U hh.choose
        obtain ⟨_, _, hc3⟩ := hLN B D hh.choose.1 u hh.choose.2 hh.choose_spec
        obtain ⟨m', hm'⟩ := hc3 k
        refine hk y (hm' z y ?_ (hz ▸ hy))
        rw [hz, sub_self, map_zero]; exact zero_le'
  rw [map_inv, hU _ hin, inv_one]

theorem isOpen_isCompact_localLevel {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hfin : IsOfFinOrder χ.μ)
    (hE : EvF n χ φ f) {cc : ℕ} (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K)
    (Uw : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (hU : (Uw : Set _) = UpLoc f cc w) :
    IsOpen (Uw : Set (GL (Fin D.N) (w.adicCompletion D.K))) ∧ IsCompact (Uw : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
  have h1 : InLocalLevelSubgroup D n cc w 1 := by
    have h : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ (Uw : Set _) := Uw.one_mem
    rw [hU] at h; exact h.1
  have ho : IsOpen (Uw : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
    refine Uw.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [(isOpen_isCompact_inLocalLevelSubgroup (n := n) hcc w).1.mem_nhds h1, invNebentypusAtPoint_near hfin hE w] with g hg hg'
    show g ∈ (Uw : Set _)
    rw [hU]
    exact ⟨hg, fun x hx => by rw [(ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g x).1 hx]; exact hg'⟩
  refine ⟨ho, (isOpen_isCompact_inLocalLevelSubgroup (n := n) hcc w).2.of_isClosed_subset (Uw.isClosed_of_isOpen ho) ?_⟩
  rw [hU]; exact fun g hg => hg.1

def Bad (D : Datum B) (n : ℕ) : Set (RamanujanSelberg.Pl D.K) := {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}

theorem bad_fin : (Bad D n).Finite :=
  (ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) n).subset fun w hw =>
    ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => hv.elim (fun h => Or.inl (Or.inl h)) Or.inr) hw

theorem localLevel_eq_of_tamePlace {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hE : EvF n χ φ f) {cc : ℕ}
    (hcc : 1 ≤ cc) (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
    {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : UpLoc f cc w = Ucg (D := D) w := by
  have _ := hE
  ext g
  constructor
  · exact fun h => h.1.1 hw
  · intro hg
    refine ⟨⟨fun _ => hg, fun h => absurd h (notP_of hw), fun h => absurd h (notRn_of hw), fun _ => ⟨hg.1, hg.2.1⟩⟩, ?_⟩
    intro x hx
    rw [(ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g x).1 hx, ← ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hm]
    refine ArtinGaloisProofs.OperatorTransferNebentypus.invNebentypusAtPoint_congr₃ f (fun u hu => ?_) fun u hu => ?_ <;>
    · rw [map_one, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne]
      rintro rfl
      first | exact notP_of hw hu | exact notRn_of hw hu

theorem lev {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hfin : IsOfFinOrder χ.μ)
    (hE : EvF n χ φ f) (hD : D.Neat) : ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧
      ∀ (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
        IsProd D U' Uw → (∀ w, (Uw w : Set _) = UpLoc f cc w) → ∀ S : Set (RamanujanSelberg.Pl D.K), S.Finite → Bad D n ⊆ S →
        ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw S ∧ ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (Uw w : Set _) = Ucg (D := D) w := by
  obtain ⟨c0, hc⟩ := ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_hom hfin hE
  refine ⟨c0, fun cc hcc => ?_⟩
  obtain ⟨hcc1, hm⟩ := hc cc hcc
  refine ⟨hcc1, fun U' Uw hP hU S hS hbad => ?_⟩
  have hcg : ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (Uw w : Set _) = Ucg (D := D) w := fun w hw => by
    rw [hU, localLevel_eq_of_tamePlace hE hcc1 hm hw]
  refine ⟨⟨hP, hS, fun w hw => ?_, fun w => isOpen_isCompact_localLevel hfin hE hcc1 w _ (hU w), ?_⟩, hcg⟩
  · rw [← ArtinGaloisProofs.NebentypusLocalLevels.nebentypusLocalLevel_eq_maximalCompact hcc1 hm w fun h => hw (hbad h)]
    exact SetLike.coe_injective ((hU w).trans (ArtinGaloisProofs.NebentypusLocalLevels.coe_Uloc_eq_UpLoc hcc1 hm w).symm)
  · obtain ⟨w, hw, htf⟩ := hD
    refine ⟨w, fun k hk => htf k ?_⟩
    rw [← hcg w hw]; exact hk
end ArtinGaloisProofs.ProductLevelLocalAction
