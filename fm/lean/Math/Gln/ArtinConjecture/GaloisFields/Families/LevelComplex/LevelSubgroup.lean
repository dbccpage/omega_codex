import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix CategoryTheory ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.Fam
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices
variable {J : ArtinGalois.Fam.Base}

def MixedPlaceCoprimeLevel : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (n : ℕ) (Mx S : Set QPlace), ArtinGalois.ZZ.IsMixedPlaceSet D Mx →
  (∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w) →
  ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w → w ∉ auxiliaryObject₂ D.K (S \ Mx) →
    ¬ D.LiesAbovePlaceSet₂ D.P w ∧ ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w ∧ IntegralGeneralLinear₃ D w ⊆ Ucg (D := D) w

section lv
variable {D : Datum J} {n cc : ℕ}

def LocalLevelConditions (D : Datum J) (n cc : ℕ) (w : RamanujanSelberg.Pl D.K) : Set (GL (Fin D.N) (w.adicCompletion D.K)) :=
  {k | (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → k ∈ Ucg (D := D) w) ∧ (D.LiesAbovePlaceSet₂ D.P w → k ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) ∧
    (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → k ∈ BlockCongruenceSubgroup D w (J.b + 1) 1) ∧ (¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w → k ∈ IntegralGeneralLinear₃ D w)}

theorem mem_levelSubgroup₄ (hcc : 1 ≤ cc) (g : ArtinGalois.Fam.FiniteAdelicGL₁₁ D) : g ∈ LevelSubgroup D n cc ↔ ∀ w, atW D w g ∈ LocalLevelConditions D n cc w := by
  have h := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc).1
  rw [← SetLike.mem_coe, h]
  rfl

theorem one_mem_localLevelConditions (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ LocalLevelConditions D n cc w := by
  have := (mem_levelSubgroup₄ (n := n) hcc 1).1 (one_mem _) w
  rwa [map_one] at this

theorem mem_Cw_iff_jF (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} (k : GL (Fin D.N) (w.adicCompletion D.K)) :
    k ∈ LocalLevelConditions D n cc w ↔ finitePlaceInclusion₂ (N := D.N) w k ∈ LevelSubgroup D n cc := by
  constructor
  · intro hk
    rw [mem_levelSubgroup₄ hcc]; intro w'
    by_cases h : w' = w
    · subst h; rw [localComponent_placeEmbedding_self]; exact hk
    · rw [localComponent_placeEmbedding_of_ne D h]; exact one_mem_localLevelConditions hcc w'
  · intro h
    have := (mem_levelSubgroup₄ hcc _).1 h w
    rwa [localComponent_placeEmbedding_self] at this

def LocalLevelFactor₂ (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) where
  carrier := LocalLevelConditions D n cc w
  one_mem' := one_mem_localLevelConditions hcc w
  mul_mem' {a b} ha hb := by
    have ha' := (mem_Cw_iff_jF hcc a).1 ha
    have hb' := (mem_Cw_iff_jF hcc b).1 hb
    exact (mem_Cw_iff_jF hcc _).2 (by rw [datum_placeEmbedding_mul]; exact mul_mem ha' hb')
  inv_mem' {a} ha := by
    have ha' := (mem_Cw_iff_jF hcc a).1 ha
    exact (mem_Cw_iff_jF hcc _).2 (by rw [datum_placeEmbedding_inv]; exact inv_mem ha')

theorem mem_GO_of_mem_Cw {w : RamanujanSelberg.Pl D.K} {k : GL (Fin D.N) (w.adicCompletion D.K)} (hk : k ∈ LocalLevelConditions D n cc w) : k ∈ IntegralGeneralLinear₃ D w := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  by_cases hb : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w
  · obtain ⟨v, hv, hov⟩ := hb
    rcases hv with (hv | hv) | hv
    · by_cases hP : v ∈ D.P
      · exact (h2 ⟨v, hP, hov⟩).1
      · exact ⟨(h1 ⟨v, ⟨hv, hP⟩, hov⟩).1, (h1 ⟨v, ⟨hv, hP⟩, hov⟩).2.1⟩
    · exact (h2 ⟨v, hv, hov⟩).1
    · exact (h3 ⟨v, hv, hov⟩).1
  · exact h4 hb

theorem mem_maximalCompact_of_mem_integralGL {w : RamanujanSelberg.Pl D.K} {k : GL (Fin D.N) (w.adicCompletion D.K)} (hk : k ∈ IntegralGeneralLinear₃ D w) : k ∈ RamanujanSelberg.KO w D.N := by
  obtain ⟨h1, h2⟩ := hk
  let m : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) := fun i j =>
    ⟨k.val i j, by rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact h1 i j⟩
  let m' : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) := fun i j =>
    ⟨k⁻¹.val i j, by rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact h2 i j⟩
  have hm : m.map (w.adicCompletionIntegers D.K).subtype = k.val := by ext i j; rfl
  have hm' : m'.map (w.adicCompletionIntegers D.K).subtype = k⁻¹.val := by ext i j; rfl
  have inj : Function.Injective (fun M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) =>
      M.map (w.adicCompletionIntegers D.K).subtype) := Matrix.map_injective Subtype.val_injective
  have e1 : m * m' = 1 := inj (by
    simp only [Matrix.map_mul, hm, hm']
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact k.mul_inv)
  have e2 : m' * m = 1 := inj (by
    simp only [Matrix.map_mul, hm, hm']
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact k.inv_mul)
  exact ⟨⟨m, m', e1, e2⟩, Units.ext hm⟩

theorem mem_GO_of_mem_KO {w : RamanujanSelberg.Pl D.K} {k : GL (Fin D.N) (w.adicCompletion D.K)} (hk : k ∈ RamanujanSelberg.KO w D.N) : k ∈ IntegralGeneralLinear₃ D w := by
  obtain ⟨m, rfl⟩ := hk
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (m.val i j).2
  · rw [← map_inv]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (m⁻¹.val i j).2

theorem v_sub_one_le {w : RamanujanSelberg.Pl D.K} {y : w.adicCompletion D.K} (a b : Fin D.N) {M : ℤ} (hM : M ≤ 0)
    (h : Valued.v (y - (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) a b) ≤ WithZero.exp M) :
    Valued.v y ≤ 1 := by
  have e : y = (y - (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) a b) +
      (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) a b := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le (h.trans ?_) ?_)
  · rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 hM
  · by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]

theorem isOpen_localLevelFactor (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) : IsOpen (LocalLevelFactor₂ (n := n) hcc w : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
  obtain ⟨x0, hx0, hx0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  have hv0 : Valued.v (baseToCompletion (D := D) w (x0 : D.F)) ≠ 0 := by
    rw [Ne, map_eq_zero]
    intro h
    apply hx0ne
    have hinj : Function.Injective (baseToCompletion (D := D) w) := by
      intro a b hab
      exact (IntermediateField.inclusion D.hFK).injective ((algebraMap D.K (w.adicCompletion D.K)).injective hab)
    exact Subtype.ext (hinj (h.trans (map_zero _).symm))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (baseToCompletion (D := D) w (x0 : D.F)) = WithZero.exp m :=
    ⟨WithZero.log _, (WithZero.exp_log hv0).symm⟩
  set M : ℤ := -(max (max (cc : ℤ) 1) (-m)) with hMdef
  have hM0 : M ≤ 0 := by omega
  have hMc : M ≤ -(cc : ℤ) := by omega
  have hM1 : M ≤ -((1 : ℕ) : ℤ) := by omega
  have hMm : M ≤ m := by omega
  let V : Set (GL (Fin D.N) (w.adicCompletion D.K)) := ⋂ a, ⋂ b,
    ({k | Valued.v (k.val a b - (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) a b) ≤ WithZero.exp M} ∩
      {k | Valued.v (k⁻¹.val a b - (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) a b) ≤ WithZero.exp M})
  have hVo : IsOpen V := by
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => IsOpen.inter ?_ ?_
    · exact (ArtinGaloisProofs.LevelSubgroupCompactOpen.clopen_le (D := D) w M).isOpen.preimage
        ((Units.continuous_val.matrix_elem a b).sub continuous_const)
    · exact (ArtinGaloisProofs.LevelSubgroupCompactOpen.clopen_le (D := D) w M).isOpen.preimage
        ((Units.continuous_coe_inv.matrix_elem a b).sub continuous_const)
  have h1V : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ V := by
    simp only [V, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq, inv_one, Units.val_one, sub_self, map_zero]
    exact fun _ _ => ⟨zero_le', zero_le'⟩
  have hVsub : V ⊆ (LocalLevelFactor₂ (n := n) hcc w : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
    intro k hk
    simp only [V, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq] at hk
    have hGO : k ∈ IntegralGeneralLinear₃ D w := ⟨fun a b => v_sub_one_le a b hM0 (hk a b).1, fun a b => v_sub_one_le a b hM0 (hk a b).2⟩
    have hoff : ∀ (a b : Fin D.N) (r : ℤ), M ≤ r → a ≠ b → Valued.v (k.val a b) ≤ WithZero.exp r := by
      intro a b r hr hab
      have := (hk a b).1
      rw [Matrix.one_apply_ne hab, sub_zero] at this
      exact this.trans (WithZero.exp_le_exp.2 hr)
    refine ⟨fun _ => ⟨hGO.1, hGO.2, fun a b => ⟨x0, hx0, ?_⟩⟩, fun _ => ⟨hGO, fun a b hab => ?_⟩,
      fun _ => ⟨hGO, fun a b hab => ?_⟩, fun _ => hGO⟩
    · rw [hm]; exact (hk a b).1.trans (WithZero.exp_le_exp.2 hMm)
    · refine hoff a b _ hMc ?_
      intro he; subst he; split_ifs at hab <;> omega
    · refine hoff a b _ hM1 ?_
      intro he; subst he; split_ifs at hab <;> omega
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hVo.mem_nhds h1V) hVsub)

end lv

theorem nebentypusLevelIsLevel_of_mixedPlaceCoprimeLevel (hMF : MixedPlaceCoprimeLevel) : NebentypusLevelIsLevel := by
  intro J D c n j cc Mx S hOK hMx hpl hcc hNeb κ hκ
  obtain ⟨J', hJ'o, hJ'⟩ := hNeb J D c n j cc hcc
  refine ⟨LocalLevelFactor₂ (n := n) hcc, J', fun w => ⟨isOpen_localLevelFactor hcc w, fun k hk => mem_maximalCompact_of_mem_integralGL (mem_GO_of_mem_Cw hk), hJ'o w⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply le_antisymm (fun k hk => mem_maximalCompact_of_mem_integralGL (mem_GO_of_mem_Cw hk))
    intro k hk
    have hGO := mem_GO_of_mem_KO hk
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => hGO⟩
    · have hin : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w := ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun x hx => Or.inl (Or.inl hx.1)) h
      exact (hMF J D n Mx S hMx hpl w hin hw).2.2 hGO
    · exact absurd h (hMF J D n Mx S hMx hpl w (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun x hx => Or.inl (Or.inr hx)) h) hw).1
    · exact absurd h (hMF J D n Mx S hMx hpl w (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun x hx => Or.inr hx) h) hw).2.1
  · obtain ⟨w, hw, htf⟩ := hOK.2
    refine ⟨w, fun g hg hfin => ?_⟩
    obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    exact htf g (hg.1 hw) m hm hgm
  · intro g; exact mem_levelSubgroup₄ hcc g
  · intro u hu
    apply hκ
    apply hJ' u.1 u.2
    intro w hw
    by_cases hw1 : w ∈ auxiliaryObject₂ D.K (S \ Mx)
    · exact hu w hw1
    · exfalso
      have hin : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w := ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun x hx => by
        rcases hx with hx | hx
        exacts [Or.inl (Or.inr hx), Or.inr hx]) hw
      obtain ⟨hnP, hnR, -⟩ := hMF J D n Mx S hMx hpl w hin hw1
      obtain ⟨v, hv | hv, hov⟩ := hw
      · exact hnP ⟨v, hv, hov⟩
      · exact hnR ⟨v, hv, hov⟩

end ArtinGaloisProofs.LevelComplexHeckeMatrices
