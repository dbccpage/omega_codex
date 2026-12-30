import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
open TotallyRealModularity (pl SphericalWithParameterAt WeightTwoMatchingOverCM sI PotentialModularityGaloisCM AlmostAllDegreeOnePlaces)
open TotallyRealModularity.PairingOfInductions (tr tr_inv sum_satake_eq_trace_of_matching unit_s gal_top gal_sup relfinrank_sup_eq_of_disjoint ae_and ae_up ae_mono ipI_singleton_left₂ ipI_singleton_right tempered_replicate sum_sI_replicate max_smul
  exists_count_eq_one_of_ipI_eq_one₂)
noncomputable section
namespace ModularityOverCMFields.DescentOverCMBase
theorem rank_s {F : Fld} [NumberField F] (c : CF F) : AutomorphicTensorProduct.rank ({c} : Isob F) = c.rk := by
  rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
theorem pairC (hA : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hJ : CyclicBaseChange.Adj) (T : TotallyRealModularity.TrEq) (Tb : TotallyRealModularity.BaseChangeInductionTraces) {F K₁ K₂ K : Fld} [NumberField F]
    [IsCMField F] [NumberField K₁] [IsCMField K₁] [NumberField K₂] [IsCMField K₂] [NumberField K] [IsCMField K]
    (s : TotallyRealModularity.Pl F → Multiset ℂ) (g₁ : GalOver F K₁) (g₂ : GalOver F K₂) (π₁ : Cusp K₁ (Fin 2)) (π₂ : Cusp K₂ (Fin 2))
    (π : Cusp K (Fin 2)) (A₁ A₂ : Isob F) (e : K = K₁ ⊔ K₂) (dj : LinearlyDisjointFromGalois F K₂ K₁) (w₁ : WeightTwoMatchingOverCM F s π₁) (w₂ : WeightTwoMatchingOverCM F s π₂)
    (w : WeightTwoMatchingOverCM F s π) (u₁ : AutomorphicTensorProduct.Unit A₁) (u₂ : AutomorphicTensorProduct.Unit A₂) (a₁ : IsWeakAutomorphicInduction g₁.1 {cf π₁ two_pos} A₁)
    (a₂ : IsWeakAutomorphicInduction g₂.1 {cf π₂ two_pos} A₂) : ipI A₁ A₂ = 1 := by
  subst e
  have l₂ : K₂ ≤ K₁ ⊔ K₂ := le_sup_right
  have gK := gal_top g₁ g₂
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  have c2 : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K₂ := Or.inr inferInstance
  have cK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ (K₁ ⊔ K₂ : Fld) := Or.inr inferInstance
  obtain ⟨B, uB, bB⟩ := hB F K₂ g₂.1 tF c2 A₁ u₁
  obtain ⟨C, uC, aC⟩ := hA K₂ _ l₂ c2 cK {cf π two_pos} (unit_s w.1)
  obtain ⟨D, uD, bD⟩ := hB K₂ _ l₂ c2 cK {cf π₂ two_pos} (unit_s w₂.1)
  obtain ⟨t1, -, s1⟩ := (Tb F K₁ g₁.1 A₁ {cf π₁ two_pos}).2 a₁
  have S1 := s1 g₁ (tr F s) (tr_inv s) (sum_satake_eq_trace_of_matching w₁)
  obtain ⟨t2, -, s2⟩ := (Tb K₂ _ l₂ C {cf π two_pos}).2 aC
  have S2 := s2 gK (tr F s) (fun x hx => tr_inv s x (Gal_anti g₂.1 hx)) (sum_satake_eq_trace_of_matching w)
  obtain ⟨t3, s3⟩ := (Tb F K₂ g₂.1 A₁ B).1 bB
  obtain ⟨t4, s4⟩ := (Tb K₂ _ l₂ {cf π₂ two_pos} D).1 bD
  have BC : B = C := T K₂ B C uB uC (t3 (t1 w₁.2.1)) (t2 w.2.1) <|
    ae_mono (ae_and (ae_and (ae_up g₂.1 S1) S2) s3) fun P hP hd e => by
      have iff : Dec P ≤ Gal (K₁ ⊔ K₂) ↔ Dec P ≤ Gal K₁ := by
        rw [Gal_sup]
        exact ⟨fun h => h.trans inf_le_left, fun h => le_inf h hd⟩
      rw [e.2, e.1.1, e.1.2, relfinrank_sup_eq_of_disjoint g₁ g₂.1 (dj), if_congr iff rfl rfl]
  have DE : D = {cf π two_pos} := T _ D _ uD (unit_s w.1) (t4 w₂.2.1) w.2.1 <|
    ae_mono (ae_and (ae_and s4 (sum_satake_eq_trace_of_matching w)) (ae_up l₂ (sum_satake_eq_trace_of_matching w₂))) fun P hP _ e => by
      rw [e.1.1, e.2, e.1.2]
  have j1 := hJ F K₂ g₂.1 A₁ A₂ B {cf π₂ two_pos} u₁ u₂ uB (unit_s w₂.1) bB a₂
  have j2 := hJ K₂ _ l₂ {cf π₂ two_pos} C D {cf π two_pos} (unit_s w₂.1) uC uD (unit_s w.1) bD aC
  rw [BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_symm, j1, BC, BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_symm, j2, DE, ipI_singleton_left₂]
  simp
theorem weakBaseChange_of_count_eq_one₂ (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hJ : CyclicBaseChange.Adj) (hF : CyclicBaseChange.BcF) (T : TotallyRealModularity.TrEq) (Tb : TotallyRealModularity.BaseChangeInductionTraces) {F K : Fld} [NumberField F]
    [IsCMField F] [NumberField K] [IsCMField K] (s : TotallyRealModularity.Pl F → Multiset ℂ) (g : GalOver F K) (π : Cusp K (Fin 2))
    (A : Isob F) (c : CF F) (w : WeightTwoMatchingOverCM F s π) (uA : AutomorphicTensorProduct.Unit A) (wA : IsWeakAutomorphicInduction g.1 {cf π two_pos} A) (cnt : A.count c = 1) :
    WBC g.1 {c} {cf π two_pos} := by
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  have tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K := Or.inr inferInstance
  obtain ⟨tA, -, ht⟩ := (Tb F K g.1 A {cf π two_pos}).2 wA
  have tpA := tA w.2.1
  have hs := ht g (tr F s) (tr_inv s) (sum_satake_eq_trace_of_matching w)
  have hc : c ∈ A := Multiset.count_pos.1 (by omega)
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hc
  have uc : AutomorphicTensorProduct.Unit {c} := fun x hx => uA x (by simp [Multiset.mem_singleton.1 hx])
  have uA' : AutomorphicTensorProduct.Unit A' := fun x hx => uA x (Multiset.mem_cons_of_mem hx)
  obtain ⟨D, uD, bD⟩ := hB F K g.1 tF tK {c} uc
  obtain ⟨D', uD', bD'⟩ := hB F K g.1 tF tK A' uA'
  have bS : WBC g.1 (c ::ₘ A') (D + D') := by
    simpa using (hF F K g.1).2.1 _ _ _ _ bD bD'
  have uS : AutomorphicTensorProduct.Unit (D + D') := fun x hx => (Multiset.mem_add.1 hx).elim (uD x) (uD' x)
  obtain ⟨tS, sS⟩ := (Tb F K g.1 _ _).1 bS
  have uR : AutomorphicTensorProduct.Unit (Multiset.replicate (F.relfinrank K) (cf π two_pos)) := fun x hx => by
    rw [Multiset.eq_of_mem_replicate hx]
    exact w.1
  have E : D + D' = Multiset.replicate (F.relfinrank K) (cf π two_pos) :=
    T K _ _ uS uR (tS tpA) (tempered_replicate _ w.2.1) <|
      ae_mono (ae_and (ae_and sS (ae_up g.1 hs)) (sum_satake_eq_trace_of_matching w)) fun P hP hd e => by
        rw [e.1.1, e.1.2, if_pos hd, sum_sI_replicate, e.2]
  obtain ⟨m, -, rfl⟩ := Multiset.le_replicate_iff.1 (E ▸ Multiset.le_add_right D D')
  have j := hJ F K g.1 {c} _ _ {cf π two_pos} uc uA uD (unit_s w.1) bD wA
  rw [ipI_singleton_right, ipI_singleton_left₂, cnt, Multiset.count_replicate_self] at j
  subst j
  simpa using bD
theorem existsZ {F : Fld} [NumberField F] (good : TotallyRealModularity.Pl F → Prop) (s : TotallyRealModularity.Pl F → Multiset ℂ) (A : Isob F)
    (h : ∀ c ∈ A, ∀ ρ : Cusp F (Fin 2), c = cf ρ two_pos → ∃ P hP, good (pl F P hP) ∧ ¬ SphericalWithParameterAt F s ρ P hP) :
    ∃ Z : Finset (Ideal Zb), (∀ P ∈ Z, ∃ hP, good (pl F P hP)) ∧ ∀ c ∈ A, ∀ ρ : Cusp F (Fin 2),
      c = cf ρ two_pos → ∃ P ∈ Z, ∃ hP, ¬ SphericalWithParameterAt F s ρ P hP := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | cons a A ih =>
    obtain ⟨Z, z1, z2⟩ := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    by_cases e : ∃ ρ : Cusp F (Fin 2), a = cf ρ two_pos
    · obtain ⟨ρ, rfl⟩ := e
      obtain ⟨P, hP, gd, nm⟩ := h _ (Multiset.mem_cons_self _ _) ρ rfl
      refine ⟨insert P Z, fun Q hQ => ?_, fun c hc ρ' e => ?_⟩
      · rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact ⟨hP, gd⟩
        · exact z1 Q hQ
      · rcases Multiset.mem_cons.1 hc with rfl | hc
        · obtain rfl := TotallyRealModularity.PairingOfInductions.cf_injective_rank_two e
          exact ⟨P, Finset.mem_insert_self _ _, hP, nm⟩
        · obtain ⟨Q, hQ, r⟩ := z2 c hc ρ' e
          exact ⟨Q, Finset.mem_insert_of_mem hQ, r⟩
    · refine ⟨Z, z1, fun c hc ρ' e' => ?_⟩
      rcases Multiset.mem_cons.1 hc with rfl | hc
      · exact (e ⟨ρ', e'⟩).elim
      · exact z2 c hc ρ' e'
theorem weightZero_of_matches_at_good_places (cc : TotallyRealModularity.CentralCharacterFromSatake) (w0 : WeightZeroOrTowerImplication) {F : Fld} [NumberField F] [IsCMField F] (good : TotallyRealModularity.Pl F → Prop) (s : TotallyRealModularity.Pl F → Multiset ℂ)
    (cof : ∀ᶠ v in cofinite, good v) (hs : ∀ᶠ v in cofinite, (s v).prod = 1) (ρ : Cusp F (Fin 2)) (u : ρ.Unitary)
    (hw : ∀ w, ∀ x ∈ ρ.parC w, x = (1, 0) ∨ x = (-1, 0)) (m : ∀ P hP, good (pl F P hP) → SphericalWithParameterAt F s ρ P hP) : W0 ρ := by
  have key : ∀ᶠ v in cofinite, (AutomorphicTensorProduct.sat (ρ.loc v)).prod = 1 := by
    filter_upwards [cof, hs] with v g p
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over F v
    have e' : pl F P hP = v := IsDedekindDomain.HeightOneSpectrum.ext e
    subst e'
    have := (m P hP g).2
    rw [show AutomorphicTensorProduct.sat (ρ.loc (pl F P hP)) = s (pl F P hP) from this]
    exact p
  refine ⟨u, fun w => ?_, cc F 2 ρ two_pos u key⟩
  have := w0 F {cf ρ two_pos} (unit_s u) (rank_s _)
    (key.mono fun v h => by simpa [satI, CF.f, cf] using h)
    (fun w x hx => hw w x (by simpa [TotallyRealFunctoriality.coI, CF.f, cf] using hx)) w
  simpa [TotallyRealFunctoriality.coI, CF.f, cf] using this
end ModularityOverCMFields.DescentOverCMBase
namespace ModularityOverCMFields
open DescentOverCMBase in
theorem egcOf : EGcOf := by
  intro hA hB hJ hF T Tb cc w0 wt ex F _ _ good s cof hs ⟨Y, fY, gY, H⟩
  obtain ⟨K₁, _, _, π₁, g₁, d₁, w₁, -, E₁⟩ := H Y ∅ fY gY (by simp)
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  obtain ⟨A₁, u₁, a₁⟩ := hA F K₁ g₁.1 tF (Or.inr inferInstance) {cf π₁ two_pos} (unit_s w₁.1)
  by_contra nm
  have wA := (wt F K₁ g₁.1 A₁ {cf π₁ two_pos} u₁ (unit_s w₁.1)).2 a₁ fun w x hx => by
    have : x ∈ π₁.parC w := by simpa [TotallyRealFunctoriality.coI, CF.f, cf] using hx
    rw [w₁.2.2.1 w] at this
    simpa using this
  have bad : ∀ c ∈ A₁, ∀ ρ : Cusp F (Fin 2), c = cf ρ two_pos →
      ∃ P hP, good (pl F P hP) ∧ ¬ SphericalWithParameterAt F s ρ P hP := fun c hc ρ e => by
    by_contra hn
    push Not at hn
    subst e
    exact nm ⟨ρ, weightZero_of_matches_at_good_places cc w0 good s cof hs ρ (u₁ _ hc)
      (fun w x hx => wA w x (Multiset.mem_bind.2 ⟨_, hc, hx⟩)) hn, hn⟩
  obtain ⟨Z, z1, z2⟩ := existsZ good s A₁ bad
  have fX : FiniteDimensional ℚ (K₁ ⊔ Y : Fld) := inferInstance
  obtain ⟨K₂, _, _, π₂, g₂, d₂, w₂, L, -⟩ := H (K₁ ⊔ Y) Z fX (gal_sup g₁ gY) z1
  have nK : NumberField (K₁ ⊔ K₂ : Fld) := CharactersWithLocalConditions.nf _
  have cK : IsCMField (K₁ ⊔ K₂ : Fld) := AutomorphicTensorProduct.isCMField_sup K₁ K₂
  have dK : LinearlyDisjointFromGalois F (K₁ ⊔ K₂) Y := fun g hg => by
    obtain ⟨h₁, m₁, e₁⟩ := d₁ g hg
    obtain ⟨h₂, m₂, e₂⟩ := d₂ h₁ (Gal_anti g₁.1 m₁)
    obtain ⟨a, b⟩ := mem_Gal_sup.1 e₂
    refine ⟨h₂, mem_Gal_sup.2 ⟨?_, m₂⟩, ?_⟩
    · simpa using mul_mem m₁ (inv_mem a)
    · simpa [mul_assoc] using mul_mem b e₁
  obtain ⟨π, w⟩ := E₁ (K₁ ⊔ K₂) le_sup_left dK
  obtain ⟨A₂, u₂, a₂⟩ := hA F K₂ g₂.1 tF (Or.inr inferInstance) {cf π₂ two_pos} (unit_s w₂.1)
  have dj : LinearlyDisjointFromGalois F K₂ K₁ := fun g hg => by
    obtain ⟨h, m, e⟩ := d₂ g hg
    exact ⟨h, m, (mem_Gal_sup.1 e).1⟩
  obtain ⟨c, hc, cnt⟩ := exists_count_eq_one_of_ipI_eq_one₂ (pairC hA hB hJ T Tb s g₁ g₂ π₁ π₂ π A₁ A₂ rfl dj w₁ w₂ w u₁ u₂ a₁ a₂)
  have b := weakBaseChange_of_count_eq_one₂ hB hJ hF T Tb s g₂ π₂ A₂ c w₂ u₂ a₂ cnt
  have c2 : c ∈ A₂ := Multiset.count_pos.1 (by omega)
  have rk : AutomorphicTensorProduct.rank ({cf π₂ two_pos} : Isob K₂) = AutomorphicTensorProduct.rank ({c} : Isob F) := (hF F K₂ g₂.1).1 _ _ b
  have r2 : c.rk = 2 := by
    rw [rank_s, rank_s] at rk
    exact rk.symm
  obtain ⟨⟨n, ρ⟩, hn⟩ := c
  obtain rfl : n = 2 := r2
  obtain ⟨P, hZ, hP, nM⟩ := z2 _ hc ρ rfl
  have L1 := L P hZ 1 (one_mem _)
  rw [one_smul] at L1
  have m := L1.2 hP
  have E := (ex F K₂ g₂.1 {cf ρ two_pos} {cf π₂ two_pos} (unit_s (u₁ _ hc)) (unit_s w₂.1) (rank_s _) b P hP).2 L1.1
  have sA : AutomorphicTensorProduct.SphI ({cf π₂ two_pos} : Isob K₂) (pt K₂ P hP).v := fun x hx => by
    obtain ⟨_, h⟩ := m.1
    rw [Multiset.mem_singleton.1 hx]
    exact h
  have sR := E.1 sA
  refine nM ⟨⟨hP, sR _ (Multiset.mem_singleton_self _)⟩, ?_⟩
  have e2 := E.2 sR
  have e3 : AutomorphicTensorProduct.sat (π₂.loc (pt K₂ P hP).v) = AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) := by
    simpa [sI, satI, CF.f, cf] using e2
  exact e3.symm.trans m.2
end ModularityOverCMFields
