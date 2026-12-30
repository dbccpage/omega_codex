import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open CMBaseChange (IsTemperedAlmostEverywhere₃ Tp)
noncomputable section
namespace TotallyRealModularity.PairingOfInductions
def tr (F : Fld) [NumberField F] (s : Pl F → Multiset ℂ) (P : Ideal Zb) : ℂ :=
  if hP : P.IsMaximal then (s (pl F P hP)).sum else 0
theorem max_smul {P : Ideal Zb} (g : G) (h : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
theorem place_smul_eq_of_mem_gal₂ {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ Gal F)
    (hQ : (g • P).IsMaximal) : pl F (g • P) hQ = pl F P hP :=
  IsDedekindDomain.HeightOneSpectrum.ext (Same.under ⟨g, hg, rfl⟩).symm
theorem tr_inv {F : Fld} [NumberField F] (s : Pl F → Multiset ℂ) (g : G) (hg : g ∈ Gal F) (P : Ideal Zb) :
    tr F s (g • P) = tr F s P := by
  by_cases hP : P.IsMaximal
  · have hQ := max_smul g hP
    rw [tr, tr, dif_pos hP, dif_pos hQ, place_smul_eq_of_mem_gal₂ hP hg hQ]
  · have hQ : ¬ (g • P).IsMaximal := fun h => hP (by simpa using max_smul g⁻¹ h)
    rw [tr, tr, dif_neg hP, dif_neg hQ]
section
variable {k K : Fld} {p q : ∀ P : Ideal Zb, P.IsMaximal → Prop}
theorem ae_and (a : AlmostAllDegreeOnePlaces K p) (b : AlmostAllDegreeOnePlaces K q) : AlmostAllDegreeOnePlaces K fun P hP => p P hP ∧ q P hP := by
  obtain ⟨B, hB⟩ := a
  obtain ⟨C, hC⟩ := b
  exact ⟨B ∪ C, fun P hP ho hd => ⟨hB P hP (fun r h => ho r (Finset.mem_union_left _ h)) hd,
    hC P hP (fun r h => ho r (Finset.mem_union_right _ h)) hd⟩⟩
theorem ae_up (h : k ≤ K) (a : AlmostAllDegreeOnePlaces k p) : AlmostAllDegreeOnePlaces K p := by
  obtain ⟨B, hB⟩ := a
  exact ⟨B, fun P hP ho hd => hB P hP ho (hd.trans (Gal_anti h))⟩
theorem ae_mono (a : AlmostAllDegreeOnePlaces K p) (f : ∀ P hP, Dec P ≤ Gal K → p P hP → q P hP) : AlmostAllDegreeOnePlaces K q := by
  obtain ⟨B, hB⟩ := a
  exact ⟨B, fun P hP ho hd => f P hP hd (hB P hP ho hd)⟩
end
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem unit_s {π : Cusp K (Fin 2)} (h : π.Unitary) : AutomorphicTensorProduct.Unit ({cf π two_pos} : Isob K) := fun c hc => by
  rw [Multiset.mem_singleton] at hc
  subst hc
  exact h
theorem sum_satake_eq_trace_of_matching {s : Pl F → Multiset ℂ} {π : Cusp K (Fin 2)} (w : WeightTwoMatchingOverCM F s π) :
    AlmostAllDegreeOnePlaces K fun P hP => (sI ({cf π two_pos} : Isob K) P hP).sum = tr F s P :=
  ae_mono w.2.2.2 fun P hP _ m => by
    have e : sI ({cf π two_pos} : Isob K) P hP = AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) := by simp [sI, satI]
    rw [e, m.2, tr, dif_pos hP]
theorem satI_replicate (r : ℕ) (c : CF K) (v : AutomorphicTensorProduct.Pl K) :
    satI (Multiset.replicate r c) v = r • satI {c} v := by
  induction r with
  | zero => simp [satI]
  | succ n ih =>
    rw [Multiset.replicate_succ, succ_nsmul, add_comm, ← ih]
    simp [satI, Multiset.cons_bind]
theorem tempered_of_le_isobaric {X Y : Isob K} (l : X ≤ Y) (h : IsTemperedAlmostEverywhere₃ Y) : IsTemperedAlmostEverywhere₃ X :=
  h.mono fun v t => ⟨fun π hπ => t.1 π (Multiset.mem_of_le l hπ), fun α hα => t.2 α (by
    obtain ⟨π, h1, h2⟩ := Multiset.mem_bind.1 hα
    exact Multiset.mem_bind.2 ⟨π, Multiset.mem_of_le l h1, h2⟩)⟩
theorem tempered_replicate {c : CF K} (r : ℕ) (h : IsTemperedAlmostEverywhere₃ {c}) : IsTemperedAlmostEverywhere₃ (Multiset.replicate r c) :=
  h.mono fun v t => ⟨fun π hπ => by
    rw [Multiset.eq_of_mem_replicate hπ]
    exact t.1 c (Multiset.mem_singleton_self c), fun α hα => by
    rw [satI_replicate] at hα
    exact t.2 α (Multiset.mem_of_mem_nsmul hα)⟩
theorem sum_sI_replicate (r : ℕ) (c : CF K) (P : Ideal Zb) (hP : P.IsMaximal) :
    (sI (Multiset.replicate r c) P hP).sum = (r : ℂ) * (sI {c} P hP).sum := by
  have e : sI (Multiset.replicate r c) P hP = r • sI {c} P hP := satI_replicate r c _
  rw [e, Multiset.sum_nsmul, nsmul_eq_mul]
theorem ipI_singleton_left₂ (c : CF K) (B : Isob K) : ipI {c} B = B.count c := by simp [ipI]
theorem ipI_singleton_right (A : Isob K) (c : CF K) : ipI A {c} = A.count c := by
  rw [BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_symm, ipI_singleton_left₂]
end
section
variable {F K₁ K₂ : Fld}
theorem gal_top (g₁ : GalOver F K₁) (g₂ : GalOver F K₂) : GalOver K₂ (K₁ ⊔ K₂) :=
  ⟨le_sup_right, fun x hx h hh => mem_Gal_sup.2
    ⟨g₁.2 x (Gal_anti g₂.1 hx) h (mem_Gal_sup.1 hh).1,
      mul_mem (mul_mem hx (mem_Gal_sup.1 hh).2) (inv_mem hx)⟩⟩
theorem gal_sup (g₁ : GalOver F K₁) (g₂ : GalOver F K₂) : GalOver F (K₁ ⊔ K₂) :=
  ⟨g₁.1.trans le_sup_left, fun x hx h hh => mem_Gal_sup.2
    ⟨g₁.2 x hx h (mem_Gal_sup.1 hh).1, g₂.2 x hx h (mem_Gal_sup.1 hh).2⟩⟩
theorem relfinrank_sup_eq_of_disjoint [FiniteDimensional ℚ K₁] [FiniteDimensional ℚ (K₁ ⊔ K₂ : Fld)] (g₁ : GalOver F K₁)
    (h2 : F ≤ K₂) (d : LinearlyDisjointFromGalois F K₂ K₁) : K₂.relfinrank (K₁ ⊔ K₂) = F.relfinrank K₁ := by
  rw [(relfinrank_eq (le_sup_right : K₂ ≤ K₁ ⊔ K₂)).1, (relfinrank_eq g₁.1).1, Gal_sup,
    Subgroup.inf_relIndex_right]
  let N : Subgroup (Gal F) := (Gal K₁).subgroupOf (Gal F)
  have : N.Normal := ⟨fun n hn x => by
    have := g₁.2 x x.2 n hn
    simpa [N, Subgroup.mem_subgroupOf] using this⟩
  let f : Gal K₂ →* Gal F ⧸ N := (QuotientGroup.mk' N).comp (Subgroup.inclusion (Gal_anti h2))
  have sf : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨h, hh, e⟩ := d x x.2
    refine ⟨⟨h, hh⟩, QuotientGroup.eq.2 ?_⟩
    simpa [N, Subgroup.mem_subgroupOf] using e
  have ker : f.ker = (Gal K₁).subgroupOf (Gal K₂) := by
    ext x
    simp [f, MonoidHom.mem_ker, N, Subgroup.mem_subgroupOf]
  show ((Gal K₁).subgroupOf (Gal K₂)).index = N.index
  rw [← ker, Subgroup.index_ker, MonoidHom.range_eq_top.2 sf, Subgroup.card_top, Subgroup.index_eq_card]
end
theorem weakBaseChange_unique_of_tempered (T : TrEq) (Tb : BaseChangeInductionTraces) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {X : Isob F}
    {Y Y' : Isob K} (hX : IsTemperedAlmostEverywhere₃ X) (u : AutomorphicTensorProduct.Unit Y) (u' : AutomorphicTensorProduct.Unit Y') (b : WBC h X Y) (b' : WBC h X Y') : Y = Y' := by
  obtain ⟨t, s⟩ := (Tb F K h X Y).1 b
  obtain ⟨t', s'⟩ := (Tb F K h X Y').1 b'
  exact T K Y Y' u u' (t hX) (t' hX) (ae_mono (ae_and s s') fun P hP _ e => by rw [e.1, e.2])
theorem pairOf' (hA : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hJ : CyclicBaseChange.Adj) (T : TrEq) (Tb : BaseChangeInductionTraces) : Pair := by
  intro F K₁ K₂ K _ _ _ _ _ _ _ _ s g₁ g₂ π₁ π₂ π A₁ A₂ e dj w₁ w₂ w u₁ u₂ a₁ a₂
  subst e
  have l₂ : K₂ ≤ K₁ ⊔ K₂ := le_sup_right
  have gK := gal_top g₁ g₂
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inl inferInstance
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
theorem memOf' (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hJ : CyclicBaseChange.Adj) (hF : CyclicBaseChange.BcF) (T : TrEq) (Tb : BaseChangeInductionTraces) : Mem := by
  intro F K _ _ _ _ s g π A c w uA wA cnt
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inl inferInstance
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
end TotallyRealModularity.PairingOfInductions
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
noncomputable section
namespace TotallyRealModularity.PairingOfInductions
theorem cf_injective_rank_two {F : Fld} [NumberField F] {ρ ρ' : Cusp F (Fin 2)} (h : cf ρ two_pos = cf ρ' two_pos) : ρ = ρ' := by
  have := congrArg Subtype.val h
  simpa using this
theorem exists_count_eq_one_of_ipI_eq_one₂ {K : Fld} [NumberField K] {A B : Isob K} (h : ipI A B = 1) : ∃ a ∈ A, B.count a = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [ipI] at h
  | cons a A ih =>
    have e : ipI (a ::ₘ A) B = B.count a + ipI A B := by simp [ipI]
    rw [e] at h
    by_cases c : B.count a = 1
    · exact ⟨a, Multiset.mem_cons_self a A, c⟩
    · obtain ⟨x, hx, hc⟩ := ih (by omega)
      exact ⟨x, Multiset.mem_cons_of_mem hx, hc⟩
theorem exists_Z {F : Fld} [NumberField F] (good : Pl F → Prop) (s : Pl F → Multiset ℂ) (A : Isob F)
    (h : ∀ c ∈ A, ∀ ρ : Cusp F (Fin 2), c = cf ρ two_pos → QuaternionJacquetLanglands.IsWeightTwo ρ →
      ∃ P hP, good (pl F P hP) ∧ ¬ SphericalWithParameterAt F s ρ P hP) :
    ∃ Z : Finset (Ideal Zb), (∀ P ∈ Z, ∃ hP, good (pl F P hP)) ∧ ∀ c ∈ A, ∀ ρ : Cusp F (Fin 2),
      c = cf ρ two_pos → QuaternionJacquetLanglands.IsWeightTwo ρ → ∃ P ∈ Z, ∃ hP, ¬ SphericalWithParameterAt F s ρ P hP := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | cons a A ih =>
    obtain ⟨Z, z1, z2⟩ := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    by_cases e : ∃ ρ : Cusp F (Fin 2), a = cf ρ two_pos ∧ QuaternionJacquetLanglands.IsWeightTwo ρ
    · obtain ⟨ρ, rfl, wρ⟩ := e
      obtain ⟨P, hP, gd, nm⟩ := h _ (Multiset.mem_cons_self _ _) ρ rfl wρ
      refine ⟨insert P Z, fun Q hQ => ?_, fun c hc ρ' e w' => ?_⟩
      · rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact ⟨hP, gd⟩
        · exact z1 Q hQ
      · rcases Multiset.mem_cons.1 hc with rfl | hc
        · obtain rfl := cf_injective_rank_two e
          exact ⟨P, Finset.mem_insert_self _ _, hP, nm⟩
        · obtain ⟨Q, hQ, r⟩ := z2 c hc ρ' e w'
          exact ⟨Q, Finset.mem_insert_of_mem hQ, r⟩
    · refine ⟨Z, z1, fun c hc ρ' e' w' => ?_⟩
      rcases Multiset.mem_cons.1 hc with rfl | hc
      · exact (e ⟨ρ', e', w'⟩).elim
      · exact z2 c hc ρ' e' w'
theorem egcOf' (hA : TotallyRealFunctoriality.WeakInductionRealOrCM) (hPr : Pair) (hM : Mem) (hE : ExactnessAtSplitPlacesAndInfinity) : EGc := by
  intro F _ _ good s _ ⟨Y, fY, gY, H⟩
  obtain ⟨K₁, _, _, π₁, g₁, d₁, w₁, -, E₁⟩ := H Y ∅ fY gY (by simp)
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inl inferInstance
  obtain ⟨A₁, u₁, a₁⟩ := hA F K₁ g₁.1 tF (Or.inr inferInstance) {cf π₁ two_pos} (unit_s w₁.1)
  by_contra nm
  have bad : ∀ c ∈ A₁, ∀ ρ : Cusp F (Fin 2), c = cf ρ two_pos → QuaternionJacquetLanglands.IsWeightTwo ρ →
      ∃ P hP, good (pl F P hP) ∧ ¬ SphericalWithParameterAt F s ρ P hP := fun c _ ρ _ wρ => by
    by_contra hn
    push Not at hn
    exact nm ⟨ρ, wρ, hn⟩
  obtain ⟨Z, z1, z2⟩ := exists_Z good s A₁ bad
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
  obtain ⟨c, hc, cnt⟩ := exists_count_eq_one_of_ipI_eq_one₂ (hPr F K₁ K₂ _ s g₁ g₂ π₁ π₂ π A₁ A₂ rfl dj w₁ w₂ w u₁ u₂ a₁ a₂)
  have c2 : c ∈ A₂ := Multiset.count_pos.1 (by omega)
  obtain ⟨ρ, rfl, wρ, ex⟩ := hE F K₂ g₂ π₂ A₂ c w₂.1 u₂ a₂ c2 (hM F K₂ s g₂ π₂ A₂ c w₂ u₂ a₂ cnt) w₂.2.2.1
  obtain ⟨P, hZ, hP, nM⟩ := z2 _ hc ρ rfl wρ
  obtain ⟨sp, e⟩ := ex P hP fun x hx => ⟨(L P hZ x hx).1, ((L P hZ x hx).2 (max_smul x hP)).1⟩
  have m := (L P hZ 1 (one_mem _)).2
  rw [one_smul] at m
  exact nM ⟨sp, e.trans (m hP).2⟩
end TotallyRealModularity.PairingOfInductions
namespace TotallyRealModularity
theorem pairOf : PairOf := fun a b j t tb => PairingOfInductions.pairOf' a b j t tb
theorem memOf : MemOf := fun _ b j f t tb => PairingOfInductions.memOf' b j f t tb
theorem egcOf : EGcOfInductionAndExactness := fun a p m e => PairingOfInductions.egcOf' a p m e
end TotallyRealModularity
end
end
