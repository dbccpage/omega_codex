import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.FreeQuotient

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {Kq : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V], Subgroup V}
  {W1 O O' : Subgroup Y.Q} {D : Set (MulAut Y.Q)} {k : MulAut Y.Q}
theorem conj_pow_pow_comm {G : Type} [Group G] (q x : G) (a b : ℕ) : (q * x ^ a * q⁻¹) ^ b = (q * x ^ b * q⁻¹) ^ a := by rw [conj_pow, conj_pow, ← pow_mul, ← pow_mul, mul_comm]
def unipotentFixedPointsOff (W1 : Subgroup Y.Q) (D : Set (MulAut Y.Q)) (O : Subgroup Y.Q) : Set Y.Q := {x | x ∉ W1 ∧ ∀ k ∈ D, ∀ m r : ℕ, EqOnHomology O ((pb (k ^ m) - 1) ^ r) 0 →
  ∀ (q : Y.Q) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom O l → l ((k ^ m) (q * x ^ O.index * q⁻¹)) = l (q * x ^ O.index * q⁻¹)}
theorem freeQuotientDegreeTwo_set_isClosed (oW : IsOpen (W1 : Set Y.Q)) (cD : ∀ k ∈ D, Continuous k) : IsClosed (unipotentFixedPointsOff W1 D O) := by
  simp only [unipotentFixedPointsOff, Set.ofPred_and, Set.ofPred_forall]
  have ct : ∀ q : Y.Q, Continuous fun x : Y.Q => q * x ^ O.index * q⁻¹ := fun q => (continuous_const.mul (continuous_pow _)).mul continuous_const
  exact IsClosed.inter oW.isClosed_compl (isClosed_iInter fun k => isClosed_iInter fun hk => isClosed_iInter fun m => isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun q => isClosed_iInter fun l =>
    isClosed_iInter fun hl => isClosed_eq (hl.1.comp ((continuous_coe_pow (cD k hk) m).comp (ct q))) (hl.1.comp (ct q)))
theorem form_pow_apply_conj_pow_eq_of_unipotent (cO : IsOpenCharacteristicSubgroup O) (cO' : IsOpenCharacteristicSubgroup O') (le : O' ≤ O) (c : Continuous k) (vu : IsVirtuallyUnipotentOnLayers (.zpowers k)) (hk : k ∈ D) {x} (hx : x ∈ unipotentFixedPointsOff W1 D O') {a : ℕ} (ha : x ^ a ∈ O) {m r : ℕ} (u : EqOnHomology O ((pb (k ^ m) - 1) ^ r) 0)
    (q : Y.Q) (l : Y.Q → ℂ_[p]) (hl : IsZeroExtendedHom O l) : l ((k ^ m) (q * x ^ a * q⁻¹)) = l (q * x ^ a * q⁻¹) := by
  obtain ⟨n', n0, N', r', u', -⟩ := vu k (Subgroup.mem_zpowers k) O' cO'
  have nO := normal_of_Cr cO
  have nO' := normal_of_Cr cO'
  have := O'.quotient_finite_of_isOpen cO'.1
  have f := form_fixed_of_pow_eq_pow le cO'.1 (s := k ^ n') ((Ke_of_Cr cO c).pow n') ((Ke_of_Cr cO' c).pow n') (a := O'.index) (b := a) O'.index_ne_zero_of_finite (nO.conj_mem _ ha q) (nO'.conj_mem _ (O'.pow_index_mem x) q)
    (conj_pow_pow_comm q x a O'.index) (hx.2 k hk n' r' u' q)
  exact unipotent_fixes_of_pow_fixes c (Ke_of_Cr cO c) u n0 f l hl
theorem unipotentFixedPointsOff_nonempty (h : IsIntersectionPairingFamily I) (q1 : CanonicalFreeQuotientProperties Kq) (q2 : secondFreeQuotientProperty Kq) (t0 : T0) (vf : ClassDiesInFreeQuotient) {X : Subgroup Y.Q → Subgroup Y.Q} (tw : IsSubgroupTower X) (hD : ∀ k ∈ D, IsVirtuallyUnipotentOnLayers (.zpowers k) ∧ HasMultiplier₂ k 1 ∧ PreservesSubgroupFamily X k ∧ PowerHasSingleRoot X k) (cW : IsOpenCharacteristicSubgroup W1) (cO : IsOpenCharacteristicSubgroup O) (le : O ≤ W1)
    (ker : ∀ (P : Type) [Group P] [Finite P] (t : Y.Q →* P), (∀ a : P, a ^ p = 1) → commutator P ≤ .center P → IsLocallyConstant t → W1 ≤ t.ker) {k0} (k0D : k0 ∈ D)
    (rk : ∀ M : ℕ, M ≠ 0 → ∃ l' : Fin 2 → Y.Q → ℂ_[p], (∀ i, IsZeroExtendedHom W1 (l' i)) ∧ LinearIndependent ℂ_[p] fun i => (pb (k0 ^ M) - 1) (l' i)) (um : MovedDualToUniversalNorms X O D) : (unipotentFixedPointsOff W1 D O).Nonempty := by
  have nO := normal_of_Cr cO
  have nW := normal_of_Cr cW
  obtain ⟨tA, -, -⟩ := t0 p Y X O tw cO.1
  have cH : IsClosed (FrattiniTowerIntersection X O : Set Y.Q) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i => (FrattiniTowerStep X O i).isClosed_of_isOpen (tA i).1
  have mq : ∀ q, O.map (MulAut.conj q).toMonoidHom = O := fun q => le_antisymm (by rintro _ ⟨y, hy, rfl⟩; exact nO.conj_mem y hy q) fun y hy => ⟨q⁻¹ * y * q, by simpa using nO.conj_mem y hy q⁻¹, by simp [mul_assoc]⟩
  have nH : (FrattiniTowerIntersection X O).Normal := ⟨fun y hy q => Subgroup.mem_iInf.2 fun i => by
    rw [← (tA i).2.2.2 (MulAut.conj q) (hasMultiplier_conj_one q).1 (tw.2 _ ⟨q, rfl⟩) (mq q)]
    exact ⟨y, Subgroup.mem_iInf.1 hy i, rfl⟩⟩
  have lH : FrattiniTowerIntersection X O ≤ O := iInf_le (fun i => FrattiniTowerStep X O i) 0
  obtain ⟨V, K, nV, nK, oV, cK, lKV, lVO, fq, kl⟩ := exists_layer_freeQuotient_killing_universalNorms q1 q2 cH nH cO.1 lH
  have mz : ∀ k ∈ D, ∀ (n : ℕ), ∀ y ∈ O, (k ^ n) y * y⁻¹ ∈ O := fun k hk n y hy => O.mul_mem ((((Ke_of_Cr cO (hD k hk).2.1.1).pow n).2 y).2 hy) (O.inv_mem hy)
  have kill : ∀ k ∈ D, ∃ n : ℕ, n ≠ 0 ∧ ∀ y ∈ O, ∀ w ∈ K, I O ((k ^ n) y * y⁻¹) w = 0 := fun k hk => by
    obtain ⟨n, n0, hn⟩ := um k hk
    refine ⟨n, n0, fun y hy w hw => ?_⟩
    have hz := mz k hk n y hy
    obtain ⟨f, e⟩ := exists_monoidHom_eq_form (u_ho h cO.1 hz)
    exact kl _ (u_ho h cO.1 hz) (nm_of_universalNorm_subgroupOf cO.1 (u_ho h cO.1 hz) e (hn y hy f ((isPairingDual_iff h cO.1 hz f).2 ⟨1, fun z => by rw [Units.val_one, one_mul, e]⟩))) w hw
  obtain ⟨n0, n00, kl0⟩ := kill k0 k0D
  obtain ⟨l', hl', li⟩ := rk n0 n00
  have c0 := (hD k0 k0D).2.1.1
  have keW := (Ke_of_Cr cW c0).pow n0
  have hm0 : HasMultiplier₂ (k0 ^ n0) 1 := by simpa using hasMultiplier_pow (hD k0 k0D).2.1 n0
  have hv : ∀ i, IsZeroExtendedHom W1 ((pb (k0 ^ n0) - 1) (l' i)) ∧ ∀ b ∈ K, (pb (k0 ^ n0) - 1) (l' i) b = 0 := fun i => by
    refine ⟨?_, fun b hb => ?_⟩
    · have := Ho_aeval_pb (continuous_coe_pow c0 n0) keW (Polynomial.X - 1) (hl' i)
      simpa only [map_sub, Polynomial.aeval_X, map_one] using this
    · simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, LinearMap.funLeft_apply]
      refine sub_eq_zero.2 (form_fixed_of_pairs_zero_with_moved h cO.1 hm0 keW (fun y hy _ => ?_) (l' i) (hl' i))
      have co := (h W1 cW.1).2.2.2.1 O le cO.1 _ (mz k0 k0D n0 y hy)
      rw [co.2.2 b fun y' _ => lVO (lKV (by simpa using nK.conj_mem b hb y'⁻¹))]
      exact finsum_eq_zero_of_forall_eq_zero fun q => kl0 y hy _ (by simpa using nK.conj_mem b hb (q.out : Y.Q)⁻¹)
  obtain ⟨x, hxW, V', lV', e, e0, oV', lKV', hxe, hm⟩ := vf p Y W1 V K (fun i => (pb (k0 ^ n0) - 1) (l' i)) nW nV nK oV cK lKV (lVO.trans le) fq ker li hv
  refine ⟨x, hxW, fun k hk m r u q l hl => ?_⟩
  obtain ⟨n, n1, kn⟩ := kill k hk
  have ck := (hD k hk).2.1.1
  have ke := Ke_of_Cr cO ck
  have hmk : HasMultiplier₂ (k ^ n) 1 := by simpa using hasMultiplier_pow (hD k hk).2.1 n
  have z : ∀ y ∈ O, y ∈ O → I O ((k ^ n) y * y⁻¹) (q * x ^ e * q⁻¹) = 0 := fun y hy _ => by
    have h1 := isForm_comp_of_isOpenInvariant (isForm_padicComplex_comp (u_ho h cO.1 (mz k hk n y hy))) (hasMultiplier_conj_one q).1 (Ke_of_Cr cO (hasMultiplier_conj_one q).1)
    have h2 := hm _ (Ho_indicator_and_eq_zero_of_restrict h1 oV' (lV'.trans lVO)).1 fun b hb => by
      rw [Set.indicator_of_mem (show b ∈ (V' : Set Y.Q) from lKV' hb)]
      simp only [Function.comp_apply, MulAut.conj_apply]
      rw [kn y hy _ (nK.conj_mem b hb q), map_zero]
    rw [Set.indicator_of_mem (show x ^ e ∈ (V' : Set Y.Q) from hxe)] at h2
    exact zC_injective (h2.trans (map_zero _).symm)
  have f2 := form_fixed_of_pow_eq_pow le_rfl cO.1 (s := k ^ n) (ke.pow n) (ke.pow n) (a := e) (b := O.index) e0 (nO.conj_mem _ (O.pow_index_mem x) q) (nO.conj_mem _ (lVO (lV' hxe)) q) (conj_pow_pow_comm q x O.index e)
    (form_fixed_of_pairs_zero_with_moved h cO.1 hmk (ke.pow n) z)
  exact unipotent_fixes_of_pow_fixes ck ke u n1 f2 l hl
theorem universalNorms_statement_of_freeQuotient (q1 : CanonicalFreeQuotientProperties Kq) (q2 : secondFreeQuotientProperty Kq) (pa : IntersectionNumbers) (t0 : T0) (lf : LF) (r1 : R1) (vf : ClassDiesInFreeQuotient) : UnipotentTowerCommonNode := by
  intro p _ Y X D ud W cW um
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  obtain ⟨tw, hD, k0, k0D, k0n⟩ := ud
  have hk0 := hD k0 k0D
  have c0 := hk0.2.1.1
  obtain ⟨O₂, cO₂, n, N, lg, l, hl, li⟩ : ∃ O, IsOpenCharacteristicSubgroup O ∧ ∃ (n : ℕ) (N : _), IsUnipotentLogarithm O (k0 ^ n) N ∧ ∃ l : Fin 2 → Y.Q → ℂ_[p], (∀ i, IsZeroExtendedHom O (l i)) ∧ LinearIndependent ℂ_[p] (N ∘ l) := by
    by_contra hc
    obtain ⟨n, n0, hn⟩ := lf p Y k0 c0 (r1 p Y k0 hk0.2.1 hk0.1 fun O cO n N g l hl li => hc ⟨O, cO, n, N, g, l, hl, li⟩)
    exact k0n n n0 hn
  obtain ⟨N₀, cN₀, ker⟩ := exists_layer_le_ker_of_exponent_class_two Y
  obtain ⟨W1, cW1, sW1⟩ := exists_Cr_subset_of_isOpen Y ((cW.1.inter cO₂.1).inter cN₀.1) ⟨⟨W.one_mem, O₂.one_mem⟩, N₀.one_mem⟩
  have cD : ∀ k ∈ D, Continuous k := fun k hk => (hD k hk).2.1.1
  have ne : ∀ O, IsOpenCharacteristicSubgroup O → O ≤ W1 → (unipotentFixedPointsOff W1 D O).Nonempty := fun O cO le => unipotentFixedPointsOff_nonempty h q1 q2 t0 vf tw hD cW1 cO le (fun P _ _ t a b c y hy => ker P t a b c (sW1 hy).2) k0D
    (fun M M0 => exists_linearIndependent_pullback_pow_sub_one c0 cO₂ cW1 (fun y hy => (sW1 hy).1.2) lg hl li M0) (um O (fun y hy => (sW1 (le hy)).1.1) cO)
  have inf : ∀ {A B : Subgroup Y.Q}, IsOpenCharacteristicSubgroup A → IsOpenCharacteristicSubgroup B → IsOpenCharacteristicSubgroup (A ⊓ B) := fun a b => ⟨a.1.inter b.1, fun k c u hu => ⟨a.2 k c u hu.1, b.2 k c u hu.2⟩⟩
  have mono : ∀ {A B : Subgroup Y.Q}, IsOpenCharacteristicSubgroup A → IsOpenCharacteristicSubgroup B → B ≤ A → unipotentFixedPointsOff W1 D B ⊆ unipotentFixedPointsOff W1 D A := fun {A B} a b le x hx =>
    have := normal_of_Cr a
    ⟨hx.1, fun k hk m r u q l hl => form_pow_apply_conj_pow_eq_of_unipotent a b le (cD k hk) (hD k hk).1 hk hx (A.pow_index_mem x) u q l hl⟩
  have : Nonempty {O : Subgroup Y.Q // IsOpenCharacteristicSubgroup O ∧ O ≤ W1} := ⟨⟨W1, cW1, le_rfl⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun O : {O : Subgroup Y.Q // IsOpenCharacteristicSubgroup O ∧ O ≤ W1} => unipotentFixedPointsOff W1 D O.1)
    (fun A B => ⟨⟨A.1 ⊓ B.1, inf A.2.1 B.2.1, inf_le_left.trans A.2.2⟩, mono A.2.1 (inf A.2.1 B.2.1) inf_le_left, mono B.2.1 (inf A.2.1 B.2.1) inf_le_right⟩)
    (fun O => ne O.1 O.2.1 O.2.2) (fun O => (freeQuotientDegreeTwo_set_isClosed cW1.1 cD).isCompact) fun O => freeQuotientDegreeTwo_set_isClosed cW1.1 cD
  have hx' := Set.mem_iInter.1 hx
  refine ⟨x, fun k hk => ⟨fun e => (hx' ⟨W1, cW1, le_rfl⟩).1 (e ▸ W1.one_mem), fun O₁ a cO₁ ha => ?_⟩⟩
  obtain ⟨m, m0, N', r, u, -⟩ := (hD k hk).1 k (Subgroup.mem_zpowers k) O₁ cO₁
  exact fo_zpowers_sup_of_form_conj_fixed (cD k hk) cO₁ m0 fun q l hl => form_pow_apply_conj_pow_eq_of_unipotent cO₁ (inf cO₁ cW1) inf_le_left (cD k hk) (hD k hk).1 hk (hx' ⟨O₁ ⊓ W1, inf cO₁ cW1, inf_le_right⟩) ha u q l hl
theorem en_of_freeQuotient_pairing (_ : DualsAreNorms) (t0 : T0) (lf : LF) (r1 : R1) (q1 : Q1) (q2 : Q2) (vf : ClassDiesInFreeQuotient) (pa : IntersectionNumbers) : UnipotentTowerCommonNode :=
  universalNorms_statement_of_freeQuotient (Kq := fun p _ V _ _ => IteratedIntegralKernel p V) (fun p _ V _ _ _ s a b => let z := q1 p V s a b; ⟨z.1, z.2.2.1, z.2.2.2.2.2⟩) q2 pa t0 lf r1 vf
theorem universalNorms_statement_of_degree_two (_ : DualsAreNorms) (t0 : T0) (lf : LF) (r1 : R1) (q1 : V.Q1) (q2 : V.Q2) (vf : ClassDiesInFreeQuotient) (pa : IntersectionNumbers) : UnipotentTowerCommonNode :=
  universalNorms_statement_of_freeQuotient (Kq := fun p _ G _ _ => V.DetectingSubgroupsIntersection p G) (fun p _ G _ _ _ s a b => let z := q1 p G s a b; ⟨z.1, z.2.2.1, z.2.2.2.2.2⟩) q2 pa t0 lf r1 vf
end ProPGrothendieck.SO.U
