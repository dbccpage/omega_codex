import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section pull
variable {x y : Pt}
theorem selfTwist_transport_subset {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c)) (D : Multiset (Cl x)) :
    stp x D ⊆ stp y (D.map (pull c.toRingHom)) := by
  rintro p ⟨hp, a, ha, η, kη, ta, n1, hη⟩
  refine ⟨hp, pull c.toRingHom a, Multiset.mem_map_of_mem _ ha, η.comp (Units.map c.toRingHom.toMonoidHom),
    kη.comp (units_map_cont h), by rw [← pull_twist_char, ta], fun e => n1 ?_, ?_⟩
  · ext u
    have := DFunLike.congr_fun e (Units.map c.symm.toRingHom.toMonoidHom u)
    have hu : Units.map c.toRingHom.toMonoidHom (Units.map c.symm.toRingHom.toMonoidHom u) = u := by
      ext; simp
    simp only [MonoidHom.comp_apply, hu, MonoidHom.one_apply] at this
    rw [this]; rfl
  · refine MonoidHom.ext fun u => ?_
    exact DFunLike.congr_fun hη (Units.map c.toRingHom.toMonoidHom u)
theorem map_pull_symm (c : y.K ≃+* x.K) (D : Multiset (Cl x)) :
    (D.map (pull c.toRingHom)).map (pull c.symm.toRingHom) = D := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun a _ => pull_symm c a).trans (Multiset.map_id D)
theorem stp_pull_of_TP {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c)) (D : Multiset (Cl x)) :
    stp y (D.map (pull c.toRingHom)) = stp x D := by
  refine Set.Subset.antisymm ?_ (selfTwist_transport_subset h D)
  have := selfTwist_transport_subset h.symm (D.map (pull c.toRingHom))
  rwa [map_pull_symm] at this
theorem not_noSelfTwist_pull {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c)) {D : Multiset (Cl x)} (hn : ¬ NoSelfTwist D) :
    ¬ NoSelfTwist (D.map (pull c.toRingHom)) := by
  obtain ⟨a, ha, η, kη, t, n1⟩ := not_noSelfTwist hn
  have hs : ¬ NoSelfTwist {a} := fun n => n1 (n a (Multiset.mem_singleton_self a) η kη t)
  exact fun n => st_pull h hs ((noSelfTwist_iff _).1 n _ (Multiset.mem_map_of_mem _ ha))
theorem noSelfTwist_pull {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c)) (D : Multiset (Cl x)) :
    NoSelfTwist (D.map (pull c.toRingHom)) ↔ NoSelfTwist D := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_contra hn; exact not_noSelfTwist_pull h hn n
  · by_contra hn
    have := not_noSelfTwist_pull h.symm hn
    rw [map_pull_symm] at this
    exact this n
theorem generic_pull₂ (C : ℕ) {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := c)) (D : Multiset (Cl x)) :
    (noSelfTwistData C).ω y (D.map (pull c.toRingHom)) = (noSelfTwistData C).ω x D ∧ (noSelfTwistData C).ℓ y (D.map (pull c.toRingHom)) = (noSelfTwistData C).ℓ x D := by
  refine ⟨?_, ?_⟩
  · show (if NoSelfTwist (D.map (pull c.toRingHom)) then 0 else mu (D.map (pull c.toRingHom))) = if NoSelfTwist D then 0 else mu D
    rw [mu_map D _ fun a _ => rank_pull_class h a]
    simp only [noSelfTwist_pull h]
  · show sInf (stp y (D.map (pull c.toRingHom))) = sInf (stp x D)
    rw [stp_pull_of_TP h]
end pull
section self
variable {x y : Pt}
theorem prime_pow_of {G : Type*} [Monoid G] {χ : G} {n : ℕ} (hn : 0 < n) (h : χ ^ n = 1) (h1 : χ ≠ 1) :
    ∃ p i : ℕ, p.Prime ∧ p ≤ n ∧ χ ^ i ≠ 1 ∧ (χ ^ i) ^ p = 1 := by
  have hm : orderOf χ ∣ n := orderOf_dvd_of_pow_eq_one h
  have hm0 : 0 < orderOf χ := Nat.pos_of_dvd_of_pos hm hn
  have hm1 : orderOf χ ≠ 1 := fun e => h1 (orderOf_eq_one_iff.1 e)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hm1
  have hple := (Nat.le_of_dvd hm0 hpd).trans (Nat.le_of_dvd hn hm)
  obtain ⟨i, hi⟩ := hpd
  have i0 : i ≠ 0 := by rintro rfl; omega
  refine ⟨p, i, hp, hple, pow_ne_one_of_lt_orderOf i0 ?_, ?_⟩
  · rw [hi]; have := hp.two_le; have := Nat.pos_of_ne_zero i0; nlinarith
  · rw [← pow_mul, mul_comm, ← hi, pow_orderOf_eq_one]
theorem pow_ind {G : Type*} [Monoid G] (P : G → Prop) (hm : ∀ a b, P a → P b → P (a * b)) {χ : G} (hχ : P χ)
    (i : ℕ) : P (χ ^ (i + 1)) := by
  induction i with
  | zero => rw [zero_add, pow_one]; exact hχ
  | succ i ih => rw [pow_succ]; exact hm _ _ ih hχ
theorem one_of_mul {G : Type*} [Group G] {a b : G} (h : b = a * b) : a = 1 := mul_eq_right.1 h.symm
theorem tw_pow_fix (η : Chr x) {a : Cl x} (t : tw η a = a) (i : ℕ) : tw (η ^ i) a = a := by
  cases i with
  | zero => have e : η ^ 0 = 1 := pow_zero η
            rw [e, tw_one]
  | succ i => exact pow_ind (G := Chr x) (fun χ => tw χ a = a)
                (fun b c hb hc => by show tw (b * c) a = a; rw [← tw_tw, hc, hb]) t i
theorem exists_mem_stp_le_mu_of_not_noSelfTwist {D : Multiset (Cl x)} (hD : AllCuspidal D) (hn : ¬ NoSelfTwist D) : ∃ p ∈ stp x D, p ≤ mu D := by
  obtain ⟨a, ha, η, kη, t, n1⟩ := not_noSelfTwist hn
  have pos := Cu.pos (hD a ha)
  have e : η ^ dm a = 1 := by
    have := cc_tw (a := a) kη pos
    rw [t] at this
    exact one_of_mul (G := Chr x) this
  obtain ⟨p, i, hp, hle, h1, h2⟩ := prime_pow_of (G := Chr x) pos e n1
  refine ⟨p, ⟨hp, a, ha, η ^ i, kη.pow i, tw_pow_fix η t i, h1, h2⟩, hle.trans ?_⟩
  have h3 : dm a ≤ dm a ^ 2 := Nat.le_self_pow (by norm_num) _
  exact h3.trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun a => dm a ^ 2) ha))
theorem mu_bind_lt {d : ℕ} (hd : d.Prime) {ξ : Chr x} (B : Cl x → Multiset (Cl y)) (N : Chr x → Chr y)
    (hB : ∀ a, Cu a → AllCuspidal (B a) ∧ rk (B a) = dm a ∧ ∀ χ : Chr x, Continuous χ → B (tw χ a) = (B a).map (tw (N χ)))
    (hbr : ∀ a, Cu a → tw ξ a = a → ∀ b ∈ B a, dm a = d * dm b) {S : Multiset (Cl x)} (hS : AllCuspidal S) {a : Cl x}
    (ha : a ∈ S) (hfix : tw ξ a = a) : mu (S.bind B) < mu S := by
  have hlt := mu_lt_dm_sq_of_tw_eq hd B N hB hbr (hS a ha) hfix
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [mu_bind, Multiset.map_cons, Multiset.sum_cons]
  show _ < ((a ::ₘ S').map fun a => dm a ^ 2).sum
  rw [Multiset.map_cons, Multiset.sum_cons]
  have : (S'.map fun a => mu (B a)).sum ≤ (S'.map fun a => dm a ^ 2).sum :=
    Multiset.sum_map_le_sum_map _ _ fun c hc => by
      have := mu_le_rk (B c); rwa [(hB c (hS c (Multiset.mem_cons_of_mem hc))).2.1] at this
  omega
end self
section up
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem qc_up (h : k ≤ k') {C : ℕ} {w : Pl k'} (hq : ResidueCardCongruentOne₂ C (und h w)) : ResidueCardCongruentOne₂ C w := by
  intro c c0 cC cop
  obtain ⟨e, -⟩ := absNorm_eq_absNorm_placeUnder_pow h w
  have hf : fd h w ≠ 0 := fun h0 => by
    have := one_lt_absNorm w
    rw [e, h0, pow_zero] at this; exact lt_irrefl _ this
  rw [e] at cop ⊢
  have cop' := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hf) _ _).1 cop
  have d2 : Ideal.absNorm (und h w).asIdeal - 1 ∣ Ideal.absNorm (und h w).asIdeal ^ fd h w - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Ideal.absNorm (und h w).asIdeal) 1 (fd h w)
  exact (hq c c0 cC cop').trans d2
theorem unitary_galoisConj {A : Isob k} (hA : Unit A) (σ : k ≃+* k) : Unit (cjI σ A) := fun π m => by
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
  exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (hA ρ hρ) σ
variable [IsCMField k] [IsCMField k']
theorem complexConj_fixed_of_isWeakBaseChange (I : In) (h : k ≤ k') {A : Isob k} {A' : Isob k'} (uA' : Unit A') (w : WBC h A A')
    (hc : cjI (IsCMField.complexConj k).toRingEquiv A = A) : cjI (IsCMField.complexConj k').toRingEquiv A' = A' := by
  have e := ((I.wops k k' h A A A' A').2 w).2.2.2.2.1 (IsCMField.complexConj k).toRingEquiv
    (IsCMField.complexConj k').toRingEquiv fun a => conj_incl h a
  rw [hc] at e
  exact isWeakBaseChange_unique I (unitary_galoisConj uA' _) uA' e w
omit [IsCMField k'] [NumberField k'] in
theorem isobaricSupport_conjPlace (I : In) {A : Isob k} (hc : cjI (IsCMField.complexConj k).toRingEquiv A = A) (w : Pl k)
    {f : (ptV k (cv w)).K ≃+* (ptV k w).K} (hf : IsSplitCompletionIso (IsCMField.complexConj k).toRingEquiv.toRingHom (cv w) w f)
    (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := f)) : isobaricSupport A (cv w) = (isobaricSupport A w).map (pull f.toRingHom) := by
  conv_lhs => rw [← hc]
  rw [isobaricSupport, isobaricSupport, BaseChangeAndInduction.cjI, Multiset.map_bind]
  simp only [Multiset.bind, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun ρ _ => ?_)
  have e1 := ((I.glob k ρ.rk ρ.f w ρ.2).2.2.2.2.2.2.2.2.1 (IsCMField.complexConj k).toRingEquiv).2 _ f hf
  have pos : 0 < dm (localComponentClass ρ.f w) := by rw [(I.glob k ρ.rk ρ.f w ρ.2).2.2.2.1]; exact ρ.2
  show supp (localComponentClass (ρ.f.cj _) (cv w)) = _
  rw [e1]
  exact supp_pull tp pos
omit [IsCMField k'] [NumberField k'] in
theorem noSelfTwistData_om_lp_conjPlace (I : In) (C : ℕ) {A : Isob k} (hc : cjI (IsCMField.complexConj k).toRingEquiv A = A) (w : Pl k) :
    (noSelfTwistData C).om A w = (noSelfTwistData C).om A (cv w) ∧ (noSelfTwistData C).lp A w = (noSelfTwistData C).lp A (cv w) := by
  rcases Multiset.empty_or_exists_mem A with rfl | ⟨π, -⟩
  · have e1 : ∀ u : Pl k, isobaricSupport (0 : Isob k) u = 0 := fun u => by simp [isobaricSupport]
    refine ⟨?_, ?_⟩
    · have e2 : ∀ x : Pt, (noSelfTwistData C).ω x 0 = 0 := fun x => if_pos fun a m => absurd m (Multiset.notMem_zero a)
      show (noSelfTwistData C).ω _ (isobaricSupport 0 w) = (noSelfTwistData C).ω _ (isobaricSupport 0 (cv w))
      rw [e1, e1, e2, e2]
    · have e2 : ∀ x : Pt, stp x 0 = ∅ := fun x => Set.eq_empty_of_forall_notMem fun p hp => by
        obtain ⟨-, a, ha, -⟩ := hp; exact Multiset.notMem_zero a ha
      have e3 : ∀ x : Pt, (noSelfTwistData C).ℓ x 0 = sInf ∅ := fun x => by
        show sInf (stp x 0) = _
        rw [e2]
      show (noSelfTwistData C).ℓ _ (isobaricSupport 0 w) = (noSelfTwistData C).ℓ _ (isobaricSupport 0 (cv w))
      rw [e1, e1, e3, e3]
  · obtain ⟨f, hf⟩ : ∃ f : (ptV k (cv w)).K ≃+* (ptV k w).K, IsSplitCompletionIso (IsCMField.complexConj k).toRingEquiv.toRingHom (cv w) w f :=
      ((I.glob k π.rk π.f w π.2).2.2.2.2.2.2.2.2.1 (IsCMField.complexConj k).toRingEquiv).1
    have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (c := f) := isometry_completion_of_automorphism _ (qv_conjPlace_eq w).symm hf
    obtain ⟨p1, p2⟩ := generic_pull₂ C tp (isobaricSupport A w)
    have e := isobaricSupport_conjPlace I hc w hf tp
    refine ⟨?_, ?_⟩
    · exact ((congrArg ((noSelfTwistData C).ω _) e).trans p1).symm
    · exact ((congrArg ((noSelfTwistData C).ℓ _) e).trans p2).symm
end up
variable (I : In)
include I in
theorem towerInductionHypotheses_noSelfTwistData (C : ℕ) : TowerInductionHypotheses (noSelfTwistData C) where
  pull := fun c h D => generic_pull₂ C h D
  P0 := fun k _ _ R A hI v hv h0 => by
    refine ⟨hI.1 v hv, ?_⟩
    by_contra hn
    obtain ⟨p, ⟨hp, -⟩, hle⟩ := exists_mem_stp_le_mu_of_not_noSelfTwist (cuspidal_isobaricSupport I A v) hn
    have e : (noSelfTwistData C).om A v = mu (isobaricSupport A v) := if_neg hn
    have := hp.pos
    omega
  adm := fun k _ _ R A hk hA hI v hv hpos => by
    have hn : ¬ NoSelfTwist (isobaricSupport A v) := fun n => by
      have e : (noSelfTwistData C).om A v = 0 := if_pos n
      omega
    have e0 : (noSelfTwistData C).om A v = mu (isobaricSupport A v) := if_neg hn
    obtain ⟨p0, hp0, hle⟩ := exists_mem_stp_le_mu_of_not_noSelfTwist (cuspidal_isobaricSupport I A v) hn
    obtain ⟨hpr, a, ha, η, kη, t, n1, hη⟩ := Nat.sInf_mem (s := stp _ (isobaricSupport A v)) ⟨p0, hp0⟩
    have hb : (noSelfTwistData C).lp A v ≤ p0 := Nat.sInf_le hp0
    refine ⟨hpr, by omega, η, kη, hη, n1, fun k' _ _ s σ ξ Cc A' hk' hA' wA e w hw => ?_⟩
    obtain ⟨Bf, hB1, hB2, hB3, hB4, hB5⟩ := I.locBC2 k k' _ s σ ξ Cc hpr hk hk' v w hw
    have hlt := mu_bind_lt hpr (ξ := lch ξ v) Bf (cN Cc.le w) hB2 (fun a ha => (hB5 a ha).2.2) (cuspidal_isobaricSupport I A v) ha
      (by rw [e]; exact t)
    rw [← hB1 A A' hA hA' wA] at hlt
    have : (noSelfTwistData C).om A' w ≤ mu (isobaricSupport A' w) := by
      show (if NoSelfTwist (isobaricSupport A' w) then 0 else mu (isobaricSupport A' w)) ≤ _
      split_ifs <;> omega
    omega
  inv := fun k k' _ _ _ _ d s σ ξ Cc A A' hd hk hk' hA hA' wA R hI =>
    ⟨fun w hw => qc_up Cc.le (hI.1 _ (mem_placesOver_finset_iff.1 hw)), complexConj_fixed_of_isWeakBaseChange I Cc.le hA' wA hI.2⟩
  cv := fun k k' _ _ _ _ d s σ ξ Cc A A' hd hk hk' hA hA' wA R hI v hv w hw =>
    Or.inr (noSelfTwistData_om_lp_conjPlace I C (complexConj_fixed_of_isWeakBaseChange I Cc.le hA' wA hI.2) w)
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
variable (I : In) (F : Fl)
include I F in
theorem term : Term := by
  intro k _ _ hk R S X A hA hR hRS hS fX gX C
  obtain ⟨k₁, _, _, h, A₁, hu₁, T1, hdj1, hS1, hA₁, wA₁, hQ⟩ :=
    grind' I F (towerInductionHypotheses_gq F C) hk R S X A hA hR hRS hS fX gX trivial
  have hAs : Unit (A₁ + BaseChangeAndInduction.cjI (IsCMField.complexConj k₁).toRingEquiv A₁) :=
    hA₁.add (unitary_galoisConj_of_unitary _ hA₁)
  have fX₁ : FiniteDimensional ℚ (X ⊔ k₁ : Fld) := IntermediateField.finiteDimensional_sup X k₁
  have hR' : ∀ v ∈ ovF h R, Split v := fun w hw => split_of_split_placeBelow h w (hR _ (mem_placesOver_finset_iff.1 hw))
  have hRS' : Disjoint (ovF h R) (ovF h S) := Finset.disjoint_left.2 fun w h1 h2 =>
    Finset.disjoint_left.1 hRS (mem_placesOver_finset_iff.1 h1) (mem_placesOver_finset_iff.1 h2)
  obtain ⟨k₂, _, _, h₂, A₂s, hu₂, T2, hdj2, hS2, hA₂s, wA₂s, hP2⟩ :=
    grind' I F (towerInductionHypotheses_noSelfTwistData I C) hu₁ (ovF h R) (ovF h S) (X ⊔ k₁) _ hAs hR' hRS' (conj_stable_placesOver hS) fX₁ (galOver_sup h gX)
      ⟨fun v hv => hQ v (mem_placesOver_finset_iff.1 hv), complexConj_add_complexConj A₁⟩
  obtain ⟨A₂, hle, hA₂, wA₂⟩ := exists_isWeakBaseChange_le I (bct I F) hu₁ T2 (Multiset.le_add_right A₁ _) hAs hA₂s wA₂s
  refine up_trans I T1 fX gX hdj1 hS1 wA₁ ⟨k₂, inferInstance, inferInstance, h₂, A₂, hu₂, T2, hdj2, hS2, hA₂, wA₂,
    fun w hw => ⟨(hP2 w hw).1, (hP2 w hw).2.mono (isobaric_support_mono hle w)⟩⟩
end AutomorphicTensorProduct
end
end
