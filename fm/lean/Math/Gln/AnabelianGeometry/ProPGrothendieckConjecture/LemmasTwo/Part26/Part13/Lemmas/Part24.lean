import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
open Topology
theorem derivedSeries_succ_le_map_of_commutator_le {P : Type} [Group P] {U : Subgroup P} (h : commutator P ≤ U) (n : ℕ) : derivedSeries P (n + 1) ≤ (derivedSeries U n).map U.subtype := by
  induction n with
  | zero => simpa [← MonoidHom.range_eq_map] using h
  | succ n i => rw [derivedSeries_succ, derivedSeries_succ U, Subgroup.map_commutator]; exact Subgroup.commutator_mono i i
theorem eventually_index_dvd_pow_and_derivedSeries_le {G : Type} [Group G] {m : ℕ} (m0 : m ≠ 0) {O : Subgroup G} [O.Normal] (f : O.index ≠ 0) {Q : ℕ → Subgroup G} (h : ∀ q, (Q q).Normal ∧ ∃ e, (Q q).index = q ^ e) (o : O = ⨅ q ∈ m.primeFactors, Q q) :
    ∀ᶠ i in atTop, O.index ∣ m ^ i ∧ derivedSeries G i ≤ O := by
  have := Nat.finite_of_card_ne_zero f
  refine ((eventually_ge_atTop O.index).mono fun i l => ((Nat.dvd_pow_self_iff f m0).2 fun r k => by_contra fun n => ?_).trans (pow_dvd_pow _ l)).and (((eventually_all_finset m.primeFactors (p := fun q i => derivedSeries G i ≤ Q q)).2 fun q k => ?_).mono fun i u => (le_iInf₂ u).trans o.ge)
  · have := Fact.mk (Nat.prime_of_mem_primeFactors k)
    obtain ⟨x, e⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ O) r (Nat.dvd_of_mem_primeFactors k)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have a : x ^ r ∈ O := (QuotientGroup.eq_one_iff _).1 (e ▸ pow_orderOf_eq_one (x : G ⧸ O))
    refine this.out.ne_one (e.symm.trans (orderOf_eq_one_iff.2 ((QuotientGroup.eq_one_iff _).2 (o.ge (Subgroup.mem_iInf.2 fun q => Subgroup.mem_iInf.2 fun j => ?_)))))
    obtain ⟨_, d, b⟩ := h q
    exact (QuotientGroup.eq_one_iff _).1 ((pow_eq_one_iff_of_coprime (((Nat.coprime_primes this.out (Nat.prime_of_mem_primeFactors j)).2 fun z => n (z ▸ j)).pow_right d)).1
      ⟨(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (o.le a) q) j), b ▸ pow_card_eq_one'⟩)
  have := Fact.mk (Nat.prime_of_mem_primeFactors k)
  obtain ⟨_, d, b⟩ := h q
  have : Finite (G ⧸ Q q) := Nat.finite_of_card_ne_zero (b.trans_ne (NeZero.ne _))
  have := (IsPGroup.of_card (G := G ⧸ Q q) b).isNilpotent
  obtain ⟨n, e⟩ := (inferInstance : Group.IsSolvable (G ⧸ Q q))
  exact (eventually_ge_atTop n).mono fun i l x u => (QuotientGroup.eq_one_iff _).1 (e.le (map_derivedSeries_le_derivedSeries (QuotientGroup.mk' _) n ⟨x, derivedSeries_antitone G l u, rfl⟩))
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} {τ : X.P →* Multiplicative ℤ_[p]} {m : X.T.KK}
theorem Lt_Ld_and_surjective_on_inertia (sm : H.InertiaFieldSmooth) (s3 : H.S3) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (h : HasLogarithmicForm X ζ τ m) : IsLeadApproximation X.T X.v X.D ζ (τ.comp (⊤ : Subgroup _).subtype) m 1 ∧ ∃ t ∈ X.TowerInertiaSet X.v, τ t = ofAdd 1 := by
  obtain ⟨c, v1, -, y, k, rfl⟩ := h
  obtain ⟨x, gs⟩ := mk_g1 (X := X)
  obtain ⟨I, hI, cI, -⟩ := sm p X _ _ gs
  obtain ⟨Y, ι, c', i, r, lw⟩ := H.exists_local_inertia_pullbackTower ⊤ sm z gs
  let e := (τ.comp (⊤ : Subgroup _).subtype).comp ι
  have b : IsSmoothWithCoordinate X.v X.D (fx _ (H.pullbackTower₂ X _ c' i).af ⊤) X.x := by
    convert s3 p X _ ⊤ I _ tower_value_normalized cI le_top (fun d o => hI.ge o.1) X.gd.2.2.2.1 using 1
    exact SetLike.ext fun a => (T.L.section12_lemma24 _ a).trans (Iff.trans ⟨fun o d u => let ⟨w, j⟩ := (r ⟨d, trivial⟩).1 (hI.le u); (congrArg (fun t => X.T.af t.1 a) j).symm.trans (o w), fun o d => o _ (hI.ge ((r _).2 ⟨d, rfl⟩))⟩ (tower_mem_fixedField_iff X.T I a).symm)
  have k' : ∀ d : (⊤ : Subgroup Y.Q), ∃ m, (τ.comp (⊤ : Subgroup _).subtype) ⟨(⊤ : Subgroup X.P).subtype.comp ι d, m⟩ = e.comp (⊤ : Subgroup _).subtype d := fun d => ⟨trivial, rfl⟩
  have q : X.v (p ^ 1 * X.D X.x) < 1 := by simpa [X.gd.2.2.1] using (H.val_prime_pos_and_lt_one (tower_value_normalized (X := X))).2
  have ce : Continuous (e.comp (⊤ : Subgroup _).subtype) := (c.comp c').comp continuous_subtype_val
  obtain ⟨ρ, r1, r2⟩ := exists_between q
  have l := H.leafData_logDeriv_kummer_root lw isOpen_univ ce b (H.kummer_root_pullbackTower (O := ⊤) k' k) r1
  rw [pow_one] at l
  obtain ⟨j, f, -, f1, f2⟩ := H.exists_surjective_pow_eq_of_form_ne_zero lw (v1.symm ▸ H.leafData_mono l r2.le)
  refine ⟨H.leafData_of_pullbackTower (O := ⊤) k' (c.comp continuous_subtype_val) (H.leafData_mono l r2.le), ?_⟩
  cases j with
  | zero => exact (f1 (ofAdd 1)).elim fun d o => ⟨_, (r _).2 ⟨d, rfl⟩, (DFunLike.congr_fun f2 d).symm.trans (by simpa using o)⟩
  | succ j => exact absurd (v1 ▸ H.val_le_max_of_leafData_of_pow_dvd lw isOpen_univ (m := 1) b (fun d => by simp [← f2, pow_succ', mul_assoc]) l) (max_lt r2 q).not_ge
theorem killedTowerForSystem_of (sm : H.InertiaFieldSmooth) (s3 : H.S3) (tg : InertiaProPTameLayersGood) (pp : T1.G.PP) (sp : H.TowersLiveOnInertia) (sf : T1.G.FewClassesVanishOnInertia) (tw : T1.G.CellTowerStatement) (hf : T1.G.CellsExist) (pm : T1.G.CellAuxiliaryStatement) : KilledTowerForSystem := by
  intro p hp X ζ hζ N θ c md th zN τ m l n lt lp ln pn n1 cτ lw
  obtain ⟨ld, t, tI, t1⟩ := Lt_Ld_and_surjective_on_inertia sm s3 hζ lt
  let χ : X.P →* Multiplicative (ZMod p) := (AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom).comp τ
  have ek : LevelSubgroupAt τ 1 = χ.ker := SetLike.ext fun d => (H.mem_level_iff_pow_dvd₂ _ _ _).trans (by
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; rfl)
  let U : OpenNormalSubgroup X.P := ⟨⟨LevelSubgroupAt τ 1, H.isOpen_level₃ lt.1 1⟩, show (LevelSubgroupAt τ 1).Normal from ek ▸ inferInstance⟩
  have nt : t ∉ LevelSubgroupAt τ 1 := fun o => PadicInt.irreducible_p.not_dvd_one (by simpa [t1] using (H.mem_level_iff_pow_dvd₂ _ _ _).1 o)
  have ix : (LevelSubgroupAt τ 1).index = p := ((Nat.dvd_prime hp.out).1 (by rw [ek, Subgroup.index_ker]; simpa using Subgroup.card_subgroup_dvd_card χ.range)).resolve_left fun o => nt (Subgroup.index_eq_one.1 o ▸ trivial)
  obtain ⟨O, z, w, zD, zt, zV, Q, q1, q2⟩ := tw p X N θ c U l n md th ⟨ix, fun o => nt (o tI)⟩ lp ln pn (fun d o => ⟨(H.mem_level_iff_pow_dvd₂ _ _ _).2 (cτ d ▸ (H.mem_level_iff_pow_dvd₂ _ _ _).1 o), by rintro _ rfl; simpa using o⟩) fun q a b f o d d' e => by
    obtain ⟨y, u, v⟩ := lw q a b d
    have := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 u f) ((IsLocallyConstant.iff_continuous _).2 o)
    rwa [show y = d' * d⁻¹ from Subtype.ext (v.trans (by rw [← e]; rfl)), MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  have nO : O.toSubgroup.Normal := ⟨fun d o s => (w.2.1 d o).2 s trivial⟩
  have lc : l.Coprime p := (Nat.coprime_primes lp hp.out).2 fun o => ln (o ▸ (dvd_mul_left l 2).mul_right n)
  obtain ⟨i, i1, i2⟩ := (eventually_index_dvd_pow_and_derivedSeries_le (mul_ne_zero lp.ne_zero (by omega)) (have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen; have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient; Subgroup.FiniteIndex.index_ne_zero) (fun q => (q1 q).2) q2).exists
  have pO : ¬ p ∣ O.toSubgroup.relIndex (LevelSubgroupAt τ 1) := fun o => hp.out.not_dvd_mul (hp.out.coprime_iff_not_dvd.1 lc.symm) pn (hp.out.dvd_of_dvd_pow (o.trans i1))
  have tO : t ^ p ∈ O := mem_open_of_tendsto_pow_of_coprime_pow_mem (l := p) (by simpa only [← pow_mul, ← pow_succ', Function.comp_def] using ((tg p X).1 t tI).comp (tendsto_add_atTop_nat 1)) O.isOpen (hp.out.coprime_iff_not_dvd.2 pO)
    (O.toSubgroup.pow_relIndex_mem (by simpa using pow_prime_pow_mem_levelSubgroup τ 1 t))
  obtain ⟨σ, cσ, eσ⟩ := CurveTowers.O.exists_eq_mul_pow_of_pow_dvd_sub (e := τ.comp O.toSubgroup.subtype) (l := 1) (lt.1.comp continuous_subtype_val) continuous_const (k := 1) fun y => by simpa using (H.mem_level_iff_pow_dvd₂ _ _ _).1 (w.1 y.2)
  rw [one_mul] at eσ
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  have e1 : ∀ d : O.toSubgroup, (τ d).toAdd = p * (σ d).toAdd := fun d => by simpa using congrArg toAdd (DFunLike.congr_fun eσ d)
  have σ1 : σ ⟨_, tO⟩ = ofAdd 1 := toAdd.injective (mul_left_cancel₀ p0 ((e1 _).symm.trans (by simp [t1])))
  have ke : ∀ d : O.toSubgroup, σ d = 1 ↔ τ d = 1 := fun d => by rw [← toAdd_eq_zero, ← toAdd_eq_zero, e1, mul_eq_zero, or_iff_right p0]
  obtain ⟨x, gs⟩ := mk_g1 (X := X)
  obtain ⟨I, hI, cI, pI, -⟩ := sm p X _ _ gs
  have l1 : IsLeadApproximation X.T X.v X.D ζ σ (m / p ^ 1) (X.v (m / p ^ 1)) := by
    obtain ⟨Y, ι, c', i, -, lw⟩ := H.exists_local_inertia_pullbackTower O sm hζ gs
    rw [map_div₀, lt.2.1]
    exact H.leafData_of_pullbackTower (V := ⊤) (e' := σ.comp (ι.comp (⊤ : Subgroup _).subtype)) (fun d => ⟨(ι d).2, rfl⟩) cσ (H.leafData_div_prime_pow lw (cσ.comp ((c'.comp continuous_subtype_val).subtype_mk fun d => (ι d).2)) 1
      (H.leafData_pullbackTower (O := ⊤) (fun d => ⟨trivial, DFunLike.congr_fun eσ (ι d)⟩) lw isOpen_univ ld))
  have tI' : t ^ p ∈ I := pow_mem (hI.ge tI) p
  have fin := sf p X O σ _ (I.subgroupOf _) cσ σ1 tI' fun e a b => let ⟨k, d, u, v⟩ := (sp p X ζ O σ hζ cσ _ x _ e _ gs l1 (hI.le tI') a b).exists; ⟨k, d, hI.ge u, v⟩
  let j : σ.ker →* ↥(O.toSubgroup ⊓ τ.ker) := (O.toSubgroup.subtype.comp σ.ker.subtype).codRestrict _ fun d => ⟨d.1.2, (ke _).1 d.2⟩
  have at' : ∀ {R}, T1.G.ForallTowerAutWithCharacter R → R p X c τ I n := fun o => o p X c τ I n (pp p X N θ c md th.1).1 lt.1 cτ cI (fun d u => ⟨hI.ge (decomposition_stabilises_inertia th d (hI.le u)).1, by rintro _ rfl; simpa using u⟩) pI ⟨t, hI.ge tI, t1⟩ pn n1
  obtain ⟨k, k0, N', ce⟩ := at' hf O z w (toAdd.injective (PadicInt.ext_of_toZModPow.1 fun j => by
    rw [toAdd_one, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact mem_open_of_tendsto_pow_of_coprime_pow_mem zt (H.isOpen_level₃ lt.1 j) (lc.pow_right j) (pow_prime_pow_mem_levelSubgroup τ j z))) pO (Set.Finite.of_finite_image (f := (·.comp j)) (fin.subset (by
    rintro _ ⟨f, ⟨a, b⟩, rfl⟩
    exact ⟨a.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun d u => b _ u⟩)) fun f _ g _ o => MonoidHom.ext fun d => DFunLike.congr_fun o ⟨⟨d, d.2.1⟩, (ke _).2 d.2.2⟩)
  obtain ⟨S, sd⟩ := at' pm (O ⊓ ⟨LevelSubgroupAt τ k, H.isOpen_level₃ lt.1 k⟩) z k N' ce
  exact ⟨k, O, S, z, N', k0, w.2.1, w.1, ⟨i + 1, i1.trans (pow_dvd_pow _ i.le_succ), (derivedSeries_succ_le_map_of_commutator_le ((Abelianization.commutator_subset_ker χ).trans ek.ge) i).trans (Subgroup.map_le_iff_le_comap.2 i2)⟩, zD, zt, zV, hI ▸ ce, hI ▸ sd⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
