import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField SymmetricPowerDeduction.AutomorphicData
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
def nf (k : Fld) [NumberField k] [h : IsTotallyReal k] : SymmetricPowerDeduction.TotallyRealSubfield := ⟨k, inferInstance, h⟩
lemma rr {E} (φ : W0.Fam E) (v) : reP φ v = φ (.inr v) := Multiset.map_id' _
lemma eq_restrict_of_transportedLocalInvariant (h : k ≤ k') {φ : Fam k} {φ' : Fam k'}
    (H : ∀ t (Q : Ideal Zb), Q.IsMaximal → ∀ g ∈ Gal k', TransportedLocalInvariant φ' t Q g = TransportedLocalInvariant φ t Q g) {v w} (o : PlaceLiesOver₆ h v w) :
    φ' w = resP (ptV k v) (ptV k' w) (WeilDeligneTheory.mv (ptV k v) (ptV k' w)) (φ v) := GaloisRepresentationBasics.Z_ext fun t g hg => by
  have o := liesOver_point_of_placeLiesOver o
  refine Eq.trans ?_ (Z_res weil o _ t g).symm
  rw [restrictConjCharacter_of_mem hg, Z_eq_Tg_at_base_prime, H t _ (ptV k' w).max g ((weil.le _).2 hg).2, Tg_eq_Z_conj φ t o.mem o.eq]
lemma Tg_eq_of_restriction (h : k ≤ k') {φ : Fam k} {φ' : Fam k'}
    (H : ∀ v w, PlaceLiesOver₆ h v w → φ' w = resP (ptV k v) (ptV k' w) (WeilDeligneTheory.mv (ptV k v) (ptV k' w)) (φ v)) (t) {Q}
    (hQ : Q.IsMaximal) {g} (hg : g ∈ Gal k') : TransportedLocalInvariant φ' t Q g = TransportedLocalInvariant φ t Q g := by
  obtain ⟨w, m, hm, e⟩ := exists_pt k' hQ
  have o' : PlaceLiesOver₆ h (ptk k _ (ptV k' w).max).v w := (over_iff h _ w (ptV k' w).ov).2 rfl
  have o := liesOver_point_of_placeLiesOver o'
  rw [Tg_eq_Z_conj _ t hm e, Tg_eq_Z_conj φ t (mul_mem (Gal_anti h hm) o.mem) (by rw [mul_smul, ← o.eq, e]), H _ _ o']
  refine (Z_res weil o ..).trans ?_
  by_cases x : m⁻¹ * g * m ∈ (ptV k' w).W
  · rw [restrictConjCharacter_of_mem x]; simp [mul_assoc]
  · rw [restrictConjCharacter_of_not_mem x, Z_not _ _ _ fun y => x ?_]
    rw [o.eqW weil]
    exact ⟨(o.memW weil).2 (by simpa [mul_assoc] using y), (Gal k').mul_mem (mul_mem (inv_mem hm) hg) hm⟩
def IsUnitaryIsobaricRestriction (h : k ≤ k') (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k) (S' : TotallyRealAndCMFunctoriality.FormalIsobaricSum k') : Prop := TotallyRealAndCMFunctoriality.Unitary S' ∧
  (∀ t (Q : Ideal Zb), Q.IsMaximal → ∀ g ∈ Gal k', TransportedLocalInvariant (TotallyRealAndCMFunctoriality.isobaricLocalParameters S').fin t Q g = TransportedLocalInvariant (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin t Q g) ∧
  ∀ (v : RP k) (w : CP k'), w.1.comap (incl h) = v.1 → (TotallyRealAndCMFunctoriality.isobaricLocalParameters S').co w = restrictRealParameterToComplex ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re v)
lemma IsUnitaryIsobaricRestriction.add {h : k ≤ k'} {A B A' B'} (a : IsUnitaryIsobaricRestriction h A A') (b : IsUnitaryIsobaricRestriction h B B') : IsUnitaryIsobaricRestriction h (A + B) (A' + B') := by
  refine ⟨fun p hp => (Multiset.mem_add.1 hp).elim (a.1 p) (b.1 p), fun t Q hQ g hg => ?_, fun v w o => ?_⟩
  · have e : ∀ {k : Fld} [NumberField k] (A B : TotallyRealAndCMFunctoriality.FormalIsobaricSum k),
        (TotallyRealAndCMFunctoriality.isobaricLocalParameters (A + B)).fin = (TotallyRealAndCMFunctoriality.isobaricLocalParameters A).fin + (TotallyRealAndCMFunctoriality.isobaricLocalParameters B).fin := fun A B => funext fun _ => Multiset.add_bind ..
    rw [e, e, Tg_add_fam, Tg_add_fam, a.2.1 t Q hQ g hg, b.2.1 t Q hQ g hg]
  · refine (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.2.2 v w o) (b.2.2 v w o)).trans ?_)
    exact (Multiset.add_bind ..).symm.trans (congrArg restrictRealParameterToComplex (Multiset.add_bind ..).symm)
lemma Tg_finset_sum {I : Type} (s : Finset I) (φ : I → Fam k) (t Q g) : TransportedLocalInvariant (∑ i ∈ s, φ i) t Q g = ∑ i ∈ s, TransportedLocalInvariant (φ i) t Q g := by
  induction s using Finset.induction_on with
  | empty => unfold TransportedLocalInvariant; split_ifs <;> simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Tg_add_fam, ih]
lemma exists_isobaricRestriction_of_lift [IsTotallyReal k] (O : T.ParOps) {h : k ≤ k'} {d} (π : UC k) {Pi : Fin d → Cusp k' (Fin m)}
    (hm : 0 < m) (u : ∀ j, (Pi j).Unitary) (S : IsStrongLifting h π.1.2 Pi) : ∃ S', IsUnitaryIsobaricRestriction h {(π, 0)} S' := by
  refine ⟨Finset.univ.val.map fun j => (⟨⟨m, Pi j⟩, hm, u j⟩, 0), fun p hp => ?_, fun t Q hQ g hg => ?_,
    fun v w o => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hp; rfl
  · have e : (TotallyRealAndCMFunctoriality.isobaricLocalParameters (Finset.univ.val.map fun j => ((⟨⟨m, Pi j⟩, hm, u j⟩ : UC k'), (0 : ℝ)))).fin = ∑ j, fam (Pi j) :=
      funext fun w => by simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map, Finset.sum_apply]; rfl
    rw [e, show (TotallyRealAndCMFunctoriality.isobaricLocalParameters {(π, 0)}).fin = fam π.1.2 from funext fun w => by simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters],
      Tg_fam_eq_Z_par O _ _ hQ, ← Z_res1 h hQ _ _ hg, S.1, map_sum, Finset.sum_apply, Finset.sum_apply, Tg_finset_sum]
    exact Finset.sum_congr rfl fun j _ => Tg_fam_eq_Z_par O _ _ hQ _
  · have := S.2.1 (coE w)
    rw [parE_eq_resRC_parR₂ _ _ v (by rw [← InfinitePlace.comap_mk, ← o]; exact congrArg (InfinitePlace.comap · _) w.1.mk_embedding)]
      at this
    simp only [GaloisRepresentationBasics.embeddingParam_complex] at this
    simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map, this]; rfl
lemma exists_isobaricRestriction_quadratic [IsTotallyReal k] (O : T.ParOps) (P : AutomorphicBaseHypotheses) {s σ η} (C : CycExt k k' 2 s σ η) (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k)
    (u : TotallyRealAndCMFunctoriality.Unitary S) : ∃ S', IsUnitaryIsobaricRestriction C.le S S' := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp [TotallyRealAndCMFunctoriality.Unitary], fun t Q _ g _ => by unfold TransportedLocalInvariant; split_ifs <;> simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters],
      fun _ _ _ => rfl⟩
  | cons a S ih =>
    obtain ⟨B, b⟩ := ih fun p hp => u p (Multiset.mem_cons_of_mem hp)
    obtain ⟨π, x⟩ := a
    obtain rfl : x = 0 := u _ (Multiset.mem_cons_self ..)
    obtain ⟨A, a⟩ : ∃ A, IsUnitaryIsobaricRestriction C.le {(π, 0)} A := by
      have L := P.arthurClozelWeakLiftingIsStrong _ _ 2 s σ η C Nat.prime_two
      by_cases e : π.1.2.tw η = π.1.2
      · obtain ⟨m, ρ, e, u', -, w⟩ := P.cyclicBaseChangeSelfTwist _ _ 2 s σ η C Nat.prime_two _ _ π.2.1 π.2.2 e
        have hm : 0 < m := by have := π.2.1; omega
        exact exists_isobaricRestriction_of_lift O π hm (fun _ => ArthurClozelStrongLifting.unitary_cj_of_unitary u' _) (L _ m 2 _ _ hm e π.2.2 (fun _ => ArthurClozelStrongLifting.unitary_cj_of_unitary u' _) w)
      · obtain ⟨ρ, u', w, -⟩ := (P.arthurClozelCyclicBaseChange₂ _ _ 2 s σ η C Nat.prime_two).1 _ _ π.2.1 π.2.2 e
        have u'' : ∀ j : Fin 1, (![ρ] j).Unitary := fun j => by fin_cases j; exact u'
        exact exists_isobaricRestriction_of_lift O π π.2.1 u'' (L _ _ 1 _ _ π.2.1 (by simp) π.2.2 u'' w)
    exact ⟨_, a.add b⟩
end AutomorphicRepresentationsGL.CM
namespace TotallyRealAndCMFunctoriality.CMFieldCase
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.CM
theorem automorphic_induction_cm_field (I : In) : C1 IsCMNumberField := fun F K _ _ _ h hK σ => by
  have : IsCMField K := hK
  obtain ⟨S, u, a, b⟩ := I.A.automorphicInductionCM_of_hypotheses I.H (nf F) K h _ σ.1.2 σ.2.1 σ.2.2
  have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  refine ⟨S, u, a, fun v => ?_⟩
  rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, zero_add]
  exact ((CM.rr _ _).symm.trans (b v.1) :)
theorem cm_case_of_totally_real_case (I : In) (c : IsobaricBaseChange IsTotallyRealField) : IsobaricBaseChange IsCMNumberField := fun F K _ _ _ h hK π => by
  have : IsCMField K := hK
  obtain ⟨E, h', i, le⟩ := exists_plus K
  have := E.tr
  have l := le (nf F) h
  obtain ⟨S, u, a1, a2, -⟩ := c F E.K l E.tr π
  obtain ⟨s, σ, η, C⟩ := CM.cyc_two I.A.X.cyc h' i
  obtain ⟨S', u', b1, b2⟩ := exists_isobaricRestriction_quadratic I.A.X.K.parOps I.P C S u
  refine ⟨S', u', fun v w o => eq_restrict_of_transportedLocalInvariant h (fun t Q hQ g hg => (b1 t Q hQ g hg).trans ?_) o, fun v w =>
    absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)), fun v w o => ?_⟩
  · exact Tg_eq_of_restriction l a1 t hQ (Gal_anti h' hg)
  · obtain ⟨v, hv⟩ := v
    obtain rfl : w.1.comap (incl h) = v := o
    refine (b2 ⟨w.1.comap (incl h'), E.tr.isReal _⟩ w rfl).trans (congrArg restrictRealParameterToComplex ?_)
    exact a2 _ _ rfl
end TotallyRealAndCMFunctoriality.CMFieldCase
