import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part02.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Multiplicative Subgroup ProPGrothendieck.CurveTowers.X.E
theorem continuous_hom_eq_one_on_kn {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] {U : Subgroup P} (o : IsOpen (U : Set P)) (e : U →* Multiplicative ℤ_[p]) (c : Continuous e) (d : U) (h : d.1 ∈ ProPQuotientKernel p U) : e d = 1 := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  obtain ⟨d, m, rfl⟩ : ∃ x ∈ _, x = d := h.imp fun _ u => ⟨u.1, Subtype.ext u.2⟩
  exact toAdd.injective (padicInt_eq_zero_of_forall_pow_dvd₆ fun j => mem_level_iff_pow_dvd.1 (mem_sInf.1 m _ ⟨isOpen_level_of_continuous c, inferInstance, (isOpenNormalOfPrimePowerIndex_subgroupOf (p := p) (U := ⊤) (isOpen_level_of_continuous (k := j) c) fun u _ => ⟨j, mem_level_iff_pow_dvd.2 (by simp)⟩).2.2.imp fun _ => (relIndex_top_right _).symm.trans⟩))
theorem exists_coprime_pow_tame_map_near_one {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N Φ c} (h : X.ActsWithOrderPrimeToP N Φ c) : ∀ W ∈ 𝓝 (1 : X.P), ∃ m, ¬ p ∣ m ∧ ∀ n d, d⁻¹ * (c ^ (m * n)) d ∈ W := fun W u => by
  classical
  obtain ⟨W', w1, w2, w3⟩ := mem_nhds_iff.1 u
  let S (a : X.T.KK) : Subgroup X.P := (MulAction.stabilizer _ a).comap X.T.af
  obtain ⟨s, e⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (w2.isClosed_compl.isCompact) (fun a => (S a : Set X.P)) (fun a => (S a).isClosed_of_isOpen (X.T.lin.2 a))
    (Set.eq_empty_of_forall_notMem fun d o => o.1 (X.T.inj (a₁ := d) (a₂ := 1) (RingEquiv.ext fun a => by rw [map_one]; exact Set.mem_iInter.1 o.2 a) ▸ w3))
  have f : (⋃ a ∈ s, Set.range (X.T.af · a)).Finite := s.finite_toSet.biUnion fun a _ => ((IsLocallyConstant.iff_eventually_eq _).2 fun x => (((X.T.lin.2 a).preimage (continuous_const_mul x⁻¹)).eventually_mem (show x ∈ _ by simp)).mono fun y o => by
    rw [← mul_inv_cancel_left x y, map_mul]; exact congrArg (X.T.af x) o).range_finite
  choose m m0 m1 using h.2.2.2
  have k (n : ℕ) : ∀ d, Φ ^ n * X.T.af d = X.T.af ((c ^ n) d) * Φ ^ n := n.rec (by simp) fun n b d => by rw [pow_succ, mul_assoc, h.2.2.1, ← mul_assoc, b, mul_assoc, pow_succ]; rfl
  refine ⟨∏ a ∈ f.toFinset, m a, fun o => (hp.out.prime.exists_mem_finset_dvd o).elim fun a b => m0 a b.2, fun n d => w1 (by_contra fun o => e.le ⟨o, Set.mem_iInter₂.2 fun a b => ?_⟩)⟩
  have v (x) : (Φ ^ ((∏ a ∈ f.toFinset, m a) * n)) (X.T.af x a) = X.T.af x a := by
    obtain ⟨j, t⟩ := (Finset.dvd_prod_of_mem m (f.mem_toFinset.2 (Set.mem_biUnion b ⟨x, rfl⟩))).mul_right n
    rw [t, pow_mul]; exact pow_mem (show Φ ^ _ ∈ MulAction.stabilizer _ _ from m1 _) j
  have := v 1
  rw [map_one] at this
  show X.T.af _ a = a
  rw [map_mul, map_inv]
  exact (X.T.af d).symm_apply_eq.2 ((congrArg _ this.symm).trans ((DFunLike.congr_fun (k _ d) a).symm.trans (v d)))
theorem towerGroupStatement_of (st : ST) : TowerGroupStatement₂ := by
  rintro p _ X N Φ c τ I H V ⟨-, ac, -, kn⟩ cI pI iv bg s on γ g1 g2 g3
  classical
  replace st := st p X
  have : H.toSubgroup.FiniteIndex := finiteIndex_of_finite_quotient
  have o : IsOpen (H.toSubgroup.normalCore : Set X.P) := isOpen_of_isClosed_of_finiteIndex _ (H.toSubgroup.normalCore_isClosed H.isClosed)
  have ct (d) : τ (c d) = τ d := by simpa [mul_inv_eq_one] using continuous_hom_eq_one_on_kn isOpen_univ (τ.comp (⊤ : Subgroup _).subtype) (bg.1.comp continuous_subtype_val) ⟨_, trivial⟩ (kn d)
  obtain ⟨k, F, a, a', f1, f2, f3, f4, f5⟩ := exists_invariant_character_conj_ne bg cI o (normalCore_le _) (fun d m => (on 0).1 ⟨m, mem_level_iff_pow_dvd.2 (by simp)⟩) iv (fun d m => (pI ⟨H.toSubgroup.normalCore.subgroupOf I, o.preimage continuous_subtype_val⟩).elim fun j e =>
      ⟨j, by rw [← e]; exact (H.toSubgroup.normalCore.subgroupOf I).pow_index_mem ⟨d, m⟩⟩) (fun k => (on k).2) ac.2.1 (fun d => ⟨fun m => c.surjective.forall.2 fun g => by simpa using (s _).1 (m g), (s d).1, (s d).2, ct d⟩) (exists_coprime_pow_tame_map_near_one ac) (fun O => ⟨_, X.sq.2 O p Fact.out⟩)
    (fun k e ce d d' u => mul_inv_eq_one.1 (by
      rw [← map_inv, ← map_mul]
      exact continuous_hom_eq_one_on_kn (isOpen_level_of_continuous bg.1) e ce _ (((st ⊤).2.1 ⟨_, isOpen_level_of_continuous bg.1⟩ le_top (isOpenNormalOfPrimePowerIndex_subgroupOf (O := LevelSubgroupAt τ k) (isOpen_level_of_continuous bg.1) fun u _ => ⟨k, mem_level_iff_pow_dvd.2 (by simp)⟩)).ge (show d'.1 * d.1⁻¹ ∈ _ from u ▸ kn d)))) (fun O U _ oO le lq => by
      obtain ⟨Y, T, r, ι, r1, r2, r3, -, -, -, -, a, b, sf⟩ := (st ⟨U, isOpen_mono le oO⟩).1
      exact nq_of_ker_le curve_towers_aux_property_holds ⟨Y.Q, Y.g, a, b, Y.odd, Y.pro, sf⟩ r r1 r2 oO le fun d m => have u := r3.le ⟨d, m, rfl⟩
        ⟨u.elim fun x v => (show x.1 = d.1 from v.2) ▸ mem_sInf.1 v.1 _ lq, fun e ce => continuous_hom_eq_one_on_kn (isOpen_mono le oO) e ce d u⟩) ⟨g1, g2⟩ g3
  have E (y : ↥(H.toSubgroup ⊓ LevelSubgroupAt τ k)) : Function.extend Subtype.val (toAdd ∘ F) 0 y.1 = (F y).toAdd := Subtype.val_injective.extend_apply ..
  refine ⟨k, Function.extend Subtype.val (toAdd ∘ F) 0, a, f3.1.1, ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp f1).congr fun y => (E y).symm), fun x m => ?_⟩, f3.1.2, f3.2, by rw [← f4, E, E]; exact f5⟩
  have u : c x ∈ H.toSubgroup ⊓ LevelSubgroupAt τ k := ⟨(s x).1 m.1, mem_level_iff_pow_dvd.2 (ct x ▸ mem_level_iff_pow_dvd.1 m.2)⟩
  exact ⟨u, (E ⟨_, u⟩).trans ((f2 ⟨x, m⟩ _ rfl).trans (E ⟨x, m⟩).symm), fun y n => (E (⟨x, m⟩ * ⟨y, n⟩)).trans ((map_mul F _ _).trans (congrArg₂ (· + ·) (E ⟨x, m⟩) (E ⟨y, n⟩)).symm)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
