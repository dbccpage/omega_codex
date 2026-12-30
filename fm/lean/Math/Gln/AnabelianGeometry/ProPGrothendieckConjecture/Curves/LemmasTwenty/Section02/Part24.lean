import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MulAction
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
theorem stabilizer_normal_index_prime_pow {p : ℕ} [Fact p.Prime] {G Q X : Type} [Group G] [Group Q] [MulAction G X] (Z : Subgroup G) (f : Q →* G) (c : ∀ z ∈ Z, ∀ d, z * f d = f d * z) (x : X) (h : ∀ z ∈ Z, ∃ d, z • x = f d • x)
    (k : ∀ d, ∃ e, f (d ^ p ^ e) • x = x) (fin : (orbit Z x).Finite) : (stabilizer Z x).Normal ∧ ∃ e, (stabilizer Z x).index = p ^ e := by
  have n : (stabilizer Z x).Normal := ⟨fun t (m : t.1 • x = x) z => show (z.1 * t.1 * z.1⁻¹) • x = x by
    obtain ⟨d, e⟩ := h _ (inv_mem z.2)
    rw [mul_smul, mul_smul, e, ← mul_smul t.1, c _ t.2, mul_smul, m, ← e, smul_inv_smul]⟩
  have := fin.to_subtype
  have := Finite.of_equiv _ (orbitEquivQuotientStabilizer Z x)
  refine ⟨n, IsPGroup.iff_card.1 (show IsPGroup p (Z ⧸ stabilizer Z x) from fun q => ?_)⟩
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨d, e⟩ := h _ z.2
  have w : ∀ m : ℕ, z.1 ^ m • x = f (d ^ m) • x := fun m => by
    induction m with
    | zero => simp
    | succ m i => rw [pow_succ', mul_smul, i, ← mul_smul, c _ z.2, mul_smul, e, ← mul_smul, ← map_mul, pow_succ]
  exact (k d).imp fun j o => (QuotientGroup.eq_one_iff (z ^ p ^ j)).2 ((w _).trans o)
theorem inertialCentralizerLemma_holds : InertialCentralizerLemma := by
  intro p hp Y T N ⟨⟨B₀, n1⟩, n2, n3⟩ B
  have an : ∀ {B B'}, B ⊆ B' → InertialCentralizer T N B' ≤ InertialCentralizer T N B := fun l => inf_le_inf_left _ (fixingSubgroup_antitone _ _ (Set.union_subset_union_left _ (Set.union_subset_union_right _ l)))
  refine ⟨fun σ m => ?_, fun B' l => le_sInf fun H ⟨_, a, ⟨e, b⟩, S, c⟩ => le_trans (sInf_le (a := H ⊓ InertialCentralizer T N B') ⟨inf_le_right, ?_, ?_, S, le_inf ((an (Set.union_subset_union_left _ l)).trans c) (an Set.subset_union_left)⟩) inf_le_left,
    fun R h σ m => ?_⟩
  · replace m := (mem_fixingSubgroup_iff _).1 m.2
    let _ : Algebra ℚ_[p] T.KK := ((algebraMap (Qb p) _).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
    have : IsScalarTower ℚ_[p] (Qb p) T.KK := .of_algebraMap_eq fun _ => rfl
    have f : ∀ c : ℚ_[p], σ (algebraMap _ _ c) = algebraMap _ _ c := fun c => m _ (.inl (.inl (n1.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩)))))
    obtain ⟨g, k⟩ : ∃ g : padicAbsGaloisGroup p, ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c) :=
      ⟨(AlgEquiv.ofRingEquiv (f := σ) f).restrictNormal (Qb p), fun c => (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) f) (Qb p) c).symm⟩
    refine ⟨g, fun c => ⟨k c, fun l => ?_⟩⟩
    obtain ⟨t, t1, t2⟩ := C.exists_teichmuller_norm_sub_lt_one l
    have e : g t = t := (algebraMap _ T.KK).injective ((k t).symm.trans (m _ (.inr ⟨t, t1, rfl⟩)))
    rw [show g c - c = g (c - t) + (t - c) by rw [map_sub, e]; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((isom_bar g _).trans_lt t2) (by rwa [norm_sub_rev]))
  · rw [Subgroup.inf_subgroupOf_right]
    exact a.comap (Subgroup.inclusion (an l))
  · rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_subgroupOf (an l)]
    exact ((Nat.dvd_prime_pow hp.out).1 ((Subgroup.relIndex_dvd_index_of_normal _ _).trans (dvd_of_eq b))).imp fun _ => And.right
  let F := fixingSubgroup (RingAut T.KK) (N : Set T.KK)
  have zF : InertialCentralizer T N B ≤ F := inf_le_right.trans (fixingSubgroup_antitone _ _ fun _ o => .inl (.inl o))
  have qF : ∀ d, T.af d ∈ F := fun d => (mem_fixingSubgroup_iff _).2 fun a o => (tower_mem_fixedField_top_iff T a).1 (n2.le (IntermediateField.subset_adjoin _ _ o)) d
  have key : ∀ a, σ ∈ InertialCentralizer T N B ⊓ stabilizer _ (R ∩ orbit F a) := fun a => by
    have fi : (orbit F a).Finite := ((minpoly N a).rootSet_finite T.KK).subset (by
      rintro _ ⟨τ, rfl⟩
      exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (n3.isIntegral a), minpoly.aeval_algHom N (AlgEquiv.ofRingEquiv (f := τ.1) fun c => τ.2 c).toAlgHom a⟩)
    have sm : ∀ τ ∈ F, τ • (R ∩ orbit F a) = τ • R ∩ orbit F a := fun τ o => Set.smul_set_inter.trans (congrArg _ (smul_orbit (⟨τ, o⟩ : F) a))
    have fx : ∀ τ : RingAut T.KK, (∀ b ∈ orbit F a, τ b = b) → τ • (R ∩ orbit F a) = R ∩ orbit F a := fun τ o => (Set.image_congr fun b i => o b i.2).trans (Set.image_id' _)
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (fi.isOpen_biInter fun b _ => T.lin.2 b) (Set.mem_iInter₂.2 fun b _ => show T.af 1 b = b by rw [map_one]; rfl)
    obtain ⟨e, he⟩ := Y.pro U.toOpenSubgroup
    obtain ⟨u, w⟩ := stabilizer_normal_index_prime_pow (p := p) (InertialCentralizer T N B) T.af (fun z o d => (o.1 _ ⟨d, rfl⟩).symm) (R ∩ orbit F a) (fun z o => (h z o).imp fun d i => (sm z (zF o)).trans ((congrArg (· ∩ _) i).trans (sm _ (qF d)).symm))
      (fun d => ⟨e, fx _ (Set.mem_iInter₂.1 (hU (he ▸ Subgroup.pow_index_mem U.toSubgroup d)))⟩) (fi.finite_subsets.subset (by
        rintro _ ⟨z, rfl⟩
        exact (sm z (zF z.2)).le.trans Set.inter_subset_right))
    refine Subgroup.mem_sInf.1 m _ ⟨inf_le_left, ?_, ?_, fi.toFinset, fun τ o => ⟨an Set.subset_union_left o, fx τ fun b i => (mem_fixingSubgroup_iff _).1 o.2 b (.inl (.inr (.inr (fi.mem_toFinset.2 i))))⟩⟩
    · rwa [Subgroup.inf_subgroupOf_left]
    · rwa [Subgroup.inf_relIndex_left]
  refine Set.ext fun a => ⟨?_, fun o => Set.image_mono Set.inter_subset_left ((key a).2.ge ⟨o, mem_orbit_self a⟩)⟩
  rintro ⟨b, o, rfl⟩
  exact ((key b).2.le ⟨b, ⟨o, mem_orbit_self b⟩, rfl⟩).1
end ProPGrothendieck.CurveTowers.T.B
