import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Filter Topology
theorem not_countable_padicInt (p : ℕ) [hp : Fact p.Prime] : ¬ Countable ℤ_[p] := fun _ => by
  obtain ⟨x, y, h⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : ℤ_[p] => {x}) (fun _ => isClosed_singleton) (by simp [Set.eq_univ_iff_forall])
  obtain rfl : y = x := Set.mem_singleton_iff.1 (interior_subset h)
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (PadicInt.norm_natCast_lt_one_iff.2 dvd_rfl)).const_add y
  rw [add_zero] at t
  obtain ⟨n, e⟩ := (t.eventually_mem (mem_interior_iff_mem_nhds.1 h)).exists
  exact pow_ne_zero n (Nat.cast_ne_zero.2 hp.out.ne_zero) (add_eq_left.1 e)
theorem exists_uncountable_pairwise_not_conj {G J T : Type} [Group G] (hJ : ¬ Countable J) (z : J → T) (A : T → Subgroup G) (i : Function.Injective (A ∘ z)) (f : ∀ j, (normalizer (A (z j) : Set G)).FiniteIndex) :
    ∃ Z ⊆ Set.range z, ¬ Z.Countable ∧ Z.Pairwise fun a b => ∀ σ, A a ≠ (A b).map (MulAut.conj σ).toMonoidHom := by
  let m : G → Subgroup G → Subgroup G := fun σ B => B.map (MulAut.conj σ).toMonoidHom
  have mm : ∀ σ τ B, m (σ * τ) B = m σ (m τ B) := fun σ τ B => by simp only [m, Subgroup.map_map, map_mul]; rfl
  let c : T → Set (Subgroup G) := fun a => Set.range (m · (A a))
  have fin : ∀ j, (c (z j)).Finite := fun j => (Set.finite_range fun x : G ⧸ normalizer (A (z j) : Set G) => m x.out (A (z j))).subset (by
    rintro _ ⟨σ, rfl⟩
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (normalizer (A (z j) : Set G)) σ
    exact ⟨σ, by simp only [e, mm]; exact congrArg (m σ) (mem_normalizer_iff_map_conj_eq.1 n.2)⟩)
  have s := Set.apply_rangeSplitting (c ∘ z)
  refine ⟨Set.range (z ∘ Set.rangeSplitting (c ∘ z)), Set.range_comp_subset_range _ _, fun h => hJ ?_, ?_⟩
  · have : Countable (Set.range (c ∘ z)) := Set.Countable.mono (s₁ := Set.range (c ∘ z)) (fun x o => by exact ⟨_, ⟨⟨x, o⟩, rfl⟩, s ⟨x, o⟩⟩) (h.image c)
    refine Set.Countable.of_preimage_singleton (f := Set.rangeFactorization (c ∘ z)) fun ⟨_, j, rfl⟩ => (((fin j).preimage i.injOn).subset fun k e => ?_).countable
    exact (congrArg Subtype.val e).le ⟨1, by simp only [m, map_one]; exact Subgroup.map_id _⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ n σ e
    refine n (congrArg _ (Subtype.ext ((s a).symm.trans (Eq.trans ?_ (s b)))))
    exact (congrArg (fun B => Set.range (m · B)) e).trans ((congrArg Set.range (funext fun τ => (mm τ σ _).symm)).trans ((mul_right_surjective σ).range_comp (m · _)))
theorem automorphismFamilyExists_of (l1 : L1) (bu : BU) (sc : ScalingAutomorphismsExist) (wt : TrivialOnFrattiniQuotient) (fp : EqualOuterActions) : AutomorphismFamilyExists := by
  intro p hp E _ _ _ q cq oq gq
  have cQ : IsClosed (q.ker : Set E) := isClosed_singleton.preimage cq
  have nK : (CharacterKernelMod p q.ker).Normal := normalizer_eq_top_iff.1 (top_le_iff.1 ((normalizer_eq_top _).ge.trans ((bu p E _ cQ).1 p).2))
  have nM := ((l1 p).2.2.2.2 (RootsOfUnityFixer p p) (.inr ⟨p, rfl⟩)).1
  have oM : IsOpen (RootsOfUnityFixer p p : Set (G0 p)) := by
    convert ((Polynomial.nthRoots p (1 : Qb p)).finite_toSet.subset fun z (h : z ∈ {z : Qb p | z ^ p = 1}) => (Polynomial.mem_nthRoots hp.out.pos).2 h).isOpen_biInter
      fun z _ => stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) z using 1
    exact Set.ext fun g => (mem_fixingSubgroup_iff _).trans (by rw [Set.mem_iInter₂]; rfl)
  have := MonoidHom.normal_ker q |>.map _ (QuotientGroup.mk'_surjective (CharacterKernelMod p q.ker))
  let C := (centralizer (q.ker.map (QuotientGroup.mk' (CharacterKernelMod p q.ker)) : Set _)).comap (QuotientGroup.mk' (CharacterKernelMod p q.ker))
  have mC : ∀ h, h ∈ C ↔ ∀ u ∈ q.ker, h * u * h⁻¹ * u⁻¹ ∈ CharacterKernelMod p q.ker := fun h => Set.forall_mem_image.trans (forall₂_congr fun u _ => by
    rw [← QuotientGroup.eq_one_iff, eq_comm]; exact (mul_inv_eq_one.trans mul_inv_eq_iff_eq_mul).symm)
  have oC : IsOpen (C : Set E) := by
    have : CompactSpace q.ker := isCompact_iff_compactSpace.1 cQ.isCompact
    let k : E × q.ker → q.ker := fun x => ⟨x.1 * x.2 * x.1⁻¹ * x.2.1⁻¹, by simp [show q x.2 = 1 from x.2.2]⟩
    have ck : Continuous k := Continuous.subtype_mk (by fun_prop) _
    refine C.isOpen_of_mem_nhds (g := 1) ((isCompact_univ.eventually_forall_of_forall_eventually (P := fun x y => k (x, y) ∈ (CharacterKernelMod p q.ker).subgroupOf q.ker) fun y _ =>
      (gq.1.2.preimage ck).mem_nhds (by simp [k, mem_subgroupOf])).mono fun x h => (mC x).2 fun u i => h ⟨u, i⟩ trivial)
  let D := C ⊓ (RootsOfUnityFixer p p).comap q
  have oD : IsOpen (D : Set E) := oC.inter (oM.preimage cq)
  have cD := D.isClosed_of_isOpen oD
  have := quotient_finite_of_isOpen _ oD
  have := quotient_finite_of_isOpen _ oq
  have : D.FiniteIndex := finiteIndex_of_finite_quotient
  have : (D.map q).FiniteIndex := ⟨by rw [index_map]; exact mul_ne_zero (finiteIndex_of_le (le_sup_left : D ≤ _)).1 index_ne_zero_of_finite⟩
  obtain ⟨β, H, G', cH, oG, b, i⟩ := sc p _ oq (D.map q) (le_inf (map_le_range _ _) (map_le_iff_le_comap.2 inf_le_right)) (isOpen_of_isClosed_of_finiteIndex _ (cD.isCompact.image cq).isClosed)
    (le_trans (by rw [normalizer_eq_top, ← MonoidHom.range_eq_map]) (le_normalizer_map q))
  rw [← ((bu p E D cD).2.2.2.2.2.2 _ q cq).1] at b
  choose z z1 z2 using fun j => fp p E E _ q q (β j).symm (.refl _) cq cq rfl rfl gq.2 ((β j).surjective.forall.2 fun g => by
    obtain ⟨y, e⟩ := g.2
    obtain ⟨o, m, e'⟩ := (b j).1 g
    refine ⟨o * y, y, by simp [e, e'], by simp [e], fun u v h => h.trans ?_⟩
    have := wt p E _ D inferInstance cQ gq.1 (fun h m => (mC h).1 m.1) m _ ((MonoidHom.normal_ker q).conj_mem u u.2 y)
    rw [mul_inv_rev, ← mul_assoc, mul_inv_eq_iff_eq_mul]
    exact Eq.trans (by group) this.symm)
  let A : (E ≃ₜ* E) → Subgroup (G0 p) := fun z => (((H.map q.range.subtype).comap q).map (z : E →* E)).map q
  have e : ∀ j, A (z j) = (H.comap (β j : q.range →* q.range)).map q.range.subtype := fun j => le_antisymm
    (by rintro _ ⟨_, ⟨y, ⟨h, m, t⟩, rfl⟩, rfl⟩; exact ⟨(β j).symm h, by simpa using m, (z2 j y h t.symm).symm⟩)
    (by rintro _ ⟨g, m, rfl⟩; obtain ⟨y, t⟩ := (β j g).2; exact ⟨_, ⟨y, ⟨_, m, t.symm⟩, rfl⟩, (z2 j y _ t).trans (by simp)⟩)
  obtain ⟨Z, s, n, w⟩ := exists_uncountable_pairwise_not_conj (not_countable_padicInt p) z A (fun j k h => i (map_injective q.range.subtype_injective ((e j).symm.trans (h.trans (e k))))) fun j => by
    have := quotient_finite_of_isOpen (G'.map q.range.subtype) (oq.isOpenMap_subtype_val _ oG)
    have : (G'.map q.range.subtype).FiniteIndex := finiteIndex_of_finite_quotient
    rw [e]
    exact finiteIndex_of_le ((Subgroup.map_mono (b j).2).trans (le_normalizer_map _))
  refine ⟨Z, _, n, (((q.range.isClosed_of_isOpen oq).isClosedMap_subtype_val _ cH).preimage cq :), ker_le_comap _ _, fun a m u o => ?_, w⟩
  obtain ⟨j, rfl⟩ := s m
  exact z1 j ⟨u, o⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
