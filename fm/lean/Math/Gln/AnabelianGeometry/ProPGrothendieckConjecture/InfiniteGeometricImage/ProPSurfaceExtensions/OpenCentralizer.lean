import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.FormValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V ProPGrothendieck.SO.U ProPGrothendieck.SO.C MulAction Multiplicative Subgroup
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {G B : Type} [Group G] [TopologicalSpace G] [Group B] [TopologicalSpace B]
theorem exists_character_div_of_dvd (t : G →* Multiplicative ℤ_[p]) (c : Continuous t) {a : ℤ_[p]} (n : a ≠ 0) (d : ∀ g, a ∣ (t g).toAdd) : ∃ s : G →* Multiplicative ℤ_[p], Continuous s ∧ ∀ g, (t g).toAdd = a * (s g).toAdd := by
  choose q e using d
  have i := mul_right_injective₀ n
  exact ⟨.mk' (fun g => ofAdd (q g)) fun u v => i (show a * q _ = a * (q u + q v) by simp [mul_add, ← e]), ((continuous_const_mul a).isClosedEmbedding i).isInducing.continuous_iff.2 ((continuous_toAdd.comp c).congr e), e⟩
theorem multiplicative_padicInt_eq_one_of_pow {t : Multiplicative ℤ_[p]} {n : ℕ} (o : n ≠ 0) (h : t ^ n = 1) : t = 1 := (smul_eq_zero.1 (show n • t.toAdd = 0 from h)).resolve_left o
variable [CompactSpace G]
theorem surjective_of_eq_ofAdd_one {t : G →* Multiplicative ℤ_[p]} (c : Continuous t) {g} (e : t g = ofAdd 1) : Function.Surjective t := fun z =>
  PadicInt.denseRange_intCast.induction_on (p := fun z : ℤ_[p] => ofAdd z ∈ Set.range t) z.toAdd ((isCompact_range c).isClosed.preimage continuous_ofAdd) fun n => ⟨g ^ n, by rw [map_zpow, e, ← ofAdd_zsmul]; simp⟩
theorem exists_continuous_hom_eq_ofAdd_one {t : G →* Multiplicative ℤ_[p]} (c : Continuous t) (n : t ≠ 1) : ∃ (s : G →* Multiplicative ℤ_[p]) (g : G), Continuous s ∧ s g = ofAdd 1 := by
  obtain ⟨g, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_toAdd.comp c).norm.continuousOn
  have o : (t g).toAdd ≠ 0 := fun z => n (MonoidHom.ext fun x => norm_le_zero_iff.1 ((m (Set.mem_univ x)).trans_eq (norm_eq_zero.2 z)))
  have o' := PadicInt.coe_ne_zero.2 o
  obtain ⟨s, a, b⟩ := exists_character_div_of_dvd t c o fun x => ⟨⟨(t x).toAdd / (t g).toAdd, by rw [norm_div]; exact div_le_one_of_le₀ (m (Set.mem_univ x)) (norm_nonneg _)⟩, Subtype.ext (mul_div_cancel₀ _ o').symm⟩
  exact ⟨s, g, a, show (s g).toAdd = 1 from mul_left_cancel₀ o ((b g).symm.trans (mul_one _).symm)⟩
theorem exists_continuous_factor_of_ker_le [T2Space B] {A : Type} [Group A] [TopologicalSpace A] (π : G →* B) (c : Continuous π) (s : Function.Surjective π) (f : G →* A) (d : Continuous f) (k : π.ker ≤ f.ker) : ∃ g : B →* A, Continuous g ∧ ∀ x, g (π x) = f x :=
  have e := π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s) ⟨f, k⟩
  ⟨_, (c.isClosedMap.isQuotientMap c s).continuous_iff.2 (d.congr fun x => (e x).symm), e⟩
omit [CompactSpace G] in
theorem transfer_comp_subgroupComap [MeasureValuedCocycles.Pf B] {A : Type} [AddCommGroup A] [TopologicalSpace A] (π : G →* B) (c : Continuous π) (s : Function.Surjective π) {O : Subgroup B} [O.FiniteIndex] [(O.comap π).FiniteIndex] (o : IsOpen (O : Set B))
    {m : O →* Multiplicative A} (d : Continuous m) (g) : (m.comp (π.subgroupComap O)).transfer g = m.transfer (π g) := by
  obtain ⟨⟨a, b⟩, e⟩ := gc_of o d ⟨Quotient.out, Quotient.out_eq⟩
  let φ : G ⧸ O.comap π → B ⧸ O := Quotient.map' π fun x y h => QuotientGroup.leftRel_apply.2 (by simpa using QuotientGroup.leftRel_apply.1 h)
  refine (IsCoinducedCocycle.tr (y := fun g q => (m (ka _ (π g) (φ q))).toAdd) ⟨fun q => (a _).comp c, fun g h => QuotientGroup.mk_surjective.forall.2 fun x => by
    beta_reduce; rw [map_mul, show φ (g⁻¹ • ↑x) = (π g)⁻¹ • φ x from congrArg QuotientGroup.mk (show π (g⁻¹ * x) = (π g)⁻¹ * π x by simp)]; exact b ..⟩ (fun x => by rw [show φ (1 : G) = (1 : B) from congrArg _ (map_one π)]; exact e _) g).trans
    (.trans (finsum_eq_of_bijective φ ⟨fun x y => Quotient.inductionOn₂' x y fun x y h => QuotientGroup.eq.2 (by simpa using QuotientGroup.eq.1 h), QuotientGroup.mk_surjective.forall.2 (s.forall.2 fun x => ⟨x, rfl⟩)⟩ fun _ => rfl) (tr_sum o d _).symm)
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
omit [CompactSpace G] in
theorem surfaceGroup_eq_one_of_pow_eq_one {z : Y.Q} {n : ℕ} (o : n ≠ 0) (h : z ^ n = 1) : z = 1 := by_contra fun m => by
  obtain ⟨e, -, rfl, -, i⟩ := (AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.1 z
  exact m (by rw [multiplicative_padicInt_eq_one_of_pow o (i m ((map_pow ..).trans (h.trans (map_one e).symm))), map_one])
variable [MeasureValuedCocycles.Pf B] {j : Y.Q →* B} (c : Continuous j) (i : Function.Injective j) (o : IsOpen (j.range : Set B))
include c i
omit [CompactSpace G] in
theorem exists_continuous_lift_of_mem_range (ι : G →* B) (d : Continuous ι) (l : ∀ g, ι g ∈ j.range) : ∃ θ : G →* Y.Q, Continuous θ ∧ ∀ g, j (θ g) = ι g :=
  have := profinite_t2Space (B := B)
  have e := fun g => congrArg Subtype.val ((MonoidHom.ofInjective i).apply_symm_apply ⟨ι g, l g⟩)
  ⟨(MonoidHom.ofInjective i).symm.toMonoidHom.comp (ι.codRestrict _ l), (c.isClosedEmbedding i).isInducing.continuous_iff.2 (d.congr fun g => (e g).symm), e⟩
include o
omit [CompactSpace G] in
theorem isOpenMap_inclusion_hom : IsOpenMap j := have := profinite_t2Space (B := B); (⟨(c.isClosedEmbedding i).isEmbedding, o⟩ : Topology.IsOpenEmbedding j).isOpenMap
theorem openCentralizer_h2 (ci : InfiniteIndexClosedSubgroups) (ι : G →* B) (d : Continuous ι) (u : Function.Injective ι) (l : ∀ g, ι g ∈ j.range) (n : ¬ IsOpen (ι.range : Set B)) : H2 p G := fun z ⟨a, b⟩ => by
  obtain ⟨θ, t, e⟩ := exists_continuous_lift_of_mem_range c i ι d l
  let φ := MonoidHom.ofInjective (f := θ) fun x y h => u (by rw [← e, h, e])
  have k : Continuous φ := t.subtype_mk _
  have k' : Continuous φ.symm := k.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  obtain ⟨w, h⟩ := (ci p Y).2 θ.range (isCompact_range t).isClosed (fun h => n (by convert isOpenMap_inclusion_hom c i o _ h using 1; ext; simp [e])) (fun g h => z (φ.symm g) (φ.symm h)) ⟨a.comp_continuous (k'.prodMap k'), fun _ _ _ => by simpa using b ..⟩
  exact ⟨w ∘ φ, isCoboundaryOn_top_iff.2 ⟨(isCoboundaryOn_top_iff.1 h).1.comp_continuous k, fun g h' => by simpa using (isCoboundaryOn_top_iff.1 h).2 (φ g) (φ h')⟩⟩
omit [CompactSpace G] i o in
theorem eq_one_of_isOpen_centralizer (i : Function.Injective j) (n : j.range.Normal) (f : centralizer (j.range : Set B) = ⊥) {e : B} (h : IsOpen (centralizer {e} : Set B)) : e = 1 := by
  obtain ⟨O, a, b, l⟩ := exists_open_normal_subset₂ h (one_mem _)
  replace l : ∀ x ∈ O, Commute x e := fun x m => mem_centralizer_singleton_iff.1 (l m)
  refine f.le (mem_centralizer_iff.2 fun g m => ?_)
  obtain ⟨q, w⟩ := mul_mem (n.conj_mem g m e) (inv_mem m)
  have := (O.comap j).quotient_finite_of_isOpen (a.preimage c)
  obtain ⟨k, k0, -, y⟩ := exists_pow_mem_of_index_ne_zero (O.comap j).index_ne_zero_of_finite q
  obtain rfl : q = 1 := surfaceGroup_eq_one_of_pow_eq_one k0.ne' (by_contra fun z => (exists_not_commute_conj z).elim fun s t => t (Commute.pow_left (i (by
    have x := b.conj_mem _ y (j s)
    rw [← map_inv, ← map_mul, ← map_mul] at x
    rw [map_mul, map_mul j _ q, w, mul_assoc e, mul_assoc e]
    exact ((l _ x).mul_right (by simpa [mul_assoc] using ((l _ (b.conj_mem' _ x g)).inv_right.conj g))).symm.eq)) k))
  exact (commutatorElement_eq_one_iff_mul_comm.1 (w.symm.trans (map_one j))).symm
end ProPGrothendieck.SO.D
