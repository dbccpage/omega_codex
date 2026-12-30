import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem n4_iff {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (P : Set ℕ) (H : Subgroup G) (o : IsOpen (H : Set G)) :
    sInf {U : Subgroup G | U.Normal ∧ IsOpen (U : Set G) ∧ ∀ q, q.Prime → q ∣ U.index → q ∈ P} ≤ H ↔ ∀ g q, q.Prime → q ∉ P → g ^ q ∈ H → g ∈ H := by
  constructor
  · intro h g q hq hP hg
    have : Nonempty {U : Subgroup G | U.Normal ∧ IsOpen (U : Set G) ∧ ∀ q, q.Prime → q ∣ U.index → q ∈ P} :=
      ⟨⊤, inferInstance, isOpen_univ, fun q a b => absurd (Nat.dvd_one.1 (by simpa using b)) a.ne_one⟩
    obtain ⟨⟨V, v1, v2, v3⟩, hV⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace
      (V := fun U : {U : Subgroup G | U.Normal ∧ IsOpen (U : Set G) ∧ ∀ q, q.Prime → q ∣ U.index → q ∈ P} => (U.1 : Set G)) (U := H)
      (fun ⟨U, u1, u2, u3⟩ ⟨V, v1, v2, v3⟩ => ⟨⟨U ⊓ V, inferInstance, u2.inter v2, fun q a b => by
        rw [← Subgroup.relIndex_mul_index (inf_le_right : U ⊓ V ≤ V), Subgroup.inf_relIndex_right] at b
        exact ((Nat.Prime.dvd_mul a).1 b).elim (fun c => u3 q a (c.trans (Subgroup.relIndex_dvd_index_of_normal _ _))) (v3 q a)⟩,
        Set.inter_subset_left, Set.inter_subset_right⟩)
      (fun U => U.1.isClosed_of_isOpen U.2.2.1)
      (fun x hx => o.mem_nhds (h (Subgroup.mem_sInf.2 fun U hU => Set.mem_iInter.1 hx ⟨U, hU⟩)))
    have c : q.Coprime V.index := (Nat.Prime.coprime_iff_not_dvd hq).2 fun d => hP (v3 q hq d)
    have e := Nat.gcd_eq_gcd_ab q V.index
    rw [c.gcd_eq_one] at e
    rw [← zpow_one g, ← Nat.cast_one, e, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact mul_mem (zpow_mem hg _) (zpow_mem (hV (V.pow_index_mem g)) _)
  · intro h
    have := Subgroup.quotient_finite_of_isOpen _ o
    have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine le_trans (sInf_le ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen o)), fun q a b => ?_⟩) H.normalCore_le
    by_contra hP
    have := Fact.mk a
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ H.normalCore) q b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    have m : g ^ q ∈ H.normalCore := by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hg, pow_orderOf_eq_one]
    have : g ∈ H.normalCore := fun c => h _ q a hP (by rw [conj_pow]; exact m c)
    rw [(QuotientGroup.eq_one_iff g).2 this, orderOf_one] at hg
    exact a.ne_one hg.symm
theorem n4_gal {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] (H : Subgroup (Ω ≃ₐ[L] Ω)) (c : IsClosed (H : Set (Ω ≃ₐ[L] Ω)))
    (t : Ω ≃ₐ[L] Ω) (h : ∀ z, (∀ s ∈ H, s z = z) → t z = z) : t ∈ H := by
  have := InfiniteGalois.fixingSubgroup_fixedField ⟨H, c⟩
  refine this.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => h z fun s hs => ?_)
  exact (IntermediateField.mem_fixedField_iff _ _).1 hz s hs
theorem n4_rng {K A F Ω : Type} [Field K] [Field A] [Field F] [Field Ω] [Algebra K A] [Algebra K Ω] [Algebra F Ω] [IsAlgClosed A] (ι : A →ₐ[K] Ω)
    (h : ∀ c, algebraMap F Ω c ∈ ι.fieldRange) {z : Ω} (hz : IsAlgebraic F z) : z ∈ ι.fieldRange := by
  have : IsAlgClosed ι.fieldRange := IsAlgClosed.of_ringEquiv _ _ (AlgEquiv.ofInjectiveField ι).toRingEquiv
  let := ((algebraMap F Ω).codRestrict ι.fieldRange h).toAlgebra
  have : IsScalarTower F ι.fieldRange Ω := .of_algebraMap_eq fun _ => rfl
  have i := hz.isIntegral.tower_top (A := ι.fieldRange)
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i))
  exact y.2
theorem n4_ac {K A Ω : Type} [Field K] [Field A] [Field Ω] [Algebra K A] [Algebra K Ω] [IsAlgClosed A] (ι : A →ₐ[K] Ω) :
    ∃ ε : algebraicClosure K A ≃ₐ[K] algebraicClosure K Ω, ∀ c, (ε c : Ω) = ι c := by
  let f : algebraicClosure K A →ₐ[K] algebraicClosure K Ω := (ι.comp (algebraicClosure K A).val).codRestrict (algebraicClosure K Ω).toSubalgebra
    fun c => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom ι)
  refine ⟨.ofBijective f ⟨f.toRingHom.injective, fun c => ?_⟩, fun _ => rfl⟩
  obtain ⟨a, e⟩ := n4_rng ι ι.fieldRange.algebraMap_mem (mem_algebraicClosure_iff.1 c.2)
  refine ⟨⟨a, mem_algebraicClosure_iff.2 ((isAlgebraic_algHom_iff ι ι.toRingHom.injective).1 ?_)⟩, Subtype.ext e⟩
  exact (show ι a = c from e) ▸ mem_algebraicClosure_iff.1 c.2
theorem n4_fin {K F M L : Type} [Field K] [Field F] [Field M] [Field L] [Algebra K F] [Algebra K M] [Algebra K L] [Algebra F M] [Algebra F L] [IsScalarTower K F M] [IsScalarTower K F L]
    [Algebra.IsAlgebraic F M] (f : M →ₐ[F] L) (_ : Algebra.EssFiniteType K F) (_ : Algebra.EssFiniteType K L) : Algebra.EssFiniteType K M ∧ Algebra.trdeg K M = Algebra.trdeg K F := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F M L := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.EssFiniteType F L := .of_comp K _ _
  have := finite_of_isAlgebraic_of_essFiniteType F M L
  exact ⟨.comp K F M, by rw [← trdeg_add_eq K F, trdeg_eq_zero (R := F), add_zero]⟩
theorem n4_geo {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) (fg : L.FG) {x : Ω} (hx : x ∈ L) (tr : Transcendental K x) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra K B) (_ : IsAlgClosed B) (ι : B →ₐ[K] Ω) (M : IntermediateField K B), Algebra.IsAlgebraic M B ∧ M.FG ∧ Algebra.trdeg K M = 1 ∧
      (∀ b, b ∈ M ↔ ι b ∈ L) ∧ (∃ b, ι b = x) ∧ ∀ (A : Type) [Field A] [Algebra K A] [IsAlgClosed A] (ι' : A →ₐ[K] Ω) a, ι' a = x → ∃ κ : B →ₐ[K] A, ∀ b, ι' (κ b) = ι b := by
  have h : K⟮x⟯ ≤ L := adjoin_simple_le_iff.2 hx
  let B := algebraicClosure K⟮x⟯ Ω
  let M := (extendScalars h).comap B.val
  have f0 : Algebra.EssFiniteType K (extendScalars h) := (essFiniteType_iff (K := L)).2 fg
  obtain ⟨f, t⟩ := n4_fin (K := K) (L := extendScalars h) ((B.val.comp M.val).codRestrict (extendScalars h).toSubalgebra fun z => z.2)
    (essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton x))) f0
  have a : Algebra.IsAlgebraic M B := inferInstance
  have t0 : Algebra.trdeg K K⟮x⟯ = 1 := by
    rw [← (RatFunc.algEquivOfTranscendental x tr).trdeg_eq, ← trdeg_add_eq K (Polynomial K),
      trdeg_eq_zero_iff.2 (IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial K))), add_zero, Polynomial.trdeg_of_isDomain]
  refine ⟨B, inferInstance, inferInstance, IsAlgClosure.isAlgClosed K⟮x⟯, B.val.restrictScalars K, M.restrictScalars K, a, essFiniteType_iff.1 f, t.trans t0, fun _ => .rfl,
    ⟨algebraMap K⟮x⟯ B (AdjoinSimple.gen K x), rfl⟩, fun A _ _ _ ι' a e => ?_⟩
  have m : ∀ b : B, b.1 ∈ ι'.fieldRange := fun b => n4_rng ι' (fun c => adjoin_simple_le_iff.2 (show x ∈ ι'.fieldRange from ⟨a, e⟩) c.2) (mem_algebraicClosure_iff.1 b.2)
  refine ⟨(AlgEquiv.ofInjectiveField ι').symm.toAlgHom.comp ((B.val.restrictScalars K).codRestrict _ m), fun b => ?_⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι').apply_symm_apply ⟨b, m b⟩)
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (P : Set ℕ)
def MemMaximalProPExtension (z : Ω) : Prop := ∀ t ∈ (MaximalProPKernel L P).map (ProPGrothendieck.Ge L).subtype, t z = z
theorem n4_cpt : CompactSpace (ProPGrothendieck.Ge L) := by
  have := hs_gal L
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  have : (ProPGrothendieck.Ge L : Set (Ω ≃ₐ[L] Ω)) = ⋂ x ∈ {x : Ω | IsAlgebraic K x}, (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x : Set _) := Set.ext fun s => by
    simp only [Set.mem_iInter]; exact hs_mem s
  exact this ▸ isClosed_biInter fun x _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := L) x)
theorem n4_cl : IsClosed ((MaximalProPKernel L P).map (ProPGrothendieck.Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) := by
  have := n4_cpt L
  refine (continuous_subtype_val.isClosedMap) _ ?_
  rw [MaximalProPKernel]
  simp only [Subgroup.coe_sInf]
  exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1
variable {L P}
theorem n4_out {z : Ω} (h : MemMaximalProPExtension L P z) {g} (hg : g ∈ ProPGrothendieck.Ge L) {q : ℕ} (hq : q.Prime) (hP : q ∉ P) (e : (g ^ q) z = z) : g z = z := by
  have := n4_cpt L
  exact (n4_iff P ((MulAction.stabilizer _ z).comap (ProPGrothendieck.Ge L).subtype) ((stabilizer_isOpen_of_isIntegral (K := L) z).preimage continuous_subtype_val)).1
    (fun t ht => h _ ⟨t, ht, rfl⟩) ⟨g, hg⟩ q hq hP e
theorem n4_in {x z : Ω} (hx : MemMaximalProPExtension L P x) (h : ∀ g ∈ ProPGrothendieck.Ge L, ∀ q : ℕ, q.Prime → q ∉ P → g x = x → (g ^ q) z = z → g z = z) : MemMaximalProPExtension L P z := by
  have := n4_cpt L
  rintro _ ⟨t, ht, rfl⟩
  exact ((n4_iff P ((MulAction.stabilizer _ x ⊓ MulAction.stabilizer _ z).comap (ProPGrothendieck.Ge L).subtype)
    (((stabilizer_isOpen_of_isIntegral (K := L) x).inter (stabilizer_isOpen_of_isIntegral (K := L) z)).preimage continuous_subtype_val)).2
    (fun g q hq hP e => have a := n4_out hx g.2 hq hP e.1; ⟨a, h _ g.2 q hq hP a e.2⟩) ht).2
theorem n4_mem {t : Ω ≃ₐ[L] Ω} (h : ∀ z, MemMaximalProPExtension L P z → t z = z) : t ∈ (MaximalProPKernel L P).map (ProPGrothendieck.Ge L).subtype :=
  have := hs_gal L; n4_gal _ (n4_cl L P) t h
theorem n4_st {z : Ω} (h : MemMaximalProPExtension L P z) (s : Ω ≃ₐ[L] Ω) : MemMaximalProPExtension L P (s z) := n4_in (x := 0) (fun _ _ => map_zero _) fun g hg q hq hP _ e => by
  refine s.symm_apply_eq.1 (n4_out (g := s⁻¹ * g * s⁻¹⁻¹) h ((hs_mem _).2 fun c hc => s.symm_apply_eq.2 ((hs_mem _).1 hg _ (hc.algHom (s.restrictScalars K).toAlgHom))) hq hP ?_)
  rw [conj_pow]
  exact s.symm_apply_eq.2 e
theorem map_Nw_subtype_normal : ((MaximalProPKernel L P).map (ProPGrothendieck.Ge L).subtype).Normal := ⟨fun n hn s => n4_mem fun _ hz => s.eq_symm_apply.1 (n4_st hz s⁻¹ n hn)⟩
theorem n4_root {p : ℕ} (hp : p.Prime) (pP : p ∈ P) {z : Ω} {n : ℕ} (h : MemMaximalProPExtension L P (z ^ p ^ n)) : MemMaximalProPExtension L P z := n4_in h fun g hg q hq hP a e => by
  rcases eq_or_ne z 0 with rfl | z0
  · exact map_zero g
  have r : (g z / z) ^ p ^ n = 1 := by rw [div_pow, ← map_pow, a, div_self (pow_ne_zero _ z0)]
  have c := (hs_mem g).1 hg (g z / z) (IsAlgebraic.of_pow (pow_pos hp.pos n) (r ▸ isAlgebraic_one))
  have i : ∀ m, (g ^ m) z = (g z / z) ^ m * z := fun m => by
    induction m with
    | zero => simp
    | succ m i => rw [pow_succ', AlgEquiv.mul_apply, i, map_mul, map_pow, c, pow_succ, mul_assoc, div_mul_cancel₀ _ z0]
  rw [i, mul_eq_right₀ z0] at e
  have := pow_gcd_eq_one.2 ⟨e, r⟩
  rwa [(((Nat.coprime_primes hq hp).2 fun b => hP (b ▸ pP)).pow_right n).gcd_eq_one, pow_one, div_eq_one_iff_eq z0] at this
end ProPGrothendieck.HyperbolicCurves
