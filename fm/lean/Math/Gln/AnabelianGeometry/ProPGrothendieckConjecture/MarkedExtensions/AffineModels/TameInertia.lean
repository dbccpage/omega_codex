import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] {x : L}

theorem gaussPoint_mem_of_mem_adjoin_simple (ga : GaussPoints₂) (ht : Transcendental K x) {O : ValuationSubring K} {R R' : ValuationSubring L} (h : LiesOverGaussPoint O x R) (h' : LiesOverGaussPoint O x R')
    {u : L} (a : u ∈ K⟮x⟯) (b : u ∈ R) : u ∈ R' := by
  obtain ⟨g, g1, -⟩ := (ga K L x ht O).2 R h
  obtain ⟨g', -⟩ := (ga K L x ht O).2 R' h'
  obtain ⟨f, q, c, d, rfl⟩ := g1 u a b
  have e : R'.valuation (aeval x q) = 1 := le_antisymm
    ((R'.valuation_le_one_iff _).2 ((g' q).1.2 ((g q).1.1 ((R.valuation_le_one_iff _).1 d.le))))
    (not_lt.1 fun s => d.not_lt ((g q).2.2 ((g' q).2.1 s)))
  rw [← R'.valuation_le_one_iff, map_div₀, e, div_one, R'.valuation_le_one_iff]
  exact (g' f).1.2 ((g f).1.1 c)

theorem exists_finset_gaussPoint_unique_on_adjoin (ga : GaussPoints₂) (gu : PowerBasisAtGaussPoints) (ht : Transcendental K x) {z : L} (hz : IsAlgebraic K⟮x⟯ z) : ∃ c : Finset K, ∀ (O : ValuationSubring K) R R', (c : Set K) ⊆ O →
    LiesOverGaussPoint O x R → LiesOverGaussPoint O x R' → ∀ u ∈ K⟮x, z⟯, u ∈ R → u ∈ R' := by
  obtain ⟨c, h⟩ := gu K L x ht z hz
  refine ⟨c, fun O R R' s a b u m n => ?_⟩
  obtain ⟨f, e, rfl⟩ := (h O R s a).2 u m n
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (gaussPoint_mem_of_mem_adjoin_simple ga ht a b (f.coeff i).2 (e i)) (pow_mem (h O R' s b).1 _)

omit [IsAlgClosed K] in
theorem eq_of_tame_inertia_pow_apply_eq (R : ValuationSubring L) (σ : RingAut L) (hσ : ∀ a, σ (algebraMap K L a) = algebraMap K L a) (i : IsInertiaMap R σ)
    (s : ∀ z : L, z ≠ 0 → ∃ a, R.valuation (algebraMap K L a * z) = 1) {n : ℕ} (hn : R.valuation n = 1) {w : L} (e : (σ ^ n) w = w) : σ w = w := by
  have h1 : ∀ z : L, z ≠ 0 → R.valuation (σ z - z) < R.valuation z := fun z a => by
    obtain ⟨c, b⟩ := s z a
    have := i _ ((R.valuation_le_one_iff _).1 b.le)
    rw [map_mul, hσ, ← mul_sub, ← b, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  have h2 : ∀ (m : ℕ) (z : L), z ≠ 0 → R.valuation ((σ ^ m) z - z) < R.valuation z := fun m => by
    induction m with
    | zero => intro z a; simpa [pos_iff_ne_zero] using a
    | succ m ih =>
      intro z a
      have b := ih (σ z) (by simpa using a)
      rw [R.valuation.map_eq_of_sub_lt (h1 z a)] at b
      have := R.valuation.map_add_lt b (h1 z a)
      rwa [sub_add_sub_cancel, ← RingAut.mul_apply, ← pow_succ] at this
  by_contra h
  have v := sub_ne_zero.2 h
  have h3 : ∑ m ∈ Finset.range n, (σ ^ m) (σ w - w) = 0 := by
    have := Finset.sum_range_sub (fun m => (σ ^ m) w) n
    simp only [e, pow_zero, RingAut.one_apply, sub_self] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => by rw [map_sub, pow_succ, RingAut.mul_apply]
  have := R.valuation.map_sum_lt (s := Finset.range n) ((R.valuation.ne_zero_iff).2 v) fun m _ => h2 m _ v
  rw [Finset.sum_sub_distrib, h3, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, hn, one_mul] at this
  exact this.false
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : ProPGrothendieck.BranchedGaloisCover k Y.Q)

theorem isAlgebraic_and_exists_primitive_element_fixed_field (hT : T.IsFreeOnPlacesWithGenus Y.g) {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) (N : OpenSubgroup Y.Q) :
    (∀ u ∈ fx k T.af N, IsAlgebraic k⟮x⟯ u) ∧ ∃ z ∈ fx k T.af N, fx k T.af N ≤ k⟮x, z⟯ := by
  obtain ⟨M, -, -, -, -, d, -⟩ := SurfaceActionWeightCriterion.towerLevelFields_holds p Y k T hT x hx ht N
  have a : k⟮x⟯ ≤ fx k T.af ⊤ := adjoin_simple_le_iff.2 hx
  have b := a.trans (tower_fixedField_top_le T N)
  have : FiniteDimensional k⟮x⟯ (extendScalars b) := by
    refine Module.finite_of_finrank_pos ?_
    rw [← relfinrank_eq_finrank_of_le b, ← relfinrank_mul_relfinrank a (tower_fixedField_top_le T N), relfinrank_eq_finrank_of_le (tower_fixedField_top_le T N), (tower_finrank_level_eq_index T _ N.isOpen).2, mul_comm, ← d]
    exact Module.finrank_pos
  refine ⟨fun u m => (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) (⟨u, m⟩ : extendScalars b)).algHom (extendScalars b).val, ?_⟩
  obtain ⟨z, hz⟩ := Field.exists_primitive_element k⟮x⟯ (extendScalars b)
  have f : extendScalars b = k⟮x⟯⟮z.1⟯ := by rw [← lift_adjoin_simple, hz, lift_top]
  refine ⟨z, z.2, fun u m => ?_⟩
  rw [← adjoin_simple_adjoin_simple]
  exact f.le m

theorem exists_mem_conj_valuationSubring_of_agree_on_fixed (N : OpenSubgroup Y.Q) (R R' : ValuationSubring T.KK) (h : ∀ z ∈ fx k T.af N, z ∈ R ↔ z ∈ R') : ∃ d ∈ N, ∀ z, T.af d z ∈ R' ↔ z ∈ R := by
  have key : ∀ E F : IntermediateField k T.KK, E ≤ F → IsGalois E T.KK → (∀ z ∈ F, z ∈ R ↔ z ∈ R') →
      ∃ γ : T.KK ≃+* T.KK, (∀ z ∈ F, γ z = z) ∧ ∀ z, γ z ∈ R' ↔ z ∈ R := by
    intro E F le _ h
    let _ : Algebra E F := (inclusion le).toRingHom.toAlgebra
    have : IsScalarTower E F T.KK := IsScalarTower.of_algebraMap_eq fun z => (coe_inclusion le z).symm
    have : IsGalois F T.KK := IsGalois.tower_top_of_isGalois E _ _
    obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := F) R R' (SetLike.ext fun z : F => h z z.2)
    exact ⟨γ.toRingEquiv, fun z hz => γ.commutes ⟨z, hz⟩, hγ⟩
  obtain ⟨γ, hc, hγ⟩ := key _ _ (tower_fixedField_top_le T N) (tower_isGalois_fixedField_top T) h
  obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 N.toSubgroup N.isClosed γ fun z hz => hc z ((tower_mem_fixedField_iff T _ z).2 hz)
  exact ⟨d, hd, fun z => by rw [e]; exact hγ z⟩

variable (Y) in
theorem exists_openSubgroup_le_ker_zmod_characters : ∃ N : OpenSubgroup Y.Q, ∀ l : Y.Q →* Multiplicative (ZMod p), IsLocallyConstant l → ∀ d ∈ N, l d = 1 := by
  have : Finite {l : Y.Q →* Multiplicative (ZMod p) // IsLocallyConstant l} :=
    Finite.of_injective (fun l => (l.1 ∘ Y.a, l.1 ∘ Y.b)) fun l m h => Subtype.ext
      ((Y.sf.2.2 _ (IsPGroup.of_card (n := 1) (by simp)) (m.1 ∘ Y.a) (m.1 ∘ Y.b) (by simp [rel])).unique
        ⟨l.2, congrArg Prod.fst h, congrArg Prod.snd h⟩ ⟨m.2, rfl, rfl⟩)
  refine ⟨⟨⨅ l : {l : Y.Q →* Multiplicative (ZMod p) // IsLocallyConstant l}, l.1.ker, ?_⟩, fun l h d a => Subgroup.mem_iInf.1 a ⟨l, h⟩⟩
  exact (congrArg IsOpen Subgroup.coe_iInf).mpr (isOpen_iInter_of_finite fun l => l.2.isOpen_fiber 1)

theorem Gs_comap_af {x : T.KK} (hx : x ∈ fx k T.af ⊤) {O : ValuationSubring k} {R : ValuationSubring T.KK} (h : LiesOverGaussPoint O x R) (q : Y.Q) :
    LiesOverGaussPoint O x (R.comap (T.af q : T.KK →+* T.KK)) := by
  refine ⟨fun a => ?_, fun a m => ?_⟩
  · rw [ValuationSubring.mem_comap, RingHom.coe_coe, T.lin.1, h.1]
  · refine (SurfaceActionWeightCriterion.valuation_map_eq_one_iff (e := (T.af q : T.KK →+* T.KK)) (V := R) (fun _ => Iff.rfl) _).1 ?_
    rw [RingHom.coe_coe, map_sub, T.lin.1, (tower_mem_fixedField_top_iff T x).1 hx]
    exact h.2 a m
end

theorem uniqueGaussPointNoInertia_of (ga : GaussPoints₂) (gu : PowerBasisAtGaussPoints) : UniqueGaussPointNoInertia := by
  classical
  intro p hp Y k _ _ _ T hT x hx ht
  obtain ⟨N, hN⟩ := exists_openSubgroup_le_ker_zmod_characters Y
  obtain ⟨al, z, zm, hz⟩ := isAlgebraic_and_exists_primitive_element_fixed_field T hT hx ht N
  obtain ⟨c, hc⟩ := exists_finset_gaussPoint_unique_on_adjoin ga gu ht (al z zm)
  refine ⟨insert (p : k)⁻¹ c, fun O R s g d => ⟨?_, fun i => T.inj (RingEquiv.ext fun w => ?_)⟩⟩
  · have s' : (c : Set k) ⊆ O := fun a m => s (by simp [show a ∈ c from m])
    let D : Subgroup Y.Q :=
      { carrier := {d | SurfaceActionWeightCriterion.PreservesValuationSubring₃ (T.af d) R}
        one_mem' := fun z => by simp
        mul_mem' := fun a b z => by rw [map_mul, RingAut.mul_apply, a, b]
        inv_mem' := fun a z => by rw [← a, ← RingAut.mul_apply, ← map_mul]; simp }
    have cl : IsClosed (D : Set Y.Q) := by
      have : (D : Set Y.Q) = ⋂ z, (fun d => T.af d z) ⁻¹' {y | y ∈ R ↔ z ∈ R} := by ext; rw [Set.mem_iInter]; rfl
      rw [this]
      exact isClosed_iInter fun z => ⟨isLocallyConstant_orbit_map₂ T.lin.2 z _ᶜ⟩
    have : Pf Y.Q := {}
    have dn := (finite_quotients_auxiliary_lemma_holds p Y.Q Y.pro D).1 fun l a b => MonoidHom.ext fun q => by
      have g' := Gs_comap_af T hx g q
      obtain ⟨n, m, e⟩ := exists_mem_conj_valuationSubring_of_agree_on_fixed T N R _ fun u v => ⟨hc O _ _ s' g g' u (hz v), hc O _ _ s' g' g u (hz v)⟩
      have := b (q * n) fun z => by rw [map_mul]; exact e z
      rwa [map_mul, hN l a n m, mul_one] at this
    have : d ∈ closure (D : Set Y.Q) := dn d
    rwa [cl.closure_eq] at this
  · have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k _).injective
    obtain ⟨V, hV⟩ := SurfaceActionWeightCriterion.exists_openNormalSubgroup_fixes T.lin.2 w
    obtain ⟨e, he⟩ := Y.pro V.toOpenSubgroup
    rw [map_one]
    refine eq_of_tame_inertia_pow_apply_eq R (T.af d) (T.lin.1 d) i (fun y => ((ga k _ x ht O).2 R g).2.2 y ?_) (n := p ^ e) ?_ ?_
    · obtain ⟨U, hU⟩ := SurfaceActionWeightCriterion.exists_openNormalSubgroup_fixes T.lin.2 y
      exact (isAlgebraic_and_exists_primitive_element_fixed_field T hT hx ht U.toOpenSubgroup).1 y ((tower_mem_fixedField_iff T _ y).2 hU)
    · have a := (R.valuation_le_one_iff _).2 ((g.1 _).2 (s (Finset.mem_insert_self _ _)))
      have b : R.valuation (p : T.KK) ≠ 0 := by simpa using hp.out.ne_zero
      rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 b)] at a
      rw [Nat.cast_pow, map_pow, le_antisymm ((R.valuation_le_one_iff _).2 (natCast_mem R p)) a, one_pow]
    · rw [← map_pow, ← he]
      exact hV _ (V.toSubgroup.pow_index_mem d)
end ProPGrothendieck.MarkedExtensions₂.M
