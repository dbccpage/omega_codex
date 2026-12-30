import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 800000 in
theorem discLiftsToPointField_of_discRingIsLocalRing (km : Z.TowerLayersStatement) (lo : DiscRingIsLocalRing) : DiscLiftsToPointField := by
  classical
  intro p _ X U O W s le nO dk
  obtain ⟨-, -, -, ga, au, fU, -⟩ := km p X U _ rfl
  have fx' := fun Q => (km p X Q _ rfl).2.2.2.2.2.1
  obtain ⟨na, vc, dx, gd⟩ := X.gd
  have aL : ∀ a ∈ W.A, a ∈ fx (Qb p) X.T.af U := fun a m => ((dk.2.2.1 a).1 m).1
  have l1 : ∀ {a}, IsIntegral W.A a → W.valuation a ≤ 1 := fun i => (W.W.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral_subring _ dk.2.2.2.1 i)
  have ti : ∀ σ : RingAut X.T.KK, (∀ a ∈ W.A, σ a ∈ W.A) → ∀ {a}, IsIntegral W.A a → IsIntegral W.A (σ a) := fun σ h _ i => i.map_of_comp_eq (σ.toRingHom.restrict _ _ h) σ.toRingHom rfl
  let B : Subring X.T.KK := (fx (Qb p) X.T.af O).toSubring ⊓ (integralClosure W.A _).toSubring
  have mm : ∀ d e a, X.T.af (d * e) a = X.T.af d (X.T.af e a) := fun d e a => by rw [map_mul]; rfl
  have st : ∀ d ∈ U, ∀ a ∈ B, X.T.af d a ∈ B := fun d o a m => ⟨(fx' O _).2 fun x u => by
    rw [← mm, ← mul_inv_cancel_left d (x * d), mm, ← mul_assoc, (fx' O a).1 m.1 (d⁻¹ * x * d) (nO.conj_mem' ⟨x, le u⟩ u ⟨d, o⟩)], ti _ (fun a m => ((fU a).1 (aL a m) d o).symm ▸ m) m.2⟩
  have oU : ∀ d ∈ O, FixesPointOverDisc X U O W d := fun d o => ⟨le o, fun a u _ => by rw [(fx' O a).1 u d o, sub_self, map_zero]; exact zero_lt_one⟩
  let G : Subgroup X.P := ⟨⟨⟨{d | FixesPointOverDisc X U O W d}, fun {d e} x y => ⟨mul_mem x.1 y.1, fun a u i => by
    rw [mm, ← sub_add_sub_cancel _ (X.T.af e a)]; exact W.valuation.map_add_lt (x.2 _ (st e y.1 a ⟨u, i⟩).1 (st e y.1 a ⟨u, i⟩).2) (y.2 a u i)⟩⟩, oU 1 (one_mem _)⟩, fun {d} x => ⟨inv_mem x.1, fun a u i => by
    have := x.2 _ (st _ (inv_mem x.1) a ⟨u, i⟩).1 (st _ (inv_mem x.1) a ⟨u, i⟩).2
    rwa [← mm, mul_inv_cancel, map_one, Valuation.map_sub_swap] at this⟩⟩
  obtain ⟨U', hU⟩ : ∃ U' : OpenSubgroup X.P, ∀ d, d ∈ U' ↔ FixesPointOverDisc X U O W d := ⟨⟨G, Subgroup.isOpen_mono (H₂ := G) oU O.isOpen⟩, fun _ => .rfl⟩
  have cs : ∀ a ∈ B, ∃ c ∈ B, (∀ d, X.T.af d c = c) ∧ W.valuation (a - c) < 1 := fun a ⟨_, f, mo, z⟩ => by
    obtain ⟨_, φ, -, h⟩ := exists_expansion_hom_valuation_sub_constantCoeff_lt dk
    have m := mem_valuationSubring_of_isIntegral_subring _ dk.2.2.2.1 ⟨f, mo, z⟩
    obtain ⟨r, -, e⟩ := (valuation_aeval_sub_lt_one_and_exists_root (e := (PowerSeries.constantCoeff.comp (C.integralSeriesOverFiniteExtensions p).subtype).comp φ) dk.2.2.2.1 (fun a => (h a).2.2) m).2 f mo z
    exact ⟨_, ⟨IntermediateField.algebraMap_mem _ r, isIntegral_algebraMap (x := (⟨_, h1_c vc dk r ((vc r).ge.trans (dk.1.1 _ (by simpa using sub_mem m ((W.W.valuation_le_one_iff _).1 e.le))))⟩ : W.A))⟩, fun d => X.T.lin.1 d r, e⟩
  have : ∀ g : U.toSubgroup, ∃ a ∈ B, W.valuation a = 1 ∧ (g.1 ∉ U' → W.valuation (X.T.af g a) < 1) := fun g => (em (g.1 ∈ U')).elim (fun o => ⟨1, one_mem _, map_one _, fun n => (n o).elim⟩) fun n => by
    obtain ⟨a, m, o⟩ : ∃ a ∈ B, ¬ W.valuation (X.T.af g a - a) < 1 := by_contra fun q => n ((hU _).2 ⟨g.2, fun a u i => by_contra fun z => q ⟨a, ⟨u, i⟩, z⟩⟩)
    obtain ⟨c, c1, c2, c3⟩ := cs _ (st _ g.2 a m)
    exact ⟨a - c, sub_mem m c1, (l1 (sub_mem m c1).2).antisymm (not_lt.1 fun q => o (by simpa using W.valuation.map_sub_lt c3 q)), fun _ => by rwa [map_sub, c2]⟩
  choose a a1 a2 a3 using this
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have := Subgroup.quotient_finite_of_isOpen (O.toSubgroup.subgroupOf U.toSubgroup) (O.isOpen.preimage continuous_subtype_val)
  have := Fintype.ofFinite (_ ⧸ O.toSubgroup.subgroupOf U.toSubgroup)
  have rp : ∀ g ∈ U, ∃ q : _ ⧸ O.toSubgroup.subgroupOf U.toSubgroup, (q.out.1 ∈ U' → g ∈ U') ∧ ∀ x ∈ B, X.T.af q.out x = X.T.af g x := fun g o => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (O.toSubgroup.subgroupOf U.toSubgroup) ⟨g, o⟩
    exact ⟨_, fun q => (U'.toSubgroup.mul_mem_cancel_right ((hU _).2 (oU _ h.2))).1 (by rw [e] at q; exact q), fun x m => by rw [e]; exact (mm _ _ _).trans (congrArg _ ((fx' O x).1 m.1 _ h.2))⟩
  have pr : ∀ {I : Type} (T : Finset I) (x : I → X.T.KK), (∀ i ∈ T, x i ∈ B) → ∀ g ∈ U, ∀ i ∈ T, W.valuation (X.T.af g (x i)) < 1 → W.valuation (X.T.af g (∏ i ∈ T, x i)) < 1 := fun T x h g o i m q => by
    rw [← Finset.mul_prod_erase _ _ m, map_mul, map_mul]
    exact mul_lt_one_of_lt_of_le q (l1 (st g o _ (prod_mem fun j u => h j (Finset.mem_of_mem_erase u))).2)
  obtain ⟨b, b1, b2, b3⟩ : ∃ b ∈ B, W.valuation b = 1 ∧ ∀ g ∈ U, g ∉ U' → W.valuation (X.T.af g b) < 1 := ⟨∏ q : _ ⧸ O.toSubgroup.subgroupOf U.toSubgroup, a q.out, prod_mem fun _ _ => a1 _, by simp [a2], fun g o n =>
    (rp g o).elim fun q h => pr _ _ (fun _ _ => a1 _) g o q (Finset.mem_univ _) (h.2 _ (a1 _) ▸ a3 _ (mt h.1 n))⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset X.T.KK, ∀ x, x ∈ T ↔ ∃ h ∈ U', X.T.af h b = x := ((Set.finite_range fun q : _ ⧸ O.toSubgroup.subgroupOf U.toSubgroup => X.T.af q.out b).subset (t := {x | ∃ h ∈ U', X.T.af h b = x}) fun _ ⟨h, o, e⟩ =>
    (rp h ((hU h).1 o).1).imp fun _ q => (q.2 b b1).trans e).exists_finset
  have tB : ∀ x ∈ T, x ∈ B := fun x m => ((hT x).1 m).elim fun h o => o.2 ▸ st h ((hU h).1 o.1).1 b b1
  obtain ⟨η, e1, e2, e3, e4⟩ : ∃ η ∈ B, W.valuation η = 1 ∧ (∀ g ∈ U, W.valuation (X.T.af g η) = 1 → g ∈ U') ∧ ∀ g ∈ U', X.T.af g η = η := ⟨∏ x ∈ T, x, prod_mem tB, by
      rw [map_prod]; exact Finset.prod_eq_one fun x m => ((hT x).1 m).elim fun h o => o.2 ▸ (W.valuation.map_eq_of_sub_lt (b2 ▸ ((hU h).1 o.1).2 b b1.1 b1.2)).trans b2,
    fun g o q => by_contra fun n => (pr T id tB g o b ((hT b).2 ⟨1, one_mem _, by rw [map_one]; rfl⟩) (b3 g o n)).ne q, fun g o => by
      rw [map_prod]
      refine Finset.prod_nbij (X.T.af g) (fun x m => ((hT x).1 m).elim fun h u => (hT _).2 ⟨g * h, mul_mem o u.1, u.2 ▸ mm _ _ _⟩) (X.T.af g).injective.injOn (fun x m => ((hT x).1 m).elim fun h u =>
        ⟨_, (hT _).2 ⟨g⁻¹ * h, mul_mem (inv_mem o) u.1, rfl⟩, by rw [← mm, mul_inv_cancel_left, u.2]⟩) fun _ _ => rfl⟩
  have uu : U'.toSubgroup ≤ U := fun d o => ((hU d).1 o).1
  have fx1 : ∀ σ : X.T.KK ≃ₐ[fx (Qb p) X.T.af U] X.T.KK, W.valuation (σ η) = 1 → ∀ x ∈ fx (Qb p) X.T.af U', σ x = x := fun σ o x m => (au σ).elim fun d q => (q.2 x).trans ((fx' U' x).1 m d (e3 d q.1 (q.2 η ▸ o)))
  have eL := (fx' U' η).2 e4
  have ad : (fx (Qb p) X.T.af U)⟮η⟯.restrictScalars (Qb p) = fx (Qb p) X.T.af U' := le_antisymm (by rw [restrictScalars_adjoin, adjoin_le_iff]; exact Set.union_subset (fx_antitone_subgroup uu) (Set.singleton_subset_iff.2 eL)) fun x m =>
    (InfiniteGalois.fixedField_fixingSubgroup _).le fun σ => fx1 σ.1 ((congrArg _ (σ.2 ⟨η, mem_adjoin_simple_self _ η⟩)).trans e2) x m
  have ad' : adjoin (Qb p) (insert η (fx (Qb p) X.T.af U : Set X.T.KK)) = fx (Qb p) X.T.af U' := by rw [← ad, restrictScalars_adjoin, Set.union_singleton]
  have cj : ∀ V : ValuationSubring X.T.KK, (∀ x ∈ fx (Qb p) X.T.af U, x ∈ V ↔ x ∈ W.W) → η⁻¹ ∈ V → ∀ x ∈ fx (Qb p) X.T.af U', x ∈ W.W ↔ x ∈ V := fun V h o x m => by
    obtain ⟨γ, q⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := fx (Qb p) X.T.af U) V W.W (SetLike.ext fun a : fx (Qb p) X.T.af U => h a a.2)
    obtain ⟨d, u, w⟩ := au γ
    rw [← q, fx1 γ ((l1 (w η ▸ (st d u η e1).2)).antisymm (not_lt.1 fun z => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 z).elim ((map_ne_zero γ).2 fun y => by simp [y] at e2) (· (map_inv₀ γ η ▸ (q _).2 o)))) x m]
  have s1 : ∀ {v' L'} {W' : ResidueDisc₂ X.T.KK}, IsDiscParameter₂ v' X.D L' W' s → s⁻¹ ∉ W'.W := fun h => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 h.2.1.2.1).resolve_left fun o => (disc_parameter_eq_one_and_ne_algebraMap h).2 0 (by rw [o, map_zero])
  obtain ⟨d1, γ, A', i1, i2, i3, i4, em⟩ := exists_conjugate_expansion_extension na vc dk e1.2 e2 fun σ o => fx1 σ o η eL
  rw [ad] at em
  have gc : ∀ c : Qb p, X.v (γ (algebraMap _ _ c)) = ‖c‖ := fun c => (congrArg X.v (γ.commutes (algebraMap _ (fx (Qb p) X.T.af U) c))).trans (vc c)
  obtain ⟨W', dk', j1⟩ := (h0_main p _ _ X.D _ X.odd (fun a b => (congrArg X.v (map_add γ a b)).trans_le (na _ _)) gc s (isAlgebraic_adjoin_branchedGaloisCover X.T (H.transcendental_of_ne_algebraMap₂ (disc_parameter_eq_one_and_ne_algebraMap dk).2)) (fun z => by
    obtain ⟨-, -, -, -, h5, _, _, -, k, -⟩ := dk
    obtain ⟨b, u, b0, w⟩ := (h5 _ (fx_antitone_subgroup le_top gd.1.1.1)).1
    have := fun a m => (k ⟨a, m⟩).2.2.2.elim fun _ q => q.1.symm.trans (mul_eq_zero_of_right _ z)
    simpa [this b u, dx, b0] using this _ w)).2 A' em
  replace j1 := fun a m => j1 a m (i4 a m)
  have ww := cj W'.W (mem_iff_mem_of_dk_of_inv_not_mem dk (fun a m => dk'.2.2.2.1 a (j1 a (i1 m))) (fun a m o => dk'.1.2.1 a ((congrArg X.v (γ.commutes ⟨a, m⟩)).trans_lt o)) (s1 dk')) (dk'.2.2.2.1 _ (j1 _ i3))
  replace dk' := dk_congr_of_eqOn dk' dk.1 (abs_eq_of_dk_of_le_one gc vc dk' fun a m o => dk.1.1 a ((ww a m).2 o)) ww
  have lw := lo p _ X.v X.D _ X.odd na vc W ⟨W.W, W'.A⟩ s _ η (j1 η i2) dk (ad'.symm ▸ dk') rfl (fun a m => j1 a (i1 m)) (minpoly.monic e1.2) (minpoly.aeval _ η) d1
  refine ⟨U', _, hU, lw, dk', fun N ⟨_, ⟨_, hB⟩, _⟩ ⟨S, hS⟩ => ?_, η, j1 η i2, _, ad', minpoly.monic e1.2, minpoly.aeval _ η, d1⟩
  obtain ⟨S', hS'⟩ := H.fg_fixedField_openSubgroup X U'
  have key : ∀ σ : X.T.KK ≃ₐ[N] X.T.KK, (∀ a ∈ insert s (insert η (S ∪ S')), σ a = a) → (∀ a ∈ W'.A, σ a ∈ W'.A) ∧ ∀ a ∈ fx (Qb p) X.T.af U', X.v (σ a) = X.v a := fun σ h => by
    obtain ⟨k1, k2⟩ := hS σ fun a m => h a (by simp [m])
    obtain ⟨g, hg⟩ := Z.exists_padicAbsGaloisGroup_pow_apply_algebraMap (θ := σ.toRingEquiv) fun c => σ.commutes ⟨_, hB.ge (Subfield.subset_closure (Or.inr ⟨c, rfl⟩))⟩
    have k3 : ∀ a ∈ W.A, σ a ∈ W.A := fun a m => k1.le ⟨a, m, rfl⟩
    have k4 := cj (W.W.comap σ.toRingHom) (mem_iff_mem_of_dk_of_inv_not_mem dk (fun a m => dk.2.2.2.1 _ (k3 a m)) (fun a m o => dk.1.2.1 _ ((k2 a m).trans_lt o)) (show σ s⁻¹ ∉ W.W by rw [map_inv₀, h s (by simp)]; exact s1 dk))
      (show σ η⁻¹ ∈ W.W by rw [map_inv₀, h η (by simp)]; exact dk'.2.2.2.1 _ (j1 _ i3))
    have k5 : ∀ a ∈ fx (Qb p) X.T.af U', σ a ∈ fx (Qb p) X.T.af U' := fun a m => (Subfield.closure_le (t := (fx (Qb p) X.T.af U').toSubfield.comap σ.toRingHom)).2 (Set.union_subset
      (by rintro _ ⟨c, rfl⟩; exact show σ _ ∈ fx (Qb p) X.T.af U' from (show σ _ = _ from hg 1 c) ▸ IntermediateField.algebraMap_mem _ _) fun x o => show σ x ∈ fx (Qb p) X.T.af U' by rw [h x (by simp [show x ∈ S' from o])]; exact hS'.le (subset_adjoin _ _ o)) (hS'.ge m)
    have k6 : ∀ a ∈ fx (Qb p) X.T.af U', IsIntegral W.A a → σ a ∈ W'.A := fun a m i => (dk'.2.2.1 _).2 ⟨k5 a m, dk.1.1 _ (mem_valuationSubring_of_isIntegral_subring _ dk.2.2.2.1 (ti σ.toRingEquiv k3 i)), fun V z =>
      mem_valuationSubring_of_isIntegral_subring V (fun a m => ((dk'.2.2.1 a).1 (lw.2.1 m)).2.2 V z) (ti σ.toRingEquiv k3 i)⟩
    refine ⟨fun a m => ?_, abs_eq_of_dk_of_le_one (v' := X.v.comp (f := σ.toRingHom) σ.injective) vc (fun c => (k2 _ (IntermediateField.algebraMap_mem _ c)).trans (vc c)) dk' fun a m o => dk.1.1 _ ((k4 a m).1 o)⟩
    obtain ⟨c, c1, c2, c3, c4⟩ := lw.2.2 a m
    have cL := ((dk'.2.2.1 c).1 c1).1
    have c0 : σ c ≠ 0 := (map_ne_zero σ).2 fun y => by simp [y] at c3
    simpa [c0] using mul_mem (k6 _ (mul_mem ((dk'.2.2.1 a).1 m).1 cL) c4) (inv_mem_disc_ring_of_valuation_eq_one dk' (k6 c cL c2) ((l1 (ti σ.toRingEquiv k3 c2)).antisymm (not_lt.1 fun z => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 z).elim c0
      (· (map_inv₀ σ c ▸ (k4 _ (inv_mem cL)).1 ((W.W.valuation_le_one_iff _).1 (by rw [map_inv₀, show W.W.valuation c = 1 from c3, inv_one])))))))
  exact ⟨_, fun σ h => ⟨Set.Subset.antisymm (Set.image_subset_iff.2 (key σ h).1) fun a m => ⟨_, (key σ.symm fun x o => σ.symm_apply_eq.2 (h x o).symm).1 a m, σ.apply_symm_apply a⟩, (key σ h).2⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
