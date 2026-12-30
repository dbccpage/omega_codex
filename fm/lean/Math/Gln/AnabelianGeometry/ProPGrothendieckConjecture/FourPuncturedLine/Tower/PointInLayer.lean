import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionWeightCriterion Polynomial IsLocalRing
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ}
theorem g0_lift (O : ValuationSubring K) {f : K[X]} (h : ∀ i, f.coeff i ∈ O) : ∃ A : O[X], A.map O.subtype = f ∧ A.degree = f.degree :=
  exists_degree_eq_of_mem_lifts ((lifts_iff_coeff_lifts f).2 fun i => ⟨⟨_, h i⟩, rfl⟩)
private theorem ne_zero_of_not_isRoot {f : K[X]} {a : K} (h : ¬ f.IsRoot a) : f ≠ 0 := fun o => h (o ▸ eval_zero)
theorem g0_res (O : ValuationSubring K) (a : O) : residue O a = 0 ↔ O.valuation a < 1 := by rw [residue_eq_zero_iff, O.valuation_lt_one_iff]
theorem g0_key (hp : p.Prime) (R : ValuationSubring L) {w : L} {g : K} (e : w ^ p = algebraMap K L g) (m : w ∈ R)
    (n : ∀ h, algebraMap K L h ∈ R → ¬ R.valuation (algebraMap K L h ^ p - w ^ p) < 1) {f : K[X]} (d : f.degree < p) (o : aeval w f ∈ R) (i : ℕ) : algebraMap K L (f.coeff i) ∈ R := by
  let U := R.comap (algebraMap K L)
  have u : ∀ z, algebraMap K L z ∈ R ↔ z ∈ U := fun _ => Iff.rfl
  obtain ⟨j, -, hj⟩ := (insert i f.support).exists_max_image (fun j => U.valuation (f.coeff j)) ⟨i, by simp⟩
  have hj' : ∀ l, U.valuation (f.coeff l) ≤ U.valuation (f.coeff j) := fun l => by
    by_cases z : f.coeff l = 0
    · simp [z]
    exact hj l (by simp [z])
  by_contra c
  have c1 : 1 < U.valuation (f.coeff j) := (not_le.1 fun o => c ((U.valuation_le_one_iff _).1 o)).trans_le (hj' i)
  have c0 : f.coeff j ≠ 0 := fun z => by simp [z] at c1
  obtain ⟨A, a1, a2⟩ := g0_lift U (f := C (f.coeff j)⁻¹ * f) fun l => by
    rw [← U.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_one.trans c1)]
    exact hj' l
  let ι : U →+* R := ((algebraMap K L).comp U.subtype).codRestrict R fun a => a.2
  have : IsLocalHom ι := ⟨fun a h => (U.valuation_eq_one_iff a).2 ((valuation_map_eq_one_iff u a.1).1 ((R.valuation_eq_one_iff _).1 h))⟩
  let G : U := ⟨g, (u g).1 (e ▸ pow_mem m p)⟩
  have ir := X_pow_sub_C_irreducible_of_prime hp (a := residue U G) (residue_surjective.forall.2 fun h z => n h.1 h.2 (by
    rw [e, ← map_pow, ← map_sub, valuation_map_lt_one_iff_of_mem_iff₂ u]
    exact (g0_res U (h ^ p - G)).1 (by rw [map_sub, map_pow, z, sub_self])))
  have A0 : A.map (residue U) ≠ 0 := fun z => by
    have := (g0_res U _).1 ((coeff_map _ j).symm.trans (congrArg (coeff · j) z))
    rw [show (A.coeff j : K) = 1 from (coeff_map U.subtype j).symm.trans (by rw [a1, coeff_C_mul, inv_mul_cancel₀ c0])] at this
    simp at this
  have := (ir.coprime_iff_not_dvd.2 ((monic_X_pow_sub_C _ hp.ne_zero).not_dvd_of_degree_lt A0 (by
    rw [degree_X_pow_sub_C hp.pos]
    exact degree_map_le.trans_lt (by rwa [a2, degree_C_mul (inv_ne_zero c0)])))).map (eval₂RingHom (ResidueField.map ι) (residue R ⟨w, m⟩))
  rw [coe_eval₂RingHom, eval₂_map, ResidueField.map_comp_residue, ← hom_eval₂, eval₂_sub, eval₂_X_pow, eval₂_C, ResidueField.map_residue, ← map_pow,
    show (⟨w, m⟩ : R) ^ p = ι G from Subtype.ext e, sub_self, (g0_res R _).2] at this
  · exact not_isCoprime_zero_zero this
  rw [show ((eval₂ ι ⟨w, m⟩ A : R) : L) = aeval w (A.map U.subtype) from (hom_eval₂ A ι R.subtype _).trans (by rw [aeval_def, eval₂_map]; rfl), a1, map_mul, map_mul, aeval_C]
  exact mul_lt_one_of_lt_of_le ((valuation_map_lt_one_iff_of_mem_iff₂ u _).2 (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ c1)) ((R.valuation_le_one_iff _).2 o)
variable [IsAlgClosed K] {u : L} (t : Transcendental K u) {O : ValuationSubring K} {R R' : ValuationSubring L} {I : Type} [DecidableEq I] {s : Finset I} (b : I → O) (a : I → ℕ) {i : I}
  (hi : i ∈ s) (v : ∀ j ∈ s, j ≠ i → O.valuation (b i - b j) = 1) (G : LiesOverGaussPoint O u R)
include t hi v G
theorem dvd_exponent_of_valuation_pow_sub_prod_lt_one {h : L} (m : h ∈ K⟮u⟯) (o : h ∈ R) (l : R.valuation (h ^ p - ∏ j ∈ s, (u - algebraMap K L (b j)) ^ a j) < 1) : p ∣ a i := by
  classical
  obtain ⟨g, g1, -⟩ := (MarkedExtensions₂.M.gaussPoints_holds K L u t O).2 R G
  obtain ⟨f, q, c, d, rfl⟩ := g1 h m o
  obtain ⟨A, rfl, -⟩ := g0_lift O ((g f).1.1 c)
  obtain ⟨B, rfl, -⟩ := g0_lift O ((g q).1.1 ((R.valuation_le_one_iff _).1 d.le))
  have z : ∀ A : O[X], A.map (residue O) = 0 ↔ R.valuation (aeval u (A.map O.subtype)) < 1 := fun A => by
    simp only [(g _).2, Polynomial.ext_iff, coeff_map, coeff_zero, g0_res]; rfl
  have B0 := fun o => d.not_lt ((z B).1 o)
  have q0 : aeval u (B.map O.subtype) ≠ 0 := fun o => by simp [o] at d
  have e := (z (A ^ p - (∏ j ∈ s, (X - C (b j)) ^ a j) * B ^ p)).2 (by
    rw [← mul_one (R.valuation _), ← one_pow p, ← d, ← map_pow, ← map_mul, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ q0), map_pow, d, one_pow] at l
    simpa [Polynomial.map_prod, map_prod] using l)
  rw [← Finset.mul_prod_erase _ _ hi] at e
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, sub_eq_zero] at e
  have r : ¬ ((∏ j ∈ s.erase i, (X - C (b j)) ^ a j).map (residue O)).IsRoot (residue O (b i)) := by
    rw [IsRoot, eval_map_apply, g0_res, eval_prod]
    refine Eq.not_lt ?_
    rw [SubmonoidClass.coe_finsetProd, map_prod]
    exact Finset.prod_eq_one fun j k => by simp [v j (Finset.mem_of_mem_erase k) (Finset.ne_of_mem_erase k)]
  have H := mul_ne_zero (pow_ne_zero (a i) (X_sub_C_ne_zero (residue O (b i)))) (ne_zero_of_not_isRoot r)
  have := congrArg (fun f => f.roots.count (residue O (b i))) e
  simp only [roots_mul (mul_ne_zero H (pow_ne_zero p B0)), roots_mul H, roots_pow, Multiset.count_add, Multiset.count_nsmul, roots_X_sub_C, Multiset.count_singleton_self,
    Multiset.count_eq_zero.2 fun o => r (isRoot_of_mem_roots o), mul_one, add_zero] at this
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).1 ⟨_, this.symm⟩
theorem g0_one (hp : p.Prime) (G' : LiesOverGaussPoint O u R') (n : ¬ p ∣ a i) {w : L} (e : w ^ p = ∏ j ∈ s, (u - algebraMap K L (b j)) ^ a j) {z : L} (m : z ∈ K⟮u⟯⟮w⟯) (o : z ∈ R) : z ∈ R' := by
  let g : K⟮u⟯ := ⟨w ^ p, e ▸ prod_mem fun _ _ => pow_mem (sub_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) _⟩
  have W : ∀ {R}, LiesOverGaussPoint O u R → w ∈ R := fun {R} G => (R.valuation_le_one_iff _).1 ((pow_eq_one_iff_left hp.ne_zero).1 (by
    rw [← map_pow, e, map_prod]
    exact Finset.prod_eq_one fun j _ => by rw [map_pow, G.2 _ (b j).2, one_pow])).le
  have mo := monic_X_pow_sub_C g hp.ne_zero
  have r : aeval w (X ^ p - C g) = 0 := by rw [map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  obtain ⟨f, rfl⟩ : z ∈ (aeval w : K⟮u⟯[X] →ₐ[K⟮u⟯] L).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← adjoin_simple_toSubalgebra_of_isAlgebraic ⟨_, mo.ne_zero, r⟩]
    exact m
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_modByMonic_eq_self_of_root r] at o ⊢
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => mul_mem (MarkedExtensions₂.M.gaussPoint_mem_of_mem_adjoin_simple MarkedExtensions₂.M.gaussPoints_holds t G G' (SetLike.coe_mem _) (g0_key hp R (g := g) rfl (W G) (fun h c l => n (dvd_exponent_of_valuation_pow_sub_prod_lt_one t b a hi v G h.2 c (e ▸ l)))
    ((degree_modByMonic_lt f mo).trans_eq (degree_X_pow_sub_C hp.pos g)) o j)) (pow_mem (W G') _)
end
theorem g0_gen {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) (l : Q →* Multiplicative (ZMod p)) (c : IsLocallyConstant l)
    (h : ∀ i ≠ 2, l (S.c i (ofAdd 1)) = 1) : l = 1 := by
  refine (S.univ _ (IsPGroup.of_card (n := 1) (by simp)) 1 1 1 (by simp [CuspidalExtension.rel])).unique ⟨c, nofun, nofun, fun i => ?_⟩ ⟨IsLocallyConstant.const _, nofun, nofun, fun _ => rfl⟩
  by_cases o : i = 2
  · simpa [CuspidalExtension.rel, List.ofFn_succ, h, o] using congrArg l S.one
  exact h i o
theorem g0_b {k : Type} [Field k] (O : ValuationSubring k) {x : k} (m : x ∈ O) (a : O.valuation x = 1) (b : O.valuation (1 - x) = 1) (i j : Fin 4) (c : i ≠ 2) (d : j ≠ 2) (e : j ≠ i) :
    O.valuation ((![0, 1, 0, ⟨x, m⟩] i : O) - (![0, 1, 0, ⟨x, m⟩] j : O)) = 1 := by
  have := (O.valuation.map_sub_swap x 1).trans b
  fin_cases i <;> fin_cases j <;> simp [a, b, this] at c d e ⊢
theorem g0_of (km : CoordinateRootsInTower₂) : G0 := by
  classical
  intro p hp k Q _ _ _ _ _ _ S T x u P p2 ne ln O un
  obtain ⟨ζ, y, hζ, hy⟩ := km p k Q S T x u P p2 ne ln 1
  obtain ⟨-, -, ht, hu, -⟩ := ln
  rw [pow_one] at hζ hy
  have : IsGalois k⟮u⟯ T.KK := hu ▸ tower_isGalois_fixedField_top T
  have le := fun {a} (m : a ∈ O) => (O.valuation_le_one_iff a).2 m
  obtain ⟨v, xo⟩ := un
  rw [map_mul, map_mul] at v
  have v3 := eq_one_of_one_le_mul_right (mul_le_one' (le (natCast_mem O p)) (le xo)) (le (sub_mem (one_mem _) xo)) v.ge
  rw [v3, mul_one] at v
  have v2 := eq_one_of_one_le_mul_right (le (natCast_mem O p)) (le xo) v.ge
  rw [v2, mul_one] at v
  have cl : ∀ H : Subgroup Q, IsClosed (H : Set Q) → (∀ l : Q →* Multiplicative (ZMod p), IsLocallyConstant l → (∀ x ∈ H, l x = 1) → l = 1) → ∀ d, d ∈ H := fun H c h d =>
    c.closure_subset ((finite_quotients_auxiliary_lemma_holds p Q S.pro H).1 h d)
  refine ⟨MarkedExtensions₂.M.exists_gaussPoint ht O, fun R d g => ⟨?_, fun i => T.inj (RingEquiv.ext fun w => ?_)⟩⟩
  · let D : Subgroup Q :=
      { carrier := {d | PreservesValuationSubring₃ (T.af d) R}
        one_mem' := fun z => by simp
        mul_mem' := fun a b z => by rw [map_mul, RingAut.mul_apply, a, b]
        inv_mem' := fun a z => by rw [← a, ← RingAut.mul_apply, ← map_mul]; simp }
    refine cl D ?_ (fun l a hl => g0_gen S l a fun i i2 => by_contra fun n => n ?_) d
    · have : (D : Set Q) = ⋂ z, (fun d => T.af d z) ⁻¹' {y | y ∈ R ↔ z ∈ R} := by ext; rw [Set.mem_iInter]; rfl
      rw [this]
      exact isClosed_iInter fun z => ⟨isLocallyConstant_orbit_map₂ T.lin.2 z _ᶜ⟩
    let b : Fin 4 → O := ![0, 1, 0, ⟨x, xo⟩]
    let e : Fin 4 → ℕ := fun j => (l (S.c j (ofAdd 1))).toAdd.val
    let w := ∏ j ∈ Finset.univ.erase 2, y j ^ e j
    have hw : w ^ p = ∏ j ∈ Finset.univ.erase 2, (u - algebraMap k _ (b j)) ^ e j := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j m => ?_
      rw [pow_right_comm, (hy j (Finset.ne_of_mem_erase m)).1]
      fin_cases j <;> simp [cu, b] at m ⊢
    have w0 : w ≠ 0 := fun z => by
      rw [z, zero_pow hp.out.ne_zero] at hw
      exact Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ fun z => by simpa [z] using g.2 _ (b j).2) hw.symm
    let χ : Q →* k := (AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom.comp l
    let H : Subgroup Q :=
      { carrier := {q | T.af q w = algebraMap k _ (χ q) * w}
        one_mem' := by simp
        mul_mem' := fun {a b} (c : _ = _) (d : _ = _) => show _ = _ by rw [map_mul, RingAut.mul_apply, d, map_mul, T.lin.1, c, map_mul, map_mul]; ring
        inv_mem' := fun {a} (c : _ = _) => (T.af a).injective (by
          rw [← RingAut.mul_apply, ← map_mul, map_mul (T.af a), T.lin.1, c, ← mul_assoc, ← map_mul, ← map_mul]; simp) }
    have hH := cl H ⟨((isLocallyConstant_orbit_map₂ T.lin.2 w).prodMk a) {z | z.1 = algebraMap k _ (AddChar.zmodChar p hζ.pow_eq_one z.2.toAdd) * w}ᶜ⟩ fun m c h => g0_gen S m c fun j j2 => h _ (by
      show _ = algebraMap k _ (ζ ^ e j) * w
      have m : j ∈ Finset.univ.erase 2 := by simp [j2]
      simp only [w]
      rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow, (hy j j2).2 j j2, if_pos rfl, Algebra.smul_def, mul_pow, map_pow, mul_assoc, map_prod]
      congr 2
      refine Finset.prod_congr rfl fun r o => ?_
      rw [map_pow, (hy r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase o))).2 j j2, if_neg (Finset.ne_of_mem_erase o).symm])
    have z0 : ∀ c : Multiplicative (ZMod p), p ∣ c.toAdd.val → c = 1 := fun c o => (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt o (ZMod.val_lt _))
    have one := fun {R R'} (g : LiesOverGaussPoint O u R) (g' : LiesOverGaussPoint O u R') {z} => g0_one (z := z) ht b e (s := Finset.univ.erase 2) (i := i) (by simp [i2]) (fun j m => g0_b O xo v2 v3 i j i2 (Finset.ne_of_mem_erase m)) g hp.out g' (fun o => n (z0 _ o)) hw
    generalize S.c i (ofAdd 1) = q
    have g' : LiesOverGaussPoint O u (R.comap (T.af q : T.KK →+* T.KK)) := (gs_map_iff (e := (T.af q : T.KK →+* T.KK)) (fun _ => Iff.rfl) (T.lin.1 q) O u).1
      (by rwa [RingHom.coe_coe, (tower_mem_fixedField_top_iff T u).1 (hu ▸ mem_adjoin_simple_self k u)])
    obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := k⟮u⟯⟮w⟯) R (R.comap (T.af q : T.KK →+* T.KK)) (SetLike.ext fun z => ⟨one g g' z.2, one g' g z.2⟩)
    obtain ⟨c, -, f⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ γ.toRingEquiv fun z hz => γ.commutes (algebraMap k⟮u⟯ _ ⟨z, hu ▸ (tower_mem_fixedField_iff T _ z).2 hz⟩)
    have := hl (q * c) fun z => by rw [map_mul, f]; exact hγ z
    have o : T.af c w = _ := hH c
    rw [f, show γ.toRingEquiv w = w from γ.commutes (AdjoinSimple.gen _ w), eq_comm, mul_eq_right₀ w0, map_eq_one_iff _ (algebraMap k T.KK).injective] at o
    rwa [map_mul, z0 (l c) ((hζ.pow_eq_one_iff_dvd _).1 o), mul_one] at this
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_fixes T.lin.2 w
  obtain ⟨e, he⟩ := S.pro V.toOpenSubgroup
  rw [map_one]
  refine MarkedExtensions₂.M.eq_of_tame_inertia_pow_apply_eq R (T.af d) (T.lin.1 d) i (fun y => ((MarkedExtensions₂.M.gaussPoints_holds k _ u ht O).2 R g).2.2 y (Algebra.IsAlgebraic.isAlgebraic _)) (n := p ^ e) ?_ ?_
  · rw [Nat.cast_pow, map_pow, ← map_natCast (algebraMap k T.KK), (valuation_map_eq_one_iff g.1 _).2 v, one_pow]
  rw [← map_pow, ← he]
  exact hV _ (V.toSubgroup.pow_index_mem d)
end ProPGrothendieck.FourPuncturedLine.G
