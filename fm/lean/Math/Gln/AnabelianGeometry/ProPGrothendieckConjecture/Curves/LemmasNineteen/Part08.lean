import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A MulAction
open ValuationSubring hiding one_mem zero_mem mul_mem add_mem neg_mem
open scoped Pointwise
variable {k E G : Type} [Field k] [Field E] [Algebra k E] {W W' : ValuationSubring E} {y a a' t : E} {c : k} [Group G] [MulSemiringAction G E] {N : Subgroup G}
theorem p1_mk (f : ∀ ν ∈ N, ν • t = t) (g : G) : (g : G ⧸ N).out • t = g • t := by
  obtain ⟨ν, e⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [e, mul_smul, f _ ν.2]
theorem p1_out (f : ∀ ν ∈ N, ν • t = t) (γ : G) (q : G ⧸ N) : γ • q.out • t = (γ • q).out • t := by
  rw [← Quotient.coe_smul_out, p1_mk f, smul_eq_mul, mul_smul]
theorem smul_sum_quotient_out_smul [Fintype (G ⧸ N)] (f : ∀ ν ∈ N, ν • t = t) (γ : G) : γ • ∑ q : G ⧸ N, q.out • t = ∑ q : G ⧸ N, q.out • t := by
  rw [Finset.smul_sum]; exact Fintype.sum_equiv (toPerm γ) _ _ (p1_out f γ)
variable [IsAlgClosed k] [SMulCommClass G k E]
theorem place_smul₂ (h : IsPlaceTrivialOnConstants k W) (γ : G) : IsPlaceTrivialOnConstants k (γ • W) := place_of_ne_top_of_isAlgClosed (fun e => h.1 (top_unique fun z _ => (smul_mem_pointwise_smul_iff (g := γ)).1 (e ▸ mem_top _)))
  fun c => by rw [mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]; exact place_algebraMap_mem h c
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Algebra.IsAlgebraic k⟮y⟯ E] (p : ℕ) [Fact p.Prime] [CharP k p]
variable (k G y) in
def groupActionHypothesis : Prop := Transcendental k y ∧ (∀ a : E, IsOpen {γ : G | γ • a = a}) ∧ (∀ γ : G, γ • y = y) ∧ ∀ (W : ValuationSubring E) (γ : G), IsPlaceTrivialOnConstants k W → γ • W = W → γ = 1
variable (H : groupActionHypothesis k G y)
include H
section
omit [IsAlgClosed k] [SMulCommClass G k E] [IsTopologicalGroup G] [CompactSpace G] [Algebra.IsAlgebraic k⟮y⟯ E]
theorem p1_sub (N : Subgroup G) : groupActionHypothesis k N y := ⟨H.1, fun a => (H.2.1 a).preimage continuous_subtype_val, fun γ => H.2.2.1 γ, fun W γ h e => Subtype.ext (H.2.2.2 W γ h e)⟩
theorem p1_y (m : y ∈ W) (γ : G) : y ∈ γ • W := by rwa [mem_pointwise_smul_iff_inv_smul_mem, H.2.2.1]
end
omit [IsTopologicalGroup G] [CompactSpace G] [Algebra.IsAlgebraic k⟮y⟯ E] in
theorem smul_mem_regularWhereRegularSubring (m : a ∈ regularWhereRegularSubring k y) (γ : G) : γ • a ∈ regularWhereRegularSubring k y := p1_R.2 fun _ h o => mem_inv_pointwise_smul_iff.1 (p1_R.1 m _ (place_smul₂ h _) (p1_y H o _))
include p
variable (a a') in
theorem p1_k2 (h : IsPlaceTrivialOnConstants k W) (h' : IsPlaceTrivialOnConstants k W') (m : y ∈ W) (m' : y ∈ W') (n : ∀ γ : G, γ • W ≠ W') : ∃ t ∈ regularWhereRegularSubring k y, (∀ γ : G, γ • t = t) ∧ (t - 1) * a ∈ W ∧ t * a' ∈ W' := by
  choose u u1 u2 u3 using fun ν : G => p1_sep (ν⁻¹ • a) a' p H.1 (place_smul₂ h ν⁻¹) h' (p1_y H m _) m' (n _)
  obtain ⟨s, e⟩ := isCompact_univ.elim_finite_subcover (fun ν : G => (ν⁻¹ * ·) ⁻¹' {γ | γ • u ν = u ν}) (fun ν => (H.2.1 _).preimage (continuous_const.mul continuous_id))
    fun ν _ => Set.mem_iUnion.2 ⟨ν, by simp⟩
  have r := fun ν => sub_mem (one_mem _) (u1 ν)
  have b := sub_mem (one_mem _) (prod_mem fun ν (_ : ν ∈ s) => r ν)
  have b' : (1 - ∏ ν ∈ s, (1 - u ν)) * a' ∈ W' := by
    rw [← neg_sub, neg_mul]; exact neg_mem (p1_p1 s fun ν _ => ⟨p1_R.1 (r ν) _ h' m', by simpa using u3 ν⟩)
  have d : ∀ μ : G, (μ • (1 - ∏ ν ∈ s, (1 - u ν)) - 1) * a ∈ W := fun μ => by
    obtain ⟨ν, i, j⟩ := Set.mem_iUnion₂.1 (e (Set.mem_univ μ))
    have j : μ • u ν = ν • u ν := inv_smul_eq_iff.1 ((mul_smul _ _ _).symm.trans j)
    rw [smul_sub, smul_one, sub_sub_cancel_left, neg_mul, Finset.smul_prod']
    refine neg_mem (p1_p0 s (fun ν _ => p1_R.1 (smul_mem_regularWhereRegularSubring H (r ν) μ) _ h m) i ?_)
    rw [← neg_sub, smul_neg, neg_mul, smul_sub, j]
    simpa [smul_sub] using mem_inv_pointwise_smul_iff.1 (u2 ν)
  generalize 1 - ∏ ν ∈ s, (1 - u ν) = t at b b' d
  have := (stabilizer G t).quotient_finite_of_isOpen (H.2.1 t)
  have := Fintype.ofFinite (G ⧸ stabilizer G t)
  have f : ∀ ν ∈ stabilizer G t, ν • t = t := fun _ => id
  refine ⟨∏ q : G ⧸ stabilizer G t, q.out • t, prod_mem fun q _ => smul_mem_regularWhereRegularSubring H b _, fun γ => ?_, p1_p1 _ fun q _ => ⟨p1_R.1 (smul_mem_regularWhereRegularSubring H b _) _ h m, d _⟩,
    p1_p0 _ (fun q _ => p1_R.1 (smul_mem_regularWhereRegularSubring H b _) _ h' m') (Finset.mem_univ ((1 : G) : G ⧸ stabilizer G t)) (by rwa [p1_mk f, one_smul])⟩
  rw [Finset.smul_prod']; exact Fintype.prod_equiv (toPerm γ) _ _ (p1_out f γ)
variable (a) in
theorem exists_invariant_separating_place_orbits (h : IsPlaceTrivialOnConstants k W) (m : y ∈ W) {J : Type} [Finite J] (U : J → ValuationSubring E) (b : J → E) :
    ∃ t ∈ regularWhereRegularSubring k y, (∀ γ : G, γ • t = t) ∧ (t - 1) * a ∈ W ∧ ∀ i, IsPlaceTrivialOnConstants k (U i) → y ∈ U i → (∀ γ : G, γ • W ≠ U i) → t * b i ∈ U i := by
  have := Fintype.ofFinite {i // IsPlaceTrivialOnConstants k (U i) ∧ y ∈ U i ∧ ∀ γ : G, γ • W ≠ U i}
  choose u u1 u2 u3 u4 using fun i : {i // IsPlaceTrivialOnConstants k (U i) ∧ y ∈ U i ∧ ∀ γ : G, γ • W ≠ U i} => p1_k2 a (b i) p H h i.2.1 m i.2.2.1 i.2.2.2
  exact ⟨∏ i, u i, prod_mem fun i _ => u1 i, fun γ => by simp [Finset.smul_prod', u2], p1_p1 _ fun i _ => ⟨p1_R.1 (u1 i) _ h m, u3 i⟩,
    fun i e f g => p1_p0 _ (fun j _ => p1_R.1 (u1 j) _ e f) (Finset.mem_univ ⟨i, e, f, g⟩) (u4 ⟨i, e, f, g⟩)⟩
variable (a') in
theorem p1_tr (h : IsPlaceTrivialOnConstants k W) (m : y ∈ W) (o : IsOpen (N : Set G)) [Fintype (G ⧸ N)] (f : ∀ ν ∈ N, ν • a = a) :
    ∃ t ∈ regularWhereRegularSubring k y, (∀ ν ∈ N, ν • t = t) ∧ (∑ q : G ⧸ N, q.out • (t * a) - a) * a' ∈ W := by
  classical
  have := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen o).isCompact
  obtain ⟨t, r, u, v, w⟩ := exists_invariant_separating_place_orbits (a * a') p (p1_sub H N) h m (fun q : G ⧸ N => q.out⁻¹ • W) fun q => a * q.out⁻¹ • a'
  refine ⟨t, r, fun ν e => u ⟨ν, e⟩, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : G) : G ⧸ N)), p1_mk (fun ν e => by rw [smul_mul', f ν e]; exact congrArg (· * a) (u ⟨ν, e⟩)), one_smul, add_sub_right_comm, add_mul, Finset.sum_mul]
  refine add_mem (by convert v using 1; ring) (sum_mem fun q e => ?_)
  have := mem_inv_pointwise_smul_iff.1 (w q (place_smul₂ h _) (p1_y H m _) fun γ g => Finset.ne_of_mem_erase e (by
    rw [← H.2.2.2 W (q.out * γ) h (by rw [mul_smul, ← eq_inv_smul_iff]; exact g), QuotientGroup.mk_mul_of_mem _ γ.2, QuotientGroup.out_eq']))
  simpa [mul_assoc] using this
theorem p1_dense (h : IsPlaceTrivialOnConstants k W) (m : y ∈ W) (a b : E) : ∃ a', (∀ γ : G, γ • a' = a') ∧ (a - a') / b ∈ W := by
  have := (stabilizer G a).quotient_finite_of_isOpen (H.2.1 a)
  have := Fintype.ofFinite (G ⧸ stabilizer G a)
  obtain ⟨t, -, u, v⟩ := p1_tr (N := stabilizer G a) b⁻¹ p H h m (H.2.1 a) fun _ => id
  exact ⟨_, smul_sum_quotient_out_smul (t := t * a) fun ν e => by rw [smul_mul', u ν e, e], by rw [← neg_sub, neg_div, div_eq_mul_inv]; exact neg_mem v⟩
theorem p1_t1 (o : IsOpen (N : Set G)) [Fintype (G ⧸ N)] : ∃ t ∈ regularWhereRegularSubring k y, (∀ ν ∈ N, ν • t = t) ∧ ∑ q : G ⧸ N, q.out • t = 1 := by
  let A : Subring E := regularWhereRegularSubring k y ⊓ (FixedPoints.subfield G E).toSubring
  let I : Ideal A := {
    carrier := {a | ∃ t ∈ regularWhereRegularSubring k y, (∀ ν ∈ N, ν • t = t) ∧ ∑ q : G ⧸ N, q.out • t = a}
    zero_mem' := ⟨0, zero_mem _, by simp, by simp⟩
    add_mem' := fun ⟨t, r, u, v⟩ ⟨t', r', u', v'⟩ => ⟨t + t', add_mem r r', fun ν e => by rw [smul_add, u ν e, u' ν e], by simp [Finset.sum_add_distrib, v, v']⟩
    smul_mem' := fun c _ ⟨t, r, u, v⟩ => have f : ∀ γ : G, γ • c.1 = c := c.2.2
      ⟨c * t, mul_mem c.2.1 r, fun ν e => by rw [smul_mul', u ν e, f], by simp [f, ← Finset.mul_sum, v]⟩ }
  by_contra n
  obtain ⟨U, l, e⟩ := I.image_subset_nonunits_valuationSubring fun e => n (e.ge (Submodule.mem_top (x := (1 : A))))
  obtain ⟨W, h, m, l⟩ : ∃ W, IsPlaceTrivialOnConstants k W ∧ y ∈ W ∧ W ≤ U := by
    obtain rfl | n := eq_or_ne U ⊤
    · obtain ⟨W, a, b, e⟩ := FinitelyGeneratedFields.exists_valuationSubring_valuation_sub_const_lt_one y H.1 0
      exact ⟨W, place_of_ne_top_of_isAlgClosed a b, mem_place_of_valuation_sub_lt_one₃ (place_of_ne_top_of_isAlgClosed a b) e, le_top⟩
    exact ⟨U, place_of_ne_top_of_isAlgClosed n fun c => l ⟨p1_R.2 fun _ h _ => place_algebraMap_mem h c, fun γ => smul_algebraMap γ c⟩, l ⟨p1_R.2 fun _ _ => id, H.2.2.1⟩, le_rfl⟩
  obtain ⟨b, -, b0⟩ := SetLike.exists_of_lt h.1.lt_top
  obtain ⟨t, r, u, v⟩ := p1_tr (a := 1) b p H h m o fun ν _ => smul_one ν
  rw [mul_one] at v
  have : W.valuation (∑ q : G ⧸ N, q.out • t) < 1 := W.mem_nonunits_iff.1 (nonunits_le_nonunits.2 l (e ⟨⟨_, sum_mem fun q _ => smul_mem_regularWhereRegularSubring H r _, smul_sum_quotient_out_smul u⟩, ⟨t, r, u, rfl⟩, rfl⟩))
  rw [← W.valuation_le_one_iff, map_mul, Valuation.map_sub_swap, W.valuation.map_one_sub_of_lt this, one_mul, W.valuation_le_one_iff] at v
  exact b0 v
variable (k G y) in
def finiteOrbitsOverEachPoint : Prop := ∀ c : k, ∃ T : Set (ValuationSubring E), T.Finite ∧ ∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → W.valuation (y - algebraMap k E c) < 1 → ∃ γ : G, γ • W ∈ T
theorem p1_fin (d : subsetConditionOverSubfield k⟮y⟯ {a : E | ∀ γ : G, γ • a = a}) : finiteOrbitsOverEachPoint k G y := fun c => by
  have : (Quotient.mk (orbitRel G (ValuationSubring E)) '' {W | IsPlaceTrivialOnConstants k W ∧ W.valuation (y - algebraMap k E c) < 1}).Finite := by_contra fun n => by
    obtain ⟨d, r⟩ := d
    let e := (Fin.valEmbedding (n := d)).trans (Set.Infinite.natEmbedding _ n)
    choose U u1 u2 using fun i => (e i).2
    choose t t1 t2 t3 t4 using fun i => exists_invariant_separating_place_orbits (y - algebraMap k E c)⁻¹ p H (u1 i).1 (mem_place_of_valuation_sub_lt_one₃ (u1 i).1 (u1 i).2) U fun _ => (y - algebraMap k E c)⁻¹
    refine r _ (fun i γ => ?_) (p1_ind H.1 U (fun i => t i * (y - algebraMap k E c)⁻¹) fun i => ⟨(u1 i).1, (u1 i).2, fun m => ?_, fun j m => t4 j i (u1 i).1 (mem_place_of_valuation_sub_lt_one₃ (u1 i).1 (u1 i).2) fun γ g => ?_⟩)
    · rw [smul_mul', t2, smul_inv'', smul_sub, H.2.2.1, smul_algebraMap]
    · exact inv_notMem_of_valuation_lt_one (u1 i).2 (fun e => H.1 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap c)) (by convert sub_mem m (t3 i) using 1; ring)
    · exact m (e.injective (Subtype.ext ((u2 j).symm.trans ((Quotient.sound (s := orbitRel G _) ⟨γ, g⟩).symm.trans (u2 i)))))
  exact ⟨_, this.image Quotient.out, fun W h l => (Quotient.mk_out (s := orbitRel G _) W).imp fun γ e => ⟨_, ⟨W, ⟨h, l⟩, rfl⟩, e.symm⟩⟩
omit H p [IsAlgClosed k] [SMulCommClass G k E] [Algebra.IsAlgebraic k⟮y⟯ E] [Fact p.Prime] [CharP k p] in
theorem p1_fs (f : finiteOrbitsOverEachPoint k G y) (o : IsOpen (N : Set G)) : finiteOrbitsOverEachPoint k N y := fun c => by
  have := N.quotient_finite_of_isOpen o
  obtain ⟨T, t, e⟩ := f c
  refine ⟨_, (Set.toFinite Set.univ).image2 (fun (q : G ⧸ N) W => q.out⁻¹ • W) t, fun W h l => ?_⟩
  obtain ⟨γ, m⟩ := e W h l
  obtain ⟨ν, u⟩ := QuotientGroup.mk_out_eq_mul N γ
  exact ⟨ν⁻¹, γ, trivial, _, m, by simp only [u, mul_inv_rev, mul_smul, inv_smul_smul]; rfl⟩
open Classical in
theorem p1_c1 (f : finiteOrbitsOverEachPoint k G y) (h : IsPlaceTrivialOnConstants k W) (m : y ∈ W) (i : ∀ γ : G, γ • a = a) : ∃ φ, (∀ γ : G, γ • φ = φ) ∧ ∀ U, IsPlaceTrivialOnConstants k U → y ∈ U → φ - (if U ∈ orbit G W then a else 0) ∈ U := by
  obtain ⟨c, l⟩ := place_exists_residue y h m
  obtain ⟨T, t, e⟩ := f c
  have := t.to_subtype
  obtain ⟨j, g, u, v⟩ := p1_den y a c
  obtain ⟨n, w⟩ := p1_one y a p h (u W h l).1
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_invariant_separating_place_orbits a p H h m (fun U : T => U.1) fun _ => a
  have s : ∀ γ : G, γ • (aeval y g ^ p ^ n * (t * a)) = aeval y g ^ p ^ n * (t * a) := fun γ => by
    rw [smul_mul', smul_mul', smul_pow', t2, i]
    exact congrArg (· ^ _ * _) ((aeval_algHom_apply (MulSemiringAction.toAlgHom k E γ) y g).symm.trans (congrArg (aeval · g) (H.2.2.1 γ)))
  refine ⟨_, s, fun U r o => ?_⟩
  split_ifs with q
  · obtain ⟨γ, rfl⟩ := q
    refine mem_pointwise_smul_iff_inv_smul_mem.2 ?_
    rw [smul_sub, s, i]
    convert add_mem (mul_mem (p1_R.1 t1 W h m) (w n le_rfl)) t3 using 1; ring
  rw [sub_zero]
  by_cases x : U.valuation (y - algebraMap k E c) < 1
  · obtain ⟨γ, z⟩ := e U r x
    refine mul_mem (pow_mem (place_aeval_mem r o g) _) ((smul_mem_pointwise_smul_iff (g := γ)).1 ?_)
    rw [smul_mul', t2, i]
    exact t4 ⟨_, z⟩ (place_smul₂ r _) (p1_y H o _) fun δ b => q ⟨γ⁻¹ * δ, (mul_smul _ _ _).trans (inv_smul_eq_iff.2 b)⟩
  · obtain ⟨d, b⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
    convert mul_mem (mul_mem (pow_mem (place_aeval_mem r o g) d) (p1_R.1 t1 U r o)) (v U r o x) using 1
    rw [b, pow_succ]; ring
theorem exists_invariant_principal_parts (f : finiteOrbitsOverEachPoint k G y) (a : ValuationSubring E → E) (S : Finset (ValuationSubring E)) (h : ∀ W, (∀ γ : G, γ • a W = a W) ∧ (∀ γ : G, a (γ • W) = a W) ∧ (a W ∈ W ∨ ∃ γ : G, γ • W ∈ S)) :
    ∃ φ, (∀ γ : G, γ • φ = φ) ∧ ∀ U, IsPlaceTrivialOnConstants k U → y ∈ U → φ - a U ∈ U := by
  classical
  choose! Φ u v using fun W r m => p1_c1 (W := W) p H f r m (h W).1
  let s := (S.image (Quotient.mk (orbitRel G (ValuationSubring E)))).filter fun q => IsPlaceTrivialOnConstants k q.out ∧ y ∈ q.out
  refine ⟨∑ q ∈ s, Φ q.out, fun γ => ?_, fun U r m => ?_⟩
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun q e => u _ (Finset.mem_filter.1 e).2.1 (Finset.mem_filter.1 e).2.2 γ
  have := sum_mem fun q (e : q ∈ s) => v _ (Finset.mem_filter.1 e).2.1 (Finset.mem_filter.1 e).2.2 U r m
  have w : ∀ q : Quotient (orbitRel G (ValuationSubring E)), U ∈ orbit G q.out ↔ ⟦U⟧ = q := fun q => orbitRel_apply.symm.trans (Quotient.mk_eq_iff_out (s := orbitRel G _)).symm
  simp only [w, Finset.sum_sub_distrib, Finset.sum_ite_eq] at this
  obtain ⟨γ, e⟩ := Quotient.mk_out (s := orbitRel G _) U
  replace e : γ • U = _ := e
  split_ifs at this with q
  · rwa [← e, (h U).2.1] at this
  rw [sub_zero] at this
  exact sub_mem this ((h U).2.2.resolve_right fun ⟨δ, b⟩ => q (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, b, Quotient.sound ⟨δ, rfl⟩⟩, e ▸ ⟨place_smul₂ r γ, p1_y H m γ⟩⟩))
theorem p1_as (l : G →* Multiplicative k) (o : IsLocallyConstant l) : ∃ r ∈ regularWhereRegularSubring k y, ∀ γ : G, γ • r = r - algebraMap k E (l γ).toAdd := by
  have := l.ker.quotient_finite_of_isOpen (o.isOpen_fiber 1)
  have := Fintype.ofFinite (G ⧸ l.ker)
  obtain ⟨t, r, u, v⟩ := p1_t1 (N := l.ker) p H (o.isOpen_fiber 1)
  refine ⟨∑ q : G ⧸ l.ker, algebraMap k E (QuotientGroup.kerLift l q).toAdd * q.out • t, sum_mem fun q _ => mul_mem (p1_R.2 fun _ h _ => place_algebraMap_mem h _) (smul_mem_regularWhereRegularSubring H r _), fun γ => ?_⟩
  rw [← mul_one (algebraMap k E (l γ).toAdd), ← v, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Fintype.sum_equiv (toPerm γ) _ _ fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [smul_mul', smul_algebraMap, p1_out u, toPerm_apply, ← sub_mul]
  simp
theorem p1_uni (h : IsPlaceTrivialOnConstants k W) (m : y ∈ W) (d : subsetConditionOverSubfield k⟮y⟯ {a : E | ∀ γ : G, γ • a = a}) : ∃ s, (∀ γ : G, γ • s = s) ∧ W.valuation s < 1 ∧ ∀ a, W.valuation a < 1 → W.valuation a ≤ W.valuation s := by
  obtain ⟨c, l⟩ := place_exists_residue y h m
  obtain ⟨s, u, v, w⟩ := exists_max_valuation_lt_one_mem h l d fun γ => by rw [smul_sub, H.2.2.1, smul_algebraMap]
  refine ⟨s, u, v, fun a o => ?_⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  obtain ⟨b, e, f⟩ := p1_dense p H h m a (a * a)
  have : W.valuation b = W.valuation a := by
    rw [show b = a * (1 - (a - b) / (a * a) * a) by field_simp; ring, map_mul, W.valuation.map_one_sub_of_lt (valuation_mul_lt_one_of_mem₈ o f), mul_one]
  exact this ▸ w b e (this ▸ o)
end ProPGrothendieck.CurveTowers.S
