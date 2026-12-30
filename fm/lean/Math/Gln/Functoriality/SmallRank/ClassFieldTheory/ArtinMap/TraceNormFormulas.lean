import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
variable {x y : Pt}
lemma index_Gal {k L : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ L] (h : k ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (Gal L).relIndex (Gal k) = Module.finrank k L := by
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower ℚ k L := .of_algebraMap_eq fun q => by simp
  refine Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := k)) ?_
  rw [mul_comm (Module.finrank k L), Module.finrank_mul_finrank,
    IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index]
  exact Subgroup.relIndex_mul_index (Gal_anti h)
def conjugatePlace₅ (y : Pt) (g : G) : Pt := ptP y.k y.fd (g⁻¹ • y.P)
  (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g⁻¹))
lemma conjPlace_eq_iff₂ {g g' : G} : (conjugatePlace₅ y g).v = (conjugatePlace₅ y g').v ↔ ∃ t ∈ Gal y.k, g'⁻¹ • y.P = t • g⁻¹ • y.P :=
  HeightOneSpectrum.ext_iff.trans ⟨trans_primes y.k (conjugatePlace₅ y g).P (conjugatePlace₅ y g').P, fun h => Same.under h⟩
lemma conjPlace_one₂ (y : Pt) : (conjugatePlace₅ y 1).v = y.v := HeightOneSpectrum.ext (by
  rw [← y.ov]; exact congrArg (Ideal.under (𝓞 y.k)) (show (1 : G)⁻¹ • y.P = y.P by simp))
lemma liesOver_conjPlace₂ (h : x.IsLocalExtension y) {g : G} (hg : g ∈ Gal x.k) : PlaceLiesOverAlong₂ (inc h.1) x.v (conjugatePlace₅ y g).v :=
  liesOver_of_smul_eq (y := conjugatePlace₅ y g) (inc h.1) g⁻¹ (fun a => (mem_Gal.1 (inv_mem hg) _ a.2).symm) (by rw [h.2]; rfl)
lemma fib_le (h : x.IsLocalExtension y) (w : PlacesOverHom (inc h.1) x.v) : letI := (exT w).toAlgebra;
    Nat.card {q : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k) // (conjugatePlace₅ y q.out).v = w.1} ≤
      Module.finrank x.K (FinitePlaceCompletion w.1) := by
  obtain ⟨M, hM, le, nm⟩ := exists_normal y.k
  let z := ptP M hM y.P y.max
  have hz : x.IsLocalExtension z := ⟨h.1.trans le, h.2⟩
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hz).ex
  let _ := (exT w).toAlgebra
  let _ := f.toAlgebra
  have := (isContinuousExtension_placesOverHom w).fin
  have key : ∀ q : {q : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k) // (conjugatePlace₅ y q.out).v = w.1},
      ∃ (F : FinitePlaceCompletion w.1 →ₐ[x.K] z.K) (τ : y.k →+* z.k), (∀ a, (τ a : Qb) = (q.1.out : G) a) ∧
        ∀ a, F (algebraMap y.k _ a) = algebraMap z.k _ (τ a) := fun q => by
    let g : G := q.1.out
    let τ : y.k →+* z.k := (g.toRingEquiv.toRingHom.comp y.k.val.toRingHom).codRestrict M fun a =>
      mem_of_fixed fun t ht => by
        have := congrArg g (mem_Gal.1 (nm g⁻¹ t ht) a (le a.2))
        simpa using this
    have o : PlaceLiesOverAlong₂ τ (conjugatePlace₅ y g).v z.v := liesOver_of_smul_eq (x := conjugatePlace₅ y g) τ g (fun _ => rfl) (smul_inv_smul g y.P).symm
    rw [q.2] at o
    obtain ⟨F, hF⟩ := o.ex
    have e := hF.comp (isContinuousExtension_placesOverHom w)
    rw [show τ.comp (inc h.1) = inc hz.1 from RingHom.ext fun a => Subtype.ext
      (mem_Gal.1 q.1.out.2 _ a.2)] at e
    exact ⟨⟨F, fun a => DFunLike.congr_fun (e.uniq hf) a⟩, τ, fun _ => rfl, hF.2⟩
  choose F τ h1 h2 using key
  refine (Nat.card_le_card_of_injective F fun q q' e => Subtype.ext ?_).trans (card_algHom_le_finrank _ _ _)
  rw [← q.1.out_eq', ← q'.1.out_eq', QuotientGroup.eq]
  refine mem_Gal.2 fun a ha => ?_
  have := (algebraMap z.k z.K).injective ((h2 q ⟨a, ha⟩).symm.trans (e ▸ h2 q' ⟨a, ha⟩))
  have := (h1 q _).symm.trans ((congrArg Subtype.val this).trans (h1 q' _))
  change (q.1.out : G).symm ((q'.1.out : G) a) = a
  rw [AlgEquiv.symm_apply_eq]; exact this.symm
lemma fib_eq (h : x.IsLocalExtension y) (w : PlacesOverHom (inc h.1) x.v) : letI := (exT w).toAlgebra;
    Nat.card {q : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k) // (conjugatePlace₅ y q.out).v = w.1} =
      Module.finrank x.K (FinitePlaceCompletion w.1) := by
  have := finiteIndex_gal_of_finiteDimensional y.k
  let X := Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k)
  let p : X → PlacesOverHom (inc h.1) x.v := fun q => ⟨(conjugatePlace₅ y q.out).v, mem_placesOverHom.2 (liesOver_conjPlace₂ h q.out.2)⟩
  refine (Finset.sum_eq_sum_iff_of_le fun w _ => fib_le h w).1 ?_ w (Finset.mem_univ _)
  refine Eq.trans ?_ ((finrank_sum x.v).trans (index_Gal h.1).symm).symm
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr (Equiv.sigmaFiberEquiv p), Nat.card_sigma]
  exact Finset.sum_congr rfl fun w _ => Nat.card_congr (Equiv.subtypeEquivRight fun q =>
    ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩)
lemma fib_idx (h : x.IsLocalExtension y) : y.D.relIndex x.D =
    Nat.card {q : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k) // (conjugatePlace₅ y q.out).v = y.v} := by
  have o : ∀ g : Gal x.k, (conjugatePlace₅ y ((g : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k)).out)).v = (conjugatePlace₅ y g).v :=
    fun g => by
      obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul ((Gal y.k).subgroupOf (Gal x.k)) g
      rw [e]; exact conjPlace_eq_iff₂.2 ⟨t.1, t.2, by simp [smul_smul]⟩
  refine Nat.card_eq_of_bijective (fun d => ⟨(⟨d.out, d.out.2.2⟩ : Gal x.k), by
    rw [o]
    refine Eq.trans ?_ (conjPlace_one₂ y)
    exact conjPlace_eq_iff₂.2 ⟨1, one_mem _, by rw [← h.2, mem_Dec.1 (inv_mem d.out.2.1)]; simp⟩⟩)
    ⟨fun d d' e => ?_, fun ⟨q, hq⟩ => ?_⟩
  · rw [← d.out_eq', ← d'.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have e1 := congrArg Subtype.val e
    simp only [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at e1
    exact (ab_D h).ge (Subgroup.mem_inf.2 ⟨(d.out⁻¹ * d'.out).2, e1⟩)
  · obtain ⟨t, ht, e⟩ := (conjPlace_eq_iff₂ (g' := 1)).1 (hq.trans (conjPlace_one₂ y).symm)
    have hd : (q.out : G) * t⁻¹ ∈ x.D := ⟨by
      change ((q.out : G) * t⁻¹) • x.P = x.P
      rw [h.2, mul_smul, smul_eq_iff_eq_inv_smul, inv_smul_eq_iff, ← e]; simp,
      (Gal x.k).mul_mem q.out.2 (inv_mem (Gal_anti h.1 ht))⟩
    refine ⟨(⟨_, hd⟩ : x.D), Subtype.ext ?_⟩
    obtain ⟨u, eu⟩ := QuotientGroup.mk_out_eq_mul (y.D.subgroupOf x.D) ⟨_, hd⟩
    refine Eq.trans (QuotientGroup.eq.2 ?_) q.out_eq'
    change (((Quotient.out _ : x.D) : G))⁻¹ * q.out ∈ Gal y.k
    rw [eu]
    simpa [mul_assoc] using mul_mem (inv_mem (show ((u : x.D) : G) ∈ Gal y.k from u.2.2)) ht
end WeilDeligneTheory.F
namespace WeilDeligneTheory
theorem locDeg {x y : Pt} (h : x.IsLocalExtension y) {f : x.K →+* y.K} (hf : x.IsExt y f) :
    (letI := f.toAlgebra; Module.finrank x.K y.K) = y.D.relIndex x.D := by
  let w : F.PlacesOverHom (F.inc h.1) x.v := ⟨y.v, F.mem_placesOverHom.2 (F.liesOver_inclusion_of_le h)⟩
  rw [F.fib_idx h, ((F.isExt_iff h.1).1 hf).uniq (F.isContinuousExtension_placesOverHom w)]
  exact (F.fib_eq h w).symm
variable {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) (v : HeightOneSpectrum (𝓞 k))
def placesOver₅ : Finset (HeightOneSpectrum (𝓞 L)) := F.PlacesOverHom (IntermediateField.inclusion h).toRingHom v
theorem mem_plOver {w} : w ∈ placesOver₅ h v ↔ w.asIdeal.comap
    (RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom) = v.asIdeal := F.mem_placesOverHom
theorem tr_sum (a : L) : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    algebraMap k (v.adicCompletion k) (Algebra.trace k L a) =
      ∑ w ∈ placesOver₅ h v, (ptV k v).tr (ptV L w) (algebraMap L (w.adicCompletion L) a) := by
  rw [← Finset.sum_coe_sort]
  exact (F.trace_sum v a).trans (Finset.sum_congr rfl fun w _ =>
    (F.tr_eq (x := ptV k v) (y := ptV L w.1) h (F.isContinuousExtension_placesOverHom w) _).symm)
theorem norm_eq_prod_localNorm₂ (a : L) : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    algebraMap k (v.adicCompletion k) (Algebra.norm k a) =
      ∏ w ∈ placesOver₅ h v, (ptV k v).nm (ptV L w) (algebraMap L (w.adicCompletion L) a) := by
  rw [← Finset.prod_coe_sort]
  exact (F.norm_prod v a).trans (Finset.prod_congr rfl fun w _ =>
    (F.localNorm_eq₂ (x := ptV k v) (y := ptV L w.1) h (F.isContinuousExtension_placesOverHom w) _).symm)
end WeilDeligneTheory
