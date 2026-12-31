import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
open ArtinSoluble.L.Loc
open ArtinSoluble.Iwasawa (Level transition)
variable {Z Z' B A W : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z] [T2Space Z] [CommRing B] [CommRing A] [AddCommGroup W]
  [Module B W] {κ κ' : Set Z → B} {I : Ideal B} {f : Z → W}

namespace LocalMeasure
omit [CommGroup Z] [IsTopologicalGroup Z] in
theorem isSch_of_isLocallyConstant (h : IsLocallyConstant f) : IsSch .univ f := ⟨h, .of_compactSpace _, by simp⟩

theorem isSchwartz_comp_mul₂ (h : IsLocallyConstant f) : IsSch .univ fun z : Z × Z => f (z.1 * z.2) := isSch_of_isLocallyConstant (h.comp_continuous continuous_mul)

theorem exists_period (h : IsLocallyConstant f) : ∃ U : OpenSubgroup Z, ∀ u ∈ U, ∀ z, f (u * z) = f z := by
  let U : Subgroup Z := ⟨⟨⟨{u | ∀ z, f (u * z) = f z}, fun a b z => by rw [mul_assoc, a, b]⟩, by simp⟩, fun {u} a z => by simpa using (a (u⁻¹ * z)).symm⟩
  exact ⟨⟨U, U.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((isSchwartz_curry (isSchwartz_comp_mul₂ h)).1.eventually_eq 1) fun u k z => by simpa using congrFun k z)⟩, fun _ => id⟩

theorem smooth_mk (U : OpenSubgroup Z) : IsLocallyConstant (QuotientGroup.mk : Z → Z ⧸ U.toSubgroup) :=
  have := QuotientGroup.discreteTopology U.isOpen
  (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

variable (κ) in
def lev (U : OpenSubgroup Z) : Level B U := integ κ fun z => .single (z : Z ⧸ U.toSubgroup) 1

theorem map_lev (d : IsDist .univ κ) {U : OpenSubgroup Z} (L : Level B U →ₗ[B] W) (e : ∀ z : Z, L (.single (z : Z ⧸ U.toSubgroup) 1) = f z) : L (lev κ U) = integ κ f :=
  (integ_map d (isSch_of_isLocallyConstant ((smooth_mk U).comp fun q => MonoidAlgebra.single q (1 : B))) L).symm.trans (congrArg _ (funext e))

theorem unit_of_lev (d : IsDist .univ κ) (h : ∀ U, IsUnit (lev κ U)) : IsUnitDist κ := by
  choose ν hν using fun U => (h U).exists_right_inv
  have tr {U V} (l : U ≤ V) : transition B l (ν U) = ν V := (h V).mul_left_cancel <| by
    rw [hν, ← show transition B l (lev κ U) = lev κ V from map_lev d (transition B l).toLinearMap (by simp), ← map_mul, hν, map_one]
  let b (U : OpenSubgroup Z) := MonoidAlgebra.basis (Z ⧸ U.toSubgroup) B
  let R (S : Set Z) (U : OpenSubgroup Z) (L : Level B U →ₗ[B] B) := ∀ z : Z, L (.single (z : Z ⧸ U.toSubgroup) 1) = S.indicator 1 z
  have dn {S U V L} (l : U ≤ V) (r : R S V L) : R S U (L ∘ₗ (transition B l).toLinearMap) := fun z => by simpa using r z
  have ex {S} (c : IsClopen S) : ∃ U L, R S U L := by
    obtain ⟨U, k⟩ := exists_period (LocallyConstant.charFn B c).isLocallyConstant
    refine ⟨U, (b U).constr B fun q => S.indicator 1 q.out, fun z => ((b U).constr_basis B _ _).trans ?_⟩
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup z
    rw [e, mul_comm]; exact k u u.2 z
  have (S : Set Z) : ∃ c, ∀ U L, R S U L → c = L (ν U) := by
    by_cases n : ∃ U L, R S U L
    · obtain ⟨V, M, r⟩ := n
      refine ⟨M (ν V), fun U L k => ?_⟩
      simpa [tr] using LinearMap.congr_fun ((b (U ⊓ V)).ext (QuotientGroup.mk_surjective.forall.2 fun z =>
        (dn (inf_le_right (a := U)) r z).trans (dn (inf_le_left (b := V)) k z).symm)) (ν _)
    · exact ⟨0, fun U L r => (n ⟨U, L, r⟩).elim⟩
  choose c hc using this
  refine ⟨d, c, fun S T s t dj => ?_, fun S s => ?_⟩
  · obtain ⟨U, L, k⟩ := ex s.isClopen
    obtain ⟨V, M, r⟩ := ex t.isClopen
    rw [hc _ _ _ k, hc _ _ _ r, hc _ (U ⊓ V) (L ∘ₗ (transition B inf_le_left).toLinearMap + M ∘ₗ (transition B inf_le_right).toLinearMap)
      fun z => by rw [Set.indicator_union_of_disjoint dj]; exact congrArg₂ (· + ·) (dn inf_le_left k z) (dn inf_le_right r z)]
    simp [tr]
  · obtain ⟨U, L, k⟩ := ex s
    rw [← map_lev d (L ∘ₗ LinearMap.mulRight B (ν U)) fun z => (hc ((z * ·) ⁻¹' S) U (L ∘ₗ LinearMap.mulLeft B (.single (z : Z ⧸ U.toSubgroup) 1)) fun w => by
      simpa [Set.indicator] using k (z * w)).symm]
    exact (congrArg L (hν U)).trans (k 1)
end LocalMeasure
open LocalMeasure

theorem IsUnitDist.exists_inv (h : IsUnitDist κ) : ∃ κ' : Set Z → B, IsDist .univ κ' ∧ ∀ (W : Type) [AddCommGroup W] [Module B W] (f : Z → W), IsLocallyConstant f →
    (integ κ fun z => integ κ' fun w => f (z * w)) = f 1 := by
  obtain ⟨d, κ', d', e⟩ := h
  refine ⟨κ', d', fun W _ _ f s => isSchwartz_induction₂ (isSch_of_isLocallyConstant s) (P := fun f => (integ κ fun z => integ κ' fun w => f (z * w)) = f 1) (fun f g a b x y => ?_) fun U w t => ?_⟩
  · beta_reduce
    rw [← x, ← y, ← integ_add d (isSchwartz_integ d' (isSchwartz_comp_mul₂ a.1)) (isSchwartz_integ d' (isSchwartz_comp_mul₂ b.1))]
    exact congrArg _ (funext fun z => integ_add d' (isSchwartz_prodMk_right (isSchwartz_comp_mul₂ a.1) z) (isSchwartz_prodMk_right (isSchwartz_comp_mul₂ b.1) z))
  · have q {W : Type} [AddCommGroup W] [Module B W] (w : W) (z) : (integ κ' fun y => if z * y ∈ U then w else 0) = κ' ((z * ·) ⁻¹' U) • w := integ_ite d'.empty ((z * ·) ⁻¹' U) w
    have := isSchwartz_integ d' (isSchwartz_comp_mul₂ (IsSch.ite t (1 : B)).1)
    simp only [q, smul_eq_mul, mul_one] at this ⊢
    simpa [e U t.isClopen, Set.indicator] using integ_map d this (LinearMap.toSpanSingleton B W w)

theorem IsUnitDist.isUnit_integ [Algebra B A] (h : IsUnitDist κ) {χ : Z →* A} (s : IsLocallyConstant χ) : IsUnit (integ κ χ) := by
  obtain ⟨κ', d, e⟩ := h.exists_inv
  refine isUnit_iff_exists_inv.2 ⟨integ κ' χ, (integ_map h.1 (isSch_of_isLocallyConstant s) (LinearMap.mulRight B _)).symm.trans (.trans (congrArg _ (funext fun z => ?_)) ((e A χ s).trans χ.map_one))⟩
  simpa using (integ_map d (isSch_of_isLocallyConstant s) (LinearMap.mulLeft B (χ z))).symm

theorem IsUnitDist.isUnit_adic [IsAdicComplete I B] (h : IsUnitDist κ) {χ : Z →* B} (c : IsCont I χ) : IsUnit (adic I κ χ) := by
  have := isLocalHom_of_le_jacobson_bot (I ^ 1) ((pow_one I).trans_le (IsAdicComplete.le_jacobson_bot I))
  refine .of_map (Ideal.Quotient.mk (I ^ 1)) _ ?_
  rw [mk_adic h.1 c]
  exact h.isUnit_integ (χ := (Ideal.Quotient.mk (I ^ 1)).toMonoidHom.comp χ) (c.2 1)

theorem isUnitDist_of_field (d : IsDist .univ κ) (h : ∀ (k : Type) [Field k] [Algebra B k], (RingHom.ker (algebraMap B k)).IsMaximal →
    ∀ χ : Z →* k, IsLocallyConstant χ → integ κ χ ≠ 0) : IsUnitDist κ := unit_of_lev d fun U => by
  by_contra n
  obtain ⟨M, _, m⟩ := exists_max_ideal_of_mem_nonunits n
  let _ := Ideal.Quotient.field M
  refine h (Level B U ⧸ M) (Algebra.ker_algebraMap_isMaximal_of_isIntegral _ _) (((Ideal.Quotient.mk M).toMonoidHom.comp (MonoidAlgebra.of B _)).comp (QuotientGroup.mk' _))
    ((smooth_mk U).comp fun q => Ideal.Quotient.mk M (.single q 1)) ?_
  exact (map_lev d (Ideal.Quotient.mkₐ B M).toLinearMap fun _ => rfl).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m)

protected theorem IsUnitDist.map (h : IsUnitDist κ) (φ : B →+* A) : IsUnitDist fun U => φ (κ U) := isUnitDist_of_field (h.1.map φ.toAddMonoidHom) fun k _ _ _ χ s => by
  let _ := ((algebraMap A k).comp φ).toAlgebra
  exact ne_of_eq_of_ne (finsum_congr fun w => Algebra.smul_def ..) (h.isUnit_integ s).ne_zero

variable {p : ℕ} [hp : Fact p.Prime]

class IsCentre (p : ℕ) (Z : Type) [CommGroup Z] [TopologicalSpace Z] : Prop where
  out : ∀ z : Z, Tendsto (fun n => (z ^ (p ^ 2 - 1)) ^ p ^ n) atTop (𝓝 1)

instance [CommGroup Z'] [TopologicalSpace Z'] [h : IsCentre p Z] [k : IsCentre p Z'] : IsCentre p (Z × Z') := ⟨fun z => (h.1 z.1).prodMk_nhds (k.1 z.2)⟩
instance [h : IsCentre p Z] : IsCentre p (Z' → Z) := ⟨fun z => tendsto_pi_nhds.2 fun i => h.1 (z i)⟩

open ArtinSoluble.L.Vec in
instance : IsCentre p (Z2 p)ˣ := ⟨fun z => by
  obtain ⟨t, e, k⟩ := Q2.exists_digit (k := ⟨z.1.1, z.1.2.1⟩) z.1.2.2
  have lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.1.one_lt)
  replace k : ‖z.1.1 - t.1‖ ≤ (p : ℝ)⁻¹ := k
  let u : Z2 p := ⟨t.1, t.2, by
    simpa using (IsUltrametricDist.norm_add_le_max (t.1 - z.1.1) z.1.1).trans (max_le ((norm_sub_rev ..).trans_le (k.trans lt.le)) z.1.2.2)⟩
  replace e : u ^ p ^ 2 = u := Subtype.ext (congrArg Subtype.val e :)
  have d : (p : Z2 p) ∣ z - u := by simpa using (CoefficientExtension₂.pow_dvd (x := z.1 - u) (n := 1)).2 (k.trans (pow_one _).ge)
  replace d : (p : Z2 p) ∣ z.1 ^ (p ^ 2 - 1) - 1 := by
    rw [← z.dvd_mul_right, sub_mul, pow_sub_one_mul (NeZero.ne _)]
    have := (d.trans (sub_dvd_pow_sub_pow _ _ (p ^ 2))).sub d
    rwa [e, sub_sub_sub_cancel_right, ← one_mul z.1, mul_pow, one_pow, one_mul] at this
  rw [(Units.continuous_val.isClosedEmbedding Units.val_injective).tendsto_nhds_iff, tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt)
  simpa using CoefficientExtension₂.pow_dvd.1 ((pow_dvd_pow _ n.le_succ).trans (dvd_sub_pow_of_dvd_sub d n))⟩

instance LocalMeasure.neZero : NeZero (p ^ 2 - 1) := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.1.one_lt)).ne'⟩

theorem LocalMeasure.exists_root : ∃ ζ : Z2 p, IsPrimitiveRoot ζ (p ^ 2 - 1) := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 2 - 1)
  exact ⟨⟨ζ, IntermediateField.subset_adjoin _ _ (h.mem_nthRootsFinset (NeZero.pos _)), (h.isOfFinOrder (NeZero.ne _)).norm_eq_one.le⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩

theorem LocalMeasure.exists_tame [c : IsCentre p Z] {k : Type} [Field k] [CharP k p] (ψ : Z2 p →+* k) {χ : Z →* k} (s : IsLocallyConstant χ) :
    ∃ θ : Z →* (Z2 p)ˣ, IsLocallyConstant θ ∧ θ ^ (p ^ 2 - 1) = 1 ∧ ∀ z, ψ (θ z) = χ z := by
  obtain ⟨ζ, h⟩ := exists_root (p := p)
  have inj : Injective (restrictRootsOfUnity ψ (p ^ 2 - 1)) := (injective_iff_map_eq_one _).2 fun x e => by
    replace e : ψ x.1.1 = 1 := congrArg (·.1.1) e
    have := geom_sum_mul x.1.1 (p ^ 2 - 1)
    rw [(mem_rootsOfUnity' _ _).1 x.2, sub_self, mul_eq_zero, sub_eq_zero] at this
    exact Subtype.ext (Units.ext (this.resolve_left fun z => by simpa [e, Nat.cast_pred (NeZero.pos (p ^ 2))] using congrArg ψ z))
  let e := MulEquiv.ofBijective _ (inj.bijective_of_nat_card_le (by
    have a := h.card_rootsOfUnity; have b := card_rootsOfUnity k (p ^ 2 - 1)
    try simp only [← Nat.card_eq_fintype_card] at a b
    omega))
  let ω := χ.toHomUnits.codRestrict (rootsOfUnity (p ^ 2 - 1) k) fun z => (mem_rootsOfUnity' _ _).2 <| ((c.1 z).eventually (s.eventually_eq 1)).exists.elim fun n q =>
    (iterateFrobenius k p n).injective (by simpa only [iterateFrobenius_def, one_pow, χ.map_pow, χ.map_one, MonoidHom.coe_toHomUnits] using q)
  exact ⟨(Subgroup.subtype _).comp (e.symm.toMonoidHom.comp ω), (IsLocallyConstant.desc ω (·.1.1) s rootsOfUnity.coe_injective).comp fun x => (e.symm x).1,
    MonoidHom.ext fun z => (e.symm (ω z)).2, fun z => congrArg (·.1.1) (e.apply_symm_apply (ω z))⟩

theorem isUnitDist_of_tame [c : IsCentre p Z] [IsAdicComplete I B] (hI : (p : B) ∈ I) (j : Z2 p →+* B) (d : IsDist .univ κ)
    (h : ∀ χ : Z →* (Z2 p)ˣ, IsLocallyConstant χ → χ ^ (p ^ 2 - 1) = 1 → IsUnit (integ κ fun z => j (χ z))) : IsUnitDist κ :=
  isUnitDist_of_field d fun k _ _ m χ s => by
    have : CharP k p := (CharP.charP_iff_prime_eq_zero hp.1).2 (by simpa using Ideal.mem_sInf.1 (IsAdicComplete.le_jacobson_bot I hI) ⟨bot_le, m⟩)
    obtain ⟨θ, a, b, e⟩ := exists_tame ((algebraMap B k).comp j) s
    rw [show ⇑χ = _ from (funext e).symm]
    exact (integ_map d (isSch_of_isLocallyConstant (a.comp fun x => j x.1)) (Algebra.linearMap B k)).trans_ne ((h θ a b).map (algebraMap B k)).ne_zero

end ArtinAllFields.EF.Op
