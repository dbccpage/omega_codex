import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.KernelHomology.Blocks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.PureChains
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.UnipotentMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Multiplicative
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
set_option maxHeartbeats 800000 in
theorem h4_of (bf : BoundedFunctionRingProperties) (ul : CommonConstituentsAreRare) (op : LineForCountablyManyWalls) (zf : OrthogonalIsFixed) (ng : NoMapsAtGeneralPairs) (xl : XL') (eg : TwoLinesComparison) (ln : LineDenseInHull) : H4 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 h9 Y m pY yY tY X n pX le
  by_contra n0
  obtain ⟨-, mo, kit⟩ := h3_c primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8 h9
  obtain ⟨fv, -, s1, -, n1, -, ek⟩ := kit U h9.1
  replace zf := ev_iff_ek_rs.1 (zf p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8 h9 Y m pY yY tY X n pX le U le_rfl h9.1)
  replace ng := ev_iff_ek_rs.1 (ng p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8 h9 Y m pY yY tY X n pX le U le_rfl h9.1)
  replace xl := ev_iff_ek_rs.1 (xl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8 h9 Y m pY yY tY X n pX le U le_rfl h9.1)
  replace ul := ev_iff_ek_rs.1 (ul p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8 h9 U le_rfl h9.1)
  obtain ⟨_, x, ω, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U h9.1
  have ub := ub_of_uv h2 u
  have := ub.1
  have tg := (bf p U _ x ω ub.2.2.1 ub.2.2.2.1 ub.2.2.2.2.1 ub.2.2.2.2.2).2.1
  have := h3_dom fv
  have fd := fun ψ => ((h3_fd fv).choose_spec ψ).1
  have rY := (pY.1.2 U le_rfl h9.1).1
  have rX := (pX.1.2 U le_rfl h9.1).1
  replace le := le U le_rfl h9.1
  have rk := pX.2 U le_rfl h9.1
  generalize κ.range = G, Y U = Y, X U = X at *
  obtain ⟨K₀, ⟨ng₀, xl₀⟩, lo⟩ := HoldsForDeepAutomorphismGroups.min mo (ng.and xl) 0
  have dp : ∀ i : ℕ, HoldsForDeepAutomorphismGroups p G fun K => ∃ O ≤ U, IsOpen (O : Set Q) ∧ K ≤ HomologyTrivialStabilizer p G O ∧ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ (i + 1) = 1 → ∀ y : U, y.1 ∈ O → ζ y = 1 := fun i => by
    have f := (h4_fin fv i).subset (t := {ζ | ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ (i + 1) = 1}) fun ζ o => ⟨IsLocallyConstant.continuous o.1, o.2⟩
    have o : IsOpen ((⨅ ζ ∈ {ζ | ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ (i + 1) = 1}, MonoidHom.ker ζ).map U.subtype : Set Q) := h9.1.isOpenMap_subtype_val _ (by
      simp only [Subgroup.coe_iInf]; exact f.isOpen_biInter fun ζ o => IsLocallyConstant.isOpen_fiber o.1 1)
    refine (kit _ o).2.2.2.2.2.2.mono fun K k => ⟨_, Subgroup.map_subtype_le _, o, k.2.1, fun ζ s t y ⟨z, v, e⟩ => ?_⟩
    rw [← Subtype.ext e]
    exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 v ζ) ⟨s, t⟩
  choose K hK using fun i => ((((dp i).and lo).and (ek.and zf)).and ((ng.and ul).and (ev_iff_ek_rs.1 rY.2))).ex
  choose e e0 e1 using fun i => (hK i).2.1.2.2.2
  obtain ⟨l, cl, sl, fi⟩ := op p U fv _ (fun i => generic_at_finiteOrder_and (tg _ (Th_and_of_isDomain (Th_and_of_isDomain ng₀.1 (hK i).2.1.1.1) rk)) (e1 i)) (by
    obtain ⟨ψ, -, c, o⟩ := exists_point_of_holdsOffThinSubset n1
    obtain ⟨y, o⟩ := DFunLike.ne_iff.1 o
    exact ⟨y, _, sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions 1), ⟨ψ, trivial, c, by simpa [sub_eq_zero] using o⟩, fun χ _ _ o => by simpa [sub_eq_zero] using o⟩)
  obtain ⟨i, hi⟩ : ∃ i, ∀ ζ ∈ FiniteOrderCharacters₂ p U, l.ker ≤ ζ.ker → ¬ IsGoodPointOfFamily (rs K₀ U) Y ζ → ζ ^ (i + 1) = 1 := by
    choose! d hd using fun ζ (o : ζ ∈ FiniteOrderCharacters₂ p U) => exists_pow_succ_eq_one_of_mem_finiteOrderCharacters o
    obtain ⟨i, q⟩ := Nat.exists_eq_add_one_of_ne_zero (Finset.prod_ne_zero_iff.2 fun ζ (_ : ζ ∈ (fi 0).toFinset) => (d ζ).succ_ne_zero)
    refine ⟨i, fun ζ s t v => ?_⟩
    obtain ⟨c, w⟩ := Finset.dvd_prod_of_mem (fun ζ => (d ζ).succ) ((fi 0).mem_toFinset.2 ⟨s, t, fun o => v o.1.1.1⟩)
    rw [← q, w, pow_mul, hd ζ s, one_pow]
  choose F F1 F2 F3 using exists_padicInt_character_isPrimitiveRoot (p := p)
  obtain ⟨y₁, l1⟩ := sl (ofAdd 1)
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (Set.infinite_range_of_injective (f := fun j => (F j).comp l) fun i j o => Nat.pow_right_injective (Fact.out : p.Prime).two_le ((F2 i).unique (by
    rw [← l1, show F i (l y₁) = F j (l y₁) from DFunLike.congr_fun o y₁, l1]; exact F2 j))).exists_notMem_finite (fi i)
  have t : (F j).comp l ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (g := F j) (F1 j) cl
  have kl : l.ker ≤ ((F j).comp l).ker := fun y o => by simp [show l y = 1 from o]
  simp only at hj
  generalize (F j).comp l = ψ at *
  obtain ⟨⟨⟨o0, o1⟩, r1⟩, dj, -⟩ := not_not.1 fun o => hj ⟨t, kl, o⟩
  obtain ⟨⟨⟨⟨O, oU, oO, kO, zO⟩, l0, -⟩, ⟨⟨r, er, cr⟩, -⟩, z⟩, -, st⟩ := hK i
  have c := IsLocallyConstant.continuous t
  have cp : ∀ a, Continuous (ψ ^ a : Pt p U) := fun a => c.pow a
  have bz := fun a => coboundaries_cocycles_invariant_and_le (r := r) (cp a) fun k => ⟨(cr k).1, (cr k).2.2 _ (cp a)⟩
  have mr : ∀ k, ⇑(r k) ∈ rs (K i) U := fun k => er.ge ⟨k, rfl⟩
  obtain ⟨W, -, w⟩ := (s1 X fun _ => rX.1 ▸ le_sup_left).2.1
  rw [rX.1] at w
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ W, vl ⟨ψ, c⟩ ∘ s ∉ TwistedCoboundaries ψ := by
    by_contra! o
    have : FiniteDimensional ℂ_[p] (TwistedCoboundaries ψ) := finiteDimensional_of_le (coboundaries_le_cocycles₃ c)
    have := (finrank_mono ((w ⟨ψ, c⟩).trans_le (span_le.2 (Set.forall_mem_image.2 o)))).trans (finrank_span_le_card _)
    simp only [r1, Subgroup.relIndex_self, Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  have gX : ∀ Ψ : ContinuousCharacterPoint p U, vl Ψ ∘ s ∈ X Ψ.1 := fun Ψ => by rw [w]; exact comp_mem_valueSpan _ s1
  obtain ⟨d, hd⟩ := ub.2.2.1 ψ.ker (IsLocallyConstant.isOpen_fiber t 1) inferInstance
  have ne : ψ ^ e i ≠ 1 := fun o => o0.1 (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (((Fact.out : p.Prime).coprime_iff_not_dvd.2 (e0 i)).pow_left d)
    (orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun y => by rw [MonoidHom.pow_apply, ← hd, ← map_pow]; exact ψ.ker.pow_index_mem y)) (orderOf_dvd_of_pow_eq_one o)))
  have b1 := bz 1
  rw [pow_one] at b1
  obtain ⟨β, β1, β2⟩ := h4_g er ((stable_iff_isGroupInvariantSubmodule er).2 ⟨le_rfl, b1.2.2, b1.1⟩) ((stable_iff_isGroupInvariantSubmodule er).2 ⟨le_rfl, (bz _).2.2, (bz _).1⟩) ((stable_iff_isGroupInvariantSubmodule er).2 ⟨(bz _).2.2, le_rfl, (bz _).2.1⟩) (fun k => (cr k).2.2 _ (cp _)) (st ψ c) o1.2.1 dj
  obtain ⟨_, x', ω', u'⟩ := universalStatement_holds p U _ _ _ MulAut.conj.range h1 ub.2.2.1 u.2.1 le_rfl (by
    rintro _ ⟨q, rfl⟩
    exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩) ψ.ker (IsLocallyConstant.isOpen_fiber t 1)
  refine h4_core eg ln h1 ub.2.2.1 t u' r (fun k => ⟨(cr k).1, (cr k).2.2 _ c⟩) (fun a => IsGoodPointOfFamily (rs K₀ U) Y (ψ ^ a)) (fun a => Y (ψ ^ a)) (g := vl ⟨ψ, c⟩ ∘ s) (by rw [pow_one]; exact (le ψ (gX ⟨ψ, c⟩)).1) s2
    (fun k => (z ψ c).2 _ (le ψ (gX ⟨ψ, c⟩)).2 _ (mr k)) (by rwa [pow_one]) (fun a o f v k y q => ?_) (fun a o => ⟨o.1, (st _ (cp a)).2.1, fun k f v => (z _ (cp a)).1 (comp_sub_mem_movingPart (mr k) v), fun k E R u v =>
      (xl₀ ⟨ψ, c⟩ t s (subset_span fun Ψ => by rw [vl_comp_uc]; exact gX Ψ) a k E R o u v).imp fun M o => ⟨o.1, fun b q => let t := o.2 b q; ⟨t.1, t.2.1, fun k => t.2.2.1 _ (restrictedMaps_mono l0 (mr k)), t.2.2.2⟩⟩⟩) (e0 i) ?_ β1
    (fun W n u v w => by rw [pow_one] at w ⊢; exact β2 W n ((stable_iff_isGroupInvariantSubmodule er).2 ⟨u, w.trans (st ψ c).2.1, v⟩) w) (by rw [pow_one]; exact (st ψ c).1)
  · have z1 := zO _ (IsLocallyConstant.comp t (· ^ a)) (hi _ (IsLocallyConstant.comp t (· ^ a)) (fun y o => by simp [show ψ y = 1 from kl o]) o)
    obtain ⟨cf, hf⟩ := mem_Zc_iff_continuous_cocycle.1 v
    obtain ⟨f', ho, ef⟩ := exists_extension_of_additive_on_open oO (fun y : O => f ⟨y, oU y.2⟩) (cf.comp (continuous_subtype_val.subtype_mk _)) fun s t => (hf ⟨s, oU s.2⟩ ⟨t, oU t.2⟩).trans (by rw [z1 _ s.2, one_mul])
    obtain ⟨-, k1, k2⟩ := mem_nn_iff.1 (kO k.2)
    have pw : ∀ y, ψ y = 1 → ∀ n : ℕ, f (y ^ n) = n * f y := fun y q n => by
      induction n with
      | zero => simpa using twistedCocycle_one hf
      | succ n i => rw [pow_succ', hf, i]; simp [q]; ring
    have := O.quotient_finite_of_isOpen oO
    obtain ⟨n, n0, -, mO⟩ := Subgroup.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y.1
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne') ?_
    rw [← pw _ q, ← pw _ (((cr k).2.2 ψ c y).trans q), ← map_pow]
    exact (congrArg f (Subtype.ext ((cr k).2.1 _))).trans ((ef ⟨_, (k1 _).2 mO⟩).symm.trans ((congrFun (k2 f' ho) _).trans (ef ⟨_, mO⟩)))
  · obtain ⟨y, o⟩ := DFunLike.ne_iff.1 ne
    have := congrFun (show _ = (0 : U → ℂ_[p]) from β1 _ (character_sub_one_mem_Zc (cp (e i)))) y
    simp only [r_ap, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, ruP, LinearMap.funLeft_apply, (cr _).2.2 _ (cp _), smul_eq_mul, ← Finset.sum_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 o)
end ProPGrothendieck.VirtuallySolubleAction
