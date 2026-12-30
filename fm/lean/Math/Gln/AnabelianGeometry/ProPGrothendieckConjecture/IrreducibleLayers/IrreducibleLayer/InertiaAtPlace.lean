import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.InvariantCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Resolvent.Eigenvector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField Polynomial ProPGrothendieck.FinitelyGeneratedFields
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {p : ℕ} [hp : Fact p.Prime]
theorem exists_ringEquiv_fixing_pow_rootsOfUnity_one_add [CharZero F] [IsAlgClosed Ω] (ir : ∀ m, Irreducible (cyclotomic (p ^ (m + 1)) F)) {S : Set Ω} (h : AlgebraicIndepOn F id S) :
    ∃ g : Ω ≃+* Ω, (∀ x ∈ S, g x = x) ∧ ∀ m z, z ^ p ^ m = 1 → g z = z ^ (1 + p) := by
  let κ := algebraicClosure F Ω
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap F κ).injective
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed F
  obtain ⟨σ, hg⟩ := SenTheoryCharts.exists_algEquiv_forall_of_forall_le (F := F) (E := κ) (fun m x y => x ^ p ^ m = 1 ∧ y = x ^ (1 + p)) fun m => by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (p ^ (m + 1))
    have pr := hζ.pow_of_coprime (1 + p) (Nat.Coprime.pow_right _ (by simp))
    obtain ⟨s, hs⟩ := IsConjRoot.exists_algEquiv (K := F) ((pr.minpoly_eq_cyclotomic_of_irreducible (ir m)).symm.trans (hζ.minpoly_eq_cyclotomic_of_irreducible (ir m)))
    refine ⟨s, ?_⟩
    rintro j hj x _ ⟨h, rfl⟩
    obtain ⟨c, e⟩ := pow_dvd_pow p (hj.trans m.le_succ)
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (ξ := x) (by rw [e, pow_mul, h, one_pow])
    rw [map_pow, hs, pow_right_comm]
  obtain ⟨U, l, ht⟩ := exists_isTranscendenceBasis_superset (R := κ) (s := S) (AlgebraicIndependent.algebraicClosure h)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := ht.1.aevalEquiv
  let e := (a.symm.toRingEquiv.trans (MvPolynomial.mapEquiv _ σ.toRingEquiv)).trans a.toRingEquiv
  have o : ∀ f, IsAlgClosure.equivOfEquiv Ω Ω e (MvPolynomial.aeval ((↑) : U → Ω) f) = MvPolynomial.aeval ((↑) : U → Ω) (MvPolynomial.map (σ.toRingEquiv : κ →+* κ) f) := fun f => by
    rw [← ht.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← ht.1.algebraMap_aevalEquiv]
    simp [e, a]
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun x m => by simpa using o (.X ⟨x, l m⟩), fun m z b => ?_⟩
  have c : z ∈ κ := mem_algebraicClosure_iff.2 (isAlgebraic_of_pow_eq_one₃ (NeZero.ne _) b)
  have := o (.C ⟨z, c⟩)
  simp only [MvPolynomial.map_C, MvPolynomial.aeval_C] at this
  exact this.trans (congrArg Subtype.val (hg m ⟨z, c⟩ _ ⟨Subtype.ext b, rfl⟩))
omit hp in
theorem exists_pow_fixing_finset_pow_rootsOfUnity [Algebra.IsAlgebraic F Ω] (g : Ω ≃ₐ[F] Ω) (S : Finset Ω) {N : ℕ} (n1 : 1 < N) (h : ∀ m z, z ^ p ^ m = 1 → g z = z ^ N) :
    ∃ n N, 1 < N ∧ (∀ z ∈ S, (g ^ n) z = z) ∧ ∀ m z, z ^ p ^ m = 1 → (g ^ n) z = z ^ N := by
  have f := Set.Finite.pi' fun z : S => rootSet_finite (minpoly F z.1) Ω
  obtain ⟨a, b, l, e⟩ := f.exists_lt_map_eq_of_forall_mem (f := fun (n : ℕ) (z : S) => (g ^ n) z.1)
    (by intro n z; rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)), aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero])
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt l
  refine ⟨c + 1, N ^ (c + 1), Nat.one_lt_pow c.succ_ne_zero n1, fun z m => ?_, fun m z o => ?_⟩
  · have := congrFun e ⟨z, m⟩
    rw [add_assoc, pow_add] at this
    exact ((g ^ a).injective this).symm
  induction c + 1 with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h m z o, ← pow_mul, ← pow_succ']
theorem character_pow_sub_one_eq_one_on_tame_inertia [CharZero F] [CharZero Ω] [IsAlgClosure F Ω] (ψ : (Ω ≃ₐ[F] Ω) →* ℤ_[p]ˣ) (h2 : p ≠ 2) (hψ : Continuous ψ) (V : ValuationSubring Ω) (hV : V.valuation p = 1) (g s : Ω ≃ₐ[F] Ω) (hi : In V g)
    (hs : ∀ x, s x ∈ V ↔ x ∈ V) {N : ℕ} (n1 : 1 < N) (o : ∀ m z, z ^ p ^ m = 1 → s z = z ^ N) : ψ g ^ (p - 1) = 1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  by_contra hne
  have hu : (ψ g ^ (N - 1)) ^ (p - 1) ≠ 1 := by
    rw [← pow_mul]
    exact (ab p Ω _ h2 hne).1 _ (mul_ne_zero (Nat.sub_ne_zero_of_lt n1) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
  obtain ⟨m, κ, k1, k2, k3⟩ := (ab p Ω _ h2 hu).2
  have h1 : ∀ u, (κ u : Ω) ^ p ^ m = 1 := fun u => by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, k2]; rfl
  have t := fun r a => tm Ω V g.toRingEquiv s.toRingEquiv (p ^ m) r a a (by simp [hV]) hi (valuation_map_eq_of_stabilizes₂ V s hs)
  let H := fixingSubgroup (Ω ≃ₐ[F] Ω) {z : Ω | z ^ p ^ m = 1}
  obtain ⟨r, hr, h⟩ := km F Ω H ((κ.comp ψ).comp H.subtype) (k1.comp_continuous (hψ.comp continuous_subtype_val)) fun a b => a.2 ⟨_, h1 _⟩
  have hc : (s * g * s⁻¹) r = κ (ψ (s * g * s⁻¹)) * r := h ⟨s * g * s⁻¹, fun z => (congrArg s ((t 0 (s⁻¹ z.1)).1 (by rw [← map_pow, z.2, map_one]))).trans (s.apply_symm_apply _)⟩
  rw [map_mul ψ, map_mul ψ, map_inv, mul_inv_cancel_comm] at hc
  have e : (κ (ψ g) : Ω) = s (κ (ψ g)) := (t r _).2 hr (h1 _) (h1 _) (h ⟨g, fun z => (t 0 z.1).1 z.2⟩) hc
  rw [o m _ (h1 _), ← Units.val_pow_eq_pow_val, Units.val_inj] at e
  apply k3
  rw [map_pow]
  apply mul_right_cancel (b := κ (ψ g))
  rw [pow_sub_one_mul (by omega), one_mul, ← e]
theorem padicInt_units_profinite : MeasureValuedCocycles.Pf ℤ_[p]ˣ := { isTotallyDisconnected_univ := isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _) }
theorem Pp_of_compact_pow_sub_one (H : Subgroup ℤ_[p]ˣ) (c : IsCompact (H : Set ℤ_[p]ˣ)) (h : ∀ x ∈ H, ∃ u, x = u ^ (p - 1)) : CuspidalExtension.IsProPGroup₃ p H := by
  have := padicInt_units_profinite (p := p)
  have := isCompact_iff_compactSpace.1 c
  have : MeasureValuedCocycles.Pf H := { isCompact_univ := this.1 }
  refine CuspidalExtension.Pp_of_pow_prime_pow_mem_nhds fun x O o => Filter.Eventually.exists (f := .atTop) (Filter.Tendsto.eventually_mem ?_ o)
  rw [(Units.isOpenEmbedding_val.isInducing.comp Topology.IsInducing.subtypeVal).tendsto_nhds_iff, Metric.tendsto_atTop]
  intro ε b
  obtain ⟨m, b⟩ := PadicInt.exists_pow_neg_lt p b
  obtain ⟨u, e⟩ := h x x.2
  have : (p : ℤ_[p]) ∣ x.1.1 - 1 := by
    rw [e, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one,
      Units.val_pow_eq_pow_val, map_pow, ZMod.pow_card_sub_one_eq_one (u.isUnit.map _).ne_zero, sub_self]
  refine ⟨m, fun n l => lt_of_le_of_lt ?_ b⟩
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  simpa using (pow_dvd_pow _ (l.trans n.le_succ)).trans (dvd_sub_pow_of_dvd_sub this n)
theorem isOfFinOrder_of_Bw_rank_one [MeasureValuedCocycles.Pf ℤ_[p]ˣ] {Γ : Subgroup ℤ_[p]ˣ} {a} (h : IsWeightedBase p Γ a) : ∀ x ∈ Γ, IsOfFinOrder x := by
  obtain ⟨B, _, _, _, W, t, ax, z, rfl, -⟩ := h
  rintro _ ⟨x, m, rfl⟩
  let c : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  have c1 : Continuous c := (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  let φ : ℤ_[p]ˣ →* Module.End (PadicAlgCl p) (PadicAlgCl p) := ((algebraMap _ _).comp c).toMonoidHom.comp (Units.coeHom _)
  have i : Function.Injective φ := fun u v e => Units.ext (Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective ((algebraMap (PadicAlgCl p) (Module.End (PadicAlgCl p) (PadicAlgCl p))).injective e)))
  refine i.isOfFinOrder_iff.1 ((ax.2.2.2.2.2.2.2.2.2 ⊤ _ ((φ.comp t.toMonoidHom).comp (Subgroup.subtype _)) ⟨isOpen_univ, inferInstance, fun v => ⟨fun l => ?_, .of_forall fun y o => ?_⟩⟩).1 (by simp) ⟨x, trivial⟩ m)
  · have : Continuous fun y : (⊤ : Subgroup B) => c (t y.1).1 * l v - l v := ((c1.comp (Units.continuous_val.comp (t.continuous.comp continuous_subtype_val))).mul continuous_const).sub continuous_const
    refine this.congr fun y => ?_
    rw [map_sub, ← smul_eq_mul, ← map_smul]
    rfl
  rw [show y = 1 from Subtype.ext (z.le o)]
  simp
omit hp in
theorem exists_place_inertia_of_point_inertia [IsAlgClosed F] (A : Finset Ω) {t : Ω} (ht : t ∈ A) (n : Transcendental F t) [Algebra.IsAlgebraic F⟮t⟯ Ω] (m : Ideal (integralClosure (Algebra.adjoin F (A : Set Ω)) Ω)) (hm : m.IsMaximal)
    (s : Ω ≃ₐ[adjoin F (A : Set Ω)] Ω) (h : ∀ y z : integralClosure (Algebra.adjoin F (A : Set Ω)) Ω, z.1 = s y → z - y ∈ m) :
    ∃ (V : ValuationSubring Ω) (a : F), (∀ c, algebraMap F Ω c ∈ V) ∧ V.valuation (t - algebraMap F Ω a) < 1 ∧ In V s := by
  let R := integralClosure (Algebra.adjoin F (A : Set Ω)) Ω
  obtain ⟨V, v1, v2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := R.toSubring) m hm.ne_top
  replace v1 : ∀ x ∈ R, x ∈ V := v1
  have v3 : ∀ x ∈ R, V.valuation x ≤ 1 := fun x o => (V.valuation_le_one_iff x).2 (v1 x o)
  replace v2 : ∀ y ∈ m, V.valuation y.1 < 1 := fun y o => V.mem_nonunits_iff.1 (v2 ⟨y, o, rfl⟩)
  have : Algebra.FiniteType F (Algebra.adjoin F (A : Set Ω)) := (Subalgebra.fg_iff_finiteType _).1 ⟨A, rfl⟩
  have r : ∀ f : F[X], aeval t f ∈ R := fun f => R.algebraMap_mem ⟨_, Algebra.adjoin_mono (by simpa using ht) (aeval_mem_adjoin_singleton F t)⟩
  obtain ⟨a, l⟩ := MarkedExtensions₂.exists_sub_algebraMap_mem_maximal (k := F) (S := Algebra.adjoin F (A : Set Ω)) m ⟨t, by simpa using r X⟩
  replace l : V.valuation (t - algebraMap F Ω a) < 1 := v2 _ l
  have hA : ∀ c, algebraMap F Ω c ∈ V := fun c => v1 _ (by simpa using r (C c))
  have i : ∀ y ∈ R, V.valuation (s y - y) < 1 := fun y o => v2 _ (h ⟨y, o⟩ ⟨s y, IsIntegral.map_of_comp_eq (RingHom.id _) (s : Ω →+* Ω)
    (RingHom.ext fun c : Algebra.adjoin F (A : Set Ω) => (s.commutes ⟨c.1, algebra_adjoin_le_adjoin _ _ c.2⟩).symm) o⟩ rfl)
  refine ⟨V, a, hA, l, fun x hx => ?_⟩
  obtain ⟨f, f0, e⟩ := (isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic F⟮t⟯ Ω)).1 x
  obtain ⟨f, rfl⟩ := map_surjective (algEquivOfTranscendental F t n : F[X] →+* _) (algEquivOfTranscendental F t n).surjective f
  obtain ⟨j, P, d, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := f) (x := C (X - C a)) (by rintro rfl; simp at f0) (mt isUnit_C.1 (not_isUnit_X_sub_C a))
  let q := P.map (aeval t : F[X] →ₐ[F] Ω).toRingHom
  have hq : q.eval x = 0 := by
    rw [aeval_def, eval₂_map, show (algebraMap (Algebra.adjoin F {t}) Ω).comp (algEquivOfTranscendental F t n : F[X] →+* Algebra.adjoin F {t}) = (aeval t : F[X] →ₐ[F] Ω).toRingHom from RingHom.ext fun c => by simp, eval₂_mul, eval₂_pow, eval₂_C] at e
    rw [eval_map]
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ fun o => n ⟨_, X_sub_C_ne_zero a, o⟩)
  have hc : ∀ i, q.coeff i ∈ R := fun i => by rw [coeff_map]; exact r _
  have : IsIntegrallyClosedIn R.toSubring Ω := inferInstanceAs (IsIntegrallyClosedIn R Ω)
  have hs : ∀ k, (divX^[k] q).eval x ∈ R := fun k => by_contra fun o => by
    obtain ⟨U, u1, u2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := R.toSubring) o
    exact u2 (eval_divX_iterate_mem_of_root₂ q x hq U (fun i => u1 (hc i)) k)
  obtain ⟨b, b1, b2, b3⟩ : ∃ b ∈ R, ¬ V.valuation b < 1 ∧ b * x ∈ R := by
    by_contra hn
    have h1 : ∀ k, V.valuation ((divX^[k] q).eval x) < 1 := by
      rintro (_ | k)
      · simp [hq]
      · by_contra o
        exact hn ⟨_, hs _, o, by rw [eval_divX_iterate_succ_mul]; exact sub_mem (hs _) (hc _)⟩
    refine d ((C_dvd_iff_dvd_coeff _ _).2 fun i => dvd_iff_isRoot.2 (by_contra fun o => ?_))
    obtain ⟨w, u⟩ := X_sub_C_dvd_sub_C_eval (p := P.coeff i) (a := a)
    have : V.valuation ((divX^[i + 1] q).eval x * x) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff x).2 hx)) (h1 _)
    have := V.valuation.map_sub_lt (h1 i) this
    rw [eval_divX_iterate_succ_mul, sub_sub_cancel, coeff_map, eq_add_of_sub_eq u] at this
    refine this.ne (Eq.trans (by simp) (FreeGroupTowers.valuation_add_algebraMap_eq_one V hA (u := (t - algebraMap F Ω a) * aeval t w) ?_ o))
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v3 _ (r w))) l
  replace b2 := le_antisymm (v3 b b1) (not_lt.1 b2)
  have b4 : V.valuation (s b) = 1 := by rw [← sub_add_cancel (s b) b, Valuation.map_add_eq_of_lt_right _ (b2 ▸ i b b1), b2]
  have : V.valuation (b * (s (b * x) - b * x) - b * x * (s b - b)) < 1 := V.valuation.map_sub_lt (by rw [map_mul, b2, one_mul]; exact i _ b3)
    (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (v3 _ b3)) (i b b1))
  rwa [show b * (s (b * x) - b * x) - b * x * (s b - b) = b * s b * (s x - x) by rw [map_mul]; ring, map_mul, map_mul, b2, b4, one_mul, one_mul] at this
end ProPGrothendieck.IR.SingleIrreducibleLayer
