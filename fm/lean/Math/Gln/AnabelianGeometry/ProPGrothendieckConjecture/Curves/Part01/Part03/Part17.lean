import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.TransferAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EigenvectorSurjectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
open Polynomial in
theorem eq_one_of_finite_order_of_one_mod_prime {G : Type} {V : Submodule ℚ_[p] (G → ℚ_[p])} (p2 : p ≠ 2) (T : End ℚ_[p] V) {N : ℕ} (N0 : N ≠ 0) (h : T ^ N = 1) (bd : ∀ l : V, ∃ c : ℚ_[p], c ≠ 0 ∧ ∀ u, ‖(c • l).1 u‖ ≤ 1)
    (t : ∀ l : V, (∀ u, ‖l.1 u‖ ≤ 1) → ∀ u, ‖(p : ℚ_[p])⁻¹ * ((T l).1 u - l.1 u)‖ ≤ 1) : T = 1 := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨m, k, n, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0 p hp.out.ne_one
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℤ[X]) (u := (p : ℤ[X]) * X) (v := p) hp.out (dvd_mul_right _ _) (by
    obtain ⟨a, e⟩ : ∃ a, p = a + 3 := ⟨p - 3, by have := hp.out.two_le; omega⟩
    generalize (p : ℤ[X]) = q
    exact ⟨(q * X) ^ a * X ^ 2, by rw [e]; ring⟩) 1 m
  obtain ⟨z, hz⟩ := powAddExpansion (1 : ℤ[X]) ((p : ℤ[X]) ^ m * ((p : ℤ[X]) * X) * (1 + (p : ℤ[X]) * y)) k
  obtain ⟨d, id⟩ : ∃ d : ℤ[X], (1 + (p : ℤ[X]) * X) ^ (p ^ m * k) = 1 + (p : ℤ[X]) ^ (m + 1) * (((k : ℤ[X]) + (p : ℤ[X]) * d) * X) :=
    ⟨(k : ℤ[X]) * y + z * (p : ℤ[X]) ^ m * X * (1 + (p : ℤ[X]) * y) ^ 2, by rw [pow_mul, ← mul_one ((p : ℤ[X]) * X), hy, hz]; ring⟩
  obtain ⟨B, rfl⟩ : ∃ B : End ℚ_[p] V, T = 1 + p * B := ⟨(p : ℚ_[p])⁻¹ • (T - 1), by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_inv_smul₀ p0, add_sub_cancel]⟩
  let Λ : Submodule ℤ V := AddSubgroup.toIntSubmodule
    { carrier := {l | ∀ u, ‖l.1 u‖ ≤ 1}
      zero_mem' := fun u => by simp
      add_mem' := fun a b u => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a u) (b u))
      neg_mem' := fun a u => (norm_neg _).trans_le (a u) }
  have hD : ∀ l ∈ Λ, aeval B d l ∈ Λ := fun l o => aeval_apply_smul_mem_of_le_comap' o d B fun l o u => by
    simpa [p0] using t l o u
  replace id := congrArg (aeval B) id
  simp only [map_pow, map_add, map_mul, map_one, map_natCast, aeval_X, h, left_eq_add] at id
  generalize aeval B d = D at hD id
  rw [← Nat.cast_pow, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero))] at id
  have e : ∀ l u, k * (B l).1 u = -(p * (D (B l)).1 u) := fun l u => by
    have := congrFun (congrArg Subtype.val (DFunLike.congr_fun id l)) u
    simpa [add_eq_zero_iff_eq_neg] using this
  have k1 : ‖(k : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 n)
  suffices B = 0 by simp [this]
  ext l u
  obtain ⟨c, c0, hc⟩ := bd (B l)
  have I : ∀ j : ℕ, B (((p : ℚ_[p])⁻¹ ^ j * c) • l) ∈ Λ := fun j => by
    induction j with
    | zero => rw [pow_zero, one_mul, map_smul]; exact hc
    | succ j ih =>
      intro u
      have := hD _ ih u
      rw [pow_succ', mul_assoc, mul_smul, map_smul, ← one_mul ‖_‖, ← k1, ← norm_mul]
      show ‖(k : ℚ_[p]) * ((p : ℚ_[p])⁻¹ * (B _).1 u)‖ ≤ _
      rwa [mul_left_comm, e, mul_neg, norm_neg, inv_mul_cancel_left₀ p0, k1]
  by_contra o
  obtain ⟨j, q⟩ := pow_unbounded_of_one_lt ‖c * (B l).1 u‖⁻¹ (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  have := I j u
  rw [map_smul] at this
  replace this : ‖_ * c * (B l).1 u‖ ≤ 1 := this
  rw [mul_assoc, norm_mul, norm_pow, norm_inv, Padic.norm_p, inv_inv] at this
  exact ((inv_lt_iff_one_lt_mul₀ (norm_pos_iff.2 (mul_ne_zero c0 o))).1 q).not_ge this
theorem mem_Hg_of_invariant {F : Type} [Field F] [Algebra (Qb p) F] [IsAlgClosed F] {C X : IntermediateField (Qb p) F} (cv : Cv C ∅) (cx : Cv X ∅) {x} (m : x ∈ GermSpanOfClasses p X) (fx : ∀ q : Ge C, ac p (geS q) x = x) : x ∈ GermSpanOfClasses p C := by
  have := cv.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := C)
  let H : Subgroup (Ge C) := { carrier := {v | ∀ z ∈ X, v.1 z = z}, one_mem' := fun _ _ => rfl, mul_mem' := fun {a b} h k z m => (congrArg a.1 (k z m)).trans (h z m)
                               inv_mem' := fun {a} h z m => a.1.symm_apply_eq.2 (h z m).symm }
  have oH : IsOpen (H : Set (Ge C)) := H.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((tendsto_groupElement_nhds C).eventually (ge_ev cx.1)) fun u ⟨v, e⟩ z m => (e z).trans (v.1.commutes ⟨z, m⟩))
  have := H.quotient_finite_of_isOpen oH
  have := H.finiteIndex_of_finite_quotient
  let N := H.normalCore
  have oN : (N : Set (Ge C)) ∈ nhds 1 := (N.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen oH))).mem_nhds N.one_mem
  have := Fintype.ofFinite (Ge C ⧸ N)
  have hT : ∀ u ∈ N, ∀ z, (geT X (geS u)).1 z = u.1 z := fun u m z => by
    obtain ⟨v, e⟩ := ge_fix (C := X) (geS u).1.1 (H.normalCore_le m)
    rw [groupElement_eq_of_apply_eq e]; exact (e z).symm
  let c : ℚ_[p] := Fintype.card (Ge C ⧸ N)
  have c0 : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let B := ∑ q : Ge C ⧸ N, ac p (geS q.out)
  have bx : B x = c • x := by
    simp only [B, LinearMap.sum_apply, fx, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]
  rw [← Submodule.smul_mem_iff _ c0, ← bx]
  clear bx fx
  refine (Submodule.span_le (p := (GermSpanOfClasses p C).comap B)).2 ?_ m
  rintro x ⟨l, h⟩
  obtain rfl := (gof_iff_eq_groupMapGerm cx.1).1 h
  obtain ⟨l1, l2, l3⟩ := ge_h1.1 l.2
  have l0 : l.1 1 = 0 := by simpa using l2 1 1
  obtain ⟨m, m1, m2, m3⟩ := exists_transfer_additive_map N oN (φ := fun u => l.1 (geT X (geS u))) (fun x a y b => by
      rw [← l2]
      exact congrArg l.1 (groupElement_eq_of_apply_eq fun z => by
        show _ = (geT X (geS x)).1 ((geT X (geS y)).1 z)
        rw [hT x a, hT y b]; rfl))
    ((l1.tendsto' 1 0 l0).comp (Tendsto.comp (g := geT X) (y := NearIdentityFilter₃ _ _) (fun s o => mem_map.2 <| mem_of_superset (j1_ev cx o) fun u ⟨v, a, b⟩ => by
      show geT X u ∈ s
      rwa [groupElement_eq_of_apply_eq b]) (tendsto_groupElement_nhds C)))
  have pw : ∀ v (n : ℕ), m (v ^ n) = n * m v := fun v n => by
    induction n with
    | zero => simpa using m2 1 1
    | succ n ih => rw [pow_succ, m2, ih]; push_cast; ring
  have i0 : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ s : Ge C, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → m s = 0 := fun V v s w => by
    have k := N.pow_index_mem s
    refine (mul_eq_zero.1 ((pw s N.index).symm.trans ((m3 _ k).trans (Finset.sum_eq_zero fun q _ => ?_)))).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)
    obtain ⟨W, a, b⟩ := exists_place_conj_valuation_sub_lt_one v (geS q.out) _ (valuation_pow_apply_sub_lt_one V (geS s).1.1 w N.index)
    refine l3 _ (Subgroup.mem_sInf.2 fun U h => h.2.2.2 W a (by simp) _ fun x o => ?_)
    rw [hT _ (Subgroup.Normal.conj_mem' inferInstance _ k _)]
    convert b x o using 3
    have : ∀ n : ℕ, (geS s).1.1 ^ n = (geS (s ^ n)).1.1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, ih]; rfl
    rw [this]; rfl
  refine Submodule.subset_span ⟨⟨m, ge_h1.2 ⟨m1, m2, fun x o => ?_⟩⟩, (gof_iff_eq_groupMapGerm cv.1).2 ?_⟩
  · refine (algebraMap ℚ_[p] ℂ_[p]).injective ((eq_zero_of_forall_norm_lt fun ε e => ?_).trans (map_zero _).symm)
    obtain ⟨U, u1, u2, u3, u⟩ := exists_open_normal_subgroup_norm_lt (l := fun x => algebraMap ℚ_[p] ℂ_[p] (m x)) ((continuous_algebraMap _ _).comp m1) (by simp [m2]) e
    exact (u x).1 (Subgroup.mem_sInf.1 o U ⟨u1, u2, u3, fun V v _ s w => (u s).2 (by simpa [i0 V v s w] using e)⟩)
  · have : B (groupMapGerm p X l.1) = ((∑ q : Ge C ⧸ N, fun u => l.1 (geT X ((geS q.out)⁻¹ * u * geS q.out)) : ConstantPreservingAutomorphisms (Qb p) F → ℚ_[p]) : PadicGermSpace p (Qb p) F) := by
      rw [← Germ.coe_coeAddHom, map_sum, LinearMap.sum_apply]; rfl
    refine this.trans (Germ.coe_eq.2 ?_)
    filter_upwards [j1_ev cv oN] with u ⟨v, a, b⟩
    rw [Finset.sum_apply, Function.comp, groupElement_eq_of_apply_eq b, m3 v a]
    refine Finset.sum_congr rfl fun q _ => congrArg l.1 (groupElement_eq_of_apply_eq fun z => ?_)
    rw [hT _ (Subgroup.Normal.conj_mem' inferInstance _ a _)]
    exact congrArg q.out.1.symm (b _)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion in
theorem homologyModPRigidity_holds : ProPGrothendieck.CurveTowers.A.HomologyModPRigidity := by
  intro p hp Ω _ _ _ Y M h G θ H
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have cv := G.1
  have := cv.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  have := compactSpace_geometricGroup₂ (M := M)
  obtain ⟨ζ, hζ⟩ := SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := klT.symm.trans cv.2.1
  let X : ProPGrothendieck.SenTheoryCharts.ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  have gn := gn_of_gq (X := X) G
  choose r r1 r2 using H
  replace r1 : ∀ u z, (r u).1 (θ z) = θ (u.1 z) := r1
  have m1 : ∀ z ∈ M, θ⁻¹ z ∈ M := fun z o => by
    obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (θ⁻¹ z)).2 fun s => θ.injective (by
      rw [← r1 ⟨s, algEquiv_mem_geometricGroup s⟩]
      simpa using (r _).1.commutes ⟨z, o⟩)
    exact e ▸ y.2
  have mi : ∀ i : ℕ, ∀ z ∈ M, (θ⁻¹ ^ i) z ∈ M := fun i => by
    induction i with
    | zero => exact fun _ => id
    | succ i ih => exact fun z o => by rw [pow_succ]; exact ih _ (m1 z o)
  obtain ⟨N, N0, hN⟩ := HyperbolicCurves.eigenvector_surjectivity_holds p X Y.odd M _ gn Y.sf.1
  replace hN : ∀ z ∈ M, (θ⁻¹ ^ N) z = z := fun z o => by
    let f : M →ₐ[Qb p] M := (θ⁻¹.toAlgHom.comp M.val).codRestrict M.toSubalgebra fun z => m1 z z.2
    have : ∀ (i : ℕ) (z : M), (f^[i] z).1 = (θ⁻¹ ^ i) z := fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih => exact fun z => by rw [pow_succ, Function.iterate_succ_apply, ih]; rfl
    exact (this N ⟨z, o⟩).symm.trans (congrArg Subtype.val (hN f _))
  have hM : ∀ j, ∀ z ∈ M, (θ⁻¹ ^ (N * j)) z = z := fun j z o => by
    rw [pow_mul]; exact (MulAction.stabilizer _ z).pow_mem (x := θ⁻¹ ^ N) (hN z o) j
  let S : (Ω ≃ₐ[Qb p] Ω) →* ConstantPreservingAutomorphisms (Qb p) Ω := .mk' (fun g => ⟨(g.toRingEquiv, 1), g.commutes⟩) fun _ _ => Subtype.ext (Prod.ext rfl (mul_one _).symm)
  have mv : ∀ l : Ge M → ℚ_[p], CarriesFunctionTo (S θ⁻¹).1.1 l (l ∘ r) := fun l u v e => congrArg l (Subtype.ext (AlgEquiv.ext (θ.surjective.forall.2 fun z => by
    have : v.1 (θ.symm (θ z)) = θ.symm _ := e (θ z)
    rw [r1, ← θ.symm_apply_apply z, this, θ.symm_apply_apply, θ.apply_symm_apply])))
  let T : End ℚ_[p] (PadicH1OfSubfield p M) := (LinearMap.funLeft ℚ_[p] ℚ_[p] r).restrict fun l o => by
    obtain ⟨l', e⟩ := (ge_mv cv cv (S θ⁻¹) m1 ⟨l, o⟩ (gof_groupMapGerm l)).1
    show l ∘ r ∈ _
    exact (funext fun v => e (r v) v fun z => θ.eq_symm_apply.2 ((r1 _ _).symm.trans (congrArg _ (θ.apply_symm_apply z))) : l'.1 = l ∘ r) ▸ l'.2
  have T1 : T = 1 := eq_one_of_finite_order_of_one_mod_prime Y.odd T N0 (by
      ext l u
      have a : ∀ (i : ℕ) u, ((T ^ i) l).1 u = l.1 (r^[i] u) ∧ ∀ z, (r^[i] u).1 ((θ ^ i) z) = (θ ^ i) (u.1 z) := fun i => by
        induction i with
        | zero => exact fun _ => ⟨rfl, fun _ => rfl⟩
        | succ i ih => exact fun u => ⟨by rw [pow_succ']; exact (ih (r u)).1, fun z => by rw [pow_succ]; exact ((ih (r u)).2 _).trans (congrArg _ (r1 u z))⟩
      obtain ⟨w, e⟩ := ge_fix (C := M) (θ ^ N).toRingEquiv fun z o => (θ ^ N).eq_symm_apply.1 (by rw [inv_pow] at hN; exact (hN z o).symm)
      have t := congrArg l.1 (show r^[N] u * w = w * u from Subtype.ext (AlgEquiv.ext fun z => show (r^[N] u).1 (w.1 z) = w.1 (u.1 z) by rw [← e, ← e]; exact (a N u).2 z))
      rw [(ge_h1.1 l.2).2.1, (ge_h1.1 l.2).2.1, add_comm, add_left_cancel_iff] at t
      exact (a N u).1.trans t) (fun l => by
      obtain ⟨b, hb⟩ := (isCompact_range (ge_h1.1 l.2).1).isBounded.exists_norm_le
      obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] (max b 0)
      have c0 := (le_max_right _ _).trans_lt hc
      refine ⟨c⁻¹, inv_ne_zero (norm_pos_iff.1 c0), fun u => ?_⟩
      show ‖c⁻¹ * l.1 u‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_one₀ c0]
      exact (hb _ ⟨u, rfl⟩).trans ((le_max_left _ _).trans hc.le)) fun l b u => by
    obtain ⟨l1, l2, l3⟩ := ge_h1.1 l.2
    obtain ⟨q, q1, q2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift (G := Ge M) (F' := Y.Q) (F := Multiplicative ℤ_[p]) h (.mk' (fun u => Multiplicative.ofAdd (α := ℤ_[p]) ⟨l.1 u, b u⟩) fun x y => Subtype.ext (l2 x y)) G.2.1 G.2.2.1 (continuous_ofAdd.comp (l1.subtype_mk _))
      fun u o => Subtype.ext (l3 u (G.2.2.2.le o))
    obtain ⟨c, e⟩ := r2 u ⟨q, q1⟩
    replace e : (q _).toAdd - (q _).toAdd = _ := e
    rw [q2, q2] at e
    rw [show (T l).1 u - l.1 u = p * c from congrArg Subtype.val e, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hp.out.ne_zero)]
    exact c.2
  obtain ⟨⟨g1, g2⟩, ⟨e, he⟩, g3⟩ := ge_holds p Ω M cv
  have fx : ∀ x ∈ GermSpanOfClasses p M, ∀ i : ℕ, ac p (S (θ⁻¹ ^ i)) x = x := fun x o i => by
    obtain ⟨l, w⟩ := e.surjective ⟨x, o⟩
    obtain rfl : e l = x := congrArg Subtype.val w
    have := ((g3 M (S θ⁻¹) cv m1 l _ ((he _ _).2 rfl)).2.1 (T l)).1 (mv l.1)
    rw [T1, he] at this
    induction i with
    | zero => rw [pow_zero, map_one, g1]; rfl
    | succ i ih => rw [pow_succ, map_mul, g2, End.mul_apply, this]; exact ih
  let Γ : Subgroup (Ω ≃ₐ[Qb p] Ω) :=
    { carrier := {g | ∃ i : ℕ, ∀ z ∈ M, g z = (θ⁻¹ ^ i) z}
      one_mem' := ⟨0, fun _ _ => rfl⟩
      mul_mem' := fun {a b} ⟨i, u⟩ ⟨j, v⟩ => ⟨i + j, fun z o => by rw [pow_add, AlgEquiv.mul_apply, AlgEquiv.mul_apply, v z o, u _ (mi j z o)]⟩
      inv_mem' := fun {a} ⟨i, u⟩ => ⟨(N - 1) * i, fun z o => a.symm_apply_eq.2 (by
        rw [u _ (mi _ z o), ← AlgEquiv.mul_apply, ← pow_add, ← one_add_mul, show 1 + (N - 1) = N by omega, hM i z o])⟩ }
  have : Finite (Γ ⧸ M.fixingSubgroup.subgroupOf Γ) := .of_surjective (fun i : Fin N => QuotientGroup.mk ⟨θ⁻¹ ^ i.1, i, fun _ _ => rfl⟩) (QuotientGroup.mk_surjective.forall.2 fun ⟨g, i, u⟩ =>
    ⟨⟨i % N, Nat.mod_lt _ (Nat.pos_of_ne_zero N0)⟩, QuotientGroup.eq.2 ((mem_fixingSubgroup_iff _ _).2 fun z o => (θ⁻¹ ^ (i % N)).symm_apply_eq.2 (by
      show g z = _
      rw [show g z = (θ⁻¹ ^ (i % N + N * (i / N))) z from (Nat.mod_add_div i N).symm ▸ u z o, pow_add, AlgEquiv.mul_apply, hM _ z o]))⟩)
  have := (M.fixingSubgroup.subgroupOf Γ).finiteIndex_of_finite_quotient
  obtain ⟨C, le, _, c1, c2⟩ := ModelsAndCentres.exists_fixedField_model cv.1 Γ (fun s => ⟨0, fun z o => s.commutes ⟨z, o⟩⟩) (M.fixingSubgroup.subgroupOf Γ) fun g o => (mem_fixingSubgroup_iff _ _).1 o
  have cc : Cv C ∅ := ⟨ModelsAndCentres.dn_fg le cv.1 hd, klT.trans hd, eq_bot_of_isAlgClosed_of_isAlgebraic _, ‹_›, Set.finite_empty⟩
  have sub : GermSpanOfClasses p M ≤ GermSpanOfClasses p C := fun x o => mem_Hg_of_invariant cc cv o fun q => by
    obtain ⟨i, u⟩ := c2 q.1
    exact (germ_action_eq_of_agree ge_holds cv (b := S (θ⁻¹ ^ i)) u o).trans (fx x o i)
  have rk : ∀ D : IntermediateField (Qb p) Ω, Cv D ∅ → ∀ g, ProPGrothendieck.IsFunctionFieldOfGenus (Qb p) D g → Nonempty (GermSpanOfClasses p D ≃ₗ[ℚ_[p]] (Fin g ⊕ Fin g → ℚ_[p])) := fun D c g a => by
    obtain ⟨g', x, b, d, -⟩ := completeCurveMapsFreeValues_holds p (Qb p) Ω D ⟨.id _⟩ c
    obtain rfl := genus_unique₂ a b
    obtain ⟨e, -⟩ := (ge_holds p Ω D c).2.1
    exact ⟨e.symm.trans (.ofBijective ((LinearMap.funLeft ℚ_[p] ℚ_[p] x).domRestrict _) d)⟩
  obtain ⟨g, q1, q2, q3⟩ := (genusBasicProperties_holds _ M C _ gn).2 (inclusion le) fun o => by
    obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (cc.2.1 ▸ one_ne_zero : Algebra.trdeg (Qb p) C ≠ 0)).transcendental
    obtain ⟨a, w⟩ := mem_bot.1 (o.le ⟨t, rfl⟩)
    exact ht ((show algebraMap _ C a = t from Subtype.ext (congrArg Subtype.val w :)) ▸ isAlgebraic_algebraMap a)
  obtain ⟨a⟩ := rk M cv _ gn
  obtain ⟨b⟩ := rk C cc _ q2
  have := b.symm.finiteDimensional
  have w := Submodule.finrank_mono sub
  rw [a.finrank_eq, b.finrank_eq] at w
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at w
  intro z o
  have := Y.sf.1
  obtain ⟨y, rfl⟩ : ∃ y : C, y = z := (q3 (by omega) (by omega) ⟨z, o⟩).imp fun _ => congrArg Subtype.val
  exact θ.eq_symm_apply.1 (c1 θ⁻¹ ⟨1, fun _ _ => rfl⟩ y y.2).symm
end ProPGrothendieck.CurveTowers.A
