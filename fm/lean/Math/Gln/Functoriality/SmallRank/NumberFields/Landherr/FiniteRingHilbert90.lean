import Mathlib
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.UnitsAreNorms
section

namespace UnitaryTraceComparison.Loc

theorem idem_pow (T : Type) [Monoid T] [Finite T] : ∃ N, 0 < N ∧ ∀ s : T, IsIdempotentElem (s ^ N) := by
  have h : ∀ s : T, ∃ N, 0 < N ∧ IsIdempotentElem (s ^ N) := fun s => by
    let _ : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    obtain ⟨_, ⟨N, hN, rfl⟩, h⟩ := exists_idempotent_in_compact_subsemigroup
      (fun _ => continuous_of_discreteTopology) {x | ∃ N, 0 < N ∧ s ^ N = x} ⟨_, 1, one_pos, rfl⟩
      (Set.toFinite _).isCompact (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, by omega, pow_add _ _ _⟩)
    exact ⟨N, hN, h⟩
  choose f h1 h2 using h
  have := Fintype.ofFinite T
  refine ⟨∏ s, f s, Finset.prod_pos fun s _ => h1 s, fun s => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ s)
  rw [hm, pow_mul]; exact (h2 s).pow m

def cand {R : Type} [Ring R] (b b' : R) (N : ℕ) (g g' : R) : R :=
  1 + g + (1 - ((1 + g) * (1 + g')) ^ N) * (b * g + b')

theorem map_hilbert90_element {R R' F : Type} [Ring R] [Ring R'] [FunLike F R R'] [RingHomClass F R R'] (f : F)
    (b b' : R) (N : ℕ) (g g' : R) : f (cand b b' N g g') = cand (f b) (f b') N (f g) (f g') := by
  simp [cand]

theorem isUnit_hilbert90_element_of_idempotent {R : Type} [CommRing R] {b b' c g g' : R} {N : ℕ} (hN : 0 < N) (hg : g * g' = 1)
    (hc : c * (b' - b) = 1) (he : IsIdempotentElem (((1 + g) * (1 + g')) ^ N)) :
    IsUnit (cand b b' N g g') := by
  by_contra h
  obtain ⟨m, hm, h1⟩ := exists_max_ideal_of_mem_nonunits h
  let φ := Ideal.Quotient.mk m
  have : IsDomain (R ⧸ m) := Ideal.Quotient.isDomain m
  have h2 : φ (cand b b' N g g') = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h1
  have h3 := congrArg φ hg
  have h4 := congrArg φ hc
  have h5 := he.map φ
  simp only [map_hilbert90_element, map_mul, map_sub, map_one, map_pow, map_add] at h2 h3 h4 h5
  unfold cand at h2
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h5 with h6 | h6
  · rw [h6] at h2
    have h7 : 1 + φ g = 0 := by
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h6) with h | h
      · exact h
      · linear_combination φ g * h - h3
    exact one_ne_zero (α := R ⧸ m) (by linear_combination φ c * h2 - h4 - φ c * (1 + φ b) * h7)
  · rw [h6, sub_self, zero_mul, add_zero] at h2
    rw [h2, zero_mul, zero_pow hN.ne'] at h6
    exact zero_ne_one h6

theorem isUnit_hilbert90_element_of_commute {R : Type} [Ring R] {b b' c g g' : R} {N : ℕ} (hN : 0 < N) (hg : g * g' = 1)
    (hc : c * (b' - b) = 1) (he : IsIdempotentElem (((1 + g) * (1 + g')) ^ N))
    (hs : ∀ x ∈ ({b, b', c, g, g'} : Set R), ∀ y ∈ ({b, b', c, g, g'} : Set R), x * y = y * x) :
    IsUnit (cand b b' N g g') := by
  let _ := Subring.closureCommRingOfComm (s := {b, b', c, g, g'}) (fun x hx y hy _ => hs x hx y hy)
  let S := Subring.closure ({b, b', c, g, g'} : Set R)
  have := isUnit_hilbert90_element_of_idempotent (R := S) (b := ⟨b, Subring.subset_closure (by simp)⟩)
    (b' := ⟨b', Subring.subset_closure (by simp)⟩) (c := ⟨c, Subring.subset_closure (by simp)⟩)
    (g := ⟨g, Subring.subset_closure (by simp)⟩) (g' := ⟨g', Subring.subset_closure (by simp)⟩) hN
    (Subtype.ext hg) (Subtype.ext hc) (Subtype.ext he)
  simpa [map_hilbert90_element] using this.map S.subtype

theorem herm_cong {R : Type} [Ring R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [ContinuousStar R] (O : Subring R) (hO : IsCompact (O : Set R)) (hs : ∀ x ∈ O, star x ∈ O) (M : ℕ)
    (h0 : ∀ x : R, (∀ k, ∃ y ∈ O, x = M ^ k • y) → x = 0) {β : R} (hβ : β ∈ O) (hβ' : β + star β = 1)
    (hc : ∀ x, x * star β = star β * x) {y : R} (hy : y ∈ O) (hy' : star y = y) :
    ∃ z ∈ O, star z + z + M • (star z * z) = y := by
  let F : R → R := fun z => y - (star z + z + M • (star z * z))
  have hF : Continuous F := by fun_prop
  let Cs : ℕ → Set R := fun k => (O : Set R) ∩ F ⁻¹' ((fun y => M ^ k • y) '' (O : Set R))
  have hcl : ∀ k, IsClosed (Cs k) := fun k =>
    hO.isClosed.inter ((hO.image (by fun_prop)).isClosed.preimage hF)
  have hne : ∀ k, (Cs k).Nonempty := fun k => by
    induction k with
    | zero => exact ⟨0, zero_mem O, y, hy, by simp [F]⟩
    | succ k ih =>
      obtain ⟨z, hz, e, he, h⟩ := ih
      have hz : z ∈ O := hz
      have he : e ∈ O := he
      have h1 : star (F z) = F z := by
        simp only [F, star_sub, star_add, star_nsmul, star_mul, star_star, hy', add_comm]
      have h2 : F z ∈ O := h ▸ nsmul_mem he _
      refine ⟨z + β * F z, add_mem hz (mul_mem hβ h2),
        -(star β * e * z + star z * β * e + star β * e * (β * F z)), neg_mem (add_mem (add_mem
          (mul_mem (mul_mem (hs _ hβ) he) hz) (mul_mem (mul_mem (hs _ hz) hβ) he))
          (mul_mem (mul_mem (hs _ hβ) he) (mul_mem hβ h2))), ?_⟩
      have h3 : F (z + β * F z) = F z - (β + star β) * F z -
          M • (star β * F z * z + star z * β * F z + star β * F z * (β * F z)) := by
        have : star (z + β * F z) = star z + star β * F z := by rw [star_add, star_mul, h1, hc]
        change y - _ = y - _ - _ - _
        rw [this]; generalize F z = t; simp only [nsmul_eq_mul]; noncomm_ring
      have h' : F z = M ^ k • e := h.symm
      rw [h3, hβ', one_mul, sub_self, zero_sub]
      generalize β * F z = t
      simp only [h', mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul, smul_neg, pow_succ']
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Cs
    (by
      rintro k z ⟨hz, e, he, h⟩
      exact ⟨hz, M • e, nsmul_mem he _, by rw [← h]; simp only [smul_smul, pow_succ]⟩) hne
    (hO.of_isClosed_subset (hcl 0) Set.inter_subset_left) hcl
  rw [Set.mem_iInter] at hz
  exact ⟨z, (hz 0).1, (sub_eq_zero.1 (h0 (F z) fun k => let ⟨e, he, h⟩ := (hz k).2; ⟨e, he, h.symm⟩)).symm⟩

end UnitaryTraceComparison.Loc
end
section

namespace UnitaryTraceComparison.Loc
variable {k A : Type} [Field k] [Ring A] [Algebra k A] [StarRing k] [StarRing A] [StarModule k A]

def LocalHermitianConditions (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] (st : A → A) (J : Subgroup Aˣ) (γ d : Aˣ) : Prop :=
  d.val ∈ Algebra.adjoin k {γ.val} ∧ (∀ h : A, st γ * h * γ = h → st d * h * γ = h * d) ∧
    ∀ x, x⁻¹ * γ * x ∈ J → x⁻¹ * d * x ∈ J

omit [StarRing k] [StarModule k A] [StarRing A] in
theorem inv_mem_adj [FiniteDimensional k A] (γ : Aˣ) : (γ⁻¹).val ∈ Algebra.adjoin k {γ.val} := by
  let S := Algebra.adjoin k {γ.val}
  let g : S := ⟨γ, Algebra.self_mem_adjoin_singleton k _⟩
  have : Function.Injective (LinearMap.mulLeft k g) := fun x y h =>
    Subtype.ext ((Units.mul_right_inj γ).1 (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective this 1
  have h : γ.val * y.val = 1 := congrArg Subtype.val hy
  rw [Units.inv_eq_of_mul_eq_one_right h]; exact y.2

theorem Q_lin (b : k) (g h : A) (H : star g * h * g = h) :
    star (algebraMap k A b * g + algebraMap k A (star b)) * h * g =
      h * (algebraMap k A b * g + algebraMap k A (star b)) := by
  simp only [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, star_add, star_smul, star_star, star_one,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, H, one_mul, mul_one, add_comm]

theorem hilbert90_element_intertwines (b : k) (N : ℕ) (γ : Aˣ) (h : A) (H : star γ.val * h * γ = h) :
    star (cand (algebraMap k A b) (algebraMap k A (star b)) N γ (γ⁻¹).val) * h * γ =
      h * cand (algebraMap k A b) (algebraMap k A (star b)) N γ (γ⁻¹).val := by
  have h1 : star γ.val * h = h * (γ⁻¹).val := by rw [Units.eq_mul_inv_iff_mul_eq, H]
  have h2 : star (γ⁻¹).val * h = h * γ := by
    conv_lhs => rw [← H, ← mul_assoc, ← mul_assoc, ← star_mul, Units.mul_inv, star_one, one_mul]
  set s := (1 + γ.val) * (1 + (γ⁻¹).val) with hs
  have hs' : s = 2 + γ + (γ⁻¹).val := by
    rw [hs, mul_add, add_mul, add_mul, Units.mul_inv, ← one_add_one_eq_two]; noncomm_ring
  have h3 : SemiconjBy h s (star s) := by
    rw [SemiconjBy, hs', star_add, star_add, add_mul, add_mul, h1, h2, star_ofNat]; noncomm_ring
  have h4 : star (1 - s ^ N) * h = h * (1 - s ^ N) := by
    rw [star_sub, star_one, star_pow, sub_mul, ← (h3.pow_right N).eq]; noncomm_ring
  have h5 : Commute γ.val s := by
    rw [hs']; exact ((Commute.ofNat_right _ 2).add_right (.refl _)).add_right (Commute.refl γ).inv_right.units_val
  have h6 : Commute γ.val (1 - s ^ N) := (Commute.one_right _).sub_right (h5.pow_right N)
  have h7 := Q_lin b _ h H
  have h8 : Commute (algebraMap k A b * γ + algebraMap k A (star b)) (1 - s ^ N) :=
    (Commute.mul_left (Algebra.commute_algebraMap_left b _) h6).add_left (Algebra.commute_algebraMap_left _ _)
  unfold cand
  rw [← hs]
  generalize algebraMap k A b * γ + algebraMap k A (star b) = v at *
  generalize 1 - s ^ N = t at *
  rw [star_add, star_mul, add_mul, add_mul, mul_assoc (star v), h4, mul_assoc (star v), mul_assoc h t, ← h6.eq,
    ← mul_assoc, ← mul_assoc, h7, mul_assoc h v, h8.eq, star_add, add_mul, add_mul, H]
  simp only [star_one]; noncomm_ring

omit [StarRing k] [StarModule k A] in
theorem lp_of (J : Subgroup Aˣ) (γ : Aˣ) (h1 : IsUnit (1 + γ.val)) (c : Aˣ → A)
    (c1 : ∀ g x : Aˣ, c (x⁻¹ * g * x) = (x⁻¹).val * c g * x) (c2 : c γ ∈ Algebra.adjoin k {γ.val})
    (c3 : ∀ h : A, star γ.val * h * γ = h → star (c γ) * h * γ = h * c γ)
    (c4 : ∀ g ∈ J, ∃ u ∈ J, u.val = c g) : ∃ d, LocalHermitianConditions k star J γ d := by
  by_cases H : ∃ x, x⁻¹ * γ * x ∈ J
  · obtain ⟨x, hx⟩ := H
    obtain ⟨u, -, hu⟩ := c4 _ hx
    have e : (x * u * x⁻¹).val = c γ := by
      rw [Units.val_mul, Units.val_mul, hu, c1]; simp [mul_assoc]
    refine ⟨x * u * x⁻¹, e ▸ c2, e ▸ c3, fun y hy => ?_⟩
    obtain ⟨u', h, hu'⟩ := c4 _ hy
    rwa [show y⁻¹ * (x * u * x⁻¹) * y = u' from Units.ext (by rw [hu', c1, ← e]; rfl)]
  · obtain ⟨u, hu⟩ := h1
    refine ⟨u, hu ▸ add_mem (one_mem _) (Algebra.self_mem_adjoin_singleton k _), fun h e => ?_,
      fun x hx => (H ⟨x, hx⟩).elim⟩
    rw [hu, star_add, add_mul, add_mul, e, star_one]; noncomm_ring

theorem loc_lp [FiniteDimensional k A] (O : Subring A) (M : ℕ) (J : Subgroup Aˣ)
    (hJ : ∀ x, x ∈ J ↔ x.val ∈ O ∧ (x⁻¹).val ∈ O ∧ ∃ y ∈ O, x.val - 1 = M • y)
    {T : Type} [Ring T] [Finite T] (r : O →+* T) [IsLocalHom r] (hM : IsUnit (M : O) ∨ (M : T) = 0)
    {b c β : k} (hb : algebraMap k A b ∈ O) (hb' : algebraMap k A (star b) ∈ O) (hc : algebraMap k A c ∈ O)
    (hc' : c * (star b - b) = 1) (hβ : algebraMap k A β ∈ O) (hβ' : β + star β = 1)
    (γ : Aˣ) (h1 : IsUnit (1 + γ.val)) : ∃ d, LocalHermitianConditions k star J γ d := by
  have hu : ∀ z : O, IsUnit (r z) → (∃ y ∈ O, z.val - 1 = M • y) → ∃ u ∈ J, u.val = z := fun z hz hy => by
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit r z hz
    exact ⟨Units.map O.subtype.toMonoidHom u, (hJ _).2 ⟨u.val.2, (u⁻¹).val.2, hy⟩, rfl⟩
  have ad := Algebra.self_mem_adjoin_singleton k γ.val
  rcases hM with hM | hM
  · obtain ⟨N, hN, hN'⟩ := idem_pow T
    obtain ⟨m, hm⟩ := hM.exists_right_inv
    refine lp_of J γ h1 (fun g => cand (algebraMap k A b) (algebraMap k A (star b)) N g (g⁻¹).val)
      (fun g x => ?_) ?_ (hilbert90_element_intertwines b N γ) fun g hg => ?_
    · have := map_hilbert90_element (MulSemiringAction.toAlgHom k A (ConjAct.toConjAct x⁻¹)) (algebraMap k A b)
        (algebraMap k A (star b)) N g (g⁻¹).val
      rw [AlgHom.commutes, AlgHom.commutes] at this
      simpa [ConjAct.units_smul_def, mul_assoc] using this.symm
    · exact add_mem (add_mem (one_mem _) ad) (mul_mem (sub_mem (one_mem _) (pow_mem (mul_mem
        (add_mem (one_mem _) ad) (add_mem (one_mem _) (inv_mem_adj γ))) _))
        (add_mem (mul_mem (algebraMap_mem _ _) ad) (algebraMap_mem _ _)))
    · obtain ⟨g1, g2, -⟩ := (hJ g).1 hg
      obtain ⟨u, h, e⟩ := hu (cand ⟨_, hb⟩ ⟨_, hb'⟩ N ⟨_, g1⟩ ⟨_, g2⟩) (by
        rw [map_hilbert90_element]
        refine isUnit_hilbert90_element_of_commute (c := r ⟨_, hc⟩) hN ?_ ?_ (hN' _) ?_
        · rw [← map_mul, ← map_one r]; congr 1; exact Subtype.ext g.mul_inv
        · rw [← map_sub, ← map_mul, ← map_one r]; congr 1
          exact Subtype.ext (by simpa using congrArg (algebraMap k A) hc')
        · rw [← Set.image_pair, ← Set.image_insert_eq, ← Set.image_insert_eq, ← Set.image_insert_eq]
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [← map_mul, ← map_mul]; congr 1
          refine Subtype.ext ?_
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
            first | exact Algebra.commutes _ _ | exact (Algebra.commutes _ _).symm | simp)
        (by
          generalize cand (R := O) _ _ _ _ _ = z
          refine ⟨_, (m * (z - 1)).2, ?_⟩
          have : z - 1 = M • (m * (z - 1)) := by rw [nsmul_eq_mul, ← mul_assoc, hm, one_mul]
          exact congrArg Subtype.val this)
      exact ⟨u, h, e.trans (map_hilbert90_element O.subtype ..)⟩
  · refine lp_of J γ h1 (fun g => algebraMap k A β * g + algebraMap k A (star β))
      (fun g x => ?_) (add_mem (mul_mem (algebraMap_mem _ _) ad) (algebraMap_mem _ _)) (Q_lin β _) fun g hg => ?_
    · simp [Algebra.algebraMap_eq_smul_one, mul_add, add_mul]
    · obtain ⟨-, -, y, hy, e⟩ := (hJ g).1 hg
      obtain ⟨u, h, e'⟩ := hu (1 + M • (⟨_, hβ⟩ * ⟨y, hy⟩)) (by simp [hM])
        ⟨_, mul_mem hβ hy, by simp⟩
      refine ⟨u, h, e'.trans ?_⟩
      change 1 + M • (algebraMap k A β * y) = _
      rw [← mul_smul_comm, ← e, eq_sub_of_add_eq' hβ', map_sub, map_one]; noncomm_ring

end UnitaryTraceComparison.Loc
end
section

open scoped WithZeroTopology Matrix
open WithZero DefiniteUnitaryGroup Matrix

namespace UnitaryTraceComparison.Loc
variable {k A ι : Type} [Field k] [Ring A] [Algebra k A] [Fintype ι] [DecidableEq ι] [Valued k ℤᵐ⁰]
  (ψ : A ≃ₐ[k] Matrix ι ι k) (O : Subring A) (hO : ∀ x, x ∈ O ↔ IsIntegralMatrix₆ Valued.v (ψ x))

include hO in
theorem ex_equiv : ∃ e : O ≃+* Matrix ι ι (Valued.v : Valuation k ℤᵐ⁰).valuationSubring,
    ∀ x, (e x).map Subtype.val = ψ x := by
  let f := ((Valued.v : Valuation k ℤᵐ⁰).valuationSubring.subtype.mapMatrix (m := ι))
  have hf : Function.Injective f := fun x y e => Matrix.ext fun i j => Subtype.ext (congr($e i j))
  let g : Matrix ι ι (Valued.v : Valuation k ℤᵐ⁰).valuationSubring →+* O :=
    (ψ.symm.toRingEquiv.toRingHom.comp f).codRestrict O fun x => (hO _).2 fun i j => by
      change Valued.v (ψ (ψ.symm (f x)) i j) ≤ 1
      rw [ψ.apply_symm_apply]; exact (x i j).2
  have hg : ∀ x, ψ (g x) = f x := fun x => ψ.apply_symm_apply _
  have : Function.Bijective g := ⟨fun x y e => hf (by rw [← hg, ← hg, e]), fun x =>
    ⟨of fun i j => ⟨ψ x i j, (hO _).1 x.2 i j⟩, Subtype.ext (ψ.injective ((hg _).trans rfl))⟩⟩
  refine ⟨(RingEquiv.ofBijective g this).symm, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := this.2 x
  rw [hg]; congr 1; exact (RingEquiv.ofBijective g this).symm_apply_apply y

include hO in
theorem alg_mem {a : k} (ha : Valued.v a ≤ 1) : algebraMap k A a ∈ O := (hO _).2 fun i j => by
  rw [ψ.commutes, algebraMap_matrix_apply]; split_ifs <;> simp [ha]

include hO in
theorem ex_red (M : ℕ) :
    ∃ r : O →+* Matrix ι ι (IsLocalRing.ResidueField (Valued.v : Valuation k ℤᵐ⁰).valuationSubring),
      IsLocalHom r ∧ (IsUnit (M : O) ∨
        (M : Matrix ι ι (IsLocalRing.ResidueField (Valued.v : Valuation k ℤᵐ⁰).valuationSubring)) = 0) := by
  obtain ⟨e, -⟩ := ex_equiv ψ O hO
  let V := (Valued.v : Valuation k ℤᵐ⁰).valuationSubring
  refine ⟨(IsLocalRing.residue V).mapMatrix.comp e.toRingHom, ⟨fun x hx => ?_⟩, ?_⟩
  · have : IsUnit ((IsLocalRing.residue V).mapMatrix (e x)) := hx
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff, ← isUnit_iff_isUnit_det] at this
    simpa using this.map e.symm
  · by_cases h : IsUnit (M : V)
    · exact .inl (by simpa using (h.map (algebraMap V (Matrix ι ι V))).map e.symm)
    · refine .inr ?_
      rw [← map_natCast (algebraMap (IsLocalRing.ResidueField V) _), ← map_natCast (IsLocalRing.residue V),
        (IsLocalRing.residue_eq_zero_iff _).2 h, map_zero]

include hO in
theorem inv_of_conj {x u : Aˣ} (h1 : u.val ∈ O) (h2 : (u⁻¹).val ∈ O) (h3 : (x⁻¹ * u * x).val ∈ O) :
    ((x⁻¹ * u * x)⁻¹).val ∈ O := by
  obtain ⟨e, he⟩ := ex_equiv ψ O hO
  have hd : ∀ y : O, ((e y).det : k) = (ψ y).det := fun y => by
    rw [← he]; exact RingHom.map_det (ValuationSubring.subtype _) _
  have a : IsUnit (⟨_, h1⟩ : O) := ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, rfl⟩
  have b : (e ⟨_, h3⟩).det = (e ⟨_, h1⟩).det := Subtype.ext (by
    rw [hd, hd]
    simp only [Units.val_mul, map_mul, det_mul]
    rw [mul_right_comm, ← det_mul, ← map_mul]; simp)
  have c := a.map e
  rw [isUnit_iff_isUnit_det, ← b, ← isUnit_iff_isUnit_det] at c
  obtain ⟨y, hy⟩ := (c.map e.symm).exists_right_inv
  rw [e.symm_apply_apply] at hy
  rw [Units.inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)]; exact y.2

variable [StarRing k] [StarRing A] (M : ℕ) (J : Subgroup Aˣ)
    (hJ : ∀ x, x ∈ J ↔ x.val ∈ O ∧ (x⁻¹).val ∈ O ∧ ∃ y ∈ O, x.val - 1 = M • y)

omit [StarRing k] in
include hO hJ in
theorem lp_one (hM : M = 1) {γ u : Aˣ} (hu : u.val = 1 + γ) (h : u ∈ J) : LocalHermitianConditions k star J γ u := by
  refine ⟨hu ▸ add_mem (one_mem _) (Algebra.self_mem_adjoin_singleton k _), fun h e => ?_, fun x hx => ?_⟩
  · rw [hu, star_add, add_mul, add_mul, e, star_one]; noncomm_ring
  · have : (x⁻¹ * u * x).val ∈ O := by
      have := add_mem O.one_mem ((hJ _).1 hx).1
      simpa [hu, mul_add, add_mul] using this
    exact (hJ _).2 ⟨this, inv_of_conj ψ O hO ((hJ _).1 h).1 ((hJ _).1 h).2.1 this, _,
      sub_mem this (one_mem _), by simp [hM]⟩

theorem pow_zero' {p : k} (hp : Valued.v p < 1) {x : k} (h : ∀ m : ℕ, Valued.v x ≤ Valued.v p ^ m) : x = 0 := by
  by_contra h0
  have h0 : Valued.v x ≠ 0 := by simpa using h0
  have h1 := (h (log (Valued.v x)).natAbs.succ).trans (pow_le_pow_left' (le_of_lt_one hp) _)
  rw [← WithZero.exp_nsmul, ← exp_log h0, exp_le_exp, log_exp] at h1
  simp only [nsmul_eq_mul, Nat.cast_succ, Int.natCast_natAbs] at h1
  have := neg_abs_le (log (Valued.v x))
  omega

include hO hJ in
theorem loc_herm (hψ : Std ψ) (hv : ∀ x : k, Valued.v (star x) = Valued.v x) {β : k} (hβ : β + star β = 1)
    (hβ' : Valued.v β ≤ 1) (hN : ∀ u : k, star u = u → Valued.v u = 1 → ∃ t, star t * t = u)
    (hc : IsCompact {x : k | Valued.v x ≤ 1}) (hcs : Continuous (star : k → k)) [T2Space k] (hM : (M : k) ≠ 0)
    {h : Aˣ} (hh : h ∈ J) (hs : star h.val = h) : ∃ j ∈ J, h.val = star j.val * j := by
  obtain ⟨h1, h2, y, hy, e⟩ := (hJ h).1 hh
  have st : ∀ x ∈ O, star x ∈ O := fun x hx => (hO _).2 fun i j => by
    rw [hψ, conjTranspose_apply, hv]; exact (hO _).1 hx j i
  have key : ∀ j ∈ O, (∃ y ∈ O, j - 1 = M • y) → h.val = star j * j → ∃ j ∈ J, h.val = star j.val * j :=
    fun j hj hj' e => by
      have a : ((h⁻¹).val * star j) * j = 1 := by rw [mul_assoc, ← e, Units.inv_mul]
      have b : j * ((h⁻¹).val * star j) = 1 := ψ.injective (by
        rw [map_mul, map_one, mul_eq_one_comm, ← map_mul, a, map_one])
      exact ⟨⟨j, _, b, a⟩, (hJ _).2 ⟨hj, mul_mem h2 (st _ hj), hj'⟩, e⟩
  rcases (show Valued.v (M : k) ≤ 1 from natCast_mem (Valued.v : Valuation k _).integer M).eq_or_lt with hm | hm
  · obtain ⟨z, z1, z2, z3⟩ := herm_int hv hβ hβ' hN (h := ψ h) (g := ψ (h⁻¹).val) (by rw [← hψ, hs])
      ((hO _).1 h1) ((hO _).1 h2) (by rw [← map_mul]; simp)
    have a : ψ.symm (z⁻¹).val ∈ O := (hO _).2 (by rwa [ψ.apply_symm_apply])
    refine key _ a ⟨algebraMap k A (M : k)⁻¹ * _, mul_mem (alg_mem ψ O hO (by simp [hm])) (sub_mem a (one_mem _)),
      ?_⟩ (ψ.injective ?_)
    · rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap k A), ← map_mul, mul_inv_cancel₀ hM]; simp
    · rw [map_mul, hψ, ψ.apply_symm_apply, ← mul_one (z⁻¹).valᴴ, ← z3]
      simp only [← mul_assoc, ← conjTranspose_mul, Units.mul_inv]
      simp [mul_assoc, -coe_units_inv]
  · have : ContinuousStar k := ⟨hcs⟩
    let O' := O.map ψ.toRingEquiv.toRingHom
    have hO' : ∀ x, x ∈ O' ↔ IsIntegralMatrix₆ Valued.v x := fun x =>
      ⟨by rintro ⟨y, hy, rfl⟩; exact (hO y).1 hy, fun h => ⟨ψ.symm x, (hO _).2 (by simpa using h), by simp⟩⟩
    have hy' : star y = y := by
      have := congrArg star e
      rw [star_sub, hs, star_one, e, star_nsmul, ← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k] at this
      exact (smul_right_injective A hM this).symm
    obtain ⟨z, ⟨z, hz, rfl⟩, hz'⟩ := herm_cong O' (by
        have := isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι => hc
        have e : (O' : Set (Matrix ι ι k)) = Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι =>
            {x : k | Valued.v x ≤ 1} :=
          Set.ext fun x => (hO' x).trans ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
        rw [e]; exact this)
      (fun x hx => (hO' _).2 fun i j => by rw [star_apply, hv]; exact (hO' _).1 hx j i) M
      (fun x hx => Matrix.ext fun i j => pow_zero' hm fun m => by
        obtain ⟨y, hy, rfl⟩ := hx m
        rw [Matrix.smul_apply, nsmul_eq_mul, map_mul, Nat.cast_pow, map_pow]
        exact mul_le_of_le_one_right' ((hO' _).1 hy i j))
      (β := algebraMap k _ β) ⟨_, alg_mem ψ O hO hβ', ψ.commutes β⟩
      (by rw [← algebraMap_star_comm, ← map_add, hβ, map_one])
      (fun x => by rw [← algebraMap_star_comm, Algebra.commutes]) (y := ψ y) ⟨y, hy, rfl⟩
      (by rw [star_eq_conjTranspose, ← hψ, hy'])
    have hz'' : star z + z + M • (star z * z) = y := ψ.injective (by
      rw [← hz', map_add, map_add, map_nsmul, map_mul, hψ]; rfl)
    refine key (1 + M • z) (add_mem (one_mem _) (nsmul_mem hz _)) ⟨z, hz, by simp⟩ ?_
    rw [eq_add_of_sub_eq' e, ← hz'', star_add, star_one, star_nsmul]
    simp only [smul_add, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; abel

end UnitaryTraceComparison.Loc
end
