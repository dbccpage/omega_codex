import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

theorem places_finite_orbits_of_agree {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (U : BranchedGaloisCover k F) (K1 : IntermediateField k U.KK) {y : U.KK}
    (hy : Transcendental k y) (hyM : y ∈ fx k U.af ⊤) (hy1 : y ∈ K1) (P : ℕ → Place k U.KK)
    (hP : ∀ n, ∀ z ∈ K1, z ∈ (P n).1 ↔ z ∈ (P 0).1) :
    ∃ n m h, n < m ∧ (∀ z ∈ K1, U.af h z = z) ∧ ProfiniteSurfaceGroupLocal.MapsPlaceTo U.af h (P n) (P m) := by
  obtain ⟨g, hg⟩ := U.curveCondition
  obtain ⟨s, hs⟩ := gal_fg hg
  let W : IntermediateField K1 U.KK := adjoin K1 (s : Set U.KK)
  have : FiniteDimensional K1 W :=
    finiteDimensional_adjoin fun x hx => gal_alg hg hy hyM hy1 (hs ▸ subset_adjoin k _ hx)
  have hM : ∀ z ∈ fx k U.af ⊤, z ∈ W := fun z hz => by
    have : fx k U.af ⊤ ≤ W.restrictScalars k := by
      rw [← hs]; exact adjoin_le_iff.2 (subset_adjoin K1 (s : Set U.KK))
    exact this hz
  have : IsGalois W U.KK := ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser U.lin.2 fun z hz =>
    ⟨⟨z, hM z ((gal_mem _ U.lin.1 _ _).2 fun d _ => hz d)⟩, rfl⟩
  have : CharZero K1 := algebraRat.charZero _
  obtain ⟨-, a2, a3⟩ := galois_exists_place_below_and_finite_places_above (k := k) (K := K1) (L := W)
  let R : ℕ → Place k W := fun n => ⟨(P n).1.comap (algebraMap W U.KK), fun c => (P n).2.1 c, ProfiniteSurfaceGroupLocal.CompactGroupGalois.valuationSubring_comap_ne_top_of_isAlgebraic₂ (P n).2.2⟩
  obtain ⟨O1, hO1⟩ := a2 (R 0)
  have hR : ∀ n, R n ∈ {O : Place k W | O.1.comap (algebraMap K1 W) = O1.1} := fun n => by
    rw [← hO1]; exact SetLike.ext fun z : K1 => hP n z z.2
  obtain ⟨n, m, hnm, e⟩ := (a3 O1).exists_lt_map_eq_of_forall_mem hR
  obtain ⟨δ, hδ⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := W) (P n).1 (P m).1 fun x => SetLike.ext_iff.1 (congrArg Subtype.val e) x
  obtain ⟨h, -, hh⟩ := ((ga_holds₂ k F U).2.1 ⊤ isOpen_univ).2.2 δ.toRingEquiv fun z hz => δ.commutes ⟨z, hM z hz⟩
  refine ⟨n, m, h, hnm, fun z hz => ?_, fun z => ?_⟩
  · rw [← hh]; exact δ.commutes (algebraMap K1 W ⟨z, hz⟩)
  · rw [← hh]; exact hδ z

theorem csp_holds : PlacesOverCuspsAreCusps := by
  intro k _ _ _ F0 _ _ _ _ _ _ F _ _ _ _ _ _ V _ q0 q U0 U j ho hq hj O0 O d hO hd hm
  have : Finite (F0 ⧸ q0.range) := q0.range.quotient_finite_of_isOpen ho
  obtain ⟨N, hN, -, v, hv⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := q0.range) Subgroup.index_ne_zero_of_finite d
  have hn : ∀ (n : ℕ) z, z ∈ O0.1 ↔ U0.af (d ^ n) z ∈ O0.1 := fun n => by
    induction n with
    | zero => intro z; rw [pow_zero, map_one]; rfl
    | succ n ih => intro z; rw [pow_succ', gal_mul, ← hm, ih]
  let P : ℕ → Place k U.KK := fun n => ⟨O.1.comap (U.af (q (v ^ n)) : U.KK →+* U.KK), fun c => by
      change U.af _ _ ∈ O.1
      rw [U.lin.1]; exact O.2.1 c, fun e => O.2.2 (top_le_iff.1 fun z _ => by
      have : U.af (q (v ^ n))⁻¹ z ∈ O.1.comap (U.af (q (v ^ n)) : U.KK →+* U.KK) := by rw [e]; trivial
      change U.af _ _ ∈ O.1 at this
      rwa [gal_inv'] at this)⟩
  have hP : ∀ n z, j z ∈ (P n).1 ↔ z ∈ O0.1 := fun n z => by
    change U.af _ _ ∈ O.1 ↔ _
    rw [← hj, ← hO, map_pow, hv, ← pow_mul, ← hn]
  obtain ⟨y, hy0, hy⟩ := gal_tr U0.curveCondition.choose_spec
  obtain ⟨n, m, h, hnm, h1, h2⟩ := places_finite_orbits_of_agree U j.fieldRange (y := j y)
    (fun e => hy ((isAlgebraic_algHom_iff j j.injective).1 e))
    ((gal_mem _ U.lin.1 _ _).2 fun f _ => by
      obtain ⟨u, rfl⟩ := hq f
      rw [← hj, (gal_mem _ U0.lin.1 _ _).1 hy0 _ trivial]) ⟨y, rfl⟩ P
    (by rintro n _ ⟨z, rfl⟩; exact (hP n z).trans (hP 0 z).symm)
  refine ⟨q (v ^ m) * h * (q (v ^ n))⁻¹, fun e => ?_, fun z => ?_⟩
  · have e1 : q0 (v ^ m) = q0 (v ^ n) := U0.inj (RingEquiv.ext fun z => j.injective (by
      change j _ = j _
      rw [hj, hj, ← mul_inv_eq_one.1 e, gal_mul, h1 (j z) ⟨z, rfl⟩]))
    rw [map_pow, map_pow, hv, ← pow_mul, ← pow_mul] at e1
    exact hnm.ne' (Nat.eq_of_mul_eq_mul_left hN (injective_pow_iff_not_isOfFinOrder.2 hd e1))
  · have := h2 (U.af (q (v ^ n))⁻¹ z)
    change U.af _ _ ∈ O.1 ↔ U.af _ _ ∈ O.1 at this
    rwa [gal_inv', ← gal_mul, ← gal_mul] at this

example : (∀ (k A B V : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [Group V] (X : BranchedGaloisCover k A) (Y : BranchedGaloisCover k B) (j : X.KK →ₐ[k] Y.KK) (s : V →* A × B), IsOpen {a | ∃ v, (s v).1 = a} → (∀ b, ∃ v, (s v).2 = b) →
    (∀ z v, Y.af (s v).2 (j z) = j (X.af (s v).1 z)) → ∀ (x : Place k X.KK) (y : Place k Y.KK), y.1.comap (j : X.KK →+* Y.KK) = x.1 →
    (∀ b, y.1.comap (Y.af b : Y.KK →+* Y.KK) = y.1 → b = 1) → ∀ a, x.1.comap (X.af a : X.KK →+* X.KK) = x.1 → ∃ n, 0 < n ∧ a ^ n = 1) ↔ PlacesOverCuspsAreCusps := by
  constructor
  · intro H k _ _ _ A _ _ _ _ _ _ B _ _ _ _ _ _ V _ q0 q X Y j h1 h2 h3 x y a h4 h5 h6
    by_contra! e
    exact h5 (isOfFinOrder_iff_pow_eq_one.2 (H k A B V X Y j (q0.prod q) h1 h2 (fun z v => (h3 v z).symm) x y
      (SetLike.ext fun z => (h4 z).symm) (fun b hb => by_contra fun c => e b c fun z => (SetLike.ext_iff.1 hb z).symm) a
      (SetLike.ext fun z => (h6 z).symm)))
  · intro H k A B V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y j s h1 h2 h3 x y h4 h5 a h6
    refine isOfFinOrder_iff_pow_eq_one.1 (by_contra fun e => ?_)
    obtain ⟨f, c1, c2⟩ := H k A B V ((MonoidHom.fst A B).comp s) ((MonoidHom.snd A B).comp s) X Y j h1 h2 (fun v z => (h3 z v).symm) x y a
      (fun z => (SetLike.ext_iff.1 h4 z).symm) e fun z => (SetLike.ext_iff.1 h6 z).symm
    exact c1 (h5 f (SetLike.ext fun z => (c2 z).symm))
end ProPGrothendieck.ProSigmaFreeGroups
