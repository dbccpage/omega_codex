import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.NearCanonicalSystems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TopPowerWeightStatement

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb)
theorem two_mul_add_le_of_hurwitz_bounds {r g0 g' m d s : ℕ} (hm : 15 ≤ m) (h1 : 2 * g' ≤ m * r + 1 + 8) (h3 : 2 * (g' : ℤ) - 2 + s = m * (2 * (g0 : ℤ) - 2 + d)) (h4 : s * (2 * d + 1) ≤ d * m) :
    2 * g0 + d ≤ r + 1 + 1 := by
  have : 2 * s ≤ m := Nat.le_of_mul_le_mul_right (by nlinarith) (2 * d).succ_pos
  have : 2 * (g0 : ℤ) - 2 + d < r + 1 := lt_of_mul_lt_mul_left (by rw [← h3, mul_add]; omega) (Int.natCast_nonneg m)
  omega
section
variable {p : ℕ} [Fact p.Prime] {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {r : ℕ} (hF : Fr p G r)
include hF
theorem largestTower_of_cofinal_genus_bound (hι : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k G) (hlow : HoldsForCofinalOpenNormal fun V => ∃ n, 2 * n ≤ rk V r + 8 ∧ IsFunctionFieldOfGenus k (fx k T.af V) n) : Max T r := by
  classical
  obtain ⟨g0, hg0⟩ := T.curveCondition
  obtain ⟨S0, hS0⟩ := T.ram
  obtain ⟨-, hdn, horb⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ G T.KK T.af _ T.lin (fix_fixedField_top T)
  choose dn hdn using hdn
  let R : Place k (fx k T.af ⊤) → Prop := fun W => ∃ (O : Place k T.KK) (x : G),
    O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = W.1 ∧ x ≠ 1 ∧ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af x O O
  let S : Finset (Place k (fx k T.af ⊤)) := (S0.image dn).filter R
  have hSR : ∀ W, W ∈ S ↔ R W := fun W => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => by
    refine Finset.mem_filter.2 ⟨?_, h⟩
    obtain ⟨O, x, e, hx, hO⟩ := h
    obtain ⟨O0, h0, f, hf⟩ := hS0 O x hx hO
    refine Finset.mem_image.2 ⟨O0, h0, Subtype.ext ?_⟩
    rw [← hdn O0, ← e]
    exact (horb _ _).2 ⟨f, hf⟩⟩
  have hch : ∀ W : S, R W := fun W => (hSR _).1 W.2
  choose up x hup hx1 hxm using hch
  have hcov : ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ O0 ∈ Finset.univ.image up, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O := fun O d hd hO => by
    have hm : dn O ∈ S := (hSR _).2 ⟨O, d, hdn O, hd, hO⟩
    refine ⟨up ⟨_, hm⟩, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, (horb _ _).1 ?_⟩
    rw [hup, hdn]
  have hcard : (Finset.univ.image up).card ≤ S.card := Finset.card_image_le.trans (by simp)
  obtain ⟨y, y1⟩ : ∃ y : G, y ≠ 1 := let ⟨e, f⟩ := hF.2.2.2; let ⟨t, ⟨_, u⟩, _⟩ := f _ CurveSurfaceGroup.as_zmodp fun _ => .ofAdd 1
    ⟨e ⟨0, zero_lt_two.trans_le hF.2.2.1⟩, fun o => one_ne_zero (Multiplicative.ofAdd.injective ((u _).symm.trans ((congrArg t (Subtype.ext o)).trans (map_one t))))⟩
  obtain ⟨N', o', -, -, z⟩ := ram_open (fun _ : Unit => y) (fun _ h => y1 ((allFreeProPSchreier_holds p G r hF).1 _ h)) 14 ⊤ isOpen_univ
  obtain ⟨N, hNo, -, l, hNx⟩ := ram_open x (fun W h => hx1 W ((allFreeProPSchreier_holds p G r hF).1 _ h)) (2 * S.card) N' o'
  obtain ⟨V, hVN, hVo, hVn, n, hn, hGn⟩ := hlow N hNo
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hm : 15 ≤ V.index := by simpa using ram_count V _ 14 (fun i j j' h => z i j j' (l (hVN h))) id 1 fun _ _ _ _ _ _ => rfl
  obtain ⟨n', A, _, u, hn', hRH, -, hc, hu⟩ := riemannHurwitz_level_orbits T g0 hg0 S (fun O W e hW f hf => by
    by_contra h1
    exact hW ((hSR W).2 ⟨O, f, e, h1, hf⟩)) V hVo
  obtain rfl : n' = n := ((gn_holds₂ k _ _ _ hGn).1 (RingEquiv.refl k) (RingEquiv.refl _) (fun _ => rfl) n').1 hn'
  have hc' : ∀ s : A, ∃ (W : S) (f : G), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f (up W) (u s) := fun s => by
    obtain ⟨W, hW, e⟩ := hc s
    exact ⟨⟨W, hW⟩, (horb _ _).1 (by rw [hup, e])⟩
  choose c f hf using hc'
  have hcnt := ram_count V x _ (fun i j j' h => hNx i j j' (hVN h)) c f (fun s t a a' e hv => by
    have h2 := hf t
    rw [← e] at h2
    exact hu s t _ hv (ram_mul (ram_inv (ram_mul (ram_pow (hxm _) a) (hf s))) (ram_mul (ram_pow (hxm _) a') h2)))
  rw [Nat.card_eq_finsetCard] at hcnt
  have h2 := hF.2.2.1
  have key := two_mul_add_le_of_hurwitz_bounds hm hn hRH hcnt
  refine ⟨g0, Finset.univ.image up, hg0, ?_, by omega, hcov⟩
  by_contra he
  have h3 := aISO_holds p k G r hF hι T V n' (fun O d hO => by
    by_contra hd
    obtain ⟨O0, h0, -⟩ := hcov O d hd hO
    exact he ⟨O0, h0⟩) hVo hn'
  have h4 : 15 * 1 ≤ V.index * (r - 1) := Nat.mul_le_mul hm (by omega)
  simp only [rk] at h3 hn
  omega
variable {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
theorem exists_sol_of_cofinal_hd (ι : k →+* Qb p) (T : BranchedGaloisCover k G) (hf : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c)))) (hT : T.SmallAutomorphismsLiftToTowers p T K (Tr p))
    (c : HoldsForCofinalOpenNormal fun V => ∃ w, rk V r ≤ 2 * w ∧ InertiaActsOnTopPowerTower p T ι V (rk V r) w) : ∃ K1, Sol T r K1 := by
  classical
  obtain ⟨U, J, e⟩ := bcx_holds k (Qb p) G ι T
  have hU' := cofinal_open_subgroups_property p k G K ι T T U U J J hf e e hT
  obtain ⟨-, x2, x3, x4⟩ := allConstantExtension_holds k (Qb p) G r ι T U J e
  have key : ∀ V : Subgroup G, IsOpen (V : Set G) → ∃ w, (∀ w', Dim p U V w' ↔ w' ≤ w) ∧ ∀ w', InertiaActsOnTopPowerTower p T ι V (rk V r) w' ↔ w' = w := by
    intro V hV
    obtain ⟨w, -, h1, h2⟩ := allDeterminantCharacter_holds p G r hF U V hU' hV
    have h3 := inertiaActsOnTopPowerTower_of_extension (allHomologyCoordinates_holds p G r) hF hV e ((h2 w).2 rfl)
    refine ⟨w, h1, fun w' => ⟨fun ⟨B', h4⟩ => ?_, fun h => h ▸ h3⟩⟩
    obtain ⟨B, h3⟩ := h3
    obtain ⟨σ, hσ, σ0, τ, κ, hs, o, -, hi⟩ := exists_lift_inertia_infinite_order hF.1 hf hT (B ∪ B')
    exact hi _ _ (topPowerAction_unique (allHomologyCoordinates_holds p G r) hF hV ((ga_holds₂ k G T).2.2.1 _ _ _ _ o)
      (h4 σ hσ σ0 τ κ hs ⟨o.1, o.2.1, fun z hz => o.2.2 z (by simp [hz])⟩)
      (h3 σ hσ σ0 τ κ hs ⟨o.1, o.2.1, fun z hz => o.2.2 z (by simp [hz])⟩))
  have dim : ∀ V : Subgroup G, IsOpen (V : Set G) → ∀ w, InertiaActsOnTopPowerTower p T ι V (rk V r) w → Dim p U V w := fun V hV w h => by
    obtain ⟨w0, h1, h2⟩ := key V hV
    exact (h1 w).2 ((h2 w).1 h).le
  have n0 : Nonempty (Qb p →+* Qb p) := ⟨RingHom.id _⟩
  obtain ⟨δ, d⟩ := allWeightOneForms_holds p G r hF U hU'
  obtain ⟨T1, θ, m, -, g⟩ := aGAL_holds p (Qb p) G r hF U _ _ (family_ratioField_levelForms_add_eight (allExactCocycle_holds p G r) (allDeterminantCharacter_holds p G r) hF hU' d fun N o => (c N o).imp fun V ⟨l, oV, nV, w, a, b⟩ => ⟨l, oV, nV, w, a, dim V oV w b⟩)
  have s : Sol U r θ.fieldRange := ⟨T1, θ, largestTower_of_cofinal_genus_bound hF n0 T1 g, m, rfl⟩
  exact x4 ⟨_, s, fun K2 s2 => aUNQ_holds_free p (Qb p) G r hF n0 U _ _ s2 s⟩
theorem exists_sol_of_determinant_pow (hK : IsSubPadic p K) (T : BranchedGaloisCover k G) (P : Subgroup G → ℕ → Prop) (c : HoldsForCofinalOpenNormal fun V => ∃ w, rk V r ≤ 2 * w ∧ P V w)
    (h : T.SmallAutomorphismsLiftToTowers p T K fun u κ => ∀ V w, P V w → ∃ y, ActsOnExteriorPowerBy p V (rk V r) κ y ∧ y ^ (p - 1) = (u ^ w) ^ (p - 1)) : ∃ K1, Sol T r K1 := by
  obtain ⟨K0, k0, _, _, _, _, _, _, hc, j, ι, T0, T0', J, -, e, -, h0⟩ := exists_tower_descent_countable (allFreeProPSchreier_holds p G r hF).2.1 p K T T _ h
  obtain ⟨ι0, hf⟩ := (emb p k0 K0 (subPadic_of_ringHom p j hK)).2 hc
  obtain ⟨h1, -⟩ := allLocalTowerTheorem_holds p k0 G r K0 hF ι0 T0 hf (tower_stable_self_of_stable p h0)
  obtain ⟨K1, s⟩ := exists_sol_of_cofinal_hd hF ι0 T0 hf (tower_stable_self_of_stable p h0) fun N o => (c N o).imp fun V ⟨l, oV, nV, w, a, b⟩ => ⟨l, oV, nV, w, a, by
    obtain ⟨w0, ⟨B, h3⟩, -⟩ := h1 V oV
    obtain ⟨σ, hσ, σ0, τ, κ, hs, o, hR, hi⟩ := exists_lift_inertia_infinite_order hF.1 hf h0 B
    obtain ⟨y, hy, h4⟩ := hR V w b
    rw [topPowerAction_unique (allHomologyCoordinates_holds p G r) hF oV ((ga_holds₂ k0 G T0).2.2.1 _ _ _ _ o) hy (h3 σ hσ σ0 τ κ hs o), ← pow_mul, ← pow_mul] at h4
    have := (Fact.out : p.Prime).one_lt
    obtain rfl : w0 = w := Nat.eq_of_mul_eq_mul_right (by omega) (hi _ _ h4)
    exact ⟨B, h3⟩⟩
  exact ⟨_, (allConstantExtension_holds k0 k G r ι T0 T J e).2.2.1 K1 s⟩
end
theorem fl2_holds : PadicSubfieldTopPowerCriterion := by
  intro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ι hι
  have : T2Space Q := .of_injective_continuous j2 j1
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨q1, hD, q2, q3, q4⟩ := extensionTowerCorrespondence_holds p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3
  obtain ⟨⟨h, T, e, hh, hR⟩, q4⟩ := @q4 _ _
  obtain ⟨q4, q5⟩ := q4 h T e hh hR
  have : CompactSpace (φ.range.comap j) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hD).isCompact
  refine ⟨fun c N => let ⟨O, w, U, o1, o2, o3, w1, w2⟩ := (fl_holds₂ p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ι hι).1 c N; ⟨O, w, U, o1, o2, o3, w1.le, w2⟩, fun H =>
    (core_holds₂ p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 (sp_of_lc_free hι) h T e hh hR).2 (exists_sol_of_cofinal_hd ((allFreeProPSchreier_holds p Q r q1).2.2 _ hD) ι T hι (q4 _ fun _ _ _ => trivial) (cf_of_open_subgroup j2 hD fun N => ?_))⟩
  obtain ⟨O, w, U, o1, o2, o3, w1, w2⟩ := H N
  refine ⟨O, o1, o2, o3, fun o4 => ⟨w, ?_⟩⟩
  rw [(q3 _ O o4).1]
  exact ⟨w1, (q5 ι hι O w o4 o2 o3).2 ⟨U, w2⟩⟩
theorem subPadicTopPowerCriterion_holds : SubPadicTopPowerCriterion := by
  intro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 hK H
  have : T2Space Q := .of_injective_continuous j2 j1
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := (restrictionToConstantsOpenSurjective_holds K Ω L C hc).1
  obtain ⟨q1, hD, -, q3, q4⟩ := extensionTowerCorrespondence_holds p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3
  obtain ⟨⟨h, T, e, hh, hR⟩, q4⟩ := @q4 _ _
  have : CompactSpace (φ.range.comap j) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hD).isCompact
  obtain ⟨κ0, k1, -⟩ := exists_continuous_conj_mulAut_normal j φ j1 j2 j3 f1
  refine (core_holds₂ p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 hK h T e hh hR).2
    (exists_sol_of_determinant_pow ((allFreeProPSchreier_holds p Q r q1).2.2 _ hD) hK T (fun V w => ∃ O ≤ φ.range.comap j, IsOpen (O : Set Q) ∧ (O.map j).Normal ∧
      O.subgroupOf _ = V ∧ ActsOnTopPowerByCyclotomicPower p r j φ (fun _ => True) O w) (cf_of_open_subgroup j2 hD fun N => ?_) ((q4 h T e hh hR).1 _ ?_))
  · obtain ⟨O, w, U, o1, o2, o3, w1, w2⟩ := H N
    exact ⟨O, o1, o2, o3, fun o4 => ⟨w, (q3 _ O o4).1 ▸ w1, O, o4, o2, o3, rfl, U, w2⟩⟩
  rintro s κ hκ _ w ⟨O, o4, o2, o3, rfl, U, hU⟩
  obtain ⟨η, -, -, hη⟩ := topExteriorPowerCharacter_holds p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 O o2 o3
  refine ⟨η s, ?_, ?_⟩
  · rw [(q3 _ O o4).1, (q3 _ O o4).2 _ κ (κ0 s) _ fun x => j2 ((hκ x).trans (k1 s x).symm)]
    exact (hη s _ _ (k1 s)).2 rfl
  · have := pow_sub_one_eq_of_eq_on_openSubgroup h2 η ((powMonoidHom w).comp ((cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut _ Ω))) U
      (fun t ht => Units.ext (((hη t _ _ (k1 t)).1 (hU t ht trivial _ (k1 t))).symm.trans (Units.val_pow_eq_pow_val _ _).symm)) s
    rw [← Units.val_pow_eq_pow_val, this, Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val _ w]
    rfl
theorem padicSubfield_and_subPadic_topPowerCriterion : PadicSubfieldTopPowerCriterion ∧ SubPadicTopPowerCriterion := ⟨fl2_holds, subPadicTopPowerCriterion_holds⟩
end ProPGrothendieck.FreeGroupTowers
