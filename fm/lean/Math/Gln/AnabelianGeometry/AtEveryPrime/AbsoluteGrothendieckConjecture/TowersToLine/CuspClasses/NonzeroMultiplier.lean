import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Centraliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem cuspElement_ne_one_atEveryPrime (X : CtxAtEveryPrime p) (c : Fin X.n) : X.x c ≠ 1 := (CuspGroups₂.grp_cusp_max_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c).1

theorem cuspElement_pow_notMem_cyc_of_ne_atEveryPrime (h : InAtEveryPrime p) (A : ArithAtEveryPrime X) {c0 c1 : Fin X.n} (hc : c1 ≠ c0) {k : ℕ} (hk : 0 < k) :
    X.x c1 ^ k ∉ Cyc (X.x c0) := fun h1 => by
  have h2 : X.x c1 ∈ Cyc (1 * X.x c1 * 1⁻¹) := by simpa using self_cyc (X.x c1)
  exact hc ((h.cuspCondition₂ X A ⊤ isOpen_univ).1 c1 c0 1 1 _ ((CU.genusZeroGroupCentreless_of_in_atEveryPrime p h X c1 1 _ h2 (cuspElement_ne_one_atEveryPrime X c1)).1 k hk)
    (pow_mem h2 k) (by simpa using h1)).1

theorem cyc_conj_ne_of_notMem_atEveryPrime (h : InAtEveryPrime p) {c0 : Fin X.n} {f : X.F} (hf : f ∉ Cyc (X.x c0)) :
    Cyc (f * X.x c0 * f⁻¹) ≠ Cyc (X.x c0) := fun h1 => by
  have h2 : X.x c0 ∈ Cyc (1 * X.x c0 * 1⁻¹) := by simpa using self_cyc (X.x c0)
  have h3 := (CU.genusZeroGroupCentreless_of_in_atEveryPrime p h X c0 1 _ h2 (cuspElement_ne_one_atEveryPrime X c0)).2.2 f (by simpa [← h1] using self_cyc _)
  exact hf (by simpa using h3)

theorem conj_ne_one_of_ne_one_atEveryPrime {f d : X.F} (hd : d ≠ 1) : f * d * f⁻¹ ≠ 1 := fun h => hd (by
  have : d = f⁻¹ * (f * d * f⁻¹) * f := by group
  rw [this, h]
  group)

theorem lam_all_atEveryPrime (h : InAtEveryPrime p) (c0 : Fin X.n) (hn : 2 ≤ X.n)
    (hcore : ∀ T : PreAtEveryPrime A, T.Tower → ∀ (O : Place (Qb p) T.KK) (c : Fin X.n) (t d : X.F), d ≠ 1 → T.MapsPlaceTo₃ d O O →
      d ∈ Cyc (t * X.x c * t⁻¹) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) →
      ∃ V la, IsOpen ((V : Subgroup X.F) : Set X.F) ∧ T.Lam V la ∧ la ≠ 0)
    (T : PreAtEveryPrime A) (hT : T.Tower) (hb : T.Br) :
    IsOpen (T.D : Set X.F) ∧ ∀ (V : Subgroup X.F) (la : ℤ_[p]), IsOpen (V : Set X.F) → T.Lam V la → la ≠ 0 := by
  have hfin : ∀ T : PreAtEveryPrime A, (∃ V la, IsOpen ((V : Subgroup X.F) : Set X.F) ∧ T.Lam V la ∧ la ≠ 0) →
      IsOpen (T.D : Set X.F) ∧ ∀ (V : Subgroup X.F) (la : ℤ_[p]), IsOpen (V : Set X.F) → T.Lam V la → la ≠ 0 := by
    rintro T ⟨V, la, a1, a2, a3⟩
    exact ((h.lam X A T V a1).2.2 la a2).2 a3
  obtain ⟨O, d, hd, hm⟩ := hb
  obtain ⟨c, t, hct⟩ := T.cusp O
  have hI : d ∈ Cyc (t * X.x c * t⁻¹) := hct ⟨_, hm.1⟩ rfl fun z => by rw [hm.2, geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime hm.1]
  by_cases hne : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0)
  · exact hfin T (hcore T hT O c t d hd hm hI hne)
  rw [not_not.mp hne] at hI
  obtain ⟨c1, hc1⟩ : ∃ c1 : Fin X.n, c1 ≠ c0 := by
    haveI : Nontrivial (Fin X.n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne c0
  have hD : IsOpen (T.D : Set X.F) := by
    obtain ⟨T', φ, a1, -, a3, a4, -, a6, -⟩ := h.conj X A T (SemidirectProduct.inl (X.x c1))
    have hmem : ∀ g : X.F, X.x c1 * g * (X.x c1)⁻¹ ∈ T'.D ↔ g ∈ T.D := fun g => by
      refine Iff.trans ?_ (a3 (SemidirectProduct.inl g))
      rw [← map_inv, ← map_mul, ← map_mul]
      rfl
    let O' : Place (Qb p) T'.KK := ⟨O.1.comap φ.symm.toRingHom, fun s => by
      change φ.symm _ ∈ O.1
      have h1 : φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s := a1 s
      rw [← h1, φ.symm_apply_apply]
      exact O.2.1 s, fun h1 => O.2.2 (eq_top_iff.mpr fun z _ => by
        have h2 : φ z ∈ O.1.comap φ.symm.toRingHom := by rw [h1]; trivial
        change φ.symm (φ z) ∈ O.1 at h2
        rwa [φ.symm_apply_apply] at h2)⟩
    have hm' : T'.MapsPlaceTo₃ (X.x c1 * d * (X.x c1)⁻¹) O' O' := ⟨(hmem d).mpr hm.1, fun z => by
      obtain ⟨z, rfl⟩ := φ.surjective z
      rw [geometricAction_eq_act_inl_atEveryPrime T'.toPre0AtEveryPrime ((hmem d).mpr hm.1), a4 ⟨_, hm.1⟩ _ (by rw [← map_inv, ← map_mul, ← map_mul])]
      change φ.symm _ ∈ O.1 ↔ φ.symm _ ∈ O.1
      rw [φ.symm_apply_apply, φ.symm_apply_apply, hm.2, geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime hm.1]⟩
    have h1 := (hfin T' (hcore T' (a6 hT) O' c0 (X.x c1) _ (conj_ne_one_of_ne_one_atEveryPrime hd) hm' (conj_mem_cyc_conj_of_mem₄ _ hI)
      (cyc_conj_ne_of_notMem_atEveryPrime h (by simpa using cuspElement_pow_notMem_cyc_of_ne_atEveryPrime h A hc1 one_pos)))).1
    have h2 : (T.D : Set X.F) = (fun g => X.x c1 * g * (X.x c1)⁻¹) ⁻¹' T'.D := Set.ext fun g => (hmem g).symm
    rw [h2]
    exact h1.preimage (by fun_prop)
  obtain ⟨k, hk, hf⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hD (X.x c1)
  obtain ⟨O2, h2⟩ := exists_movesPlace_to_atEveryPrime T.toPre0AtEveryPrime (T.D.inv_mem hf) O
  have h3 := movesPlace_mul₂_atEveryPrime _ (movesPlace_mul₂_atEveryPrime _ h2 hm) (movesPlace_inv₂_atEveryPrime _ h2)
  rw [inv_inv, ← mul_assoc] at h3
  exact hfin T (hcore T hT O2 c0 _ _ (conj_ne_one_of_ne_one_atEveryPrime hd) h3 (conj_mem_cyc_conj_of_mem₄ _ hI) (cyc_conj_ne_of_notMem_atEveryPrime h (cuspElement_pow_notMem_cyc_of_ne_atEveryPrime h A hc1 hk)))

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
