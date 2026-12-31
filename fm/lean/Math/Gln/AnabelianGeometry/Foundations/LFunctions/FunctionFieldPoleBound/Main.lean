import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionFieldPoleBound.LocalTerm
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionFieldPoleBound.Poles
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.FinitelyManyRamifiedPlaces
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues MultisetOfRthRoots LocalFactorRoots AugmentationRepresentation LFunctionPoleBound
theorem functionFieldPoleBound_of_traceFormula : ProductFormulaTraceTheory.LFunctionRationality → ProductFormulaTraceTheory.E1 → ProductFormulaTraceTheory.E2 → ProductFormulaTraceTheory.FieldOfCoverExists → InducedMatrixStatement → K0 → LFunctionRootPoleBounds → TameEulerCharacteristicDegree → BB := by
  intro hT h1 _ hD _ k0 wg ec ka K _ _ _ _ l _ sq r hK hl hq p S N hp p0
  obtain ⟨hB, f, hr⟩ := bs hK hl hp p0
  by_cases hS : S.Nonempty
  swap
  · exact ⟨0, fun _ _ _ h => (hS h.1).elim⟩
  obtain ⟨Z, hZ, hz⟩ := FinitelyManyRamifiedPlaces.ram (FinitelyManyRamifiedPlaces.pk hK) N.toSubgroup N.isOpen (IntegralDerivations.lk hD hB _ N.isOpen).1
  obtain ⟨T, t1, t2⟩ : ∃ T : Finset (P ka K), S ⊆ T ∧ InertiaOff₂ (B2.sS T) ⊆ N.toSubgroup := by
    refine ⟨S ∪ (hZ.preimage (f := fun V : P ka K => V.1) Subtype.val_injective.injOn).toFinset, Finset.subset_union_left, fun g ⟨s, a, b⟩ => hz ⟨s, ⟨a.1, fun k => a.2 ?_⟩, b⟩⟩
    obtain ⟨x, hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) a.1
    rw [← hx] at k ⊢
    exact mS.2 (by simp [k])
  have fZ : (B2.sS T).Finite := T.finite_toSet.image _
  have nZ : ∃ V ∈ B2.sS T, V ≠ ⊤ := hS.elim fun x hx => ⟨_, mS.2 (t1 hx), x.2.2⟩
  have := LocalFrobenius.fi (H := N.toSubgroup) N.isOpen
  obtain ⟨e, he⟩ := ec l p ka K hB N.toSubgroup _ N.isOpen fZ nZ
  obtain ⟨d, W, w1, w2⟩ := aug l N.toSubgroup N.isOpen
  obtain ⟨c, hc⟩ := poles wg hB hr hl hq T
  refine ⟨(r * e).toNat + r * c + r * d * c, fun σ A io h hw B B' L dj => ?_⟩
  have h' : IsPureOffSet σ T A io := ⟨hS.mono t1, fun V k => h.2 V fun c => k (t1 c)⟩
  obtain ⟨π, hπ⟩ := (k0 ka K l sq r hK hl hq σ).2.1 d W
  have h2 := pmul h' (isPure_of_finite_image hB h'.1 t2 w1) hπ
  obtain ⟨Z1, P1, a1, a2, a3⟩ := hc _ _ _ _ h'
  obtain ⟨Z2, P2, b1, b2, b3⟩ := hc _ _ _ _ h2
  have R1 := rc_top_of_unr_outside fun V k => (h'.2 V k).1.1
  obtain ⟨E, E', c1, c2, c3⟩ := core hT hB hr fZ nZ R1 fun x k => (iv_and_eq_charpoly_roots_of_rt hB (h'.2 x (mt mS.2 k)).1).2
  obtain ⟨G, G', g1, g2, g3⟩ := core hT hB hr fZ nZ (rc_top_of_unr_outside fun V k => (h2.2 V k).1.1) fun x k => (iv_and_eq_charpoly_roots_of_rt hB (h2.2 x (mt mS.2 k)).1).2
  have u := he r _ (rt f E + rt f G) (rt f E' + rt f G') ⟨⟨R1.1.1, fun g _ g' _ => R1.1.2 g trivial g' trivial⟩, σ.cont.continuousOn, σ.fin.imp fun _ e => ⟨e.1, fun g _ => e.2 g⟩,
    fun g _ => R1.2.2.2 g trivial⟩ (fun g hg ⟨⟨s, s1, _, s2⟩, k⟩ => by
      by_cases m : below s ∈ B2.sS S
      · exact congrArg Units.val (hw g ⟨⟨s, s1, m, s2⟩, k⟩ hg)
      · exact (rc_top_of_unr_outside fun V k => (h.2 V k).1.1).2.2.2 g trivial ⟨s, ⟨s1, m⟩, s2⟩)
    ⟨fun b hb => by
      rw [add_add_add_comm, Multiset.mem_add] at hb
      exact hb.elim (c2.1 b) (g2.1 b), fun n hn => by
      rw [LocalTerm₂.main h1 hB N.isOpen hn t2 (fun g a k => by beta_reduce; rw [map_mul, Units.val_mul, show (σ.ρ a).val = 1 from R1.2.2.2 a trivial k, mul_one])
        (fun g a => by beta_reduce; rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]), psm_add_eq, psm_add_eq, add_sub_add_comm, ← c2.2 n hn, ← g2.2 n hn]
      have F : {o : PlaceOrbitQuotient (⊤ : Subgroup (GK K)) | IsPlaceOff (B2.sS T) o.out ∧ dg p ⊤ o.out ∣ n}.Finite :=
        (KroneckerEigenvalues.fin (H := ⊤) hB isOpen_univ (B2.sS T) (n + 1)).subset fun o k => ⟨k.1, Nat.lt_succ_of_le (Nat.le_of_dvd hn k.2)⟩
      refine Eq.trans (finsum_congr fun o => finsum_congr fun _ => ?_) (finsum_mem_add_distrib F)
      have : ∀ g, (π.ρ g).val.trace = (σ.ρ g).val.trace * (W.ρ g).val.trace := fun g => by
        rw [hπ]
        exact (finProdFinEquiv.symm.sum_comp fun a => Matrix.kroneckerMap (· * ·) (σ.ρ _).val (W.ρ _).val a a).trans (Matrix.trace_kronecker _ _)
      simp only [this, w2]
      split_ifs <;> ring⟩
  have f1 := r1 hB hr
  have v1 := congrArg Multiset.card (eq c3.1 c1 a1.1 a2 fun n hn => (c3.2 n hn).symm.trans (a1.2 n hn))
  have v2 := congrArg Multiset.card (eq g3.1 g1 b1.1 b2 fun n hn => (g3.2 n hn).symm.trans (b1.2 n hn))
  obtain ⟨D, d1, d2⟩ := ext (A := A) hB hr t1 fun V k => zero_not_mem_of_norm_eq_pos one_pos (h.2 V k).2
  have v3 := Multiset.card_le_card (le (Z' := P1 + D) L.1 dj a1.1 (by simp [a2, d1]) fun n hn => by
    rw [← L.2 n hn, d2 n hn, a1.2 n hn, psm_add_eq]; ring)
  simp only [Multiset.card_add, card_rootMultiset f1] at u v1 v2
  have v4 : (Z1.card : ℤ) + Z2.card - P1.card - P2.card ≤ (r * e).toNat := by
    have : (f : ℤ) * (Z1.card + Z2.card - P1.card - P2.card) = r * e := by
      zify at v1 v2
      push_cast at u
      linear_combination u + f * v1 + f * v2
    have a := Int.self_le_toNat (r * e)
    have b := Int.natCast_nonneg (r * e).toNat
    by_contra k
    nlinarith
  omega
end PadicSections.G.PurityGeneralLinear
