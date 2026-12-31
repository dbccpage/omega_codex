import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField Matrix
section
variable {k L : Type} [Field k] [Field L] [Algebra k L] (P : Place k L)
theorem place_valuation_algebraMap_le_one (c : k) : P.1.valuation (algebraMap k L c) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 c)
theorem place_valuation_algebraMap_eq_one₃ {c : k} (hc : c ≠ 0) : P.1.valuation (algebraMap k L c) = 1 := by
  have h1 := place_valuation_algebraMap_le_one P c
  have h2 := place_valuation_algebraMap_le_one P c⁻¹
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < P.1.valuation (algebraMap k L c) := zero_lt_iff.2 (by simpa using hc)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)
def hasValueAtPlace₂ (f : L) (c : k) : Prop := P.1.valuation (f - algebraMap k L c) < 1
variable {P}
theorem valuation_le_one_of_hasValueAtPlace {f : L} {c : k} (h : hasValueAtPlace₂ P f c) : P.1.valuation f ≤ 1 := by
  have := P.1.valuation.map_add_le (le_of_lt h) (place_valuation_algebraMap_le_one P c)
  rwa [sub_add_cancel] at this
theorem valuation_eq_one_of_hasValueAtPlace {f : L} {c : k} (h : hasValueAtPlace₂ P f c) (hc : c ≠ 0) : P.1.valuation f = 1 := by
  have := P.1.valuation.map_add_eq_of_lt_right (x := f - algebraMap k L c) (y := algebraMap k L c) (by rw [place_valuation_algebraMap_eq_one₃ P hc]; exact h)
  rwa [sub_add_cancel, place_valuation_algebraMap_eq_one₃ P hc] at this
theorem hasValueAtPlace_zero_iff {f : L} : hasValueAtPlace₂ P f (0 : k) ↔ P.1.valuation f < 1 := by simp [hasValueAtPlace₂]
theorem value_eq_zero_iff_valuation_lt_one {f : L} {c : k} (h : hasValueAtPlace₂ P f c) : c = 0 ↔ P.1.valuation f < 1 :=
  ⟨fun e => hasValueAtPlace_zero_iff.1 (e ▸ h), fun e => by_contra fun hc => e.ne (valuation_eq_one_of_hasValueAtPlace h hc)⟩
theorem cg_c (c : k) : hasValueAtPlace₂ P (algebraMap k L c) c := by simp [hasValueAtPlace₂]
theorem hasValueAtPlace_add {f f' : L} {c c' : k} (h : hasValueAtPlace₂ P f c) (h' : hasValueAtPlace₂ P f' c') : hasValueAtPlace₂ P (f + f') (c + c') := by
  have := P.1.valuation.map_add_lt h h'
  unfold hasValueAtPlace₂
  convert this using 2
  rw [map_add]; ring
theorem hasValueAtPlace_mul {f f' : L} {c c' : k} (h : hasValueAtPlace₂ P f c) (h' : hasValueAtPlace₂ P f' c') : hasValueAtPlace₂ P (f * f') (c * c') := by
  have h1 : P.1.valuation ((f - algebraMap k L c) * f') < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_right' (valuation_le_one_of_hasValueAtPlace h')).trans_lt h
  have h2 : P.1.valuation ((f' - algebraMap k L c') * algebraMap k L c) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_right' (place_valuation_algebraMap_le_one P c)).trans_lt h'
  have := P.1.valuation.map_add_lt h1 h2
  unfold hasValueAtPlace₂
  convert this using 2
  rw [map_mul]; ring
theorem hasValueAtPlace_inv {f : L} {c : k} (h : hasValueAtPlace₂ P f c) (hc : c ≠ 0) : hasValueAtPlace₂ P f⁻¹ c⁻¹ := by
  have h1 := valuation_eq_one_of_hasValueAtPlace h hc
  have hf : f ≠ 0 := by rintro rfl; simp at h1
  have hc' : algebraMap k L c ≠ 0 := by simpa using hc
  have e : f⁻¹ - algebraMap k L c⁻¹ = -(f - algebraMap k L c) / (f * algebraMap k L c) := by
    rw [map_inv₀]; field_simp; ring
  unfold hasValueAtPlace₂
  rw [e, map_div₀, map_mul, h1, place_valuation_algebraMap_eq_one₃ P hc, Valuation.map_neg]
  simpa [hasValueAtPlace₂] using h
theorem hasValueAtPlace_sum {ι : Type} (s : Finset ι) {f : ι → L} {c : ι → k} (h : ∀ i, hasValueAtPlace₂ P (f i) (c i)) : hasValueAtPlace₂ P (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cg_c (P := P) 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact hasValueAtPlace_add (h a) ih
theorem cg_aeval {ι : Type} {f : ι → L} {c : ι → k} (h : ∀ i, hasValueAtPlace₂ P (f i) (c i)) (p : MvPolynomial ι k) : hasValueAtPlace₂ P (aeval f p) (eval c p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using cg_c (P := P) a
  | add p q hp hq => rw [map_add, map_add]; exact hasValueAtPlace_add hp hq
  | mul_X p i hp => simpa using hasValueAtPlace_mul hp (h i)
theorem valuation_lt_iff_eq_zero_or_div_notMem {f g : L} (hg : g ≠ 0) : P.1.valuation f < P.1.valuation g ↔ f = 0 ∨ g / f ∉ P.1 := by
  by_cases hf : f = 0
  · simpa [hf, zero_lt_iff] using hg
  have h0 : 0 < P.1.valuation f := zero_lt_iff.2 (by simpa using hf)
  rw [← P.1.valuation_le_one_iff, map_div₀, div_le_one₀ h0]
  simp [hf]
end
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (T : BranchedGaloisCover k Q)
theorem exists_level_finite_poles {s : Set T.KK} (hs : s.Finite) : ∃ M : IntermediateField k T.KK, s ⊆ M ∧
    ∀ f ∈ M, ((fun P : Place k T.KK => (P.1 : Set T.KK) ∩ M) '' {P | f ∉ P.1}).Finite := by
  let V : Subgroup Q :=
    { carrier := {d | ∀ z ∈ s, T.af d z = z}
      mul_mem' := fun ha hb z hz => by rw [map_mul, RingAut.mul_apply, hb z hz, ha z hz]
      one_mem' := fun z _ => by rw [map_one]; rfl
      inv_mem' := fun {d} hd z hz => by
        rw [map_inv]
        exact (T.af d).injective (by rw [hd z hz]; exact (T.af d).apply_symm_apply z) }
  have hV : IsOpen (V : Set Q) := by
    have : (V : Set Q) = ⋂ z ∈ s, {d | T.af d z = z} := by ext d; simp [V]
    rw [this]
    exact hs.isOpen_biInter fun z _ => T.lin.2 z
  obtain ⟨n, _, _, _, -⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 V hV).1
  refine ⟨fx k T.af V, fun z hz => (tower_mem_fixedField_iff T V z).2 fun d hd => hd z hz, fun f hf => ?_⟩
  refine (((FunctionFieldAdelesRiemannRoch.primitivePartOrderPPoint_holds (k := k) (F := fx k T.af V)).2.1 ⟨f, hf⟩).1.image fun O => Subtype.val '' (O.1 : Set (fx k T.af V))).subset ?_
  rintro _ ⟨P, hP, rfl⟩
  let O : Place k (fx k T.af V) := ⟨P.1.comap (algebraMap _ T.KK), fun c => P.2.1 c, fun e => hP (by
    have : (⟨f, hf⟩ : fx k T.af V) ∈ P.1.comap (algebraMap _ T.KK) := e ▸ ValuationSubring.mem_top _
    exact this)⟩
  refine ⟨O, fun e => hP ((FunctionFieldAdelesRiemannRoch.mem_iff_ord O ⟨f, hf⟩).2 (ge_of_eq e)), ?_⟩
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨hw, w.2⟩, fun hz => ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩
def placesConstantsAndValues : Prop := (∀ f : T.KK, (∀ O : Place k T.KK, f ∈ O.1) → ∃ c, algebraMap k T.KK c = f) ∧ ∀ O : Place k T.KK, ∀ f ∈ O.1, ∃ c : k, hasValueAtPlace₂ O f c
theorem placesConstantsAndValues_of_allTower [TotallyDisconnectedSpace Q] (H : allTowerSecondProperty) : placesConstantsAndValues T := by
  obtain ⟨n, hn⟩ := T.curveCondition
  have := H k Q T.KK T.af ⊤ n T.lin hn
  exact ⟨this.2.2.1, this.2.2.2.1⟩
variable {T}
theorem exists_place_regular_of_finite (H : placesConstantsAndValues T) {u : T.KK} (hu : ∀ c, algebraMap k T.KK c ≠ u) {s : Set T.KK} (hs : s.Finite) : ∃ P : Place k T.KK, s ⊆ P.1 := by
  obtain ⟨M, hM, hf⟩ := exists_level_finite_poles T (hs.insert u)
  have h1 : ∀ c : k, ∃ P : Place k T.KK, (u - algebraMap k T.KK c)⁻¹ ∉ P.1 := fun c => by
    by_contra! h
    obtain ⟨d, hd⟩ := H.1 _ h
    exact hu (d⁻¹ + c) (by rw [map_add, map_inv₀, hd]; simp)
  choose P hP using h1
  have h2 : ∀ (O : Place k T.KK) c, (u - algebraMap k T.KK c)⁻¹ ∉ O.1 → hasValueAtPlace₂ O u c := fun O c h => by
    have := (valuation_lt_iff_eq_zero_or_div_notMem (P := O) (f := u - algebraMap k T.KK c) one_ne_zero).2 (Or.inr (by simpa using h))
    simpa [hasValueAtPlace₂] using this
  have hi : Function.Injective fun c => ((P c).1 : Set T.KK) ∩ M := fun c c' e => by
    have hm : (u - algebraMap k T.KK c')⁻¹ ∈ M := M.inv_mem (M.sub_mem (hM (Set.mem_insert _ _)) (M.algebraMap_mem _))
    have h3 := h2 (P c) c' fun h => hP c' ((Set.ext_iff.1 e _).1 ⟨h, hm⟩).1
    have h4 := hasValueAtPlace_add (h2 _ _ (hP c)) (hasValueAtPlace_mul (cg_c (-1)) h3)
    have h5 := (value_eq_zero_iff_valuation_lt_one h4).2 (by simp)
    linear_combination h5
  have h6 := hs.biUnion fun f h => hf f (hM (Set.mem_insert_of_mem _ h))
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := (Set.infinite_range_of_injective hi).exists_notMem_finite h6
  refine ⟨P c, fun f h => by_contra fun h' => hc ?_⟩
  exact Set.mem_biUnion h ⟨P c, h', rfl⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
