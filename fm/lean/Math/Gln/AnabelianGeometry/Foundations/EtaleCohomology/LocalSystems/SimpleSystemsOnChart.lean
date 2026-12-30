import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TwistClasses.Representatives
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.VariableExtension
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.StableSubspace
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.SimpleSystemsOnChart
open HE DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner LocalSystemEquidistribution
section
variable {E W ι : Type} [Field E] [Monoid W] [Fintype ι] {d : ι → ℕ} (π : (j : ι) → W →* Matrix (Fin (d j)) (Fin (d j)) E)
theorem full (hd : ∀ j, 1 ≤ d j) (hs : ∀ j, Submodule.span E (Set.range (π j)) = ⊤) (hn : ∀ i j, (∀ w, (π i w).trace = (π j w).trace) → i = j)
    (V : Submodule E ((j : ι) → Matrix (Fin (d j)) (Fin (d j)) E)) (h : ∀ w, (fun j => π j w) ∈ V) (i : ι) (Y) : Pi.single i Y ∈ V := by
  let P := fun j => MonoidAlgebra.lift E _ W (π j)
  have hP : ∀ j w, P j (MonoidAlgebra.of E W w) = π j w := fun j w => by simp [P]
  have hsu : ∀ j, Function.Surjective (P j) := fun j y => by
    have : y ∈ LinearMap.range (P j).toLinearMap := by
      refine (Submodule.span_le.2 ?_ : Submodule.span E (Set.range (π j)) ≤ _) (by rw [hs]; trivial)
      rintro _ ⟨w, rfl⟩; exact ⟨_, hP j w⟩
    exact this
  have h1 : ∀ x, (fun j => P j x) ∈ V := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of w => simpa only [hP] using h w
    | add a b ha hb => simp only [map_add]; exact V.add_mem ha hb
    | smul r a ha => simp only [map_smul]; exact V.smul_mem r ha
  have h3 : ∀ s : Finset ι, ∃ x, P i x = Y ∧ ∀ j ∈ s, j ≠ i → P j x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hsu i Y
    | insert a s _ ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      by_cases ha : a = i
      · exact ⟨x, hx, fun j hj hn => (Finset.mem_insert.1 hj).elim (fun e => (hn (e.trans ha)).elim) fun e => hx' j e hn⟩
      · obtain ⟨w, hw⟩ := not_forall.1 (mt (hn a i) ha)
        obtain ⟨y, hy, hy'⟩ := MonoidCharacterIndependence.sep (P i) (P a) (hsu i) (hsu a) (hd i) (hd a) ⟨MonoidAlgebra.of E W w, by rwa [hP, hP]⟩
        refine ⟨x * y, by simp [hx, hy'], fun j hj hn => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [hy]
        · simp [hx' j hj hn]
  obtain ⟨x, hx, hx'⟩ := h3 Finset.univ
  convert h1 x using 1
  funext j
  by_cases e : j = i
  · subst e; simp [hx]
  · rw [Pi.single_eq_of_ne e, hx' j (Finset.mem_univ _) e]
end
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
def sy {A : Type} [CommRing A] [IsDomain A] {c : ℕ} (i : FractionFieldGaloisGroup A ≃ₜ* ConstantExtensionFixingSubgroup C c) (R : Sys C l S) (hd : R.c ∣ c) : LadicGaloisSystem l A :=
  ⟨R.d, R.ρ.comp ((Subgroup.inclusion (gc_le hd)).comp i.toMulEquiv.toMonoidHom),
    fun x y => (R.cont x y).comp ((continuous_inclusion (gc_le hd)).comp i.continuous), R.fin.imp fun _ k => ⟨k.1, fun _ => k.2 _⟩⟩
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem av (hA : HAv) (hl : l ≠ C.p) : PointsAndPlaces l ka C S := by
  have := isAlgebraic_rat_Qb
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq ((C.p ^ C.f : ℕ) : PadicAlgCl l) two_pos
  exact hA l ka K C S (IsAlgClosed.lift (R := ℚ) (M := PadicAlgCl l) (S := HR.Qb)).toRingHom sq h hl hsq
theorem per (R : Sys C l S) {n b : ℕ} (hn : 1 ≤ n) (h1 : R.c ∣ n) (h2 : R.c ∣ b) {z} (hz : z ∈ RationalChartPoints C S n) : R.ev n (th C b z) = R.ev n z := by
  obtain ⟨F, hF⟩ := exF h
  have hσ : HasDegreeOnConstants C (F ^ b) b := by simpa using hF.pow b
  obtain ⟨s, g, hs, hg⟩ := ex_g h R.hc hn h1 hz
  let σ : ConstantExtensionFixingSubgroup C R.c := ⟨_, (mem_constantExtensionGroup_iff_dvd h R.hc hσ).2 h2⟩
  rw [ev_eq h R hz hs g hg, ev_eq h R (frobeniusTwist_mem_rationalChartPoints_of_degree hσ hz) (liesOver_act_of_hasDegreeOnConstants hσ hs) (σ * g * σ⁻¹) (fr_conj _ _ _ hg), show (σ * g * σ⁻¹)⁻¹ = σ * g⁻¹ * σ⁻¹ by group,
    map_mul, map_mul, map_inv R.ρ σ, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
theorem dic (hp : Pts) (hD : CurveAsChartDictionary) (hl : l ≠ C.p) {c : ℕ} (hc : 1 ≤ c) {S₁ : ValuationSubringSet K} (h1 : S₁.Finite) :
    ∃ (k kb A : Type) (_ : Field k) (_ : Field kb) (_ : Algebra k kb) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (i : FractionFieldGaloisGroup A ≃ₜ* ConstantExtensionFixingSubgroup C c) (S' : ValuationSubringSet K) (a : A)
      (φ : (A →ₐ[k] kb) → ClosureCoordinateTuple C), Base k kb l ∧ Nat.card k = C.p ^ (C.f * c) ∧ Algebra.trdeg k A = 1 ∧ (∀ g, Geo g ↔ (i g).1 ∈ N C) ∧ (∃ g : FractionFieldGaloisGroup A, Deg k g 1) ∧
      S ∪ S₁ ⊆ S' ∧ S'.Finite ∧ Nice k A a ∧ (∀ n, 1 ≤ n → Set.BijOn φ (RationalPointsOfBasicOpen k kb a n) (RationalChartPoints C S' (c * n))) ∧
      ∀ (R : Sys C l S) (hd : R.c ∣ c), (sy i R hd).Unr kb k a ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen k kb a n, (sy i R hd).ev n z = R.ev (c * n) (φ z) := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := h.2.2.1
  have : NeZero c := ⟨by omega⟩
  let k := FiniteField.Extension ka C.p c
  let kb := AlgebraicClosure k
  have : IsAlgClosure ka kb := ⟨inferInstance, Algebra.IsAlgebraic.trans ka k kb⟩
  have hb : Base k kb l := CliffordBaseChange.base (VariableExtension.base h hl)
  obtain ⟨A, _, _, _, t, i, -, a1, a2, a3, a4⟩ := hD ka kb k K C S IsAlgClosed.lift c h hc (FiniteField.finrank_extension ka C.p c)
  obtain ⟨S', a, b1, b2, -, n1, n2, n3⟩ := a4 S₁ 1 h1 one_ne_zero
  have hS : S ⊆ S' := Set.subset_union_left.trans b1
  obtain ⟨F, hF⟩ := exF h
  refine ⟨k, kb, A, _, _, _, _, inferInstance, _, i, S', a, _, hb, by rw [FiniteField.natCard_extension, h.2.1, pow_mul], a1, fun g => (a2 g).trans mem_N.symm, a3, b1, b2, n1, n2, fun R hd => ?_⟩
  have hU : (sy i R hd).Unr kb k a := fun z hz g hg => by
    obtain ⟨b, s, s1, s2⟩ := (n3 z g hz).1.1 hg
    have := n1.2.1
    obtain ⟨n, hn, r⟩ := FrobeniusElementExistence₄.ex_rat hb z
    exact R.unr s s1.1 (off h (frobeniusTwist_mem_rationalChartPoints_of_degree (by simpa using hF.pow (c * b)) (mem_XQ_of_subset hS ((n2 n hn).1 ⟨hz, r⟩))) s1) _ s2
  refine ⟨hU, fun n hn z hz => ?_⟩
  obtain ⟨g, hg⟩ := FrobeniusElementExistence₄.exists_Frb_of_mem_PQ hp hb n1 hz
  obtain ⟨b, s, s1, s2, -⟩ := ((n3 z g hz.1).2 n hn).1 hg
  have hx := mem_XQ_of_subset hS ((n2 n hn).1 hz)
  rw [← per h R (Nat.mul_pos hc hn) (hd.mul_right n) (hd.mul_right b) hx, FrobeniusElementExistence₄.ev_eq hp hb n1 hU hz.1 hg,
    ev_eq h R (frobeniusTwist_mem_rationalChartPoints_of_degree (by simpa using hF.pow (c * b)) hx) s1 ⟨i g, gc_le hd (i g).2⟩ s2, map_inv, map_inv]; rfl
theorem lift {A : Type} [CommRing A] [IsDomain A] {c : ℕ} (hc : 1 ≤ c) {i : FractionFieldGaloisGroup A ≃ₜ* ConstantExtensionFixingSubgroup C c} (hi : ∀ g, Geo g ↔ (i g).1 ∈ N C) (w : N C) :
    ∃ g, Geo g ∧ ∀ (R : Sys C l S) (hd : R.c ∣ c), (sy i R hd).ρ g = pi h R w := by
  obtain ⟨g, e⟩ := i.surjective ⟨w, N_le h hc w.2⟩
  refine ⟨g, (hi g).2 (e ▸ w.2), fun R hd => ?_⟩
  show R.ρ (Subgroup.inclusion (gc_le hd) (i g)) = _
  rw [e]; rfl
theorem auxiliaryFullCondition {ι : Type} [Fintype ι] (R : ι → Sys C l S) (h1 : ∀ i, (R i).Simple) (h2 : ∀ i j, (R i).GeoEq (R j) → i = j)
    (V : Submodule (PadicAlgCl l) ((j : ι) → Matrix (Fin (R j).d) (Fin (R j).d) (PadicAlgCl l))) (H : ∀ w, (fun j => (pi h (R j) w).val) ∈ V) (i : ι) (Y) : Pi.single i Y ∈ V :=
  full (fun j => (Units.coeHom _).comp (pi h (R j))) (fun j => (h1 j).1) (fun j => ((simple_iff h _).1 (h1 j)).2) (fun a b e => h2 a b ((geoEq_iff_character_eq h _ _).2 (funext e))) V H i Y
end PadicSections.G.FunctionFieldLanglands.SimpleSystemsOnChart
