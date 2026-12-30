import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.RankBound
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F) (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (hSm : Equivalence M.SameChartValues) (old : Fin M.n → Prop)

theorem eq_zero_of_sum_component_of_sum_badPlace_class (p : ℕ)
    (hst : ∀ s : M.SpecialFibrePlace → ZMod p, M.IsFlow₂ s → (∀ w : M.SpecialFibrePlace, old w.1 → s w = 0) → s = 0)
    (s : {e : {x // x ∈ hfin.toFinset} // ¬ old e.1.1} → ZMod p)
    (h1 : ∀ v : Fin M.n, ∑ e with e.1.1.1 = v, s e = 0)
    (h2 : ∀ v' : Quotient (BadPlaceSetoid M hfin hSm), ∑ e with Quotient.mk (BadPlaceSetoid M hfin hSm) e.1 = v', s e = 0) :
    s = 0 := by
  set E := {x // x ∈ hfin.toFinset}
  let s' : M.SpecialFibrePlace → ZMod p := fun w => if h : w ∈ hfin.toFinset ∧ ¬ old w.1 then s ⟨⟨w, h.1⟩, h.2⟩ else 0
  have hs'0 : ∀ w, M.Gd w → s' w = 0 := by
    intro w hw
    simp only [s']
    rw [dif_neg]
    rintro ⟨h, -⟩
    exact (mem_badPlaces_toFinset_iff M hfin w).1 h hw
  have hsum : ∀ P : E → Prop, ∑ e with P e, s' e.1 = ∑ e with P e.1, s e := by
    intro P
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun e : E => ¬ old e.1.1)]
    have h0 : ∑ e : {e : E // ¬ ¬ old e.1.1}, (if P e.1 then s' e.1.1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      simp only [s']
      rw [dif_neg (fun h => e.2 h.2), ite_self]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro e _
    simp only [s']
    rw [dif_pos ⟨e.1.2, e.2⟩]
  have hfl : M.IsFlow₂ s' := by
    refine (flow_iff_sum_badPlaces_eq_zero M hfin hSm s' hs'0).2 ⟨fun v => ?_, fun v' => ?_⟩
    · have e1 := hsum (fun e => e.1.1 = v)
      first
        | (rw [e1]; exact h1 v)
        | (have e3 := e1.trans (by convert h1 v); convert e3 using 3)
    · have e1 := hsum (fun e => Quotient.mk (BadPlaceSetoid M hfin hSm) e = v')
      first
        | (rw [e1]; exact h2 v')
        | (have e3 := e1.trans (by convert h2 v'); convert e3 using 3)
  have hz := hst s' hfl (fun w hw => by
    simp only [s']
    rw [dif_neg (fun h => h.2 hw)])
  funext e
  have := congrFun hz e.1.1
  simp only [s', Pi.zero_apply] at this
  rw [dif_pos ⟨e.1.2, e.2⟩] at this
  exact this

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F) (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (hSm : Equivalence M.SameChartValues) (old : Fin M.n → Prop)

theorem exists_eq_add_component_badPlace_class (p : ℕ) [Fact p.Prime]
    (hst : ∀ s : M.SpecialFibrePlace → ZMod p, M.IsFlow₂ s → (∀ w : M.SpecialFibrePlace, old w.1 → s w = 0) → s = 0)
    (A : Type) [AddCommGroup A] (t : {e : {x // x ∈ hfin.toFinset} // ¬ old e.1.1} → A) :
    ∃ (c : Fin M.n → A) (c' : Quotient (BadPlaceSetoid M hfin hSm) → A),
      ∀ e, t e = c e.1.1.1 + c' (Quotient.mk (BadPlaceSetoid M hfin hSm) e.1) := by
  have key := (bipartiteGraphFlows_holds p {e : {x // x ∈ hfin.toFinset} // ¬ old e.1.1} (Fin M.n)
    (Quotient (BadPlaceSetoid M hfin hSm)) (fun e => e.1.1.1)
    (fun e => Quotient.mk (BadPlaceSetoid M hfin hSm) e.1)).2
    (fun s h1 h2 => eq_zero_of_sum_component_of_sum_badPlace_class M hfin hSm old p hst s (by convert h1) (by convert h2)) A t
  obtain ⟨⟨c, c', hcc⟩, -⟩ := key
  exact ⟨c, c', fun e => congrFun hcc e⟩

theorem exists_eq_mul_component_badPlace_class (p : ℕ) [Fact p.Prime]
    (hst : ∀ s : M.SpecialFibrePlace → ZMod p, M.IsFlow₂ s → (∀ w : M.SpecialFibrePlace, old w.1 → s w = 0) → s = 0)
    (φ : {e : {x // x ∈ hfin.toFinset} // ¬ old e.1.1} → κˣ) :
    ∃ (c : Fin M.n → κˣ) (c' : Quotient (BadPlaceSetoid M hfin hSm) → κˣ),
      ∀ e, φ e = c e.1.1.1 * c' (Quotient.mk (BadPlaceSetoid M hfin hSm) e.1) := by
  obtain ⟨c, c', h⟩ := exists_eq_add_component_badPlace_class M hfin hSm old p hst (Additive κˣ) (fun e => Additive.ofMul (φ e))
  refine ⟨fun i => Additive.toMul (c i), fun P => Additive.toMul (c' P), fun e => ?_⟩
  have := congrArg Additive.toMul (h e)
  rw [toMul_add] at this
  exact this

end

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]

theorem exists_val_ne_zero_of_order_eq_zero (hF : IsFunField k L) {f : L} {E : HDiv k L} (hE : IsDivOf k L f E) (W : HPlace k L)
    (hW : E W = 0) : ∃ c, c ≠ 0 ∧ Val W f c := by
  obtain ⟨π, hπ⟩ := ZeroSetFiniteness.unif_ex hF W
  have h1 : W.1.valuation f = 1 := by rw [hE W π hπ, hW, zpow_zero]
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex hF W ((W.1.valuation_le_one_iff _).1 h1.le)
  refine ⟨c, ?_, hc⟩
  rintro rfl
  rw [val_iff_valuation_sub_lt_one, map_zero, sub_zero, h1] at hc
  exact lt_irrefl _ hc

omit [IsAlgClosed k] in
theorem isDivOf_of_smul {f : L} {E : HDiv k L} {a : k} (ha : a ≠ 0) (hE : IsDivOf k L (a • f) E) :
    IsDivOf k L f E := by
  intro V t ht
  rw [← hE V t ht, Algebra.smul_def, map_mul, valuation_algebraMap_const_eq_one₉ V ha, one_mul]

omit [IsAlgClosed k] in
theorem ne_zero_of_val_mul_ne_zero {f u : L} {W : HPlace k L} {c : k} (hc : c ≠ 0) (h : Val W (f * u) c) : f ≠ 0 := by
  rintro rfl
  rw [zero_mul] at h
  exact hc (val_unique_value (val_zero_zero W) h).symm

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F) (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (hSm : Equivalence M.SameChartValues) (old : Fin M.n → Prop)

set_option synthInstance.maxSize 512 in
theorem exists_tuple_Val_add (hst : ∀ s : M.SpecialFibrePlace → ZMod l, M.IsFlow₂ s → (∀ w : M.SpecialFibrePlace, old w.1 → s w = 0) → s = 0)
    (Db : ∀ i, HDiv κ (M.Fb i)) (hDb0 : ∀ i W, ¬ M.Gd ⟨i, W⟩ → Db i W = 0)
    (X : ∀ i, Set (HPlace κ (M.Fb i))) (hXf : ∀ i, (X i).Finite) (hXb : ∀ i W, ¬ M.Gd ⟨i, W⟩ → W ∈ X i)
    (hXn : ∀ i, (X i).Nonempty) (gn : Fin M.n → ℕ) (hgn : ∀ i, IsGenus κ (M.Fb i) (gn i))
    (hold : ∀ i, old i → 2 * (gn i : ℤ) - 1 ≤ (Db i).deg - (hXf i).toFinset.card)
    (hnew : ∀ i, ¬ old i → IsGenus κ (M.Fb i) 0 ∧ (Db i).deg = 0) :
    (∃ g ∈ GluedRiemannRochSpace M Db, (∀ i, g i ≠ 0) ∧
      ∀ i W, (¬ old i ∨ W ∈ X i) → ∀ E, IsDivOf κ (M.Fb i) (g i) E → E W + Db i W = 0) ∧
    ∀ y : {x // x ∈ hfin.toFinset} → κ, ∃ (h : ∀ i, LSp (Db i)) (z : Quotient (BadPlaceSetoid M hfin hSm) → κ),
      ∀ e : {x // x ∈ hfin.toFinset}, Val e.1.2 (h e.1.1).1 (y e + z (Quotient.mk _ e)) := by
  have hk : IsAlgClosed κ := b.ok.1.2.1
  set st := BadPlaceSetoid M hfin hSm
  have hbadE : ∀ e : {x // x ∈ hfin.toFinset}, ¬ M.Gd e.1 := fun e => (mem_badPlaces_toFinset_iff M hfin e.1).1 e.2
  have hφ : ∀ i, ∃ φ : M.Fb i, ¬ old i → φ ∈ LSp (Db i) ∧ φ ≠ 0 ∧
      ∀ E, IsDivOf κ (M.Fb i) φ E → E + Db i = 0 := by
    intro i
    by_cases hi : old i
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨φ, h1, h2, -, h4⟩ := exists_generator_LSp_of_genus_zero (M.rd i).1 (hnew i hi).1 (Db i) (hnew i hi).2
      exact ⟨φ, fun _ => ⟨h1, h2, h4⟩⟩
  choose φ hφ using hφ
  have hφv : ∀ e : {e : {x // x ∈ hfin.toFinset} // ¬ old e.1.1}, ∃ c : κ, c ≠ 0 ∧ Val e.1.1.2 (φ e.1.1.1) c := by
    intro e
    obtain ⟨-, h2, h4⟩ := hφ _ e.2
    obtain ⟨-, -, hdiv, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb e.1.1.1) (M.rd _).1
    obtain ⟨E, hE⟩ := hdiv _ h2
    have h5 := congrArg (fun D => D e.1.1.2) (h4 E hE)
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h5
    rw [hDb0 _ _ (hbadE e.1), add_zero] at h5
    exact exists_val_ne_zero_of_order_eq_zero (M.rd _).1 hE _ h5
  choose φc hφc0 hφc using hφv
  obtain ⟨c, c', hcc⟩ := exists_eq_mul_component_badPlace_class M hfin hSm old l hst (fun e => Units.mk0 (φc e) (hφc0 e))
  have hcc' : ∀ e, φc e = (c e.1.1.1 : κ) * (c' (Quotient.mk st e.1) : κ) := fun e => by
    have := congrArg Units.val (hcc e)
    simpa using this
  have hπ : ∀ i (W : HPlace κ (M.Fb i)), ∃ π, IsUnif W π := fun i W => ZeroSetFiniteness.unif_ex (M.rd i).1 W
  choose π hπ using hπ
  constructor
  · have hf : ∀ i, old i → ∃ f ∈ LSp (Db i), ∀ W ∈ (hXf i).toFinset, Val W (f * π i W ^ Db i W)
        (if h : (⟨i, W⟩ : M.SpecialFibrePlace) ∈ hfin.toFinset then ((c' (Quotient.mk st ⟨⟨i, W⟩, h⟩) : κˣ) : κ) else 1) := by
      intro i hi
      exact exists_mem_LSp_prescribed_leading_values (M.rd i).1 (gn i) (hgn i) (Db i) _ (hold i hi) (fun W => π i W ^ Db i W)
        (fun W _ => ⟨π i W, hπ i W, map_zpow₀ _ _ _⟩) _
    choose f hfL hfv using hf
    have htne : ∀ i (W : HPlace κ (M.Fb i)), (if h : (⟨i, W⟩ : M.SpecialFibrePlace) ∈ hfin.toFinset then
        ((c' (Quotient.mk st ⟨⟨i, W⟩, h⟩) : κˣ) : κ) else 1) ≠ 0 := by
      intro i W
      split_ifs
      · exact Units.ne_zero _
      · exact one_ne_zero
    let g : ∀ i, M.Fb i := fun i => if hi : old i then f i hi else ((c i)⁻¹ : κˣ) • φ i
    have hgv : ∀ e : {x // x ∈ hfin.toFinset}, Val e.1.2 (g e.1.1) (c' (Quotient.mk st e) : κ) := by
      intro e
      by_cases hi : old e.1.1
      · have h1 := hfv _ hi e.1.2 ((hXf _).mem_toFinset.2 (hXb _ _ (hbadE e)))
        rw [dif_pos e.2, hDb0 _ _ (hbadE e), zpow_zero, mul_one] at h1
        simp only [g, dif_pos hi]
        exact h1
      · have h1 := val_smul_const₂ (((c e.1.1)⁻¹ : κˣ) : κ) (hφc ⟨e, hi⟩)
        rw [hcc' ⟨e, hi⟩] at h1
        simp only [g, dif_neg hi]
        convert h1 using 1
        · (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim) | (simp_all; done) | measurability | linarith | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) | (simp; ring1) | (norm_cast; done) | (congr 2; done) | (congr!; done) | (ext; rfl) | (funext; simp; done) | (dsimp only; rfl) | cat_disch | tauto | grind | aesop | with_unfolding_all rfl)
    refine ⟨g, ⟨fun i => ?_, fun w hw => ⟨_, hgv ⟨w, (mem_badPlaces_toFinset_iff M hfin w).2 hw⟩⟩,
      fun w w' hw hw' hs => ?_⟩, fun i => ?_, fun i W hW E hE => ?_⟩
    · by_cases hi : old i
      · simp only [g, dif_pos hi]; exact hfL i hi
      · simp only [g, dif_neg hi]
        rw [Units.smul_def]
        exact Submodule.smul_mem _ _ (hφ i hi).1
    · rw [valueAtPlace_eq_of_val (hgv ⟨w, (mem_badPlaces_toFinset_iff M hfin w).2 hw⟩),
        valueAtPlace_eq_of_val (hgv ⟨w', (mem_badPlaces_toFinset_iff M hfin w').2 hw'⟩)]
      congr 2
      exact Quotient.sound hs
    · by_cases hi : old i
      · obtain ⟨W, hW⟩ := hXn i
        simp only [g, dif_pos hi]
        exact ne_zero_of_val_mul_ne_zero (htne i W) (hfv i hi W ((hXf i).mem_toFinset.2 hW))
      · simp only [g, dif_neg hi]
        rw [Units.smul_def]
        exact smul_ne_zero (Units.ne_zero _) (hφ i hi).2.1
    · by_cases hi : old i
      · have hWX : W ∈ X i := hW.resolve_left (not_not.2 hi)
        simp only [g, dif_pos hi] at hE
        exact order_add_eq_zero_of_val_mul_ne_zero (hπ i W) (map_zpow₀ _ _ _) (htne i W) (hfv i hi W ((hXf i).mem_toFinset.2 hWX)) hE
      · simp only [g, dif_neg hi] at hE
        rw [Units.smul_def] at hE
        have := congrArg (fun D => D W) ((hφ i hi).2.2 E (isDivOf_of_smul (Units.ne_zero _) hE))
        simpa using this
  · intro y
    let t : {e : {x // x ∈ hfin.toFinset} // ¬ old e.1.1} → κ := fun e => y e.1 / (c' (Quotient.mk st e.1) : κ)
    obtain ⟨x, z0, hxz⟩ := exists_eq_add_component_badPlace_class M hfin hSm old l hst κ t
    let z : Quotient st → κ := fun P => -(z0 P) * (c' P : κ)
    have hf : ∀ i, old i → ∃ f ∈ LSp (Db i), ∀ W ∈ (hXf i).toFinset.filter (fun W => ¬ M.Gd ⟨i, W⟩),
        Val W (f * 1) (if h : (⟨i, W⟩ : M.SpecialFibrePlace) ∈ hfin.toFinset then y ⟨⟨i, W⟩, h⟩ + z (Quotient.mk st ⟨⟨i, W⟩, h⟩)
          else 0) := by
      intro i hi
      have hc := Finset.card_filter_le (hXf i).toFinset (fun W => ¬ M.Gd ⟨i, W⟩)
      refine exists_mem_LSp_prescribed_leading_values (M.rd i).1 (gn i) (hgn i) (Db i) _ (by have := hold i hi; omega) (fun _ => 1)
        (fun W hW => ⟨π i W, hπ i W, ?_⟩) _
      rw [hDb0 _ _ (Finset.mem_filter.1 hW).2, zpow_zero, map_one]
    choose f hfL hfv using hf
    refine ⟨fun i => if hi : old i then ⟨f i hi, hfL i hi⟩ else
      ⟨(x i / (c i : κ)) • φ i, Submodule.smul_mem _ _ (hφ i hi).1⟩, z, fun e => ?_⟩
    by_cases hi : old e.1.1
    · have h1 := hfv _ hi e.1.2 (Finset.mem_filter.2 ⟨(hXf _).mem_toFinset.2 (hXb _ _ (hbadE e)), hbadE e⟩)
      rw [dif_pos e.2, mul_one] at h1
      simp only [dif_pos hi]
      exact h1
    · simp only [dif_neg hi]
      have h1 := val_smul_const₂ (x e.1.1 / (c e.1.1 : κ)) (hφc ⟨e, hi⟩)
      rw [hcc' ⟨e, hi⟩] at h1
      convert h1 using 1
      have hx := hxz ⟨e, hi⟩
      simp only [t] at hx
      have hcu : (c e.1.1 : κ) ≠ 0 := Units.ne_zero _
      have hcp : (c' (Quotient.mk st e) : κ) ≠ 0 := Units.ne_zero _
      simp only [z]
      field_simp
      have hy : y e = (x e.1.1 + z0 (Quotient.mk st e)) * (c' (Quotient.mk st e) : κ) := by
        rw [← hx]; field_simp
      rw [hy]
      ring

end
end PadicSections.G.LocalCurveModels.X
