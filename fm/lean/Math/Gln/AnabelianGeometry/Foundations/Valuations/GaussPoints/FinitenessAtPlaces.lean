import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.DegreeCount
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.UniformizerTransfer
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

namespace GaussResidueIndex
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem fr_eq (M M' : GaussModel b F) (i : Fin M.n) (i' : Fin M'.n) (hV : M.V i = M'.V i') {u : F} (hu : u ∈ M.V i) :
    Module.finrank κ⟮M.red i u⟯ (M.Fb i) = Module.finrank κ⟮M'.red i' u⟯ (M'.Fb i') := by
  have hu' : u ∈ M'.V i' := hV ▸ hu
  rw [IntegralClosureSubalgebra.red_of hu, IntegralClosureSubalgebra.red_of hu']
  let φ : M.V i →+* M'.V i' :=
    { toFun := fun x => ⟨x.1, hV ▸ x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hloc : IsLocalHom ((M'.R i').comp φ) := by
    have := (M'.rd i').2.1
    refine ⟨fun x hx => ?_⟩
    have h1 : IsUnit (φ x) := isUnit_of_map_unit (M'.R i') _ hx
    have h2 := ((M'.V i').valuation_eq_one_iff (φ x)).1 h1
    change (M'.V i').valuation x.1 = 1 at h2
    rw [← hV] at h2
    exact ((M.V i).valuation_eq_one_iff x).2 h2
  have hsurj : Function.Surjective ((M'.R i').comp φ) := by
    intro y
    obtain ⟨z, hz⟩ := (M'.rd i').2.2.1 y
    exact ⟨⟨z.1, hV.symm ▸ z.2⟩, hz⟩
  have := (M.rd i).2.1
  have h := res_fr (M.R i) ((M'.R i').comp φ) (M.rd i).2.2.1 hsurj (fun k => by
    obtain ⟨c, rfl⟩ := b.ok.2.1 k
    have hc : algebraMap Ω F c.1 ∈ M.V i := IntegralClosureSubalgebra.alg_mem (M := M) i c
    exact ⟨⟨_, hc⟩, (M.rd i).2.2.2 c hc, (M'.rd i').2.2.2 c (hV ▸ hc)⟩) ⟨u, hu⟩
  exact h

theorem sum_finrank_reduction_eq_finrank (hND : NoDefect₂) (hM0 : M0) (M : GaussModel b F) {u : F} (htr : Transcendental Ω u)
    (hG : ∀ V, LiesOverGaussPoint₂ b u V → V ∈ Set.range M.V) :
    ∑ i, Module.finrank κ⟮M.red i u⟯ (M.Fb i) = Module.finrank Ω⟮u⟯ F := by
  obtain ⟨Mu, hMu, -⟩ := ((hM0 l Ω F).2 κ b).2.2 u M.ff.1 htr
  have hnd := hND l Ω κ F b Mu
  rw [hMu] at hnd
  have hσ : ∀ i', ∃ i, M.V i = Mu.V i' := fun i' => by
    have hg : LiesOverGaussPoint₂ b u (Mu.V i') := by rw [← hMu]; exact (Mu.ff.2.2.2 _).2 ⟨i', rfl⟩
    exact hG _ hg
  choose σ hσ using hσ
  have hσi : Function.Injective σ := fun x y h => Mu.ff.2.2.1 (by rw [← hσ x, ← hσ y, h])
  rw [← hnd, ← Finset.sum_filter_of_ne (p := fun i => i ∈ Finset.univ.image σ)]
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_image (fun x _ y _ h => hσi h)]
    refine Finset.sum_congr rfl fun i' _ => ?_
    have hg : LiesOverGaussPoint₂ b u (Mu.V i') := by rw [← hMu]; exact (Mu.ff.2.2.2 _).2 ⟨i', rfl⟩
    have hu : u ∈ M.V (σ i') := by
      rw [hσ i']
      exact ((Mu.V i').valuation_le_one_iff _).1 (by
        have := hg.2 0 (zero_mem _); rw [map_zero, sub_zero] at this; exact le_of_eq this)
    exact fr_eq M Mu (σ i') i' (hσ i') hu
  · intro i _ hne
    have ht : Transcendental κ (M.red i u) := by
      intro hal; exact hne (fr0 (M.rd i).1 hal)
    obtain ⟨i', hi'⟩ := (Mu.ff.2.2.2 (M.V i)).1 (by rw [hMu]; exact gs_of_transcendental_red M i ht)
    refine Finset.mem_image.2 ⟨i', Finset.mem_univ _, M.ff.2.2.1 ?_⟩
    rw [hσ i', hi']

end GaussResidueIndex

open GaussResidueIndex in
theorem finitenessAtPlaces_of_parts (hM0 : M0) (hND : NoDefect₂) (hM1 : M1) (hM2 : M2) (hM3 : M3) (hCn : ModelConstantsStatement) : GaussModelUnitStatement := by
  intro l _ Ω κ F _ _ _ _ b M u w Q c hG hQ hv
  have : IsAlgClosed Ω := isAlgClosed_of_Bs b
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨heqv, _, hw2⟩ := hM2 l Ω κ F b M
  by_cases htr : Transcendental Ω u
  swap
  · obtain ⟨z, rfl⟩ := M.ff.1.2.2 u (not_not.1 htr)
    have hz : z = c.1 := ValuationChartEvaluation.val_const_eq hv
    subst hz
    exact ⟨fun Q' _ => Q'.2.1 _, fun w' _ => IntegralClosureSubalgebra.alg_mem (M := M) w'.1 c⟩
  set B : Set κ := ({b.r c} ∪ ⋃ i, {k | u ∈ M.V i ∧ M.red i u = algebraMap κ (M.Fb i) k}) ∪
    ((⋃ w0 ∈ {w0 : M.SpecialFibrePlace | ¬ M.Gd w0}, {k | Val w0.2 (M.red w0.1 u) k}) ∪ {k | Val w.2 (M.red w.1 u) k}) with hB
  have hsub1 : ∀ (W : M.SpecialFibrePlace), Set.Subsingleton {k | Val W.2 (M.red W.1 u) k} :=
    fun W x hx y hy => ZeroSetFiniteness.val_uniq hx hy
  have hBf : B.Finite := by
    refine ((Set.finite_singleton _).union (Set.finite_iUnion fun i => ?_)).union
      (((hM3 l Ω κ F b M).1.biUnion fun w0 _ => (hsub1 w0).finite).union (hsub1 w).finite)
    refine Set.Subsingleton.finite fun x hx y hy => (algebraMap κ (M.Fb i)).injective ?_
    rw [← hx.2, ← hy.2]
  obtain ⟨k0, -, hk0⟩ := (Set.infinite_univ.sdiff hBf).nonempty
  obtain ⟨c0, hc0⟩ := b.ok.2.1 k0
  have hk1 : k0 ≠ b.r c := fun h => hk0 (Or.inl (Or.inl h))
  have hk2 : ∀ i, u ∈ M.V i → M.red i u ≠ algebraMap κ (M.Fb i) k0 :=
    fun i hu h => hk0 (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hu, h⟩)))
  have hk3 : ∀ w0 : M.SpecialFibrePlace, ¬ M.Gd w0 → ¬ Val w0.2 (M.red w0.1 u) k0 :=
    fun w0 hg h => hk0 (Or.inr (Or.inl (Set.mem_biUnion hg h)))
  have hk4 : ¬ Val w.2 (M.red w.1 u) k0 := fun h => hk0 (Or.inr (Or.inr h))
  set a := u - algebraMap Ω F c0.1 with ha
  have hcV : ∀ i, algebraMap Ω F c0.1 ∈ M.V i := fun i => IntegralClosureSubalgebra.alg_mem (M := M) i c0
  have hred : ∀ i, u ∈ M.V i → M.red i a = M.red i u - algebraMap κ (M.Fb i) k0 := by
    intro i hu; rw [ha, IntegralClosureSubalgebra.red_sub hu (hcV i), ZeroSetFiniteness.red_alg M i c0, hc0]
  have hnV : ∀ i, u ∉ M.V i → a ∉ M.V i := by
    intro i hu h; apply hu; have := add_mem h (hcV i); rwa [ha, sub_add_cancel] at this
  have huV : ∀ i, a ∈ M.V i → u ∈ M.V i := fun i h => by_contra fun hu => hnV i hu h
  have hadj : ∀ i, κ⟮M.red i a⟯ = κ⟮M.red i u⟯ := by
    intro i
    by_cases hu : u ∈ M.V i
    · rw [hred i hu, DivisorOfZerosDegree.adj_sub]
    · have h1 : M.red i a = 0 := by simp only [GaussModel.red, hnV i hu, dite_false]
      have h2 : M.red i u = 0 := by simp only [GaussModel.red, hu, dite_false]
      rw [h1, h2]
  have htra : Transcendental Ω a := DivisorOfZerosDegree.tr_sub htr _
  have hNa : ∑ i, Module.finrank κ⟮M.red i a⟯ (M.Fb i) = Module.finrank Ω⟮a⟯ F := by
    rw [ha, DivisorOfZerosDegree.adj_sub, ← sum_finrank_reduction_eq_finrank hND hM0 M htr hG]
    exact Finset.sum_congr rfl fun i _ => by rw [hadj i]
  have hval : ∀ w0 : M.SpecialFibrePlace, Transcendental κ (M.red w0.1 a) → Val w0.2 (M.red w0.1 a) 0 →
      Val w0.2 (M.red w0.1 u) k0 := by
    intro w0 ht h0
    have hu : u ∈ M.V w0.1 := huV _ (by
      by_contra hn; apply ht; simp only [GaussModel.red, hn, dite_false]; exact isAlgebraic_zero)
    rw [hred _ hu] at h0; exact ReductionValueUniqueness.val_sub.1 h0
  have hZ : ∀ w0 : M.SpecialFibrePlace, Transcendental κ (M.red w0.1 a) → Val w0.2 (M.red w0.1 a) 0 → M.Gd w0 :=
    fun w0 ht h0 => by_contra fun hg => hk3 w0 hg (hval w0 ht h0)
  have hw : ∀ w0 : M.SpecialFibrePlace, Transcendental κ (M.red w0.1 a) → Val w0.2 (M.red w0.1 a) 0 → ¬ M.SameChartValues w w0 := by
    intro w0 ht h0 hs
    have he : w = w0 := (hZ w0 ht h0).1 w (heqv.symm hs)
    subst he; exact hk4 (hval w ht h0)
  have hinv : ∀ Q', M.PlaceReducesTo₂ Q' w → a⁻¹ ∈ Q'.1 := fun Q' hQ' => inv_mem_place_of_degree_count hM1 hM2 hCn M htra hNa hZ w hw Q' hQ'
  have norms_le_uniformBound : ∀ i, u ∉ M.V i → (M.V i).valuation a⁻¹ < 1 := by
    intro i hu
    have hgt : 1 < (M.V i).valuation u := by
      by_contra h; push Not at h; exact hu (((M.V i).valuation_le_one_iff _).1 h)
    have hc1 : (M.V i).valuation (algebraMap Ω F c0.1) ≤ 1 := ((M.V i).valuation_le_one_iff _).2 (hcV _)
    have h2 : (M.V i).valuation a = (M.V i).valuation u :=
      Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hc1 hgt)
    rw [map_inv₀, h2]; exact inv_lt_one_of_one_lt₀ hgt
  have hxV : ∀ w', M.SameChartValues w w' → a⁻¹ ∈ M.V w'.1 := by
    intro w' _
    by_cases hu : u ∈ M.V w'.1
    · have hr : M.red w'.1 a ≠ 0 := by
        rw [hred _ hu, sub_ne_zero]; exact hk2 _ hu
      have h1 : (M.V w'.1).valuation a = 1 := ReductionValueUniqueness.val_one M (sub_mem hu (hcV _)) hr
      exact ((M.V w'.1).valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
    · exact ((M.V w'.1).valuation_le_one_iff _).1 (le_of_lt (norms_le_uniformBound _ hu))
  obtain ⟨cb, hcb1, hcb2⟩ := (hw2 w).2.2 a⁻¹ hinv hxV
  have hvQ : Val Q a (c.1 - c0.1) := ValuationChartEvaluation.val_sub hv (ValuationChartEvaluation.val_alg c0.1)
  have hd0 : b.r (c - c0) ≠ 0 := by rw [map_sub, hc0]; exact sub_ne_zero.2 (Ne.symm hk1)
  have hd : (c.1 - c0.1) ≠ 0 := fun h => hd0 (by
    have : c - c0 = 0 := Subtype.ext h
    rw [this, map_zero])
  obtain ⟨c1, hc1v, hc1r⟩ := hcb2 Q hQ
  have hvQi : Val Q a⁻¹ (c.1 - c0.1)⁻¹ := ChartUniformizer.val_inv hvQ hd
  have he1 : c1.1 = (c.1 - c0.1)⁻¹ := ZeroSetFiniteness.val_uniq hc1v hvQi
  have hcb0 : cb ≠ 0 := by
    rw [← hc1r]; intro h0
    have h1 : (c - c0) * c1 = 1 := Subtype.ext (by
      show (c.1 - c0.1) * c1.1 = 1
      rw [he1, mul_inv_cancel₀ hd])
    have h2 := congrArg b.r h1
    rw [map_mul, h0, mul_zero, map_one] at h2; exact zero_ne_one h2
  refine ⟨fun Q' hQ' => ?_, fun w' hw' => ?_⟩
  · obtain ⟨c2, hc2v, hc2r⟩ := hcb2 Q' hQ'
    have hc20 : c2.1 ≠ 0 := fun h => hcb0 (by
      rw [← hc2r]
      have : c2 = 0 := Subtype.ext h
      rw [this, map_zero])
    have h1 := ReductionValueUniqueness.mem_of_val_ne hc2v hc20
    have h2 : Q'.1.valuation a = 1 := by rw [map_inv₀] at h1; exact inv_eq_one.1 h1
    have h3 : a ∈ Q'.1 := (Q'.1.valuation_le_one_iff _).1 (le_of_eq h2)
    have := add_mem h3 (Q'.2.1 c0.1)
    rwa [ha, sub_add_cancel] at this
  · by_contra hu
    have hlt := norms_le_uniformBound _ hu
    have hmem : a⁻¹ ∈ M.V w'.1 := ((M.V w'.1).valuation_le_one_iff _).1 (le_of_lt hlt)
    have hr0 : M.red w'.1 a⁻¹ = 0 := by
      rw [IntegralClosureSubalgebra.red_of hmem]
      have := (M.rd w'.1).2.1
      have hk : (⟨a⁻¹, hmem⟩ : M.V w'.1) ∈ RingHom.ker (M.R w'.1) := by
        rw [ker_max (M.R w'.1), IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ValuationSubring.valuation_eq_one_iff]
        exact ne_of_lt hlt
      exact hk
    have h := hcb1 w' hw'
    rw [hr0] at h
    exact hcb0 (ZeroSetFiniteness.val_uniq h (by have := ValuationChartEvaluation.val_alg (W := w'.2) (0 : κ); rwa [map_zero] at this))

end PadicSections.G.LocalCurveModels
