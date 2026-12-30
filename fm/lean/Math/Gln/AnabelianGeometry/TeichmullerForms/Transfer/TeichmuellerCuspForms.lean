import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Support
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Heights
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Frames

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {g k : ℕ} {P : ProfiniteGrp.{0}}

structure SpanOn (k : ℕ) (S : Set (MarkedCurve g P)) : Prop where
  support : ∀ Λ : Functional g P k, Λ.HasFiniteHeight → ∃ E : Finset (Σ X : MarkedCurve g P, X.Frame),
    ∀ f : cuspForms g P k, (∀ x ∈ E, f.1 x.1 x.2 = 0) →
      ∃ f' : cuspForms g P k, Λ f' = 0 ∧ (∀ X ∈ S, f'.1 X = f.1 X) ∧ ∀ X ∉ S, f'.1 X = 0
  separate : ∀ X ∈ S, ∀ E : Finset (MarkedCurve g P), (∀ Y ∈ E, ¬ X.Isomorphic Y) →
    ∃ f : cuspForms g P k, (∀ q, f.1 X q ≠ 0) ∧ ∀ Y ∈ E, ∀ q, f.1 Y q = 0

theorem Description.spanOn {T : Tower p F} {S : Set (MarkedCurve g P)} (D : Description T S) (hg : 2 ≤ g)
    (hB : FormsAreBounded g P) (E : T.Extensions) (hU : Siegel.Uniqueness p (Fin T.genus))
    (hfin : T.FiniteOnLevels D.coordinates) : ∀ᶠ k in atTop, SpanOn k S := by
  classical
  obtain ⟨j, hj⟩ := (E.finiteSupport hU D.x_mem hfin D.components).exists
  filter_upwards [D.forms j, hB.boundedOn] with k ⟨e, he, hΦ⟩ hB
  replace hj := hj e he
  generalize D.coordinates.topForms (e * T.t ^ j) = M at hΦ hj
  obtain ⟨A, hA⟩ := hj
  obtain ⟨Φ, hoff, hsurj, hval⟩ := hΦ
  choose γ hγM hγ0 hγ using hval
  have hgen (X q) : (D.point X).IsGenerator M (γ X q) :=
    ⟨hγM X q, hγ0 X q, fun f hf => (hγ X q (.const _ ⟨f, hf⟩)).1⟩
  let pt (X : S) : D.components × T.interior := ⟨D.component X, D.point X, D.point_mem X⟩
  have hzero (f) (X : S) (q) : (Φ f).1 X.1 q = 0 ↔ A.values f (pt X) = 0 := by
    rw [(hγ X q f).2]
    exact ⟨(hgen X q).value_eq_zero (A.isGenerator (D.point_mem X)) (f _).2,
      (A.isGenerator (D.point_mem X)).value_eq_zero (hgen X q) (f _).2⟩
  refine ⟨fun Λ hΛ => ?_, fun X hX E hE => ?_⟩
  · have hh : FamilyFiniteHeight (Λ ∘ₗ Φ) := fun u hu hM => by
      have := hu.to_subtype
      obtain ⟨h, hi, hae⟩ := hB Λ hΛ _ ((Set.finite_range fun s : u => Φ (.const _ ⟨s, hM s.2⟩)).insert 0)
      refine ⟨h, hi, hae.mono fun w hw f c hc hf => hw (Φ f) c hc fun X => ?_⟩
      by_cases hX : X ∈ S
      · obtain ⟨s, hs, b, hb, hf, hle⟩ := hf (D.component ⟨X, hX⟩) (D.point ⟨X, hX⟩)
        refine ⟨Φ (.const _ ⟨s, hM hs⟩), .inr ⟨⟨s, hs⟩, rfl⟩, _, hle, fun q => ?_⟩
        rw [(hγ ⟨X, hX⟩ q _).2, (hγ ⟨X, hX⟩ q _).2, hf, mul_div_assoc]
        exact Point.value_mul _ hb ((hgen _ _).2.2 s (hM hs))
      · exact ⟨0, .inl rfl, 0, by simpa using hc.le, fun q => by simp [hoff f X hX]⟩
    obtain ⟨E, hE⟩ := hA _ hh
    choose X hc hX using fun x : D.components × T.interior => D.surjective x.1 x.2 x.2.2
    have q (x) : (X x).1.Frame := ((X x).1.toCurve.nonempty_frame hg).some
    refine ⟨E.image fun x => ⟨X x, q x⟩, fun f h0 => ?_⟩
    obtain ⟨f', hf'⟩ := hsurj f.1 f.2
    refine ⟨Φ f', hE f' fun x hx => ?_, hf', hoff f'⟩
    rw [Finset.forall_mem_image] at h0
    rw [← (hzero f' (X x) (q x)).1 ((congrFun (hf' _ (X x).2) _).trans (h0 hx)), A.values_apply, ← hc x]
    exact A.value_congr le_top x.2.2 (hX x).symm (f' _).2 trivial
  obtain ⟨f, h1, h0⟩ := A.separate_top (pt ⟨X, hX⟩) ((E.subtype _).image pt) (by
    rw [Finset.forall_mem_image]
    exact fun Y hY h h' => hE Y (Finset.mem_subtype.1 hY) (D.injective ⟨X, hX⟩ Y h h'))
  refine ⟨Φ f, fun q h => one_ne_zero (h1.symm.trans ((hzero f ⟨X, hX⟩ q).1 h)), fun Y hY q => ?_⟩
  by_cases h : Y ∈ S
  · exact (hzero f ⟨Y, h⟩ q).2 (h0 _ (Finset.mem_image_of_mem _ (Finset.mem_subtype.2 hY)))
  · exact congrFun (hoff f Y h) q

theorem evaluationsSpan_of_parts {I : Type} [Finite I] (part : MarkedCurve g P → I)
    (H : ∀ i, SpanOn k {X | part X = i}) : Rigidity.EvaluationsSpan g P k := by
  classical
  have := Fintype.ofFinite I
  refine ⟨fun Λ hΛ => ?_, fun n X q hX => Fintype.linearIndependent_iff.2 fun c hc i => ?_⟩
  · choose E hE using fun i => (H i).support Λ hΛ
    obtain ⟨c, hc⟩ := exists_eq_sum_of_ker (Λ := Λ) (S := Finset.univ.biUnion E)
      (e := fun x : Σ X : MarkedCurve g P, X.Frame => evaluation k x.1 x.2) fun f h0 => by
        choose f' h1 h2 h3 using fun i => hE i f fun x hx => h0 x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)
        have : f = ∑ i, f' i := Subtype.ext <| funext fun X => by
          rw [Submodule.coe_sum, Finset.sum_apply, Fintype.sum_eq_single (part X) fun i hi => h3 i X hi.symm,
            h2 _ X rfl]
        rw [this, map_sum, Finset.sum_eq_zero fun i _ => h1 i]
    exact hc ▸ Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)
  obtain ⟨f, h1, h0⟩ := (H _).separate (X i) rfl ((Finset.univ.erase i).image X) (by
    rw [Finset.forall_mem_image]
    exact fun j hj h => Finset.ne_of_mem_erase hj (hX i j h).symm)
  have := LinearMap.congr_fun hc f
  rw [LinearMap.sum_apply, Fintype.sum_eq_single i fun j hj => ?_] at this
  · exact (mul_eq_zero.1 this).resolve_right (h1 _)
  · exact mul_eq_zero_of_right _ (h0 _ (Finset.mem_image_of_mem _ (by simpa using hj)) _)

end MainClauses.AnabelianReciprocity.Forms.Transfer
