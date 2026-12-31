import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Descent.BoundedOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.FiniteIndexAscent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Classes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Extension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.ConstantExtension

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (IsRiemannGenus)
noncomputable section

theorem torsion_exists_pull_eq_of_nsmul_eq_zero (hD : TorsionCardCharZero) {k k' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Algebra k k'] {X : Cv k} {X' : Cv k'} {ι : X.F →+* X'.F} (hι : IsConstExt k k' ι)
    (hi : Function.Injective (pull ι)) (n : ℕ) (y : J X') (hn : 1 ≤ n) (hy : n • y = 0) : ∃ x : J X, pull ι x = y := by
  have e1 := hD k X _ n FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (Nat.cast_ne_zero.mpr (by omega))
  have e2 := hD k' X' _ n FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (Nat.cast_ne_zero.mpr (by omega))
  rw [KummerClassesFrobenius.KummerConstantExtension.gen_eq hι] at e2
  have hfin : (Tor X' n).Finite := Set.finite_of_ncard_pos (by rw [e2]; positivity)
  have hsub : pull ι '' Tor X n ⊆ Tor X' n := by
    rintro _ ⟨x, hx, rfl⟩
    show n • pull ι x = 0
    rw [← map_nsmul, show n • x = 0 from hx, map_zero]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_image_of_injective _ hi, e1, e2]) hfin
  have hy' : y ∈ pull ι '' Tor X n := by rw [heq]; exact hy
  obtain ⟨x, -, hx⟩ := hy'
  exact ⟨x, hx⟩

theorem descent_of_semilinear_fixed {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k} (hL : EigenbasisWeightCount X) {P : Place k X.F}
    {u y : X.F} (h : Gd P u y) {τ : k ≃+* k} {σ : RingAut X.F} (hs : Semi (X := X) (Y := X) τ σ) (hu : σ u = u)
    (hy : σ y = y) : Tr σ P P := by
  obtain ⟨G, g1, -, -, g4⟩ := hL P u y h
  obtain ⟨P', hP⟩ := placeValue_tr hs P
  have h1 := placeValue_tr_val hs hP h.u0
  have h2 := placeValue_tr_val hs hP h.y0
  rw [map_zero] at h1 h2
  rw [hu] at h1
  rw [hy] at h2
  rwa [((g4 P 0 0 h.u0 h.y0).2 g1).2.2 P' h1 h2] at hP

theorem finite_image_of_hyperfilter_eventually_const {M Q : Type} (A : Set M) (φ : M → Q)
    (h : ∀ x : ℕ → M, (∀ n : ℕ, x n ∈ A) → ∃ q : Q, ∀ᶠ n : ℕ in (hyperfilter ℕ : Filter ℕ), φ (x n) = q) :
    (φ '' A).Finite := by
  by_contra hf
  let e := Set.Infinite.natEmbedding _ hf
  choose x x1 x2 using fun n : ℕ => (e n).2
  obtain ⟨q, hq⟩ := h x x1
  have h1 : {n : ℕ | φ (x n) = q}.Subsingleton := fun n hn m hm =>
    e.injective (Subtype.ext (by rw [← x2, ← x2, hn, hm]))
  exact h1.finite.notMem_hyperfilter hq

theorem descentTheorem_of_complete_field (hV : JacobianDivisibleCharZero) (hD : TorsionCardCharZero)
    (hA : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k),
      EigenbasisWeightCount X ∧ PlaceIsSimplePointOfPlaneModel X ∧ ClassIsSumOfGenusPoints X ∧ TransferStatement X)
    (hC : ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
      (X : Cv C), CoreStatement₂ X) : DescentTheorem := by
  intro K _ _ _ C _ _ _ _ _ _ X Δ _ τ ρ l hl hl1 h1 h2 h3 h4
  classical
  obtain ⟨hL, hE, hR, hU⟩ := hA K X
  obtain ⟨M, _, _, _, _, _, ι, hι⟩ := AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas.constantClassDimensionBound_holds₃ K X.F C
  let XC : Cv C := ⟨M⟩
  obtain ⟨up, p1, p2, p3, p4, p5⟩ := hU C XC ι hι
  have hi : Function.Injective (pull (X := X) (Z := XC) ι) := KummerClassesFrobenius.KummerConstantExtension.pull_inj conormProperties_holds divisorClassRepresentation_holds hι
  choose u y huy using hE
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := K) (F := X.F)
  let dn : Place C XC.F → Place K X.F := Function.invFun up
  have hdn : ∀ V : Place K X.F, dn (up V) = V := Function.leftInverse_invFun p1
  obtain ⟨B, U, -, u1, u2, u3, u4⟩ := hC C XC l (Set.range up) (fun Z => ι (u (dn Z))) (fun Z => ι (y (dn Z))) hl1
    (Set.infinite_range_of_injective p1) (by rintro _ ⟨V, rfl⟩; rw [hdn]; exact p4 V _ _ (huy V))
  obtain ⟨P⟩ := FunctionFieldAdelesRiemannRoch.exists_place (k := K) (F := X.F)
  let t : X.F := algebraMap (RatFunc K) X.F RatFunc.X
  obtain ⟨Δ', hΔ, hΔ'⟩ := exists_finiteIndex_fixes_finset_of_finite_orbit ρ h3 (insert t (insert (u P) (insert (y P)
    (B.image (fun Z => u (dn Z)) ∪ B.image fun Z => y (dn Z)))))
  have hP : ∀ δ ∈ Δ', Tr (ρ δ) P P := fun δ hδ =>
    descent_of_semilinear_fixed hL (huy P) (h1 δ) (hΔ' δ hδ _ (by simp)) (hΔ' δ hδ _ (by simp))
  have hfin : ∀ n : ℕ, {x : J X | l ^ n • x = 0}.Finite := fun n => Set.finite_of_ncard_pos (s := Tor X (l ^ n)) (by
    rw [hD K X _ _ FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (Nat.cast_ne_zero.2 (pow_ne_zero n hl.ne_zero))]
    exact pow_pos (pow_pos hl.pos n) _)
  refine ascentFromFiniteIndexSubgroup_holds Δ (J X) _ Δ' l hl hΔ (fun δ ε x => ?_) hfin ?_
  · rw [map_mul, ((actionOnCurveDatum_holds₂ K X).2 _ _ (h1 δ)).2 _ _ (h1 ε)]; rfl
  let U' : AddSubgroup (J X) :=
    { carrier := {x | (∀ δ : Δ', aJ (ρ δ) x = x) ∧ pull (Z := XC) ι x ∈ U}
      zero_mem' := ⟨fun δ => map_zero _, by rw [map_zero]; exact zero_mem _⟩
      add_mem' := fun {a b} ha hb => ⟨fun δ => by rw [map_add, ha.1, hb.1], by rw [map_add]; exact add_mem ha.2 hb.2⟩
      neg_mem' := fun {a} ha => ⟨fun δ => by rw [map_neg, ha.1], by rw [map_neg]; exact neg_mem ha.2⟩ }
  refine ⟨U', fun x hx => hx.1, fun x hx => ?_, ?_⟩
  · obtain ⟨z, z1, z2⟩ := u1 _ hx.2
    obtain ⟨x0, rfl⟩ := hV K X l hl.pos x
    obtain ⟨x1, k1⟩ := torsion_exists_pull_eq_of_nsmul_eq_zero hD (X' := XC) hι hi l (z - pull ι x0) hl.pos (by rw [smul_sub, z2, map_nsmul, sub_self])
    have k2 : pull (Z := XC) ι (x0 + x1) = z := by rw [map_add, k1, add_sub_cancel]
    have k3 : l • (x0 + x1) = l • x0 := hi (by rw [map_nsmul, k2, z2])
    refine ⟨x0 + x1, ⟨fun δ => hi ?_, k2 ▸ z1⟩, k3⟩
    obtain ⟨τ', t1, t2⟩ := h2 δ
    obtain ⟨σ, ⟨s1, s2⟩, -⟩ := (GoodReductionLogForms.ext_of XC K X ι hι).2 _ _ τ' (h1 δ) t2
    have k4 := p5 _ _ _ _ (h1 δ) s1 s2
    have k5 : aJ σ z ∈ U := u3 τ' σ s1 t1 (fun Z hZ => ⟨by
      rw [s2, hΔ' δ δ.2 _ (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Z, hZ, rfl⟩))))], by
      rw [s2, hΔ' δ δ.2 _ (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Z, hZ, rfl⟩))))]⟩) z z1
    rw [← k4, k2, ← sub_eq_zero]
    refine u2 _ (sub_mem k5 z1) ?_
    rw [smul_sub, ← map_nsmul, z2, k4, hx.1, sub_self]
  · have hf := finite_image_of_hyperfilter_eventually_const {x : J X | ∀ δ : Δ', aJ (ρ δ) x = x}
      (fun x => (QuotientAddGroup.mk (pull (Z := XC) ι x) : J XC ⧸ U)) fun x hx => by
        choose W w1 w2 using fun n : ℕ => hR _ P (x n) FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus
        choose Z hZ using fun m : Fin (FunctionFieldAdelesRiemannRoch.gen K X.F) => descent_lim h1 h4 (XC := XC) ι up p3 Δ' _ (hyperfilter ℕ)
          (fun n : ℕ => W n m) (fun n => ⟨W n, fun δ hδ => w2 n _ _ (h1 δ) (hP δ hδ) (hx n ⟨δ, hδ⟩) m⟩) t
          (fun δ hδ => hΔ' δ hδ _ (Finset.mem_insert_self _ _)) (KummerClassesFrobenius.KummerConstantExtension.adm (X := X) (X' := XC) hι).2
        refine ⟨QuotientAddGroup.mk (∑ m, cl (Z m) (up P)), (eventually_all.2 fun m => u4 _ _ _ (hZ m)).mono
          fun n hn => ?_⟩
        rw [QuotientAddGroup.eq_iff_sub_mem, w1 n, map_sum, ← Finset.sum_sub_distrib]
        refine sum_mem fun m _ => ?_
        rw [p2, ← cl_add_cl _ (Z m), add_sub_cancel_right]
        exact hn m
    have := hf.to_subtype
    obtain ⟨S, s1, s2⟩ := as_fin (fun x : J X => ∀ δ : Δ', aJ (ρ δ) x = x) (fun x s : J X => pull (Z := XC) ι (x - s) ∈ U)
      (fun x => (⟨_, Set.mem_image_of_mem _ x.2⟩ : (fun x => (QuotientAddGroup.mk (pull (Z := XC) ι x) : J XC ⧸ U)) ''
        {x : J X | ∀ δ : Δ', aJ (ρ δ) x = x})) fun x x' h => by
        rw [map_sub]; exact QuotientAddGroup.eq_iff_sub_mem.1 (congrArg Subtype.val h)
    refine ⟨S, fun x hx => ?_⟩
    obtain ⟨s, k1, k2⟩ := s2 x hx
    exact ⟨s, k1, fun δ => by rw [map_sub, hx, s1 s k1], k2⟩

end
end AbsoluteGrothendieck.CurvePlaceCharts
