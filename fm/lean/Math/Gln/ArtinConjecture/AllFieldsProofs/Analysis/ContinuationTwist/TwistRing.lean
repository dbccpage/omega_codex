import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Uniqueness
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistAtInfinity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ContinuationTwist.RulesTwistTwo
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped MC
open MC (𝕆)
open Two.Aux (diagonalIdeal elt)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {η : G →* Rˣ} (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R)

variable (η) in
def twI : MC.𝕀 R G →+* MC.𝕀 R G :=
  ArtinAllFields.Pt.ofChr (algebraMap R⟦X⟧ (MC.𝕀 R G)) ((Units.map (algebraMap R (MC.𝕀 R G)).toMonoidHom).comp η * univChar _ G)

include hη

theorem twisted_of_sub_one_mem_maximalIdeal (g : G) : algebraMap R (MC.𝕀 R G) (η g) * of _ g - 1 ∈ maximalIdeal (MC.𝕀 R G) := fun u => hη g (by
  have := (u.map (aug R⟦X⟧ G)).map (constantCoeff (R := R))
  simpa [IsScalarTower.algebraMap_apply R R⟦X⟧ (MC.𝕀 R G)] using this)

theorem integralTwist_of (g : G) : twI η (of _ g) = algebraMap R (MC.𝕀 R G) (η g) * of _ g := by
  rw [twI, ArtinAllFields.Pt.ofChr_of]
  exacts [rfl, ⟨maximalIdeal _, inferInstance, PComplete.mem_maximalIdeal p _, fun g => twisted_of_sub_one_mem_maximalIdeal hη g⟩]

omit hη in
theorem integralTwist_algebraMap_powerSeries (a : R⟦X⟧) : twI η (algebraMap _ _ a) = algebraMap _ _ a := ArtinAllFields.Pt.ofChr_algebraMap _ a

theorem integralTwist_algebraMap (a : R) : twI η (algebraMap R _ a) = algebraMap R _ a := by
  rw [IsScalarTower.algebraMap_apply R R⟦X⟧ (MC.𝕀 R G), integralTwist_algebraMap_powerSeries]

theorem map_twI_idl_le : (diagonalIdeal E R).map (twI η) ≤ diagonalIdeal E R := by
  rw [Ideal.map_le_iff_le_comap]
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a m
    rw [Ideal.mem_comap, Ideal.mem_comap, integralTwist_algebraMap hη]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m)
  · rw [ArtinSoluble.Iwasawa.augIdeal, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_one, integralTwist_of hη]
    have e : algebraMap R (MC.𝕀 R G) (η g) * of _ g - 1 =
        algebraMap R (MC.𝕀 R G) (η g) * (of _ g - 1) + algebraMap R (MC.𝕀 R G) ((η g).1 - 1) := by
      rw [map_sub, map_one]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩))) ?_
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hη g))

theorem exists_T : ∃ T : Two E R →+* Two E R, ∀ a, T (Two.of E R a) = Two.of E R (twI η a) := by
  have le : (diagonalIdeal E R).map ((algebraMap (MC.𝕀 R G) (Bdry (diagonalIdeal E R) (elt E R))).comp (twI η)) ≤ Bdry.ideal (diagonalIdeal E R) (elt E R) := by
    rw [← Ideal.map_map]
    refine (Ideal.map_mono (map_twI_idl_le hη)).trans ?_
    rw [Ideal.map_le_iff_le_comap]
    intro a m
    simpa using Bdry.algebraMap_mem (k := 1) (by simpa using m)
  have un : IsUnit (((algebraMap (MC.𝕀 R G) (Bdry (diagonalIdeal E R) (elt E R))).comp (twI η)) (elt E R)) := by
    have u := Bdry.isUnit_T (diagonalIdeal E R) (elt E R)
    set c := algebraMap R (MC.𝕀 R G) (η E.γ)
    have e : twI η (elt E R) = c * elt E R + algebraMap R⟦X⟧ (MC.𝕀 R G) X * algebraMap R (MC.𝕀 R G) ((η E.γ).1 - 1) := by
      simp only [elt, map_mul, map_sub, map_one, integralTwist_algebraMap_powerSeries, integralTwist_of hη, c]; ring
    have cu : IsUnit (algebraMap (MC.𝕀 R G) (Bdry (diagonalIdeal E R) (elt E R)) c) := ((η E.γ).isUnit.map _).map _
    have mi : algebraMap R⟦X⟧ (MC.𝕀 R G) X * algebraMap R (MC.𝕀 R G) ((η E.γ).1 - 1) ∈ diagonalIdeal E R :=
      Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hη E.γ)))
    have m := Bdry.algebraMap_mem (k := 1) (I := diagonalIdeal E R) (T := elt E R) (by rw [pow_one]; exact mi)
    rw [pow_one] at m
    rw [RingHom.comp_apply, e, map_add, map_mul]
    obtain ⟨w, hw⟩ := (cu.mul u).exists_left_inv
    refine (isUnit_of_mul_isUnit_right (x := w) ?_)
    refine Ideal.isUnit_of_sub_one_mem_jacobson_bot _ ?_
    rw [mul_add, hw, add_sub_cancel_left]
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mul_mem_left _ _ m)
  obtain ⟨T, hT⟩ := Bdry.exists_lift (I := diagonalIdeal E R) (T := elt E R) (Bdry.ideal (diagonalIdeal E R) (elt E R)) _ le un
  exact ⟨T, hT⟩

omit hη in
theorem mul_sub_one_mem {A : Type} [CommRing A] {J : Ideal A} {x y : A} (hx : x - 1 ∈ J) (hy : y - 1 ∈ J) : x * y - 1 ∈ J := by
  have : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [this]; exact J.add_mem (J.mul_mem_right _ hx) hy

theorem algebraMap_character_sub_one_mem (g : G) : algebraMap R (MC.𝕀 R G) ((η g).1) - 1 ∈ maximalIdeal (MC.𝕀 R G) := fun u => hη g (by
  have := (u.map (aug R⟦X⟧ G)).map (constantCoeff (R := R))
  simpa [IsScalarTower.algebraMap_apply R R⟦X⟧ (MC.𝕀 R G)] using this)

variable {d : G →* Multiplicative ℤ_[p]}

theorem twist_comp_integralTwist : (Two.Aux.tw R d).comp (twI η) = (twI η).comp (Two.Aux.tw R d) := by
  refine ringHom_ext' (maximalIdeal (MC.𝕀 R G)) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) (fun g => ?_)
  · rw [RingHom.comp_apply, integralTwist_of hη, map_mul, Two.Aux.tw_of, IsScalarTower.algebraMap_apply R R⟦X⟧ (MC.𝕀 R G), Two.Aux.tw_alg,
      ← IsScalarTower.algebraMap_apply]
    exact mul_sub_one_mem (algebraMap_character_sub_one_mem hη g) (Two.Aux.small R d g)
  · simp only [RingHom.comp_apply, integralTwist_algebraMap_powerSeries, Two.Aux.tw_alg]
  · rw [RingHom.comp_apply, RingHom.comp_apply, integralTwist_of hη, map_mul, Two.Aux.tw_of, map_mul, integralTwist_algebraMap_powerSeries, integralTwist_of hη,
      IsScalarTower.algebraMap_apply R R⟦X⟧ (MC.𝕀 R G), Two.Aux.tw_alg]
    ring

omit hη in
theorem inclusion_algebraMap_coeff (r : R) : MC.inc R G (algebraMap R (MC.𝕀 R G) r) = algebraMap (𝕆 R) (MC.𝔸 R G) (algebraMap R (𝕆 R) r) := by
  rw [IsScalarTower.algebraMap_apply R R⟦X⟧ (MC.𝕀 R G), MC.inc, mapCoeff_algebraMap, ← MC.𝕆.of_C]; rfl

theorem inclusion_comp_integralTwist : (MC.inc R G).comp (twI η) = (MC.tw η).comp (MC.inc R G) := by
  have s := MC.Det.tw_spec hη
  refine ringHom_ext' (maximalIdeal (MC.𝔸 R G)) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) (fun g => ?_)
  · show MC.inc R G (twI η (of _ g)) - 1 ∈ _
    have := s.2.2 g
    rw [s.2.1] at this
    rw [integralTwist_of hη, map_mul, inclusion_algebraMap_coeff, MC.inc, mapCoeff_of]; exact this
  · rw [RingHom.comp_apply, RingHom.comp_apply, integralTwist_algebraMap_powerSeries, MC.inc, mapCoeff_algebraMap]; exact (s.1 _).symm
  · rw [RingHom.comp_apply, RingHom.comp_apply, integralTwist_of hη, map_mul, inclusion_algebraMap_coeff, MC.inc, mapCoeff_of]; exact (s.2.1 g).symm

theorem mc_T (hd : ∀ g, ((d g).toAdd : ℚ_[p]) = (E.ℓ g).toAdd) (m : Two.Maps E R d) {T : Two E R →+* Two E R}
    (hT : ∀ a, T (Two.of E R a) = Two.of E R (twI η a)) (a : Two E R) : m.mc (T a) = MC.tw η (m.mc a) := by
  have := ArtinAllFieldsProofs.ContinuationTwist.RulesTwistAtInf.tw_local hη
  have le : (diagonalIdeal E R).map ((MC.tw η).comp ((MC.inc R G).comp (Two.Aux.tw R d))) ≤ maximalIdeal (MC.𝔸 R G) := by
    rw [← Ideal.map_map]
    refine (Ideal.map_mono (Two.Aux.map_mc R hd)).trans ?_
    rw [Ideal.map_le_iff_le_comap]; exact fun x h => Ideal.mem_comap.2 (map_nonunit (MC.tw η) x h)
  have i1 := RingHom.congr_fun (twist_comp_integralTwist hη (d := d))
  have i2 := RingHom.congr_fun (inclusion_comp_integralTwist hη (G := G))
  simp only [RingHom.comp_apply] at i1 i2
  let F : Two E R →+* MC.𝔸 R G := m.mc.comp T
  let F' : Two E R →+* MC.𝔸 R G := (MC.tw η).comp m.mc
  refine Two.Aux.hom_eq (I := diagonalIdeal E R) (T := elt E R) (J := maximalIdeal (MC.𝔸 R G)) le F F' (fun x => ?_) (fun x => ?_) a
  · show m.mc (T (Two.of E R x)) = MC.tw η (MC.inc R G (Two.Aux.tw R d x))
    rw [hT, ← i2]
    exact (m.mc_of (twI η x)).trans (congrArg (MC.inc R G) (i1 x))
  · show MC.tw η (m.mc (Two.of E R x)) = MC.tw η (MC.inc R G (Two.Aux.tw R d x))
    exact congrArg (MC.tw η) (m.mc_of x)

theorem twistZero_of (g : G) : Edge.twist₀ η hη (of R g) = algebraMap R _ (η g) * of R g := twist_of _ _ _ _ g
omit hη in
theorem twistZero_algebraMap (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) (r : R) : Edge.twist₀ η hη (algebraMap R _ r) = algebraMap R _ r := (twist _ _ η _).commutes r

theorem twR_C : (mapCoeff G (PowerSeries.C (R := R))).comp (Edge.twist₀ η hη) = (twI η).comp (mapCoeff G PowerSeries.C) := by
  have c (r : R) : mapCoeff G (PowerSeries.C (R := R)) (algebraMap R _ r) = algebraMap R (MC.𝕀 R G) r := by
    rw [mapCoeff_algebraMap, IsScalarTower.algebraMap_apply R R⟦X⟧ (MC.𝕀 R G)]; rfl
  refine ringHom_ext' (maximalIdeal (MC.𝕀 R G)) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun r => ?_) (fun g => ?_)
  · rw [RingHom.comp_apply, twistZero_of hη, map_mul, c, mapCoeff_of]; exact twisted_of_sub_one_mem_maximalIdeal hη g
  · rw [RingHom.comp_apply, RingHom.comp_apply, twistZero_algebraMap hη, c, integralTwist_algebraMap hη]
  · rw [RingHom.comp_apply, RingHom.comp_apply, twistZero_of hη, map_mul, c, mapCoeff_of, integralTwist_of hη]

theorem here_T (m : Two.Maps E R d) {T : Two E R →+* Two E R} (hT : ∀ a, T (Two.of E R a) = Two.of E R (twI η a)) (a : E.𝔸 R) :
    m.here (E.twist η hη a) = T (m.here a) := by
  have i := RingHom.congr_fun (twR_C hη (G := G))
  simp only [RingHom.comp_apply] at i
  let F : E.𝔸 R →+* Bdry (diagonalIdeal E R) (elt E R) := m.here.comp (E.twist η hη)
  let F' : E.𝔸 R →+* Bdry (diagonalIdeal E R) (elt E R) := T.comp m.here
  have tw (x : Iwasawa R G) : F (algebraMap _ _ x) = Two.of E R (mapCoeff G PowerSeries.C (Edge.twist₀ η hη x)) := by
    show m.here (E.twist η hη (algebraMap _ _ x)) = _
    rw [Edge.twist_algebraMap, m.here_of]; rfl
  refine RingHom.congr_fun (Bdry.hom_ext (Bdry.ideal (diagonalIdeal E R) (elt E R)) (F := F) (F' := F') (fun x hx => ?_) (fun x => ?_)) a
  · rw [tw]
    have h1 : mapCoeff G PowerSeries.C (Edge.twist₀ η hη x) ∈ diagonalIdeal E R :=
      Two.Aux.map_I E R ▸ Ideal.mem_map_of_mem _ ((E.extends_twist η hη).le hx)
    have := Bdry.algebraMap_mem (k := 1) (I := diagonalIdeal E R) (T := elt E R) (by rw [pow_one]; exact h1)
    rwa [pow_one] at this
  · rw [tw, i]
    show _ = T (m.here (algebraMap _ _ x))
    rw [m.here_of, hT]

omit hη in
theorem small' (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) (g : G) :
    (((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) g).1 - 1 ∈ maximalIdeal (𝕆 R) := by
  simpa using map_nonunit (algebraMap R (𝕆 R)) _ (hη g)

theorem tw_eq0 : MC.tw η = Edge.twist₀ ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (small' hη) := by
  have s := MC.Det.tw_spec hη
  ext x
  refine Edge.iwasawa_hom_ext (maximalIdeal (𝕆 R)) (PComplete.mem_maximalIdeal p _) (F := MC.tw η)
    (F' := Edge.twist₀ ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (small' hη)) (fun g => ?_) (fun r => ?_) (fun g => ?_) x
  · rw [show Edge.twist₀ ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (small' hη) (of (𝕆 R) g) = _ from twist_of _ _ _ _ g]
    simpa using small' hη g
  · rw [show Edge.twist₀ ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (small' hη) (algebraMap (𝕆 R) _ r) = _ from (twist _ _ _ _).commutes r]
    exact s.1 r
  · rw [show Edge.twist₀ ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (small' hη) (of (𝕆 R) g) = _ from twist_of _ _ _ _ g, s.2.1]; rfl

theorem edge_T (m : Two.Maps E R d) {T : Two E R →+* Two E R}
    (hT : ∀ a, T (Two.of E R a) = Two.of E R (twI η a)) (a : Two E R) :
    m.edge (T a) = E.twist ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (small' hη) (m.edge a) := by
  set η' := (Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η
  have i := RingHom.congr_fun (inclusion_comp_integralTwist hη (G := G))
  have e0 := tw_eq0 hη (G := G)
  simp only [RingHom.comp_apply] at i
  let φ := (algebraMap (Iwasawa (𝕆 R) G) (E.𝔸 (𝕆 R))).comp ((Edge.twist₀ η' (small' hη)).comp (MC.inc R G))
  have le : (diagonalIdeal E R).map φ ≤ Bdry.ideal (E.I (𝕆 R)) (E.T (𝕆 R)) := by
    rw [← Ideal.map_map, ← Ideal.map_map, Two.Aux.map_inc]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.2 (E.extends_twist η' (small' hη)).le)
  let F : Two E R →+* E.𝔸 (𝕆 R) := m.edge.comp T
  let F' : Two E R →+* E.𝔸 (𝕆 R) := (E.twist η' (small' hη)).comp m.edge
  refine Two.Aux.hom_eq (I := diagonalIdeal E R) (T := elt E R) (J := Bdry.ideal (E.I (𝕆 R)) (E.T (𝕆 R))) le F F' (fun x => ?_) (fun x => ?_) a
  · show m.edge (T (Two.of E R x)) = _
    rw [hT, m.edge_of]
    show _ = algebraMap _ _ (Edge.twist₀ η' (small' hη) (MC.inc R G x))
    rw [← e0, ← i]; rfl
  · show E.twist η' (small' hη) (m.edge (Two.of E R x)) = _
    rw [m.edge_of, Edge.twist_algebraMap]; rfl

end ArtinAllFieldsProofs.ContinuationTwist.RulesTwistTwo
