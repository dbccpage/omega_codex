import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SewingAllEdges
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.RelationsAlongTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SystemsAndMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.BasesAndQuotients

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over)
open AbsoluteGrothendieck.CurveGroupType (bs)

def edgeOrLegFlag {k n : ℕ} : Fin k ⊕ Fin n → GraphFlag k n
  | Sum.inl e => Sum.inl (e, false)
  | Sum.inr j => Sum.inr j

theorem xi_rep {k n : ℕ} {P : Type} [Group P] (s : Fin k → P) (η : Fin k ⊕ Fin n → P) (x : Fin k ⊕ Fin n) :
    flagElementsOfEdges s η (edgeOrLegFlag x) = η x := by
  rcases x with e | j <;> rfl

theorem surfaceSystem_fundamentalGroup_type : Type_Cut := by
  classical
  intro k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t hS hV hU
  obtain ⟨g, α', β', x, r, h1, h2, h3, h4, h5⟩ := exists_surface_generators_of_graphSystem hS (graphSystemRelations_systemOfGraphMap hV hU.2.1)
  refine ⟨g, α', β', x, ?_, h2, h4⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hS.1; omega⟩
  refine (CurveGroupType.SurfaceGroupStructure.as_bas F g m α' β' x).2 ⟨h1, fun P _ _ a => ?_⟩
  let Θ : {ψ : F →* P // IsLocallyConstant ψ} → Fin g ⊕ Fin g ⊕ Fin m → P := fun ψ j => ψ.1 (bs α' β' x j)
  have hΘ : Function.Injective Θ := fun ψ ψ' h => by
    have ka : ∀ j, α' j ∈ ψ.1.eqLocus ψ'.1 := fun j => congrFun h (.inl j)
    have kb : ∀ j, β' j ∈ ψ.1.eqLocus ψ'.1 := fun j => congrFun h (.inr (.inl j))
    obtain ⟨k1, k2⟩ := h5 _ ka kb (mem_of_surface_relation h1 ka kb fun j => congrFun h (.inr (.inr j)))
    exact Subtype.ext (hom_ext_of_graphSystem hV hU h3 ψ.2 ψ'.2 k1 k2)
  have := Finite.of_injective Θ hΘ
  obtain ⟨T, hT, hx⟩ := exists_solution_graphSystemRelations hS
  let Ξ : {ψ : F →* P // IsLocallyConstant ψ} × (Fin S.r → P) →
      (∀ v, Fin (S.gv v) → P) × (∀ v, Fin (S.gv v) → P) × (Fin k → P) × (T → P) := fun u =>
    let q : Fin (S.r + 1) → P := Fin.cons 1 u.2
    (fun v j => (q v)⁻¹ * u.1.1 (i v (α v j)) * q v, fun v j => (q v)⁻¹ * u.1.1 (i v (β v j)) * q v,
      fun e => (q (S.vt e))⁻¹ * u.1.1 (t e) * q (S.vo e),
      fun c => (q (S.vx (edgeOrLegFlag c.1)))⁻¹ * u.1.1 (i _ (y _ ⟨edgeOrLegFlag c.1, rfl⟩)) * q (S.vx (edgeOrLegFlag c.1)))
  have hΞ : Function.Surjective Ξ := by
    rintro ⟨a, b, s, c⟩
    obtain ⟨η, k1, k2⟩ := hx P a b s fun z => if h : z ∈ T then c ⟨z, h⟩ else 1
    obtain ⟨φ, l1, l2, l3⟩ := exists_graphMap_of_graphSystemRelations hV _ k1
    obtain ⟨⟨ψ, q⟩, m1, m2, m3, m4⟩ := (hU.2.2 P φ s l1 l2).exists
    have hq : (Fin.cons 1 (Fin.tail q) : Fin (S.r + 1) → P) = q := by
      rw [← show q 0 = 1 from m2, Fin.cons_self_tail]
    refine ⟨(⟨ψ, m1⟩, Fin.tail q), ?_⟩
    simp only [Ξ, hq, Prod.mk.injEq]
    have o : ∀ v d, (q v)⁻¹ * ψ (i v d) * q v = φ v d := fun v d => by rw [m3 v d]; group
    refine ⟨funext fun v => funext fun j => ?_, funext fun v => funext fun j => ?_, funext fun e => ?_,
      funext fun z => ?_⟩
    · exact (o _ _).trans (congrFun (congrFun (congrArg graphSystem₂.a l3) v) j)
    · exact (o _ _).trans (congrFun (congrFun (congrArg graphSystem₂.b l3) v) j)
    · rw [m4 e]; group
    · refine (o _ _).trans ((congrFun (congrArg graphSystem₂.ξ l3) (edgeOrLegFlag z.1)).trans ((xi_rep s η _).trans ?_))
      rw [k2 _ z.2, dif_pos z.2]
  have hc := Nat.card_le_card_of_surjective Ξ hΞ
  have h6 : Nat.card (∀ v, Fin (S.gv v) → P) = Nat.card P ^ ∑ v, S.gv v := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun v _ => by rw [Nat.card_fun, Nat.card_fin]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, h6] at hc
  simp only [Nat.card_fun, Nat.card_fin, ← pow_add] at hc
  have e1 : Nat.card T = T.card := by simp
  rw [e1, show ∑ v, S.gv v + (∑ v, S.gv v + (k + T.card)) = g + (g + m) + S.r by omega, pow_add] at hc
  have hb := hΘ.bijective_of_nat_card_le (by
    rw [Nat.card_fun, Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]
    exact Nat.le_of_mul_le_mul_right hc (pow_pos Nat.card_pos _))
  obtain ⟨ψ, hψ⟩ := hb.2 a
  exact ⟨ψ.1, ⟨ψ.2, fun j _ => congrFun hψ j⟩, fun ψ' h' => congrArg Subtype.val
    (hΘ (a₁ := ⟨ψ', h'.1⟩) ((funext fun j => h'.2 j (Finset.mem_univ _)).trans hψ.symm))⟩

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
