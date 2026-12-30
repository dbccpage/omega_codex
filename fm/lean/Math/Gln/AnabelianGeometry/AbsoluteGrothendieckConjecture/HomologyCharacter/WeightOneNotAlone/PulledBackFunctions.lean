import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F]

theorem mem_polynomial_degree_three_of_cocycle (N : Subgroup G) (q A B : G → ℂ_[p]) (hc : Continuous q) (h0 : ∀ y : G, y ∉ N → q y = 0)
    (hq : ∀ u ∈ N, ∀ v ∈ N, q (u * v) = q u + q v + A u * B v)
    (hB : ∀ u ∈ N, ∀ v ∈ N, B (u * v) = B u + B v) : q ∈ Pol p N 3 := by
  refine ⟨hc, fun l hl hlen y => ?_⟩
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hlen
  have ha : a ∈ N := hl a (by simp)
  have hb : b ∈ N := hl b (by simp)
  have hd : c ∈ N := hl c (by simp)
  simp only [dif, mul_one, one_mul, mul_assoc]
  by_cases hy : y ∈ N
  · have e1 := hq a ha _ (N.mul_mem hb (N.mul_mem hd hy))
    have e2 := hq a ha _ (N.mul_mem hd hy)
    have e3 := hq a ha _ (N.mul_mem hb hy)
    have e4 := hq a ha _ hy
    have e5 := hB b hb _ (N.mul_mem hd hy)
    have e6 := hB b hb _ hy
    linear_combination e1 - e2 - e3 + e4 + A a * (e5 - e6)
  · have hz : ∀ u ∈ N, ∀ w : G, w ∉ N → u * w ∉ N := fun u hu w hw h =>
      hw ((N.mul_mem_cancel_left hu).1 h)
    rw [h0 _ (hz a ha _ (hz b hb _ (hz c hd _ hy))), h0 _ (hz b hb _ (hz c hd _ hy)),
      h0 _ (hz a ha _ (hz c hd _ hy)), h0 _ (hz c hd _ hy), h0 _ (hz a ha _ (hz b hb _ hy)),
      h0 _ (hz b hb _ hy), h0 _ (hz a ha _ hy), h0 _ hy]
    ring

open Classical in
def tw_pull (pr : G →* F) (V : Subgroup F) (ψ : V → ℂ_[p]) : G → ℂ_[p] :=
  fun y => if h : pr y ∈ V then ψ ⟨pr y, h⟩ else 0

theorem tw_pull_in (pr : G →* F) (V : Subgroup F) (ψ : V → ℂ_[p]) {y : G} (h : pr y ∈ V) :
    tw_pull p pr V ψ y = ψ ⟨pr y, h⟩ := dif_pos h

theorem tw_pull_out (pr : G →* F) (V : Subgroup F) (ψ : V → ℂ_[p]) {y : G} (h : pr y ∉ V) :
    tw_pull p pr V ψ y = 0 := dif_neg h

theorem tw_pull_cont [IsTopologicalGroup F] (pr : G →* F) (hpr : Continuous pr) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (ψ : V → ℂ_[p]) (hc : Continuous ψ) : Continuous (tw_pull p pr V ψ) := by
  let U : Set G := {y | pr y ∈ V}
  have hUo : IsOpen U := hV.preimage hpr
  have hUc : IsOpen Uᶜ := ((Subgroup.isClosed_of_isOpen V hV).preimage hpr).isOpen_compl
  have hon : ContinuousOn (tw_pull p pr V ψ) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hc.comp ((hpr.comp (continuous_subtype_val (p := fun y : G => y ∈ U))).subtype_mk
      (fun y : U => (show pr (y : G) ∈ V from y.2)))).congr fun y => ?_
    exact (tw_pull_in p pr V ψ (show pr (y : G) ∈ V from y.2)).symm
  have hoff : ContinuousOn (tw_pull p pr V ψ) Uᶜ :=
    (continuousOn_const (c := (0 : ℂ_[p]))).congr (fun y hy => tw_pull_out p pr V ψ hy)
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · exact hon.continuousAt (hUo.mem_nhds hy)
  · exact hoff.continuousAt (hUc.mem_nhds hy)

theorem tw_pull_pol [IsTopologicalGroup F] (pr : G →* F) (hpr : Continuous pr) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (ψ : V → ℂ_[p]) (A B : F → ℂ_[p]) (hc : Continuous ψ)
    (hq : ∀ u v : V, ψ (u * v) = ψ u + ψ v + A u * B v)
    (hB : ∀ u v : F, B (u * v) = B u + B v) : tw_pull p pr V ψ ∈ Pol p (V.comap pr) 3 := by
  refine mem_polynomial_degree_three_of_cocycle p _ _ (fun y => A (pr y)) (fun y => B (pr y)) (tw_pull_cont p pr hpr V hV ψ hc)
    (fun y hy => tw_pull_out p pr V ψ hy) (fun u hu v hv => ?_) (fun u _ v _ => by
      simp only [map_mul, hB])
  have hu' : pr u ∈ V := hu
  have hv' : pr v ∈ V := hv
  have huv : pr (u * v) ∈ V := (V.comap pr).mul_mem hu hv
  rw [tw_pull_in p pr V ψ hu', tw_pull_in p pr V ψ hv', tw_pull_in p pr V ψ huv]
  have e : (⟨pr (u * v), huv⟩ : V) = ⟨pr u, hu'⟩ * ⟨pr v, hv'⟩ := Subtype.ext (map_mul pr u v)
  rw [e, hq]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
