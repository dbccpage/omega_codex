import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerDualityCount.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.DualSelmerDimensionCount
open Module ArtinSoluble ArtinSoluble.Tate Selmer

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
  {A κ ι ι₁ ι₂ : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

set_option maxHeartbeats 1000000 in
theorem lift_of_dual' (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
    {ρ : MatRep K.toSubgroup ι κ} {ρ₁ : MatRep K.toSubgroup ι₁ κ} {ρ₂ : MatRep K.toSubgroup ι₂ κ}
    (hρ : ρ.IsRep A S) (hρ₁ : ρ₁.IsRep A S) (hρ₂ : ρ₂.IsRep A S)
    (j : (ι₁ → κ) →ₗ[κ] (ι → κ)) (q : (ι → κ) →ₗ[κ] (ι₂ → κ)) (hj : Function.Injective j) (hq : Function.Surjective q)
    (hex : LinearMap.range j = LinearMap.ker q)
    (hje : ∀ g x, j (ρ₁.lin g x) = ρ.lin g (j x)) (hqe : ∀ g x, q (ρ.lin g x) = ρ₂.lin g (q x))
    (jt : (ι → κ) →ₗ[κ] (ι₁ → κ)) (hjt : ∀ x y, j x ⬝ᵥ y = x ⬝ᵥ jt y)
    (L : Submodule κ (∀ i, ρ.localOneCocycles A (v i))) (L₂ : Submodule κ (∀ i, ρ₂.localOneCocycles A (v i)))
    (hL : ∀ x : ∀ i, ρ.localOneCocycles A (v i), (∀ i, (x i).1 ∈ ρ.localOneCoboundaries (v i)) → x ∈ L)
    (hqL : ∀ x₂ : ∀ i, ρ₂.localOneCocycles A (v i), x₂ ∈ L₂ ↔ ∃ x ∈ L, ∀ i, (x₂ i).1 = fun g => q ((x i).1 g))
    (hdual : ∀ y₁ ∈ (ρ₁.tate A).cocycles A S,
      (∀ (x₁ : ∀ i, ρ₁.localOneCocycles A (v i)), ∀ x ∈ L, (∀ i, (x i).1 = fun g => j ((x₁ i).1 g)) →
        ∑ i, pair A (x₁ i).1 (loc (v i) y₁) = 0) →
      ∃ y ∈ (ρ.tate A).cocycles A S, (∀ x ∈ L, ∑ i, pair A (x i).1 (loc (v i) y) = 0) ∧
        (fun g => jt (y g) - y₁ g) ∈ LinearMap.range (cobd (ρ₁.tate A).lin)) :
    ∀ h₂ ∈ ρ₂.cocycles A S, (∃ x₂ ∈ L₂, ∀ i, (x₂ i).1 = loc (v i) h₂) →
      ∃ h ∈ ρ.cocycles A S, (∃ x ∈ L, ∀ i, (x i).1 = loc (v i) h) ∧
        (fun g => q (h g) - h₂ g) ∈ LinearMap.range (cobd ρ₂.lin) := by
  have hρt := hρ.tate hS.pPlaces_subset
  have hρ₁t := hρ₁.tate hS.pPlaces_subset
  have hρ₂t := hρ₂.tate hS.pPlaces_subset
  have := finite_cocycles hK hS hρ
  have := finite_cocycles hK hS hρ₁
  have := finite_cocycles hK hS hρ₂
  have := finite_cocycles hK hS hρt
  have := finite_cocycles hK hS hρ₁t
  have := finite_cocycles hK hS hρ₂t
  have : ∀ i, FiniteDimensional κ (ρ.localOneCocycles A (v i)) := fun i => (hρ.isTate (v i)).finrank_contCocycles.1
  have hqt : ∀ x y, q x ⬝ᵥ y = x ⬝ᵥ adj q y := adj_spec q
  have hjte : ∀ g y, jt ((ρ.tate A).lin g y) = (ρ₁.tate A).lin g (jt y) := tate_adj (A := A) j hje jt hjt
  have hqte : ∀ g y, adj q ((ρ₂.tate A).lin g y) = (ρ.tate A).lin g (adj q y) := tate_adj (A := A) q hqe (adj q) hqt
  have hjts : Function.Surjective jt := surj_of_adj hj jt hjt
  have hexd : LinearMap.range (adj q) = LinearMap.ker jt := dual_exact j q hj hq hex jt hjt
  have hcard := card_exact j q hj hq hex
  obtain ⟨-, hjgq⟩ := ccMap_exact (A := A) (inertiaOff K.toSubgroup S) ρ₁ ρ ρ₂ j q hje hqe hj hex
  obtain ⟨hjg, -⟩ := ccMap_exact (A := A) (inertiaOff K.toSubgroup S) ρ₁ ρ ρ₂ j q hje hqe hj hex
  obtain ⟨hqtg, hqtjt⟩ := ccMap_exact (A := A) (inertiaOff K.toSubgroup S) (ρ₂.tate A) (ρ.tate A) (ρ₁.tate A)
    (adj q) jt hqte hjte (adj_injective hq) hexd
  obtain ⟨hjl, hjlq⟩ := locMap_exact (A := A) (v := v) ρ₁ ρ ρ₂ j q hje hqe hj hex
  set jg := ccMap A (inertiaOff K.toSubgroup S) ρ₁ ρ j hje
  set qg := ccMap A (inertiaOff K.toSubgroup S) ρ ρ₂ q hqe
  set jtg := ccMap A (inertiaOff K.toSubgroup S) (ρ.tate A) (ρ₁.tate A) jt hjte
  set qtg := ccMap A (inertiaOff K.toSubgroup S) (ρ₂.tate A) (ρ.tate A) (adj q) hqte
  set jl := locMap (A := A) (v := v) ρ₁ ρ j hje
  set ql := locMap (A := A) (v := v) ρ ρ₂ q hqe
  set L₁ := L.comap jl with hL₁def
  have hL₂ : L.map ql = L₂ := by
    ext x₂
    rw [hqL, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, fun i => rfl⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, funext fun i => Subtype.ext (e i).symm⟩
  have cL : finrank κ L = finrank κ L₂ + finrank κ L₁ := by
    rw [finrank_exact jl ql hjl hjlq L, hL₂]
  have hL₁ : ∀ x₁ : ∀ i, ρ₁.localOneCocycles A (v i), (∀ i, (x₁ i).1 ∈ ρ₁.localOneCoboundaries (v i)) → x₁ ∈ L₁ := by
    intro x₁ hx
    refine hL (jl x₁) fun i => ?_
    obtain ⟨a, ha⟩ := hx i
    refine ⟨j a, funext fun g => ?_⟩
    show _ = j ((x₁ i).1 g)
    rw [← ha, cobd_apply, cobd_apply, map_sub]
    exact congrArg (· - j a) (hje _ _).symm
  have hL₂b : ∀ x₂ : ∀ i, ρ₂.localOneCocycles A (v i), (∀ i, (x₂ i).1 ∈ ρ₂.localOneCoboundaries (v i)) → x₂ ∈ L₂ := by
    intro x₂ hx
    choose b hb using hx
    choose a ha using fun i => hq (b i)
    rw [hqL]
    refine ⟨fun i => ⟨cobd (ρ.loc (v i)).lin (a i), (hρ.isTate (v i)).cobd_mem (a i)⟩,
      hL _ fun i => ⟨a i, rfl⟩, fun i => ?_⟩
    rw [← hb i]
    funext g
    show (ρ₂.loc (v i)).lin g (b i) - b i = q ((ρ.loc (v i)).lin g (a i) - a i)
    rw [map_sub, ← ha i]
    exact congrArg (· - q (a i)) (hqe _ _).symm
  set Sel := L.comap (locAll S A v ρ)
  set Sel₁ := L₁.comap (locAll S A v ρ₁)
  set Sel₂ := L₂.comap (locAll S A v ρ₂)
  have hSel₁ : Sel.comap jg = Sel₁ := Submodule.ext fun _ => Iff.rfl
  have cSel : finrank κ Sel = finrank κ (Sel.map qg) + finrank κ Sel₁ := by
    rw [finrank_exact jg qg hjg hjgq Sel, hSel₁]
  have hle : Sel.map qg ≤ Sel₂ := by
    rintro _ ⟨h, hh, rfl⟩
    show ql (locAll S A v ρ h) ∈ L₂
    rw [← hL₂]
    exact Submodule.mem_map_of_mem hh
  set D := (L.map (pairAll hρ v)).dualCoannihilator.comap (locAll S A v (ρ.tate A))
  set D₁ := (L₁.map (pairAll hρ₁ v)).dualCoannihilator.comap (locAll S A v (ρ₁.tate A))
  set D₂ := (L₂.map (pairAll hρ₂ v)).dualCoannihilator.comap (locAll S A v (ρ₂.tate A))
  have hD₂ : D.comap qtg = D₂ := by
    ext y₂
    refine (mem_dualSelmerCondition hρ L (qtg y₂)).trans (Iff.trans ?_ (mem_dualSelmerCondition hρ₂ L₂ y₂).symm)
    constructor
    · intro H x₂ hx₂
      rw [← hL₂] at hx₂
      obtain ⟨x, hx, rfl⟩ := hx₂
      rw [← H x hx]
      exact Finset.sum_congr rfl fun i _ => pair_comp q (adj q) hqt (x i).1 (loc (v i) y₂.1)
    · intro H x hx
      rw [← H (ql x) (hL₂ ▸ Submodule.mem_map_of_mem hx)]
      exact Finset.sum_congr rfl fun i _ => (pair_comp q (adj q) hqt (x i).1 (loc (v i) y₂.1)).symm
  have hcobd : ∀ c : ι → κ, cobd (ρ.tate A).lin c ∈ (ρ.tate A).cocycles A S := fun c =>
    IsContCocycle.cobd (hρt.cont.orbit c) fun g hg => by
      rw [MatRep.lin_apply, hρt.unr g hg, Matrix.one_mulVec]
  have hD₁ : D.map jtg = D₁ := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      replace hy := (mem_dualSelmerCondition hρ L y).1 hy
      refine (mem_dualSelmerCondition hρ₁ L₁ _).2 fun x₁ hx₁ => ?_
      rw [← hy (jl x₁) hx₁]
      exact Finset.sum_congr rfl fun i _ => (pair_comp j jt hjt (x₁ i).1 (loc (v i) y.1)).symm
    · intro y₁ hy₁
      replace hy₁ := (mem_dualSelmerCondition hρ₁ L₁ y₁).1 hy₁
      obtain ⟨y, hyZ, horth, c₁, hc₁⟩ := hdual y₁.1 y₁.2 fun x₁ x hx e => hy₁ x₁ (by
        show jl x₁ ∈ L
        convert hx using 1
        exact funext fun i => Subtype.ext (e i).symm)
      obtain ⟨c, rfl⟩ := hjts c₁
      have m1 : (⟨y, hyZ⟩ : (ρ.tate A).cocycles A S) ∈ D := (mem_dualSelmerCondition hρ L ⟨y, hyZ⟩).2 horth
      have m2 : (⟨cobd (ρ.tate A).lin c, hcobd c⟩ : (ρ.tate A).cocycles A S) ∈ D :=
        (mem_dualSelmerCondition hρ L ⟨cobd (ρ.tate A).lin c, hcobd c⟩).2 fun x _ => Finset.sum_eq_zero fun i _ => by
          rw [loc_cobd]; exact (hρ.isTate (v i)).pair_cobd' (x i).2 c
      refine ⟨_, sub_mem m1 m2, ?_⟩
      refine Subtype.ext (funext fun g => ?_)
      have e := congrFun hc₁ g
      rw [cobd_apply] at e
      show jt (y g - ((ρ.tate A).lin g c - c)) = y₁.1 g
      rw [map_sub, map_sub, hjte, e]
      abel
  have cD : finrank κ D = finrank κ D₁ + finrank κ D₂ := by
    rw [finrank_exact qtg jtg hqtg hqtjt D, hD₁, hD₂]
  have c0 : finrank κ Sel + (Fintype.card σ + K.toSubgroup.index / 2) * Fintype.card ι = finrank κ D + finrank κ L :=
    finrank_condition hK hS hv hρ L hL
  have c1 : finrank κ Sel₁ + (Fintype.card σ + K.toSubgroup.index / 2) * Fintype.card ι₁ =
      finrank κ D₁ + finrank κ L₁ :=
    finrank_condition hK hS hv hρ₁ L₁ hL₁
  have c2 : finrank κ Sel₂ + (Fintype.card σ + K.toSubgroup.index / 2) * Fintype.card ι₂ =
      finrank κ D₂ + finrank κ L₂ :=
    finrank_condition hK hS hv hρ₂ L₂ hL₂b
  have hfin : finrank κ (Sel.map qg) = finrank κ Sel₂ := by
    rw [hcard, Nat.mul_add] at c0
    generalize (Fintype.card σ + K.toSubgroup.index / 2) * Fintype.card ι₁ = a at c0 c1
    generalize (Fintype.card σ + K.toSubgroup.index / 2) * Fintype.card ι₂ = b at c0 c2
    omega
  have heq : Sel.map qg = Sel₂ := Submodule.eq_of_le_of_finrank_eq hle hfin
  rintro h₂ hh₂ ⟨x₂, hx₂, e⟩
  have mem : (⟨h₂, hh₂⟩ : ρ₂.cocycles A S) ∈ Sel₂ := by
    show locAll S A v ρ₂ ⟨h₂, hh₂⟩ ∈ L₂
    convert hx₂ using 1
    exact funext fun i => Subtype.ext (e i).symm
  rw [← heq] at mem
  obtain ⟨h, hhS, hqh⟩ := mem
  refine ⟨h.1, h.2, ⟨locAll S A v ρ h, hhS, fun i => rfl⟩, ?_⟩
  have e2 : (fun g => q (h.1 g)) = h₂ := congrArg Subtype.val hqh
  rw [show (fun g => q (h.1 g) - h₂ g) = 0 from funext fun g => by rw [← e2, sub_self]; rfl]
  exact zero_mem _

end ArtinAllFieldsProofs.DualSelmerDimensionCount
