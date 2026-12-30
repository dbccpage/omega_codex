import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Existence

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps

variable {p : ℕ} [Fact p.Prime]

theorem magnus_length_one_add {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (i : Fin R) (u v : V) :
    μ (u * v) [i] = μ u [i] + μ v [i] := by
  rw [hμ.2.2.1 u v]
  simp only [wordSeriesMul]
  norm_num [Finset.sum_range_succ, hμ.2.1]
  try ring

theorem magnusCoordinate_basis_singleton {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (i j : Fin R) :
    μ (b j : V) [i] = if i = j then 1 else 0 := by
  rw [hμ.2.2.2 j]
  simp [wordSeriesOnePlusX]

theorem exists_magnus_coordinate_length_one_ne_zero {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g m R : ℕ}
    (α β : Fin g → V) (y : Fin (m + 1) → V) (hMS : MarkSys p α β y) (hm : 1 ≤ m)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]) (hb : IsFreeProPBasis p ⊤ R b)
    (hμ : IsMagnusSeries₂ p b μ) : ∃ i, μ (y 0) [i] ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h1p : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
  let P := Multiplicative (ZMod (p ^ 1))
  have hP : IsPGroup p P := IsPGroup.of_card (n := 1) (by
    rw [show Nat.card P = Nat.card (ZMod (p ^ 1)) from Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_zmod])
  let f : Fin (m + 1) → ZMod (p ^ 1) := fun c =>
    (if c = 0 then 1 else 0) - (if c = Fin.last m then 1 else 0)
  have hf0 : f 0 = 1 := by
    have : (0 : Fin (m + 1)) ≠ Fin.last m := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [f, this]
  have hrel : rel (fun _ : Fin g => (1 : P)) (fun _ => 1) (fun c => Multiplicative.ofAdd (f c)) = 1 := by
    unfold rel
    rw [List.prod_ofFn, List.prod_ofFn]
    simp only [mul_one, inv_one, Finset.prod_const_one, one_mul]
    rw [← ofAdd_sum]
    simp [f, Finset.sum_sub_distrib]
  obtain ⟨t, ⟨htl, -, -, hty⟩, -⟩ := hMS.2.2.2 P hP _ _ _ hrel
  let c : Fin R → ZMod (p ^ 1) := fun i => Multiplicative.toAdd (t (b i : V))
  let z : V → (Fin R → ZMod (p ^ 1)) := fun v i => PadicInt.toZModPow 1 (μ v [i])
  have hzc : Continuous z := continuous_pi fun i => (AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.cont_z p 1).comp (hμ.1 [i])
  let t' : V →* P := MonoidHom.mk' (fun v => Multiplicative.ofAdd (∑ i, z v i * c i)) (by
    intro u v
    simp only [z, magnus_length_one_add hμ, map_add, add_mul, Finset.sum_add_distrib, ofAdd_add])
  have ht'l : IsLocallyConstant (t' : V → P) := by
    have : (t' : V → P) = (fun w : Fin R → ZMod (p ^ 1) => Multiplicative.ofAdd (∑ i, w i * c i)) ∘ z := rfl
    rw [this]
    exact ((IsLocallyConstant.iff_continuous z).2 hzc).comp _
  have hbt : ∀ j, t' (b j : V) = t (b j : V) := by
    intro j
    simp [t', z, c, magnusCoordinate_basis_singleton hμ, apply_ite (PadicInt.toZModPow 1), ite_mul]
    rw [← ofAdd_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, ofAdd_toAdd]
  obtain ⟨f1, -, hu⟩ := hb P hP fun i => t (b i : V)
  have hc : Continuous (Subgroup.topEquiv (G := V)).toMonoidHom := continuous_subtype_val
  have e1 := (hu (t.comp (Subgroup.topEquiv (G := V)).toMonoidHom) ⟨htl.comp_continuous hc, fun i => rfl⟩).trans
    (hu (t'.comp (Subgroup.topEquiv (G := V)).toMonoidHom) ⟨ht'l.comp_continuous hc, fun i => hbt i⟩).symm
  have e2 := congrArg (fun T : (⊤ : Subgroup V) →* P => T ⟨y 0, Subgroup.mem_top _⟩) e1
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.topEquiv_apply] at e2
  rw [hty 0, hf0] at e2
  have e3 : t' (y 0) = 1 := by
    simp [t', z, hcon]
  rw [e3] at e2
  exact one_ne_zero (Multiplicative.ofAdd.injective (e2.trans ofAdd_zero.symm))

end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
