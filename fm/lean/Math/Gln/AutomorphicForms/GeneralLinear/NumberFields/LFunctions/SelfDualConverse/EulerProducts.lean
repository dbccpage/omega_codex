import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.FactorsAtInfinity

open NumberField Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.QuarticTwistFamilies.EulerProductEquations
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison
open FactorsAtInfinity

variable {C E P : Type} [CommRing C] [TopologicalSpace C] [Fn C] [Field E] [NumberField E] {Ψ : C ≃+* ℂ} {π : P ≃ Pl E} {V : P → Prop} {W : Finset (Pl E)}
  {F F' : P → C → C} {A A' : Regular.Lists E}

omit [Fn C] in
theorem hasProd_iff (k : Iso Ψ) (hV : ∀ v, V v ↔ π v ∈ W) {G : P → C} {G' : Pl E → ℂ} (h : ∀ v, Ψ (G v) = G' (π v)) (x : C) :
    (∀ U ∈ 𝓝 x, ∃ (l : ℕ) (u : Fin l → P), ∀ (r : ℕ) (w : Fin r → P), Inj w → (∀ i, ¬ V (w i)) → (∀ j, V (u j) ∨ ∃ i, w i = u j) → (prod fun i => G (w i)) ∈ U) ↔
      HasProd (fun v : {v // v ∉ W} => G' v.1) (Ψ x) := by
  have hp {r : ℕ} (w : Fin r → P) : Ψ (prod fun i => G (w i)) = ∏ i, G' (π (w i)) := by simp only [AdelicTransferComparison.prod_eq, map_prod, h]
  show _ ↔ Tendsto (fun b : Finset {v // v ∉ W} => ∏ v ∈ b, G' v.1) atTop _
  rw [tendsto_atTop']
  constructor
  · intro H U hU
    obtain ⟨l, u, hu⟩ := H _ (k.1.continuousAt hU)
    refine ⟨(Finset.univ.image fun j => π (u j)).subtype _, fun b hb => ?_⟩
    have := hu _ (fun i => π.symm (b.equivFin.symm i).1.1)
      (fun i j e => b.equivFin.symm.injective (Subtype.ext (Subtype.ext (π.symm.injective e))))
      (fun i e => (b.equivFin.symm i).1.2 (by simpa using (hV _).1 e))
      (fun j => or_iff_not_imp_left.2 fun n => ⟨b.equivFin ⟨⟨π (u j), mt (hV _).2 n⟩, hb (by simp)⟩, by simp⟩)
    rw [Set.mem_preimage, hp] at this
    simp only [Equiv.apply_symm_apply] at this
    rwa [b.equivFin.symm.prod_comp fun v => G' v.1.1, Finset.prod_coe_sort b fun v => G' v.1] at this
  · intro H U hU
    obtain ⟨a, ha⟩ := H _ (k.2.continuousAt (x := Ψ x) (by rwa [Ψ.symm_apply_apply]))
    refine ⟨_, fun i => π.symm (a.equivFin.symm i).1.1, fun r w wi wV wu => ?_⟩
    have := ha (Finset.univ.map ⟨fun i => ⟨π (w i), mt (hV _).2 (wV i)⟩, fun i j e => wi i j (π.injective (congrArg Subtype.val e))⟩) fun v hv => by
      obtain e | ⟨i, e⟩ := wu (a.equivFin ⟨v, hv⟩)
      · exact (v.2 (by simpa using (hV _).1 e)).elim
      · exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, Subtype.ext ((congrArg π e).trans (by simp))⟩
    rw [Finset.prod_map] at this
    have e : Ψ.symm (Ψ (prod fun i => G (w i))) ∈ U := by rw [hp]; exact this
    rwa [Ψ.symm_apply_apply] at e

theorem eul (D : Dic Ψ) (hV : ∀ v, V v ↔ π v ∈ W) (L : Loc Ψ π F A) (s x : C) : Eul (nm π) V F s x ↔ Regular.HasPartialEulerProduct₂ W A (Ψ s) (Ψ x) :=
  hasProd_iff D.iso hV (G := fun v => Fn.inv (F v (pw (nat (nm π v)) (-s)))) (G' := fun v => ((A v).map fun z : ℂ => 1 - z * (RamanujanSelberg.q v : ℂ) ^ (-Ψ s)).prod⁻¹) (fun v => by
    rw [D.inv, L, D.pw _ _ (RamanujanSelberg.q (π v)) (Nat.cast_pos.2 (one_pos.trans (one_lt_norm _))) (by rw [nat_eq, map_natCast]; rfl), map_neg]) x

theorem exists_fun {p : (C → C) → Prop} {p' : (ℂ → ℂ) → Prop} (h : ∀ f g, (∀ x, Ψ (f x) = g (Ψ x)) → (p f ↔ p' g)) : (∃ f, p f) ↔ ∃ g, p' g :=
  ⟨fun ⟨f, a⟩ => ⟨fun z => Ψ (f (Ψ.symm z)), (h _ _ fun x => by rw [Ψ.symm_apply_apply]).1 a⟩,
    fun ⟨g, a⟩ => ⟨fun z => Ψ.symm (g (Ψ z)), (h _ _ fun x => by rw [Ψ.apply_symm_apply]).2 a⟩⟩
theorem all {p : C → Prop} {p' : ℂ → Prop} (h : ∀ x, p x ↔ p' (Ψ x)) : (∀ x, p x) ↔ ∀ z, p' z := (forall_congr' h).trans Ψ.surjective.forall.symm
theorem ex {p : C → Prop} {p' : ℂ → Prop} (h : ∀ x, p x ↔ p' (Ψ x)) : (∃ x, p x) ↔ ∃ z, p' z := (exists_congr h).trans Ψ.surjective.exists.symm
theorem map_nat (n : ℕ) : Ψ (nat n) = (n : ℝ) := by rw [nat_eq, map_natCast]; rfl
theorem map_one_sub (s : C) : Ψ (1 + -s) = 1 - Ψ s := by rw [map_add, map_one, map_neg, sub_eq_add_neg]

end EulerProductEquations
open GeneralLinearForms.RamanujanBridge FactorsAtInfinity EulerProductEquations in
theorem eulerProduct_functionalEquation_holds : EulerProductFunctionalEquation := by
  intro C E P _ _ _ _ _ Ψ π V W F F' A A' a a' D hV L L' ha
  refine ⟨exists_fun (Ψ := Ψ) fun f g h => and_congr (D.ent f g h) (and_congr
    (forall_real D fun x r e => exists_real D fun K K' e' => exists_congr fun n => all (Ψ := Ψ) fun s =>
      imp_congr (D.le _ _ _ _ (abs_re D s) e) (D.le _ _ _ _ ?_ ?_))
    (all (Ψ := Ψ) fun s => imp_congr (D.le _ _ _ _ (map_nat 3) (D.re s)) (ex (Ψ := Ψ) fun y =>
      and_congr (h s ▸ eul D hV L s _) (and_congr (eul D hV L' s y) ?_)))), fun b b' c N N' hb N0 hN =>
    and_congr Ψ.map_ne_zero_iff.symm (exists_fun (Ψ := Ψ) fun f g h => exists_fun (Ψ := Ψ) fun f' g' h' => and_congr (D.ent f g h) (and_congr (D.ent f' g' h') (and_congr
      (all (Ψ := Ψ) fun s => imp_congr (D.lt _ _ _ _ (map_nat 2) (D.re s)) (and_congr (h s ▸ eul D hV L s _) (h' s ▸ eul D hV L' s _)))
      (all (Ψ := Ψ) fun s => ?_))))⟩
  · rw [D.nrm, h]
  · rw [pow_eq, map_mul, map_pow, map_add, map_one, abs_im D, e']
    norm_cast
  · rw [← Ψ.injective.eq_iff, h, map_mul, ha, map_one_sub]
  · rw [← Ψ.injective.eq_iff, map_mul, map_mul, map_mul, map_mul, h, h', ha, hb, map_one_sub, D.pw _ _ _ N0 hN]

end GeneralLinearForms.QuarticTwistFamilies
