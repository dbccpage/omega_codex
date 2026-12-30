import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.NestedRadicals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.IteratedConstantTerm₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (blk_apply uni_add uni_qs map_uni cont_uni cont_blk)

def K0 {i l i' : ℕ} (h : i' ≤ i) (w : Blk i i' ⊕ Blk (i + l) i) : Prop := w ∈ Set.range (f0 (l := l) h)

theorem main : ConverseTheoremPreliminaries.St_base → AllBlockMatrixIdentities → ConstantTermTransitivity := by
  intro hb _ k _ _ _ i l i' Φ hi hc hQ h0 g
  have hi' : i' ≤ i := hi.le
  have ha : St_avg := hb.avg
  have hq : Continuous (qq i' : (Blk (i + l) i → Ad k) → Blk (i + l) i → Ad k) := continuous_pi fun p => by
    unfold qq
    split_ifs
    · exact continuous_const
    · exact continuous_apply p
  let H : (Blk i i' ⊕ Blk (i + l) i → Ad k) → ℂ := fun W => Φ (uni (W ∘ f0 hi') * uni (qq i' (W ∘ Sum.inr)) * g)
  have hH : Continuous H := hc.comp (((cont_uni.comp (continuous_pi fun q => continuous_apply (f0 hi' q))).mul
    (cont_uni.comp (hq.comp (continuous_pi fun p => continuous_apply (Sum.inr p))))).mul continuous_const)
  have hA : ∀ y : Blk i i' → Ad k, ct i Φ (bl (uni y) (1 : G k l) * g) =
      avg fun x : Blk (i + l) i → Ad k => H (Sum.elim y x ∘ ⇑(Equiv.refl (Blk i i' ⊕ Blk (i + l) i))) := by
    intro y
    let F : (Blk (i + l) i → Ad k) → ℂ := fun x => Φ (uni x * (bl (uni y) (1 : G k l) * g))
    have hFc : Continuous F := hc.comp (cont_uni.mul continuous_const)
    have hFp : Per F := by
      intro ξ x
      show Φ (uni (ra ξ + x) * _) = Φ (uni x * _)
      have e : (uni (ra ξ) : G k (i + l)) = rat (uni ξ) := (map_uni _ ξ).symm
      rw [uni_add, mul_assoc, e]
      exact hQ _ _ (uni_qs (by omega) ξ)
    have hs : Continuous fun x : Blk (i + l) i → Ad k => ss hi' y x :=
      continuous_pi fun p => (continuous_const.matrix_mul (cont_blk.comp hq)).matrix_elem p.1.1 p.1.2
    have h1 : ∀ x (q : Blk (i + l) i), ¬ q.1.1.val < i' → ss hi' y x q = 0 := by
      intro x q hq'
      simp only [ss, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun c _ => by rw [blk_apply, dif_neg (fun hh => hq' hh.1), zero_mul]
    have h2 : ∀ x x' : Blk (i + l) i → Ad k, (∀ q : Blk (i + l) i, ¬ q.1.1.val < i' → x q = x' q) →
        ss hi' y x = ss hi' y x' := by
      intro x x' hx
      have : qq i' x = qq i' x' := funext fun p => by
        unfold qq
        split_ifs with hp
        · rfl
        · exact hx p hp
      unfold ss
      rw [this]
    have hsh := GeneralLinearForms.Proofs₂.L_c69.shear ha (fun p : Blk (i + l) i => p.1.1.val < i') (ss hi' y) hs h1 h2 F hFc hFp
    calc ct i Φ (bl (uni y) (1 : G k l) * g) = avg F := rfl
      _ = avg (fun x => F (x + ss hi' y x)) := hsh.symm
      _ = _ := by
        congr 1
        funext x
        show Φ (uni (x + ss hi' y x) * (bl (uni y) (1 : G k l) * g)) = Φ (uni (nestedBlockEntries hi' y x) * uni (qq i' x) * g)
        rw [← mul_assoc, key hi' y x]
  simp only [hA]
  rw [← (ha k (Blk i i' ⊕ Blk (i + l) i)).sum _ _ (Equiv.refl _) H hH]
  let κ0 := K0 (l := l) hi'
  rw [GeneralLinearForms.Proofs₂.L_c69.split ha κ0 H hH]
  have hz : ∀ u, avg (fun v => H (GeneralLinearForms.Proofs₂.L_c69.J κ0 u v)) = 0 := by
    intro u
    let f1 : Blk (i + l) i' → {w // κ0 w} := fun q => ⟨f0 hi' q, q, rfl⟩
    have hf1 : Function.Injective f1 := fun q q' e => f0_inj hi' (congrArg Subtype.val e)
    have hJ1 : ∀ v, GeneralLinearForms.Proofs₂.L_c69.J κ0 u v ∘ f0 hi' = v ∘ f1 := fun v => funext fun q => by
      simp only [GeneralLinearForms.Proofs₂.L_c69.J, Function.comp_apply]
      rw [dif_pos ⟨q, rfl⟩]
    have hJ2 : ∀ v, qq i' (GeneralLinearForms.Proofs₂.L_c69.J κ0 u v ∘ Sum.inr) = qq i' (GeneralLinearForms.Proofs₂.L_c69.J κ0 u 0 ∘ Sum.inr) :=
      fun v => funext fun p => by
        unfold qq
        split_ifs with hp
        · rfl
        · have hn : ¬ κ0 (Sum.inr p) := by
            rintro ⟨q, hq'⟩
            have e := congrArg g0 hq'
            rw [g0_f0] at e
            have : q.1.1.val < i' := q.2.1
            rw [e] at this
            exact hp this
          simp only [GeneralLinearForms.Proofs₂.L_c69.J, Function.comp_apply, dif_neg hn]
    let h' := uni (qq i' (GeneralLinearForms.Proofs₂.L_c69.J κ0 u 0 ∘ Sum.inr)) * g
    calc avg (fun v => H (GeneralLinearForms.Proofs₂.L_c69.J κ0 u v))
        = avg (fun v => (fun w : Blk (i + l) i' → Ad k => Φ (uni w * h')) (v ∘ f1)) := by
          congr 1
          funext v
          show Φ (uni (GeneralLinearForms.Proofs₂.L_c69.J κ0 u v ∘ f0 hi') * uni (qq i' (GeneralLinearForms.Proofs₂.L_c69.J κ0 u v ∘ Sum.inr)) * g) = _
          rw [hJ1 v, hJ2 v, mul_assoc]
      _ = avg fun w : Blk (i + l) i' → Ad k => Φ (uni w * h') :=
          GeneralLinearForms.Proofs₂.L_c69.marg ha f1 hf1 _ (hc.comp (cont_uni.mul continuous_const))
      _ = ct i' Φ h' := rfl
      _ = 0 := congrFun h0 h'
  refine (congrArg avg (funext fun u => ?_)).trans (GeneralLinearForms.Proofs₂.L_c69.avg_zero _)
  exact hz u

end GeneralLinearForms.GodementJacquet.IteratedConstantTerm₂
