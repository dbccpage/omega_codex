import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.TriangularContraction
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.SectionBound

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP ValLat Classical PeriodBoundGradedLattices.Gd
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
open Vl
theorem transpose_mul_mul_eq_submatrix {k ι κ ι' κ' : Type} [CommRing k] [Fintype ι] [Fintype κ] (t : Matrix κ ι k) (f : κ' → κ) (g : ι' → ι) :
    (mx k f)ᵀ * (t * mx k g : Matrix κ ι' k) = t.submatrix f g := by ext; simp [Matrix.mul_apply, mx]
namespace UltrafilterModuleSystem
variable {S : UltrafilterModuleSystem b R G} {j : ℕ}
section
variable {V σ σ' κ ν ν' : Type} [Fintype V] [DecidableEq V] [Fintype σ] [Fintype σ'] [Fintype κ] [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
  (ψ : PolynomialModuleStructure V (R j) ν) (ψ' : PolynomialModuleStructure V (R j) ν') {e : V → ℕ} (n : V → ℕ) {m : ℕ} (w : Matrix ν' (Fin m) (R j))
theorem gen_le {θ : Matrix κ σ (MvPolynomial V (R j))} (d : ∀ i s v, (θ i s).degreeOf v ≤ e v) (x : (S.M j).Sub σ) :
    card ν' * lg (Val θ x ψ) ≤ card ν * (lg (Val θ x ψ') + card κ *
      (|(card ν' : ℝ) - ((∏ v, n v) * m : ℕ)| + (((∏ v, (n v + e v)) * m : ℕ) - S.rk (cyc Unit (n + e) ψ' w)))) := by
  have a := val_le (ψ := ψ) (x := x) (S.a j) d (le_refl (n + e))
  have c := (length_le_length_map_add_colength (S.mass j) _ _).trans (add_le_add_left (sub_length_mono (cyc_le (ψ := ψ') (x := x) d (le_refl (n + e)) w)) _)
  have r : card κ * S.rk (cyc Unit (n + e) ψ' w) ≤ S.rk (cyc κ (n + e) ψ' w) := by
    have := S.rk_bd fun _ : κ => cyc Unit (n + e) ψ' w
    rw [Finset.sum_const, nsmul_eq_mul, show (blockDiagonal fun _ : κ => cyc Unit (n + e) ψ' w) = (mx (R j) fun y : (Unit × ν') × κ => (y.2, y.1.2))ᵀ *
      (cyc κ (n + e) ψ' w * mx (R j) fun y : ((Unit × ExponentBox₅ (n + e)) × Fin m) × κ => ((y.2, y.1.1.2), y.1.2) : Matrix (κ × ν') _ (R j)) from by
        rw [transpose_mul_mul_eq_submatrix]; ext; simp [cyc, blockDiagonal_apply], Finset.card_univ] at this
    exact this.ge.trans ((S.rk_mul _ _).2.1.trans (S.rk_mul _ _).1)
  have u := sub_length_le_card (S.mass j) (Val θ x ψ)
  rw [length_copies_eq_card_mul, ← S.rk_eq] at c
  simp only [card_prod, card_pi, card_fin, Nat.cast_mul, Pi.add_apply] at c u ⊢
  have p := mul_le_mul (le_abs_self ((card ν' : ℝ) - (∏ v, n v : ℕ) * m)) u (sub_length_nonneg _) (abs_nonneg _)
  have a' := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) m)
  have c' := mul_le_mul_of_nonneg_left (c.trans (add_le_add_right (sub_le_sub_left r _) _)) (Nat.cast_nonneg (α := ℝ) (card ν))
  linarith
theorem val_cols (θ : Matrix κ σ (MvPolynomial V (R j))) (θ' : Matrix κ σ' (MvPolynomial V (R j))) (x : (S.M j).Sub σ) (y : (S.M j).Sub σ') :
    Val (fromCols θ θ') (x.oplus y : (S.M j).Sub _) ψ = Val θ x ψ ⊔ Val θ' y ψ := by
  have e : ∀ z : (σ ⊕ σ') × ν → (S.M j).W, act _ (atM ψ (fromCols θ θ')) z =
      act _ (atM ψ θ) (fun s => z (.inl s.1, s.2)) + act _ (atM ψ θ') fun s => z (.inr s.1, s.2) := fun z => by
    ext; simp [act_apply, Fintype.sum_prod_type, atM]
  refine le_antisymm ?_ (sup_le ?_ ?_) <;> rintro _ ⟨z, h, rfl⟩
  · rw [e]
    exact Submodule.add_mem_sup ⟨fun s => z (.inl s.1, s.2), Sub.mem_pi.2 fun q => (Sub.mem_pi.1 h q).1, rfl⟩
      ⟨fun s => z (.inr s.1, s.2), Sub.mem_pi.2 fun q => (Sub.mem_pi.1 h q).2, rfl⟩
  · exact ⟨fun s => s.1.elim (fun a => z (a, s.2)) 0, Sub.mem_pi.2 fun q => ⟨Sub.mem_pi.1 h q, y.1.zero_mem⟩,
      (e _).trans ((congrArg _ (map_zero _)).trans (add_zero _))⟩
  · exact ⟨fun s => s.1.elim 0 fun a => z (a, s.2), Sub.mem_pi.2 fun q => ⟨x.1.zero_mem, Sub.mem_pi.1 h q⟩,
      (e _).trans ((congrArg (· + _) (map_zero _)).trans (zero_add _))⟩
end
end UltrafilterModuleSystem
open UltrafilterModuleSystem in
theorem genM (hL : ModuleSystemLawsStatement) : GenericModularStatement := fun b R G _ _ S =>
  { ct := fun n en D ϱ m x h hm hx f => UltrafilterModuleSystem.ct (hL _ _ _ S) n en D ϱ m x h hm hx _ (fun _ _ _ => rfl) f
    gen := fun {V _ _ ι ι' κ ν ν'} e ψ ψ' θ θ' t t' s s' h ⟨n, m, w, g₁, g₂⟩ q q' => by
      have g := ExponentialSizeIndexSets.Lil.add (g₁.abs_le (f := fun j => |_|) (.of_forall fun _ => (abs_abs _).le)) g₂
      have Q : ∀ {ι : ExponentialSizeIndexSets b} (θ : Mat (fun j => MvPolynomial (V j) (R j)) κ ι) (t : Mat R (κ.mul ν) (ι.mul ν)) (s : Mat R (κ.mul ν') (ι.mul ν')),
          (∀ᶠ j in (b.U : Filter ℕ), (∀ a' a v, (θ j a' a).degreeOf v ≤ e j v) ∧ t j = atM (ψ j) (θ j) ∧ s j = atM (ψ' j) (θ j)) → S.AsymptoticMatrixCondition t → S.AsymptoticMatrixCondition s := by
        intro ι θ t s h q
        have z : (ι.mul ν').Sim (κ.mul ν') := ExponentialSizeIndexSets.Sim.mul (Tendsto.congr (fun j => by
          have := (ν.pos j).ne'
          simp only [card_prod, Nat.cast_mul]; field_simp) q.sim) (.refl _)
        refine z.isNegligibleSize (squeeze_zero' (.of_forall fun j => div_nonneg (by linarith [S.rk_le (s j)]) (Nat.cast_nonneg _)) (h.mono fun j a => ?_)
          (by simpa only [add_zero] using Tendsto.add (q.sim.symm.isNegligibleSize q) (g.add g)))
        have k := gen_le (S := S) (ψ j) (ψ' j) (n j) (w j) a.1 ⊤
        simp only [Val, cpS, Sub.pi_top, ← S.rk_eq, ← a.2.1, ← a.2.2] at k
        have := κ.pos j; have := ν.pos j; have := ν'.pos j
        simp only [card_prod, Nat.cast_mul (card _)]
        generalize |(_ : ℝ)| + (_ : ℝ) = E at k ⊢
        field_simp
        linarith
      have Qs := Q θ t s (h.mono fun _ a => ⟨fun a' c v => (a.1 a' v).1 c, a.2.1, a.2.2.2.1⟩) q
      have Qs' := Q θ' t' s' (h.mono fun _ a => ⟨fun a' c v => (a.1 a' v).2 c, a.2.2.1, a.2.2.2.2⟩) q'
      have vl : ∀ {ι ν : ExponentialSizeIndexSets b} {t : Mat R (κ.mul ν) (ι.mul ν)}, S.AsymptoticMatrixCondition t → ∀ x a, val ((S.op t (S.cp 1 x)).step a) = val (x.step a) := fun q x a => by
        rw [S.op_eq q]; exact (LengthPreservingMonotoneMap.hv _ _).trans (LengthPreservingMonotoneMap.hv _ _)
      refine ⟨Qs, Qs', fun x y => PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ (S.mass_N.trans S.mass_N.symm) (fun a => (vl q x a).trans (vl Qs x a).symm)
        (fun a => (vl q' y a).trans (vl Qs' y a).symm) fun a c => ?_⟩
      obtain ⟨u, f⟩ := (S.U ι).surj (x.step a)
      obtain ⟨u', f'⟩ := (S.U ι').surj (y.step c)
      rw [S.op_step q _ (S.step_copies_eq_class 1 x f).symm, S.op_step q' _ (S.step_copies_eq_class 1 y f').symm, S.op_step Qs _ (S.step_copies_eq_class 1 x f).symm,
        S.op_step Qs' _ (S.step_copies_eq_class 1 y f').symm, ← SupHomClass.map_sup, ← SupHomClass.map_sup]
      refine (le_of_tendsto_of_tendsto ((S.U _).tendsto_val _) (((S.U _).tendsto_val _).add g) (h.mono fun j a => ?_)).trans_eq (add_zero _)
      have k := gen_le (S := S) (ψ j) (ψ' j) (n j) (w j) (θ := fromCols (θ j) (θ' j)) (fun i s v => s.rec (a.1 i v).1 (a.1 i v).2)
        ((S.e (u j)).oplus (S.e (u' j)))
      simp only [val_cols] at k
      simp only [Pi.sup_apply, S.val_e, OrderIso.map_sup, S.e_mp, S.embed_copies_one_eq_pi, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, card_prod, Nat.cast_mul (card _)]
      have := κ.pos j; have := ν.pos j; have := ν'.pos j
      generalize |(_ : ℝ)| + (_ : ℝ) = E at k ⊢
      field_simp
      linarith }

end JetModuleSystems
