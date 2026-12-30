import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.LimitLatticeStatements

open Filter Topology Matrix Fintype
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem PP PP.Sub
namespace Wc
variable {A : Arith} {G : Type} [Fintype G]

theorem crossedProduct_mem_directSum_iff {U : G → A.M.Sub Unit} {x} : x ∈ (HarderNarasimhan.directSumSub U : A.M.Sub G).1 ↔ ∀ g, (fun _ : Unit => x g) ∈ (U g).1 := by
  have e : (HarderNarasimhan.directSumSub U : A.M.Sub G) = Finset.univ.inf fun j => (U j).comap (sel ℚ fun _ => j) :=
    (Finset.inf_univ_eq_iInf _).symm
  rw [e, coe_finsetInf, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun g => mem_comap_selection_iff
theorem directSum_eq_comap_pi (U : G → A.M.Sub Unit) :
    (HarderNarasimhan.directSumSub U : A.M.Sub G) = (Sub.pi U).comap (sel ℚ (Prod.snd : Unit × G → G)) :=
  Sub.ext fun x => by rw [crossedProduct_mem_directSum_iff, mem_comap_selection_iff, Sub.mem_pi]; rfl
theorem crossedProduct_directSum_eq_pi_map (U : G → A.M.Sub Unit) :
    (HarderNarasimhan.directSumSub U : A.M.Sub G) = (Sub.pi U).map (sel ℚ fun g : G => ((), g)) := by
  classical
  rw [directSum_eq_comap_pi]
  exact (map_eq_comap (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) _).symm
theorem crossedProduct_length_directSum (U : G → A.M.Sub Unit) : lg (HarderNarasimhan.directSumSub U : A.M.Sub G) = ∑ g, lg (U g) := by
  classical
  rw [← length_pi₂, crossedProduct_directSum_eq_pi_map]
  refine le_antisymm (length_map_le₆ _ _) ?_
  have := length_map_le₆ (sel ℚ (Prod.snd : Unit × G → G)) ((Sub.pi U).map (sel ℚ fun g : G => ((), g)) : A.M.Sub G)
  rw [Sub.map_map, sel_mul_sel_eq_sel_comp] at this
  have e : sel ℚ ((fun g : G => ((), g)) ∘ (Prod.snd : Unit × G → G)) = 1 := sel_id_eq_one
  rwa [e, Sub.map_one] at this

theorem exists_rows (b : Matrix G G ℂ) : ∃ c : Matrix (Fin b.rank) G ℂ, ∀ v, c *ᵥ v = 0 → b *ᵥ v = 0 := by
  classical
  let β := Module.finBasis ℂ (LinearMap.range b.mulVecLin)
  refine ⟨LinearMap.toMatrix' (β.equivFun.toLinearMap ∘ₗ b.mulVecLin.rangeRestrict), fun v hv => ?_⟩
  have h : β.equivFun (b.mulVecLin.rangeRestrict v) = 0 := by
    rw [← Matrix.toLin'_apply] at hv
    erw [Matrix.toLin'_toMatrix'] at hv
    exact hv
  exact congrArg Subtype.val (β.equivFun.map_eq_zero_iff.1 h)

theorem rows {P : Type} [Fintype P] (b : P → Matrix G G ℂ) : ∃ (m : ℕ) (b' : Matrix (Fin m) (G × (P × Bool)) ℝ),
    m ≤ 2 * ∑ p, (b p).rank ∧ ∀ (t : P → Matrix G G ℂ) (h : ℝ), (∀ p, CBdOn h (t p) (b p)) →
      ∀ v, b' *ᵥ v = 0 → euc _ (realMatrixOfComplexFamily t *ᵥ v) ≤ Real.exp (2 * h) * euc _ v := by
  choose c hc using fun p => exists_rows (b p)
  let e := Fintype.equivFin (Σ p, Fin (b p).rank × Bool)
  let d : Matrix (Σ p, Fin (b p).rank × Bool) (G × (P × Bool)) ℝ :=
    fun q => realMatrixOfComplexFamily (fun _ : P => c q.1) (q.2.1, q.1, q.2.2)
  refine ⟨_, fun i => d (e.symm i), by simp [Finset.mul_sum, mul_comm], fun t h ht v hv => ?_⟩
  rw [euclideanForm_eq_sum_normSq_complexVector, euclideanForm_eq_sum_normSq_complexVector, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [complexVector_realMatrixOfComplexFamily_mulVec]
  refine ht p _ (hc p _ (funext fun i => ?_))
  have key : ∀ s, realOrImaginaryPart s ((c p *ᵥ cx v p) i) = 0 := fun s => by
    have := congrFun hv (e ⟨p, i, s⟩)
    rw [← realMatrixOfComplexFamily_mulVec (fun _ : P => c p) v i p s]
    simpa [mulVec, d] using this
  exact Complex.ext (key false) (key true)

variable [Group G]
theorem rightTranslationMatrix_mulVec {R : Type} [CommRing R] (k : G) (v : G → R) (g) : (rightTranslationMatrix₂ R k *ᵥ v) g = v (g * k) := by
  simp only [rightTranslationMatrix₂, mulVec, dotProduct]
  rw [Finset.sum_eq_single (g * k) (fun b _ hb => by simp [hb.symm]) (by simp)]
  simp
omit [Fintype G] in
theorem rightTranslationMatrix_eq_selection (k : G) : rightTranslationMatrix₂ ℚ k = sel ℚ fun g => g * k := by
  ext g g'; by_cases e : g * k = g' <;> simp [rightTranslationMatrix₂, sel, e, @eq_comm _ g']
theorem subAction_mul (g h : GG Name) (S : A.M.Sub Unit) : mvS (g * h) S = mvS g (mvS h S) := A.act.mul g h Unit S
theorem subAction_mem_steps (g : GG Name) {U : A.M.Sub Unit} : U ∈ A.steps → mvS g U ∈ A.steps
  | ⟨x, a, hx, e⟩ => ⟨_, a, hx.move g.2, e ▸ A.act_F g x a hx⟩
end Wc

open Wc in
theorem limitLatticeCrossStatement_holds (h : Head) : LimitLatticeCrossStatement := fun {A} dg {G} _ _ π =>
  { hom := ⟨⟨⟨⟨ioG π, fun S S' => by
        simp only [ioG, mvS, crossedProduct_directSum_eq_pi_map, Hom.app_sup]
        exact (congrArg _ (pi_sup _ _)).trans (Sub.map_sup _ _ _)⟩, fun S S' => by
        simp only [ioG, mvS, directSum_eq_comap_pi, Hom.app_inf]
        exact (congrArg _ (pi_inf _ _)).trans (Sub.comap_inf _ _ _)⟩, by
        simp only [ioG, mvS, directSum_eq_comap_pi, Hom.app_top]
        exact (congrArg _ pi_top).trans (Sub.comap_top _), by
        simp only [ioG, mvS, crossedProduct_directSum_eq_pi_map, Hom.app_bot]
        exact (congrArg _ pi_bot).trans (Sub.map_bot _)⟩, fun _ => rfl⟩
    lg := fun S => by simp [ioG, crossedProduct_length_directSum, mvS, A.act_length]
    word := fun S hS => Arith.word_tensorDirectSum fun _ => Arith.word_act _ hS
    deg := fun U hU => by
      have T := (h.2.2.2 A dg).1
      rw [ioG, T.deg_dsum _ fun g => Arith.word_step (subAction_mem_steps _ hU)]
      have : ∑ _g : G, (-1 : ℝ) ≤ ∑ g, dg.deg (mvS (π g) U) := Finset.sum_le_sum fun g _ =>
        le_trans (by linarith [Real.log_two_lt_d9]) (T.deg_step _ (subAction_mem_steps _ hU))
      simpa using this
    prm := fun k S => Sub.ext fun y => by
      rw [rightTranslationMatrix_eq_selection, mem_map_selection_iff]
      simp only [ioG, crossedProduct_mem_directSum_iff, ← subAction_mul, ← map_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩ g
        exact hx _
      · intro hy
        refine ⟨fun g => y (g * k⁻¹), fun g => by simpa using hy (g * k⁻¹), funext fun g => by simp⟩
    tame := fun k => ⟨fun v _ => by
        simp only [rightTranslationMatrix_mulVec, mul_zero, Real.exp_zero, one_mul]
        exact (Equiv.sum_comp (Equiv.mulRight k) fun g => ‖v g‖ ^ 2).le, by
        intro _
        ext g g'
        have := rightTranslationMatrix_mulVec k⁻¹ (fun a => rightTranslationMatrix₂ ℂ k a g') g
        rw [mul_apply]
        refine this.trans ?_
        simp [rightTranslationMatrix₂, one_apply]⟩
    cast := fun k => by ext g g'; simp only [rightTranslationMatrix₂, map_apply]; split_ifs <;> simp
    rows := rows }

end HeightLimitLattices
