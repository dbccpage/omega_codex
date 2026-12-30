import Gln.GaussianModel.AllRanks.MirrorAutomorphism.GenericCrossings
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.CrossingSymmetry
import Gln.GaussianModel.AllRanks.Descent.TwistedFrame

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far Sht

variable {τ : Scale} {L : Lin} [World L] [IsRich L] [HasCopies L] [Motives.HasReadings L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]
  (m : Mirror W n) (X : (Sht W n).Sub ι)

theorem emb_symm_apply : m.symm.isGeneric.emb (m.symm X) = m.isGeneric.emb X :=
  (m.symm.emb_apply X).trans (IsGeneric.emb_congr _ X _ m.model_symm_symm)

@[simp] theorem apply_symm_apply : m (m.symm X) = X := (m.isGeneric.emb.eq_iff).1 (by rw [emb_apply, emb_symm_apply])

@[simp] theorem symm_apply_apply : m.symm (m X) = X := (m.symm.isGeneric.emb.eq_iff).1 (by rw [emb_symm_apply, emb_apply])

@[simp] theorem symm_symm_apply : m.symm.symm X = m X := by rw [← m.symm_apply_apply X, m.symm.symm_apply_apply, apply_symm_apply]

theorem flow_act_apply (ξ : ℝ) {g} (lin : g ∈ linearGL n) :
    flow W n ξ (act W g (m X)) = m (flow W n (ξ + (absDet g).log) (act W (inverseTransposeOverField g) X)) := by
  let P ξ (g : linearGL n) d := ∀ {ι : Type} [Finite ι] (X : (Sht W n).Sub ι),
    flow W n ξ (act W g.1 (m X)) = m (flow W n (ξ + (absDet g.1).log + d) (act W (inverseTransposeOverField g.1) X))
  have mul {ξ g d ξ' g' d'} (h : P ξ g d) (h' : P ξ' g' d') : P (ξ + ξ') (g * g') (d + d') := fun X => by
    rw [Subgroup.coe_mul, ← flow_flow, ← act_act _ g.2 g'.2, ← act_flow, h', h, act_flow, flow_flow, act_act _ (inverseTransposeOverField_mem g.2) (inverseTransposeOverField_mem g'.2), map_mul, map_mul,
      Real.log_mul (absDet_pos _).ne' (absDet_pos _).ne']
    ring_nf
  lift g to linearGL n using lin
  have zero {d} (h : P 0 1 d) : d = 0 := by_contra fun ne => (exists_flow_ne W n ne).elim fun X e => e (by simpa using (h X).symm)
  obtain ⟨c, h⟩ := m.exists_twist
  choose f le h using fun ξ (g : linearGL n) => h ξ g.1 g.2
  have inv {ξ g d} (k : P ξ g d) : d + f (-ξ) g⁻¹ = 0 := zero (add_neg_cancel ξ ▸ mul_inv_cancel g ▸ @mul _ _ _ _ _ _ k (h (-ξ) g⁻¹) :)
  have neg ξ g : f ξ g ≤ 0 := not_lt.1 fun pos => by
    have pow (k : ℕ) : P (k • ξ) (g ^ k) (k • f ξ g) := by
      induction k with
      | zero => simp [P]
      | succ k i => rw [succ_nsmul, succ_nsmul, pow_succ]; exact mul i (h ξ g)
    obtain ⟨k, l⟩ := exists_lt_nsmul pos c
    linarith [inv (pow k), inv (h (k • ξ) (g ^ k)), le (k • ξ) (g ^ k)]
  rw [h, show f ξ g = 0 by linarith [neg ξ g, neg (-ξ) g⁻¹, inv (h ξ g)], add_zero]

theorem map_flow (ξ : ℝ) : m (flow _ n ξ X) = flow _ n ξ (m X) := by simpa using (m.flow_act_apply X ξ (one_mem _)).symm

theorem act_apply {g} (lin : g ∈ linearGL n) : act _ g (m X) = m (flow _ n (absDet g).log (act _ (inverseTransposeOverField g) X)) := by
  simpa using m.flow_act_apply X 0 lin

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P}
  (x : (Sht.line W n).Ext C) (v : C.Var)

theorem exists_function (c : x.emb.range ≤ v.const) (f : ∀ T ∈ (Sht.line W n).frames, x.frame T ∈ v.frames) {e : TwistFormula L n} {u S R} (b : IsUniformDisjointLabel u S R)
    (r : On S e.rel) : ∃ A, v.Subbundle₃ A ∧
      Tendsto (fun ξ => dist (v.val (x.pt ξ) A) (x.emb (m.symm (e.formulaMixtureVote u S (Sht.const _ n) ((Sht.model W n).kernelsAtFrequency ((twist n).1 *ᵥ ξ)))))) (cocompact _) (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, Φ, _, -⟩ := Curve.IsLine.exists_functionField m.symm.isGeneric.line m.symm.isGeneric.isFull_line 0
  have h : Descent.IsOver Φ.ext Φ.var := ⟨Φ.const_eq, fun _ m => Φ.frames_eq ▸ Set.mem_image_of_mem _ m, Φ.rational⟩
  obtain ⟨κ, M, B⟩ := exists_bounds e
  obtain ⟨A, ⟨a, -⟩, t⟩ := exists_limit (j := m.const) m.hasLang h Φ.world b r B
  obtain ⟨_, _, _, _, _, _, _, _, y, w, -, -, k⟩ := Descent.exists_over (Sht.line W n) (Sht.isGeneric W n).isFull_line
  obtain ⟨A, a, t⟩ := m.symm.isGeneric.exists_function h k a (Y := fun ξ => m.symm (value W u S e ξ)) (by simp only [emb_symm_apply, emb_value b r]; exact t)
  have s {ι : Type} [Finite ι] (X : (Sht W n).Sub ι) : (y.emb.transfer x.emb).restrict k.const_eq.le (y.emb X) = x.emb X := y.emb.transfer_apply x.emb
  have mem := (Sht.isGeneric W n).frame_mem 1
  obtain ⟨ρ, const, val, -⟩ := w.exists_hom_of_surjective v _ HaarGroup.Level.surjective_refl ((y.emb.transfer x.emb).restrict k.const_eq.le)
    (fun _ _ _ _ => c (x.emb.range_self _)) (k.rational 0) (v.rational_of_frame (x := x.pt 0) (f _ mem) (by simp [x.width_eq mem])
      fun ψ => x.K_about mem ψ 0 ▸ c (x.emb.range_self _)) fun w => by
    obtain ⟨T, m, w⟩ := (Sht.line W n).unbounded w
    exact ⟨_, k.frames T m, _, x.mem m, by rwa [y.width_eq m], by simp [x.width_eq m, y.width_eq m], fun ψ => by
      rw [x.K_about m, y.K_about m, s]; simp⟩
  refine ⟨_, (ρ.subbundle_emb_iff a.1).2 a, t.congr fun ξ => ?_⟩
  have e := val (w.field_tr (shift ξ) a.1)
  have tr : v.tr (shift ξ) (ρ.emb A) = ρ.emb (w.tr (shift ξ) A) := ρ.tr_eq (g := shift ξ) trivial a.1
  rw [← tr, v.val_tr _ _ (ρ.field a.1), w.val_tr _ _ a.1, ← map_smul, ← map_smul, shift_smul, add_zero] at e
  obtain ⟨Y, q⟩ := k.exists_val a.1 ξ
  rw [e, ← q, s, Emb.dist_eq, Emb.dist_eq, value]

theorem exists_twisted (h : Descent.IsOver x v) (w : Pos) : ∃ K : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋) → Ω.Sub Unit, (∀ E, v.field (K E)) ∧
    ∀ s : Finset _, ∀ δ > 0, ∀ᶠ ξ in cocompact _, ∃ Θ, IsPacking Θ ∧
      ∀ E ∈ s, dist (v.val (x.pt ξ) (K E)) (x.emb (turn Θ (m.symm ((Sht.model W n).kernelsAtFrequency ((twist n).1 *ᵥ ξ) w E)))) ≤ δ :=
  have twice (ξ : Fin n → 𝔸) : (twist n).1 *ᵥ (twist n).1 *ᵥ ξ = ξ := by simp
  (((Sht.isGeneric W n).map m.symm.emb).exists_twisted_functions h (tendsto_twist n) (fun _ _ _ _ b r =>
    (m.exists_function x v h.const_eq.ge h.frames b r).imp fun _ a =>
      ⟨a.1.1, by simpa only [Formula.map_formulaMixtureVote b r, Function.comp_def, twice] using a.2.comp (tendsto_twist n)⟩) w).imp
        fun _ a => ⟨a.1, fun s δ p => by simpa only [twice] using (tendsto_twist n).eventually (a.2 s δ p)⟩

end Grand.Mirror
