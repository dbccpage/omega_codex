import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q} {ψ c c' : Q → ℂ_[p]} {κ κ' : MulAut Q}
theorem dp_z0 (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 := ⟨h.1, continuousOn_const, h.2.2.1, fun a m b n => ⟨(h.2.2.2 a m b n).1, by simp⟩⟩
theorem dp_bd (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ψ - 1) := ⟨h.1, h.1.sub continuousOn_const, h.2.2.1, fun a m b n => ⟨(h.2.2.2 a m b n).1, by simp [(h.2.2.2 a m b n).1]; ring⟩⟩
theorem dp_sum {ι : Type} (s : Finset ι) (a : ι → ℂ_[p]) {e : ι → Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (k : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (e i)) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ fun u => ∑ i ∈ s, a i * e i u :=
  ⟨h.1, continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (k i).2.1, h.2.2.1, fun u m v n => ⟨(h.2.2.2 u m v n).1, by
    simp only [fun i => ((k i).2.2.2 u m v n).2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring⟩⟩
theorem dp_lin (a b : ℂ_[p]) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (k : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c') : NodalCurveWithGroup.IsCharacterCocyclePair O ψ fun u => a * c u - b * c' u :=
  ⟨h.1, (continuousOn_const.mul h.2.1).sub (continuousOn_const.mul k.2.1), h.2.2.1, fun u m v n => ⟨(h.2.2.2 u m v n).1, by
    simp only [(h.2.2.2 u m v n).2, (k.2.2.2 u m v n).2]; ring⟩⟩
theorem dp_comp (ch : SubgroupLayerCondition O) (k : Continuous κ) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ∘ κ) (c ∘ κ) :=
  have m : Set.MapsTo κ O O := fun u a => (ch κ k u).2 a
  ⟨h.1.comp k.continuousOn m, h.2.1.comp k.continuousOn m, by simp [h.2.2.1], fun u a v b => by simpa using h.2.2.2 _ (m a) _ (m b)⟩
theorem dp_gal {σ : ℂ_[p] →+* ℂ_[p]} (s : Continuous σ) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O (fun u => σ (ψ u)) fun u => σ (c u) :=
  ⟨s.comp_continuousOn h.1, s.comp_continuousOn h.2.1, by simp [h.2.2.1], fun u a v b => by simp [h.2.2.2 _ a _ b]⟩
theorem dp_one (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : c 1 = 0 := by simpa [h.2.2.1] using (h.2.2.2 1 O.one_mem 1 O.one_mem).2
theorem dp_inv (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {q : Q} (m : q ∈ O) : ψ q⁻¹ * ψ q = 1 ∧ c q⁻¹ = -(ψ q⁻¹ * c q) := by
  have := h.2.2.2 _ (inv_mem m) _ m
  rw [inv_mul_cancel, h.2.2.1, dp_one h] at this
  exact ⟨this.1.symm, by linear_combination -this.2⟩
variable (p O x) in
def dp_U : Prop := (∀ i, x i ∈ O) ∧ ∀ (ψ : Q → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ec O x ψ w) ∧ ec O x ψ w ∘ x = w ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → c ∘ x = w → Set.EqOn c (ec O x ψ w) O
variable (x ψ c) in
def dp_P : Fin r → ℂ_[p] := fun j => (ψ (x 0) - 1) * c (x j.succ) - (ψ (x j.succ) - 1) * c (x 0)
theorem actionMatrix_apply (j k) : mx O x κ ψ j k = dp_P x ψ (ec O x (ψ ∘ κ) (Pi.single k.succ 1) ∘ κ.symm) j := rfl
variable (U : dp_U p O x)
include U
theorem dp_ext (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (k : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c') (e : ∀ i, c (x i) = c' (x i)) : Set.EqOn c c' O :=
  ((U.2 ψ _ (dp_z0 h)).2.2 c h (funext e)).trans ((U.2 ψ _ (dp_z0 h)).2.2 c' k rfl).symm
theorem dp_val (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (w i) : ec O x ψ w (x i) = w i := congrFun (U.2 ψ w (dp_z0 h)).2.1 i
theorem dp_exp (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (m : u ∈ O) : c u = ∑ k, c (x k) * ec O x ψ (Pi.single k 1) u :=
  dp_ext U h (dp_sum _ _ h fun k => (U.2 ψ _ (dp_z0 h)).1) (fun i => by simp [dp_val U h, Pi.single_apply]) m
theorem dp_K (ch : SubgroupLayerCondition O) (k : Continuous κ) (h : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ∘ κ) c) : mx O x κ ψ *ᵥ dp_P x (ψ ∘ κ) c = (ψ (κ (x 0)) - 1) • dp_P x ψ (c ∘ κ.symm) := by
  have e : ∀ i, (ψ (κ (x 0)) - 1) * c (κ.symm (x i)) - c (x 0) * (ψ (x i) - 1) = ∑ k, dp_P x (ψ ∘ κ) c k * ec O x (ψ ∘ κ) (Pi.single k.succ 1) (κ.symm (x i)) := fun i => by
    have := dp_exp U (dp_lin (ψ (κ (x 0)) - 1) (c (x 0)) h (dp_bd h)) (u := κ.symm (x i)) ((ch κ k _).1 (by simpa using U.1 i))
    simp only [Fin.sum_univ_succ, Pi.sub_apply, Function.comp, MulEquiv.apply_symm_apply, Pi.one_apply] at this
    rw [this, mul_comm (c (x 0)), sub_self, zero_mul, zero_add]
    simp only [dp_P, Function.comp, mul_comm]
  ext j
  simp only [Matrix.mulVec, dotProduct, actionMatrix_apply, Pi.smul_apply, smul_eq_mul]
  have : ∀ a : Fin r → ℂ_[p], ∑ k, dp_P x ψ (ec O x (ψ ∘ κ) (Pi.single k.succ 1) ∘ κ.symm) j * a k = (ψ (x 0) - 1) * ∑ k, a k * ec O x (ψ ∘ κ) (Pi.single k.succ 1) (κ.symm (x j.succ)) -
      (ψ (x j.succ) - 1) * ∑ k, a k * ec O x (ψ ∘ κ) (Pi.single k.succ 1) (κ.symm (x 0)) := fun a => by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, dp_P, Function.comp]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, ← e, ← e, dp_P, Function.comp, Function.comp]
  ring
theorem dp_mul (ch : SubgroupLayerCondition O) (k : Continuous κ) (k' : Continuous κ') (l' : Continuous κ'.symm) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : mx O x κ ψ * mx O x κ' (ψ ∘ κ) = (ψ (κ (x 0)) - 1) • mx O x (κ * κ') ψ := by
  ext j i
  have z := dp_comp ch l' (U.2 _ (Pi.single i.succ 1) (dp_z0 (dp_comp ch k' (dp_comp ch k h)))).1
  rw [show ((ψ ∘ κ) ∘ κ') ∘ κ'.symm = ψ ∘ κ by ext; simp] at z
  exact congrFun (dp_K U ch k z) j
theorem dp_id (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : mx O x 1 ψ = (ψ (x 0) - 1) • (1 : Matrix _ _ _) := by
  ext j i
  have : ∀ w i, ec O x (ψ ∘ (1 : MulAut Q)) w ((1 : MulAut Q).symm (x i)) = w i := dp_val U h
  simp only [actionMatrix_apply, dp_P, Function.comp_apply, this]
  simp [Pi.single_apply, Matrix.one_apply]
theorem actionMatrix_conj_mul (ch : SubgroupLayerCondition O) (k : Continuous κ) (l : Continuous κ.symm) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {q : Q} (m : q ∈ O) (e : ψ ∘ MulAut.conj q = ψ) : mx O x (MulAut.conj q * κ) ψ = ψ q⁻¹ • mx O x κ ψ := by
  ext j i
  have z := dp_comp ch l (U.2 _ (Pi.single i.succ 1) (dp_z0 (dp_comp ch k h))).1
  rw [show (ψ ∘ κ) ∘ κ.symm = ψ by ext; simp] at z
  rw [Matrix.smul_apply, actionMatrix_apply, actionMatrix_apply, show ψ ∘ (MulAut.conj q * κ : MulAut Q) = ψ ∘ κ from congrArg (· ∘ κ) e]
  change dp_P x ψ ((ec O x (ψ ∘ κ) (Pi.single i.succ 1) ∘ κ.symm) ∘ (MulAut.conj q).symm) j = _
  generalize _ ∘ κ.symm = d at z
  have f : ∀ u ∈ O, d (q⁻¹ * u * q) = ψ q⁻¹ * (d u + d q * (ψ u - 1)) := fun u a => by
    rw [(z.2.2.2 _ (mul_mem (inv_mem m) a) _ m).2, (z.2.2.2 _ (inv_mem m) _ a).2, (z.2.2.2 _ (inv_mem m) _ a).1, (dp_inv z m).2]; ring
  simp only [dp_P, Function.comp, MulAut.conj_symm_apply, f _ (U.1 _), smul_eq_mul]
  ring
theorem actionMatrix_ringHom_comp (ch : SubgroupLayerCondition O) (k : Continuous κ) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {σ : ℂ_[p] →+* ℂ_[p]} (s : Continuous σ) (i j) : mx O x κ (fun u => σ (ψ u)) i j = σ (mx O x κ ψ i j) := by
  have z := dp_comp ch k h
  have := (U.2 _ (Pi.single j.succ 1) (dp_z0 (dp_gal s z))).2.2 _ (dp_gal s (U.2 _ (Pi.single j.succ 1) (dp_z0 z)).1) (funext fun a => by
    simp only [Function.comp_apply, dp_val U z, Pi.single_apply]; split_ifs <;> simp)
  have f : ∀ a, ec O x ((fun u => σ (ψ u)) ∘ κ) (Pi.single j.succ 1) (κ.symm (x a)) = σ (ec O x (ψ ∘ κ) (Pi.single j.succ 1) (κ.symm (x a))) :=
    fun a => (this ((ch κ k _).1 (by simpa using U.1 a))).symm
  simp only [actionMatrix_apply, dp_P, Function.comp_apply, f, map_sub, map_mul, map_one]
theorem coboundary_of_proportional_on_basis (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (i) (n : ψ (x i) ≠ 1) (e : ∀ j, (ψ (x i) - 1) * c (x j) = (ψ (x j) - 1) * c (x i)) : CharacterCochainCondition O ψ c := by
  have n' := sub_ne_zero.2 n
  refine ⟨c (x i) / (ψ (x i) - 1), fun u m => ?_⟩
  have := dp_ext U h (dp_lin (c (x i) / (ψ (x i) - 1)) 0 (dp_bd h) h) (fun j => by
    simp only [Pi.sub_apply, Pi.one_apply, zero_mul, sub_zero]; field_simp; linear_combination e j) m
  simpa using this
theorem dp_sc (ch : SubgroupLayerCondition O) (k : Continuous κ) (l : Continuous κ.symm) (e : ψ ∘ κ = ψ) (n : ψ (x 0) ≠ 1) {a : ℂ_[p]} (s : mx O x κ ψ = a • (1 : Matrix _ _ _)) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) :
    CharacterCochainCondition O ψ (c ∘ κ.symm - (a / (ψ (x 0) - 1)) • c) := by
  have n' := sub_ne_zero.2 n
  have z := dp_comp ch l h
  rw [show ψ ∘ κ.symm = ψ by ext u; simpa using (congrFun e (κ.symm u)).symm] at z
  have K := dp_K U ch k (e.symm ▸ h)
  rw [s, e, show ψ (κ (x 0)) = ψ (x 0) from congrFun e _, Matrix.smul_mulVec, Matrix.one_mulVec] at K
  refine coboundary_of_proportional_on_basis U (by convert dp_lin 1 (a / (ψ (x 0) - 1)) z h using 1; ext; simp) 0 n fun j => ?_
  rcases j.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
  · rfl
  have := congrFun K j
  simp only [dp_P, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this ⊢
  field_simp
  linear_combination -this
end
end ProPGrothendieck.HyperbolicCurves
