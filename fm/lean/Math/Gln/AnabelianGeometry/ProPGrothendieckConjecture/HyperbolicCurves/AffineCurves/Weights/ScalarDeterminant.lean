import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.CyclotomicCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.EvaluationIndependence

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {n : ℕ} {x : Fin n → Q} {ψ ψ' c c' : Q → ℂ_[p]} {u₀ : Q} {κ κ' : MulAut Q}
variable (p O x) in
def E1c : Prop := Fr p O x ∧ ∀ (ψ : Q → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ec O x ψ w) ∧ ec O x ψ w ∘ x = w
variable (O x ψ) in
def basisCocycle (b : Fin n) : Q → ℂ_[p] := ec O x ψ (Pi.single b 1)
variable (ψ u₀ κ c) in
def normalisedCocycleAction (u : Q) : ℂ_[p] := c (κ u) + (c u₀ - c (κ u₀)) / (ψ u₀ - 1) * (ψ u - 1)
variable (O x ψ u₀ κ) in
def cocycleActionMatrix₂ : Matrix (Fin n) (Fin n) ℂ_[p] := .of fun a b => normalisedCocycleAction ψ (basisCocycle O x ψ b) u₀ κ (x a)
variable (O ψ κ) in
def E1k : Prop := Continuous κ ∧ ∀ u ∈ O, κ u ∈ O ∧ ψ (κ u) = ψ u
theorem e1_z0 (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 := ⟨z.1, continuousOn_const, z.2.2.1, fun a ha b hb => ⟨(z.2.2.2 a ha b hb).1, by simp⟩⟩
theorem e1_one (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : c 1 = 0 := by simpa [z.2.2.1] using (z.2.2.2 1 O.one_mem 1 O.one_mem).2
theorem e1_sum {I : Type} [Fintype I] (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {e : I → Q → ℂ_[p]} (h : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (e i)) (a : I → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ fun u => ∑ i, a i * e i u :=
  ⟨z.1, continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h i).2.1, z.2.2.1, fun u hu v hv => ⟨(z.2.2.2 u hu v hv).1, by
    simp only [fun i => ((h i).2.2.2 u hu v hv).2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring⟩⟩
theorem e1_bd (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ψ - 1) := ⟨z.1, z.1.sub continuousOn_const, z.2.2.1, fun a ha b hb => ⟨(z.2.2.2 a ha b hb).1, by
  simp only [Pi.sub_apply, Pi.one_apply, (z.2.2.2 a ha b hb).1]; ring⟩⟩
theorem e1_comp (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (k : E1k O ψ κ) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (c ∘ κ) :=
  ⟨z.1, z.2.1.comp k.1.continuousOn fun u hu => (k.2 u hu).1, z.2.2.1, fun a ha b hb => ⟨(z.2.2.2 a ha b hb).1, by
    simp only [Function.comp, map_mul, (z.2.2.2 _ (k.2 a ha).1 _ (k.2 b hb).1).2, (k.2 a ha).2]⟩⟩
theorem isCocycle_normalisedCocycleAction (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (k : E1k O ψ κ) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (normalisedCocycleAction ψ c u₀ κ) := by
  convert d1_lin ((c u₀ - c (κ u₀)) / (ψ u₀ - 1)) (e1_bd z) (e1_comp z k) using 1
  exact funext fun u => add_comm _ _
theorem e1_gal (σ : padicAbsGaloisGroup p) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (e : ∀ u ∈ O, ψ' u = σ • ψ u) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' (σ • c) :=
  ⟨(z.1.const_smul σ).congr e, z.2.1.const_smul σ, by rw [e 1 O.one_mem, z.2.2.1, padicAbsGalois_smul_def, map_one], fun a ha b hb => by
    simp only [Pi.smul_apply, e a ha, e b hb, e _ (mul_mem ha hb), (z.2.2.2 a ha b hb).1, (z.2.2.2 a ha b hb).2, padicAbsGalois_smul_def, map_mul, map_add, and_self]⟩
theorem e1_pow (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (hu : u ∈ O) (e : ψ u = 1) (m : ℕ) : c (u ^ m) = m * c u := by
  induction m with
  | zero => simp [e1_one z]
  | succ m ih => rw [pow_succ', (z.2.2.2 u hu _ (pow_mem hu m)).2, ih, e]; push_cast; ring
theorem e1_ker (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (N : Subgroup Q) [N.Normal] [N.FiniteIndex] (h : ∀ u ∈ N, c u = 0) {u : Q} (hu : u ∈ O) (e : ψ u = 1) : c u = 0 := by
  have := h _ (N.pow_index_mem u)
  rw [e1_pow z hu e] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)
theorem e1_inj (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (N : Subgroup Q) [N.Normal] [N.FiniteIndex] (h : ∀ u ∈ N, c u = 0) (m : u₀ ∈ O) (ne : ψ u₀ ≠ 1) (h₀ : c u₀ = 0) : ∀ u ∈ O, c u = 0 := fun u hu => by
  have M := z.2.2.2
  have a := mul_mem m hu
  have b := mul_mem (inv_mem a) (mul_mem hu m)
  have e : ψ ((u₀ * u)⁻¹ * (u * u₀)) = 1 := by
    rw [(M _ (inv_mem a) _ (mul_mem hu m)).1, (M _ hu _ m).1, mul_comm (ψ u), ← (M _ m _ hu).1, ← (M _ (inv_mem a) _ a).1, inv_mul_cancel, z.2.2.1]
  have := (M _ a _ b).2
  rw [mul_inv_cancel_left, e1_ker z N h b e, (M _ hu _ m).2, (M _ m _ hu).2, h₀] at this
  exact (mul_eq_zero.1 (show (ψ u₀ - 1) * c u = 0 by linear_combination -this)).resolve_left (sub_ne_zero.2 ne)
omit [Fact p.Prime] in
theorem generator_mem_of_isFreeProPOn (f : Fr p O x) (i : Fin n) : x i ∈ O := let ⟨z, h, _⟩ := f.2.2; h i ▸ (z i).2
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem e1_in (f : Fr p O x) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (K : AddSubgroup ℂ_[p]) (cl : IsClosed (K : Set ℂ_[p])) (m : ∀ u ∈ O, ∀ a ∈ K, ψ u * a ∈ K) (h : ∀ i, c (x i) ∈ K) :
    ∀ u ∈ O, c u ∈ K := fun u hu =>
  e1_gen f ⟨⟨⟨{v : O | c v ∈ K}, fun {a b} ha hb => show c (a * b) ∈ K from (z.2.2.2 a a.2 b b.2).2 ▸ add_mem ha (m a a.2 _ hb)⟩, show c 1 ∈ K from e1_one z ▸ zero_mem K⟩, fun {a} ha => by
    have := (z.2.2.2 _ (inv_mem a.2) a a.2).2
    rw [inv_mul_cancel, e1_one z, eq_comm, add_eq_zero_iff_eq_neg] at this
    exact show c a.1⁻¹ ∈ K from this ▸ neg_mem (m _ (inv_mem a.2) _ ha)⟩ (cl.preimage z.2.1.domRestrict) (fun i v e => show c v ∈ K from e ▸ h i) ⟨u, hu⟩
theorem cocycle_ext_on_generators₂ (f : Fr p O x) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c') (h : ∀ i, c (x i) = c' (x i)) : ∀ u ∈ O, c u = c' u := fun u hu => by
  have := e1_in f (d1_lin (-1) z z') ⊥ isClosed_singleton (by simp) (by simp [h]) u hu
  simpa [neg_add_eq_zero] using this
variable (h : E1c p O x)
include h
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem e1_y (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (b : Fin n) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (basisCocycle O x ψ b) ∧ ∀ a, basisCocycle O x ψ b (x a) = (1 : Matrix _ _ ℂ_[p]) a b :=
  ⟨(h.2 ψ _ (e1_z0 z)).1, fun a => (congrFun (h.2 ψ _ (e1_z0 z)).2 a).trans (by rw [Pi.single_apply, Matrix.one_apply])⟩
theorem e1_rep (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : ∀ u ∈ O, c u = ∑ b, c (x b) * basisCocycle O x ψ b u :=
  cocycle_ext_on_generators₂ h.1 z (e1_sum (e1_z0 z) (fun b => (e1_y h z b).1) _) fun i => by simp [(e1_y h z _).2, Matrix.one_apply]
theorem e1_mv (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (k : E1k O ψ κ) (m : u₀ ∈ O) : cocycleActionMatrix₂ O x ψ u₀ κ *ᵥ (c ∘ x) = normalisedCocycleAction ψ c u₀ κ ∘ x := funext fun a => by
  simp only [Matrix.mulVec, dotProduct, cocycleActionMatrix₂, normalisedCocycleAction, Matrix.of_apply, Function.comp]
  rw [e1_rep h z _ (k.2 _ (generator_mem_of_isFreeProPOn h.1 a)).1, e1_rep h z _ (k.2 _ m).1, e1_rep h z _ m, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem e1_mul (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (k : E1k O ψ κ) (k' : E1k O ψ κ') (m : u₀ ∈ O) : cocycleActionMatrix₂ O x ψ u₀ (κ * κ') = cocycleActionMatrix₂ O x ψ u₀ κ' * cocycleActionMatrix₂ O x ψ u₀ κ := by
  ext a b
  refine .trans ?_ (congrFun (e1_mv h (isCocycle_normalisedCocycleAction (u₀ := u₀) (e1_y h z b).1 k) k' m) a).symm
  simp only [cocycleActionMatrix₂, normalisedCocycleAction, Matrix.of_apply, Function.comp, MulAut.mul_apply, (k'.2 _ m).2, (k'.2 _ (generator_mem_of_isFreeProPOn h.1 a)).2]
  ring
theorem basisCocycle_galois_smul (σ : padicAbsGaloisGroup p) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (e : ∀ u ∈ O, ψ' u = σ • ψ u) (b : Fin n) : ∀ u ∈ O, basisCocycle O x ψ' b u = σ • basisCocycle O x ψ b u :=
  cocycle_ext_on_generators₂ h.1 (e1_y h (e1_gal σ z e) b).1 (e1_gal σ (e1_y h z b).1 e) fun i => by
    rw [(e1_y h z b).2, (e1_y h (e1_gal σ z e) b).2, Matrix.one_apply]
    split_ifs <;> simp [padicAbsGalois_smul_def]
theorem det_cocycleActionMatrix_galois_smul (σ : padicAbsGaloisGroup p) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (e : ∀ u ∈ O, ψ' u = σ • ψ u) (k : E1k O ψ κ) (m : u₀ ∈ O) : (cocycleActionMatrix₂ O x ψ' u₀ κ).det = σ • (cocycleActionMatrix₂ O x ψ u₀ κ).det := by
  refine .trans (congrArg _ ?_) ((galoisExtendCompletion σ).map_det _).symm
  ext a b
  have xa := generator_mem_of_isFreeProPOn h.1 a
  show normalisedCocycleAction ψ' _ _ _ _ = σ • normalisedCocycleAction ψ _ _ _ _
  simp only [normalisedCocycleAction, padicAbsGalois_smul_def, map_add, map_mul, map_div₀, map_sub, map_one, basisCocycle_galois_smul h σ z e b _ m, basisCocycle_galois_smul h σ z e b _ (k.2 _ m).1, basisCocycle_galois_smul h σ z e b _ (k.2 _ xa).1, e _ m, e _ xa]
theorem det_cocycleActionMatrix_mem_closed_subfield (K : IntermediateField ℚ_[p] ℂ_[p]) (cl : IsClosed (K : Set ℂ_[p])) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (e : ∀ u ∈ O, ψ u ∈ K) (k : E1k O ψ κ) (m : u₀ ∈ O) : (cocycleActionMatrix₂ O x ψ u₀ κ).det ∈ K := by
  have y : ∀ b, ∀ u ∈ O, basisCocycle O x ψ b u ∈ K := fun b => e1_in h.1 (e1_y h z b).1 K.toSubfield.toAddSubgroup cl (fun u hu a ha => K.mul_mem (e u hu) ha) fun i => by
    rw [(e1_y h z b).2, Matrix.one_apply]
    split_ifs
    exacts [K.one_mem, K.zero_mem]
  rw [Matrix.det_apply']
  refine sum_mem fun s _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => ?_)
  have xa := generator_mem_of_isFreeProPOn h.1 (s i)
  exact add_mem (y _ _ (k.2 _ xa).1) (mul_mem (div_mem (sub_mem (y _ _ m) (y _ _ (k.2 _ m).1)) (sub_mem (e _ m) (one_mem _))) (sub_mem (e _ xa) (one_mem _)))
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem tendsto_det_cocycleActionMatrix_one {E : Type} {F : Filter E} {k : E → MulAut Q} (t : ∀ u, Tendsto (k · u) F (𝓝 u)) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (m : u₀ ∈ O) : Tendsto (fun s => (cocycleActionMatrix₂ O x ψ u₀ (k s)).det) F (𝓝 1) := by
  have y : ∀ b, ∀ u ∈ O, Tendsto (fun s => basisCocycle O x ψ b (k s u)) F (𝓝 (basisCocycle O x ψ b u)) := fun b u hu => ((e1_y h z b).1.2.1.continuousAt (h.1.1.mem_nhds hu)).tendsto.comp (t u)
  refine ((continuous_id.matrix_det).tendsto' 1 1 Matrix.det_one).comp (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_)
  have := (y b _ (generator_mem_of_isFreeProPOn h.1 a)).add ((((y b _ m).const_sub (basisCocycle O x ψ b u₀)).div_const (ψ u₀ - 1)).mul_const (ψ (x a) - 1))
  rwa [sub_self, zero_div, zero_mul, add_zero, (e1_y h z b).2] at this
omit h in
theorem det_cocycleActionMatrix_eq_pow_of_scalar {r : ℕ} (hr : 1 ≤ r) {x : Fin (r + 1) → Q} (h : E1c p O x) (N : Subgroup Q) [N.Normal] [N.FiniteIndex] (le : N ≤ O) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (k : E1k O ψ κ) (m : u₀ ∈ N) (ne : ψ u₀ ≠ 1)
    (e : ∀ u ∈ N, ψ' u = ψ u) {a : ℂ_[p]} (s : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair N ψ' c → CharacterCochainCondition N ψ' (c ∘ κ - a • c)) : (cocycleActionMatrix₂ O x ψ u₀ κ).det = a ^ r := by
  have n0 := sub_ne_zero.2 ne
  rw [← e1_sc hr a (fun i => (1 - a) / (ψ u₀ - 1) * (ψ (x i) - 1)) (basisCocycle O x ψ · u₀)]
  · congr 1
    ext i b
    obtain ⟨y1, y2⟩ := e1_y h z b
    obtain ⟨β, hβ⟩ := s _ (d1_mono le y1 e)
    have q : ∀ u ∈ N, (-((1 - a) / (ψ u₀ - 1) * basisCocycle O x ψ b u₀) • (ψ - 1) + (-a • basisCocycle O x ψ b + normalisedCocycleAction ψ (basisCocycle O x ψ b) u₀ κ)) u = 0 := fun u hu => by
      have q1 := hβ u hu
      have q2 := hβ u₀ m
      simp only [normalisedCocycleAction, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Function.comp, e _ hu, e _ m] at q1 q2 ⊢
      field_simp
      linear_combination (ψ u₀ - 1) * q1 - (ψ u - 1) * q2
    have := e1_inj (d1_lin _ (e1_bd z) (d1_lin _ y1 (isCocycle_normalisedCocycleAction y1 k))) N q (le m) ne (q _ m) _ (generator_mem_of_isFreeProPOn h.1 i)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, y2] at this
    simp only [cocycleActionMatrix₂, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    linear_combination this
  · have : ψ u₀ - 1 = ∑ b, (ψ (x b) - 1) * basisCocycle O x ψ b u₀ := e1_rep h (e1_bd z) _ (le m)
    rw [← div_mul_cancel₀ (1 - a) n0]
    nth_rw 5 [this]
    rw [Finset.mul_sum, div_mul_cancel₀ _ n0]
    exact Finset.sum_congr rfl fun i _ => by ring
end ProPGrothendieck.HyperbolicCurves
