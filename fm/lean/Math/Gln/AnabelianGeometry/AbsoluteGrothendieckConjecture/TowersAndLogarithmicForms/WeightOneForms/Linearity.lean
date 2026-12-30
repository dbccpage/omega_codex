import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.FormTransportLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Coordinates

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gaussField_ev_forall {n : ℕ} {G : GaussField₂ p n} {h : ℕ} {Q : Fin h → G.De → Prop} (hQ : ∀ i, G.HoldsOnOpenGaussSubgroup (Q i)) :
    G.HoldsOnOpenGaussSubgroup fun σ => ∀ i, Q i σ := by
  classical
  choose S hS hQ using hQ
  refine ⟨Finset.univ.biUnion S, fun s hs => ?_, fun σ hσ i => hQ i σ fun s hs => hσ s ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs
    exact hS i s hi
  · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hs⟩

theorem gHom_of_forall_coord {n : ℕ} {G : GaussField₂ p n} {h : ℕ} {P : G.De → Fin h → ℤ_[p]}
    (hP : ∀ i, G.IsContinuousHomOnOpenSubgroup fun σ => ![P σ i]) : G.IsContinuousHomOnOpenSubgroup P := by
  classical
  choose S hS hadd hev using hP
  have hm : ∀ i, ∀ s ∈ S i, s ∈ Finset.univ.biUnion S := fun i s hs =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hs⟩
  refine ⟨Finset.univ.biUnion S, fun s hs => ?_, fun σ τ hσ hτ => funext fun i => ?_, fun k => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs
    exact hS i s hi
  · exact congrFun (hadd i σ τ (fun s hs => hσ s (hm i s hs)) fun s hs => hτ s (hm i s hs)) 0
  · exact gaussField_ev_forall fun i => gaussField_ev_mono (hev i k) fun σ hσ => hσ 0

theorem gHom_and_frm_hy_of_matrix (hH : EtaExistsUnique p) {n : ℕ} {G : GaussField₂ p n} {R h : ℕ} {P0 : G.De → Fin R → ℤ_[p]} (h0 : G.IsContinuousHomOnOpenSubgroup P0)
    (M : Fin R → Fin h → ℤ_[p]) {P : G.De → Fin h → ℤ_[p]} (hP : G.HoldsOnOpenGaussSubgroup fun σ => ∀ i, P σ i = ∑ j, P0 σ j * M j i) :
    G.IsContinuousHomOnOpenSubgroup P ∧ ∀ (c : Fin h → ℂ_[p]) (k : Fin n),
      G.frm c (fun i => G.hy P i k) = G.frm (fun j => form c (M j)) fun j => G.hy P0 j k := by
  let π : (Fin R → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) := Matrix.vecMulLinear (Matrix.of M)
  have hπ : ∀ a i, π a i = ∑ j, a j * M j i := fun a i => rfl
  obtain ⟨h1, h2⟩ := ((hH n R G).2.1 P0 h0).2.2.2.1 h π
  obtain ⟨h3, h4⟩ := ((hH n h G).2.1 _ h1).2.1 P (gaussField_ev_mono hP fun σ hσ => funext fun i => by rw [hσ i, hπ])
  refine ⟨h3, fun c k => ?_⟩
  simp only [h4, h2, hπ, GaussField₂.frm, form, GaussField₂.zp, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, RingHom.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

variable {KK Γ : Type} [Field KK] [Algebra (Qb p) KK] {x : KK} {act : Γ → KK → KK} {Q : Set Γ}

theorem logFormPullbackAt_sum (hH : EtaExistsUnique p) {R m : ℕ} {P0 : Γ → Fin R → ℤ_[p]} {a : Fin R → Fin m → ℂ_[p]}
    {g : Fin m → KK} (ha : ∀ j, LogFormPullbackAt p x act Q ![1] (fun v => ![P0 v j]) (a j) g) (c : Fin R → ℂ_[p]) :
    LogFormPullbackAt p x act Q c P0 (fun i => ∑ j, c j * a j i) g := by
  classical
  intro n G io q L x0 F hL D hs hx hxL hD hEv
  have H := fun j => ha j n G io q L x0 F hL D hs hx hxL hD hEv
  have h0 : G.IsContinuousHomOnOpenSubgroup fun σ => P0 (q σ) := gHom_of_forall_coord fun j => (H j).1
  refine ⟨h0, fun k => ?_⟩
  have e : ∀ j, G.hy (fun σ => P0 (q σ)) j k * G.θ k = (∑ i, G.io (a j i) * io (g i)) * D k (io x) := fun j => by
    rw [← (H j).2 k, (gHom_and_frm_hy_of_matrix hH h0 (fun j' _ => if j' = j then 1 else 0) (P := fun σ => ![P0 (q σ) j])
      (gaussField_ev_mono hEv fun σ _ i => by simp)).2]
    simp [GaussField₂.frm, form, apply_ite (GaussFieldAbelConverse.zc p), apply_ite G.io]
  simp only [GaussField₂.frm, Finset.sum_mul, mul_assoc, e, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem logFormPullbackAt_matrix_iff (hH : EtaExistsUnique p) {R h m m0 : ℕ} {P0 : Γ → Fin R → ℤ_[p]} {P : Γ → Fin h → ℤ_[p]}
    (M : Fin R → Fin h → ℤ_[p]) (hP : ∀ v ∈ Q, ∀ i, P v i = ∑ j, P0 v j * M j i) {c0 : Fin R → ℂ_[p]}
    {a0 : Fin m0 → ℂ_[p]} {g0 : Fin m0 → KK} (h0 : LogFormPullbackAt p x act Q c0 P0 a0 g0) (c : Fin h → ℂ_[p])
    (a : Fin m → ℂ_[p]) (g : Fin m → KK) :
    LogFormPullbackAt p x act Q c P a g ↔ LogFormPullbackAt p x act Q (fun j => form c (M j)) P0 a g := by
  refine ⟨fun H => ?_, fun H => ?_⟩ <;> intro n G io q L x0 F hL D hs hx hxL hD hEv <;>
    have h1 := (h0 n G io q L x0 F hL D hs hx hxL hD hEv).1 <;>
    have h2 := gHom_and_frm_hy_of_matrix hH h1 M (P := fun σ => P (q σ)) (gaussField_ev_mono hEv fun σ hσ => hP _ hσ.1) <;>
    have h3 := (H n G io q L x0 F hL D hs hx hxL hD hEv).2
  · exact ⟨h1, fun k => by rw [← h2.2, h3]⟩
  · exact ⟨h2.1, fun k => by rw [h2.2, h3]⟩

theorem logFormPullbackAt_mono {Q' : Set Γ} (hQ : Q' ⊆ Q) {h m : ℕ} {c : Fin h → ℂ_[p]} {P : Γ → Fin h → ℤ_[p]}
    {a : Fin m → ℂ_[p]} {g : Fin m → KK} (H : LogFormPullbackAt p x act Q c P a g) : LogFormPullbackAt p x act Q' c P a g :=
  fun n G io q L x0 F hL D hs hx hxL hD hEv =>
    H n G io q L x0 F hL D hs hx hxL hD (gaussField_ev_mono hEv fun _ hσ => ⟨hQ hσ.1, hσ.2⟩)

theorem logFormPullbackAt_single_sum_smul {h m : ℕ} {c : Fin h → ℂ_[p]} {P : Γ → Fin h → ℤ_[p]} {β : Fin m → Qb p} {g : Fin m → KK}
    (H : LogFormPullbackAt p x act Q c P (fun i => algebraMap (Qb p) ℂ_[p] (β i)) g) :
    LogFormPullbackAt p x act Q c P ![1] ![∑ i, β i • g i] := by
  intro n G io q L x0 F hL D hs hx hxL hD hEv
  obtain ⟨h1, h2⟩ := H n G io q L x0 F hL D hs hx hxL hD hEv
  exact ⟨h1, fun k => by simp [h2 k, Algebra.smul_def, hs]⟩

theorem logFormPullbackAt_add_mul {h : ℕ} {c c' : Fin h → ℂ_[p]} {P : Γ → Fin h → ℤ_[p]} {g g' : KK} (s : Qb p)
    (H : LogFormPullbackAt p x act Q c P ![1] ![g]) (H' : LogFormPullbackAt p x act Q c' P ![1] ![g']) :
    LogFormPullbackAt p x act Q (fun i => c i + algebraMap (Qb p) ℂ_[p] s * c' i) P ![1] ![g + algebraMap (Qb p) KK s * g'] := by
  intro n G io q L x0 F hL D hs hx hxL hD hEv
  obtain ⟨h1, h2⟩ := H n G io q L x0 F hL D hs hx hxL hD hEv
  obtain ⟨-, h3⟩ := H' n G io q L x0 F hL D hs hx hxL hD hEv
  refine ⟨h1, fun k => ?_⟩
  have e2 := h2 k
  have e3 := h3 k
  simp only [GaussField₂.frm, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hs,
    Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul, Fin.isValue] at e2 e3 ⊢
  rw [e2, e3]

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
