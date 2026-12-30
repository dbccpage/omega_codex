import Gln.GaussianModel.AllRanks.Descent.Symmetry
import Gln.GaussianModel.AllRanks.Descent.TwistedLine

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology Far Grand.Descent HaarGroup

variable {τ : Scale} {L Ω k₀ : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {ι P : Type} [Finite ι] [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀]
  [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P} {v : C.Var} {ξ : ℝ}

theorem _root_.Maass.Descent.IsCoordinate.exists_areCoordinates [C.IsLine] {j : SitedFieldEmbedding k₀ Ω} {φ x} {A : ℤ → Ω.Sub Unit} {b} (h : IsCoordinate v j φ x A b) (f : C.IsFull)
    (r : v.Rational x) (c : ∀ {ι : Type} [Finite ι] (X : k₀.Sub ι), v.const (j X)) (ne : ¬v.const (A 0)) : ∃ A' : ℕ+ → _,
      AreCoordinates v j φ x A' (fun m g => b (root m g)) ∧ ∀ m i (g : FarGroup n), v.val (g • x) (A' m i) = v.val (root m g • x) (A i) := by
  obtain ⟨A', a, val⟩ := Grand.Descent.exists_areCoordinates (fun _ : Unit => h) f r c fun K _ per =>
    K.eq_bot_iff.2 fun _ m => eq_zero_of_bounded (isCompact_periods (h.bdl 0).1 ne) fun q => per () _ (K.smul_mem q m)
  exact ⟨fun m => A' ((), m), ⟨r, c, fun _ => a.coordinate _, (Equiv.punitProd ℕ+).symm.surjective.range_comp (A' · 0) ▸ a.separates⟩, fun _ => val _⟩

variable (W n) in
@[simps] def Sht.frobenius (p : 0 < ξ) : Frobenius (Sht W n) :=
  ⟨fun m => flow W n (m * ξ), by simp, by simp [flow_flow, add_mul], Real.exp ξ, by simpa⟩

variable [NeZero n] [IsRich L] [HasCopies L] [Motives.HasReadings L]

namespace Descent.IsOver
variable {e : (Sht.line W n).Ext C} (h : IsOver e v)

theorem isCoordinate (p : 0 < ξ) {A : Ω.Sub ι} (a : v.Subbundle₃ A) :
    IsCoordinate v e.emb (Sht.frobenius W n p) (e.pt 0) (fun m => (h.flow (m * ξ)).emb A) fun g => e.emb.invOn (v.val (g • e.pt 0) A) where
  reads m := ⟨(h.flow _).field a.1, tendsto_const_nhds.congr fun g => by
    obtain ⟨X, x⟩ := h.exists_val a.1 (g • 0)
    rw [← map_smul, h.val_flow _ a.1, ← x]; simp⟩
  bdl _ := ((h.flow _).subbundle_emb_iff a.1).2 a
  ht_le := ⟨v.ht A, fun m => by rw [(h.flow _).ht_eq a.1, scale_flowLevel, mul_comm, mul_comm _ ξ, Real.exp_mul]; simp⟩
  equicontinuous := (equicontinuous_iff fun _ => ((h.flow _).subbundle_emb_iff a.1).2 a).2 fun ε q =>
    (thin_smul ((v.jets_Γ_val a.1 q).and thin_mass_pos) one_pos).mono fun α k m => by
      obtain ⟨o, z⟩ := k (Real.exp ((m : ℤ) * ξ))⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))⟩
      have := HalfOscillationLe.hom (fun T m s => v.val_pt a.1 ▸ o T m s v.pt) (h.flow ((m : ℤ) * ξ)) a z
      rwa [mul_left_comm, ← Level.mass_profile, show (flowLevel n ((m : ℤ) * ξ)).profile ((Real.exp ((m : ℤ) * ξ))⁻¹ • α) = α by ext; simp [Real.exp_nonneg]] at this

theorem field_le [C.IsLine] (f : C.IsFull) {A : Ω.Sub Unit} (a : v.Subbundle₃ A) (ne : ¬v.const A) {F : SubField Ω} (c : v.const ≤ F)
    (mem : ∀ ξ (m : ℕ+) b B, v.Subbundle₃ B → (∀ u, v.val (e.pt u) B = v.val (e.pt ((m : ℚ)⁻¹ • u + b)) ((h.flow ξ).emb A)) → F B) : v.field ≤ F := by
  obtain ⟨A', coord, val⟩ := (h.isCoordinate one_pos a).exists_areCoordinates f (h.rational 0) h.const (((h.flow _).const_iff a.1).not.2 ne)
  refine fun _ _ B b => (Theorem.out coord).generate (h.const_eq ▸ c) (fun m i => shift.surjective.forall.2 fun b =>
    mem (i * 1) m ((m : ℚ)⁻¹ • b) _ (v.subbundle_translate _ ((coord.coordinate m).bdl i)) fun u => ?_) b fun ε p => .of_forall fun g =>
      (h.exists_val b (g • 0)).imp fun X x => by simp [x, p.le]
  have := val m i (shift (b + u))
  rw [v.val_tr _ _ ((coord.coordinate m).bdl i).1]
  simpa only [root_shift, ← map_smul, shift_smul, add_zero, smul_add, add_comm _ ((m : ℚ)⁻¹ • u)] using this

include h in
theorem eq_top_of_values [C.IsLine] (f : C.IsFull) {A : Ω.Sub Unit} (a : v.Subbundle₃ A) (ne : ¬v.const A) {F : SubField (Sht W n)} (c : Sht.consts W n ≤ F)
    (mem : ∀ᶠ u in cocompact _, ∀ ξ X, e.emb X = v.val (e.pt u) A → F (Sht.flow W n ξ X)) : F = ⊤ := by
  obtain ⟨N, hN⟩ : ∃ N, N = ⨅ ξ, F.preimage (Sht.flow W n ξ) := ⟨_, rfl⟩
  have l : Sht.consts W n ≤ N := SitedFieldEmbedding.range_le _ |>.2 fun _ _ X => by simpa [hN] using c (SitedFieldEmbedding.range_self _ X)
  have rich : N.Rich := ⟨(Sht.packings W n).mono l, (Sht.swaps W n).mono l le_top⟩
  have := rich.isRich_lin
  have iff {ι : Type} [Finite ι] {X : (Sht W n).Sub ι} : N X ↔ ∀ ξ, F (Sht.flow W n ξ X) := hN ▸ SubField.iInf_apply
  obtain ⟨φ, k⟩ := (h.isCoordinate one_pos a).exists_restrict (N := N) (fun m _ _ X x => iff.2 fun ξ => (Sht.flow_flow X ξ _).symm ▸ iff.1 x _) (by
    rw [farAt_map _ e.injective]
    filter_upwards [(tendsto_farAt 0).eventually (PointTopology.far_eq_cocompact (G := FarGroup n) (P := Fin n → 𝔸) ▸ mem)] with g z
    obtain ⟨X, x⟩ := h.exists_val a.1 (g • 0)
    rw [← map_smul, ← x, SitedFieldEmbedding.invOn_apply]; exact iff.2 fun ξ => z ξ X x)
  obtain ⟨A', coord, -⟩ := k.exists_areCoordinates f (h.rational 0) (fun _ => h.const _) (((h.flow _).const_iff a.1).not.2 ne)
  have := (Sht.isGeneric W n).range_emb_le rich l fun w p => by simpa using coord.exists_frame_over (Sht.isGeneric W n).isFull_line f p
  exact top_unique fun _ _ X _ => Sht.flow_zero X ▸ iff.1 (this (X := X) (by simp)) 0

end Descent.IsOver

variable (W n) in
theorem Sht.exists_flow_ne (z : ξ ≠ 0) : ∃ X : (Sht W n).Sub Unit, flow W n ξ X ≠ X := by
  obtain ⟨Ω, _, _, _, P, _, _, C, e, v, _, -, h⟩ := exists_over (line W n) (isGeneric W n).isFull_line
  obtain ⟨A, b, ne⟩ := exists_not_const v
  have a := b.1
  by_contra! fix
  have := (h.flow ξ).ht_eq a
  rw [eq_of_orbit ((h.flow ξ).field a) a (e.pt 0) fun g => by
    obtain ⟨X, x⟩ := h.exists_val a (g • 0)
    rw [← map_smul, h.val_flow _ a, ← x, h.flow_emb, fix], scale_flowLevel, eq_comm, mul_left_eq_self₀] at this
  exact ne (v.const_iff.2 ⟨b, this.resolve_left (by simpa)⟩)

end Grand
