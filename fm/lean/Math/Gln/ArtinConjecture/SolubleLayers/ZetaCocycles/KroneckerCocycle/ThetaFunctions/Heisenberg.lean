import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.BergmanKernel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.DualLattice
noncomputable section
open Matrix Filter Topology Set MeasureTheory Module
open scoped Real ComplexOrder ComplexConjugate
namespace ArtinSoluble.Z.K.Th
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' H'' : Matrix J J ℂ} {θ θ' f : (J → ℂ) → ℂ} {a b z w : J → ℂ}

theorem finrank_sq (h : IsPol L H) : finrank ℂ (theta L H) ^ 2 = L.toAddSubgroup.relIndex (dual L H).toAddSubgroup := by
  classical
  rw [← Nat.cast_inj (R := ℝ), index_dual h, ← finrank_eq h]; simp [sq]

attribute [local irreducible] heisenbergCommutator in
theorem irreducible (h : IsPol L H) {S : Submodule ℂ ((J → ℂ) → ℂ)} (hS : S ≤ theta L H) (h0 : S ≠ ⊥)
    (hs : ∀ a ∈ dual L H, ∀ θ ∈ S, shift H a θ ∈ S) : S = theta L H := by
  have := finite h; have := Submodule.finiteDimensional_of_le hS
  obtain ⟨Q, r, hQ, hr, hi⟩ : ∃ (Q : Type) (r : Q → J → ℂ), finrank ℂ (theta L H) ^ 2 = Nat.card Q ∧
      (∀ q, r q ∈ dual L H) ∧ ∀ q q', -r q + r q' ∈ L → q = q' :=
    ⟨_ ⧸ L.toAddSubgroup.addSubgroupOf (dual L H).toAddSubgroup, fun q => q.out.1, finrank_sq h, fun q => q.out.2,
      fun q q' e => by rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q']; exact QuotientAddGroup.eq.2 e⟩
  obtain ⟨χ, eχ⟩ : ∃ χ : Q → Multiplicative (dual L H) →* ℂ, ∀ q b, χ q b = heisenbergCommutator H (r q) b.toAdd.1 :=
    ⟨fun q => ⟨⟨fun b => heisenbergCommutator H (r q) b.toAdd.1, by simp [heisenbergCommutator]⟩, fun _ _ => heisenbergCommutator_add_right⟩, by simp⟩
  have hχ := (linearIndependent_monoidHom _ ℂ).comp χ fun q q' e => hi _ _ <| mem_lattice_of_heisenbergCommutator_eq_one h fun b hb => by
    have : heisenbergCommutator H (r q) b = heisenbergCommutator H (r q') b := by simpa [eχ] using DFunLike.congr_fun e (.ofAdd ⟨b, hb⟩)
    rw [heisenbergCommutator_add_left, ← this, ← heisenbergCommutator_add_left, neg_add_cancel]; simp [heisenbergCommutator]
  obtain ⟨θ, hθ, n0⟩ := S.ne_bot_iff.1 h0
  obtain ⟨z, hz⟩ := Function.ne_iff.1 n0
  have li : LinearIndependent ℂ fun q => (shift H (r q)).restrict (hs _ (hr q)) := linearIndependent_iff'.2 fun s c e i hi => by
    have := linearIndependent_iff'.1 hχ s (fun q => c q * shift H (r q) θ (z - r i)) (funext fun b => by
      have := congrArg (fun T : S →ₗ[ℂ] S => (T ⟨_, hs _ b.toAdd.2 θ hθ⟩).1 (z - r i - b.toAdd.1)) e
      simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply] at this ⊢
      refine mul_left_cancel₀ (Complex.exp_ne_zero
        (-(π * herm H (z - r i - b.toAdd.1) b.toAdd.1 + π * herm H b.toAdd.1 b.toAdd.1 / 2))) ?_
      rw [Finset.mul_sum, Pi.zero_apply, mul_zero]
      refine (Finset.sum_congr rfl fun q _ => ?_).trans this
      show _ * (_ * χ q b) = c q * shift H (r q) (shift H b.toAdd.1 θ) _
      rw [eχ, shift_comm h.pos.1, Pi.smul_apply, shift_apply (a := b.toAdd.1), sub_add_cancel, smul_eq_mul]; ring) i hi
    exact (mul_eq_zero.1 this).resolve_right (by rwa [shift_eq_zero, sub_add_cancel])
  have := li.finite; have := Fintype.ofFinite Q
  have le := li.fintype_card_le_finrank
  rw [finrank_linearMap, ← Nat.card_eq_fintype_card, ← hQ, sq] at le
  exact Submodule.eq_of_le_of_finrank_le hS (Nat.mul_self_le_mul_self_iff.1 le)

theorem le_of_eigen {V I : Type} [AddCommGroup V] [Module ℂ V] (U : I → V →ₗ[ℂ] V) (hc : ∀ i j v, U i (U j v) = U j (U i v))
    (S W : Submodule ℂ V) [FiniteDimensional ℂ W] (hW : ∀ i, ∀ v ∈ W, U i v ∈ W ∧ U i (U i v) = v)
    (hS : ∀ v ∈ W, (∀ i, ∃ c : ℂ, c * c = 1 ∧ U i v = c • v) → v ∈ S) : W ≤ S := by
  induction hn : finrank ℂ W using Nat.strong_induction_on generalizing W with | _ n ih
  by_cases e : ∀ i, ∃ c : ℂ, c * c = 1 ∧ W ≤ End.eigenspace (U i) c
  · exact fun v hv => hS v hv fun i => (e i).imp fun c h => ⟨h.1, End.mem_eigenspace_iff.1 (h.2 hv)⟩
  push Not at e
  obtain ⟨i, e⟩ := e
  have k (c : ℂ) (h1 : c * c = 1) : W ⊓ End.eigenspace (U i) c ≤ S :=
    ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 (e c h1))) _
      (fun j v hv => ⟨⟨(hW j v hv.1).1, End.mem_eigenspace_iff.2 (by rw [hc, End.mem_eigenspace_iff.1 hv.2, map_smul])⟩,
        (hW j v hv.1).2⟩) (fun v hv => hS v hv.1) rfl
  intro v hv
  obtain ⟨m, e⟩ := hW i v hv
  have h1 := k 1 (by simp) ⟨add_mem hv m, End.mem_eigenspace_iff.2 (by simp [e, add_comm])⟩
  have h2 := k (-1) (by simp) ⟨sub_mem hv m, End.mem_eigenspace_iff.2 (by simp [e])⟩
  convert S.smul_mem 2⁻¹ (add_mem h1 h2); module

theorem theta_le_of_eigen (h : IsPol L H) {L' : Submodule ℤ (J → ℂ)} (le : L ≤ L') (h2 : ∀ a ∈ L', a + a ∈ L)
    (hi : ∀ a ∈ L', ∀ b ∈ L', ∃ m : ℤ, (herm H a b).im = m) {S : Submodule ℂ ((J → ℂ) → ℂ)}
    (hS : ∀ θ ∈ theta L H, (∀ a ∈ L', ∃ c : ℂ, c * c = 1 ∧ shift H a θ = c • θ) → θ ∈ S) : theta L H ≤ S := by
  have := finite h
  refine le_of_eigen (fun a : L' => shift H a) (fun a b v => ?_) _ _
    (fun a θ hθ => ⟨shift_mem h.pos.1 (fun b hb => hi _ a.2 b (le hb)) hθ, ?_⟩) fun θ hθ e => hS θ hθ fun a ha => e ⟨a, ha⟩
  · rw [shift_comm h.pos.1, heisenbergCommutator_eq_one_iff.2 (hi _ a.2 _ b.2), one_smul]
  · have : (herm H a a).im = 0 := by linarith [im_swap h.pos.1 a a]
    rw [shift_shift h.pos.1, hθ.2 _ (h2 _ a.2)]; simp [phase, this]

def scale (L : Submodule ℤ (J → ℂ)) (c : ℂ) : Submodule ℤ (J → ℂ) := L.comap (c • .id)

omit [Fintype J] in
theorem mem_scale {c : ℂ} : a ∈ scale L c ↔ c • a ∈ L := .rfl

theorem pol_half (h : IsPol L H) : IsPol (scale L 2) (4 • H) where
  lat := h.lat.of_nsmul two_ne_zero (fun a ha => by simpa only [mem_scale, two_smul] using ha)
    fun a ha => mem_tors (by rw [mem_scale, two_smul]; exact add_mem ha ha)
  pos := (h.nsmul (by simp)).pos
  even a ha b hb := (h.even _ (mem_scale.1 ha) _ (mem_scale.1 hb)).imp fun m e => by
    rw [← e, herm_nsmul, herm_smul_left, herm_smul_right]; simp; ring

theorem square_mem (h : H.IsHermitian) (h1 : ∀ z, AnalyticAt ℂ θ z) (h2 : ∀ z, AnalyticAt ℂ θ' z)
    (e : ∀ b ∈ L, ∃ c : ℂ, c * c = 1 ∧ shift H b θ = c • θ ∧ shift H b θ' = c • θ') (a : J → ℂ) :
    shift H a θ * shift H (-a) θ' ∈ theta L (H + H) := by
  refine ⟨fun z => (analytic_shift h1 z).mul (analytic_shift h2 z), fun b hb => ?_⟩
  obtain ⟨c, hc, e, e'⟩ := e b hb
  rw [shift_mul, shift_comm h (a := b), shift_comm h (a := b), e, e', map_smul, map_smul, smul_mul_smul_comm,
    smul_mul_smul_comm, hc, ← heisenbergCommutator_add_right, add_neg_cancel]
  simp [heisenbergCommutator]

theorem exists_ne_zero (h : IsPol L H) (z : J → ℂ) : ∃ θ ∈ theta L H, θ z ≠ 0 := by
  have le : scale L 2⁻¹ ≤ L := fun a ha => by convert L.add_mem (mem_scale.1 ha) (mem_scale.1 ha); module
  have h2 (a) (ha : a ∈ L) : a + a ∈ scale L 2⁻¹ := by rw [mem_scale]; convert ha; module
  have h' : IsPol (scale L 2⁻¹) ((2⁻¹ : ℂ) • H) :=
    ⟨h.lat.of_nsmul one_ne_zero (fun a ha => by simpa using le ha) fun a ha => ⟨2, two_ne_zero, two_smul ℕ a ▸ h2 a ha⟩,
      posDef_half h.pos, fun a ha b hb => by
        simpa only [herm_smul, herm_smul_left] using h.even _ (mem_scale.1 ha) b (le hb)⟩
  by_contra! hn
  refine ne_bot h' (le_bot_iff.1 (theta_le_of_eigen h' le h2 (fun a ha b hb => (h.even a ha b hb).imp fun m e => ?_)
    fun θ hθ e => ?_))
  · simp [e]
  refine (Submodule.mem_bot _).2 (funext fun x => by_contra fun hx => hx (congrFun ?_ x))
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := z + -(x - z)) (fun y _ => hθ.1 y) analyticOnNhd_const ?_
  have hc : Continuous fun y => θ (z + -(y - z)) := (diff hθ).continuous.comp (by fun_prop)
  filter_upwards [(hc.continuousAt (x := z + -(x - z))).eventually_ne (y := 0) (by simpa using hx)] with y hy
  have m := square_mem h'.pos.1 hθ.1 hθ.1 (fun b hb => (e b hb).imp fun c e => ⟨e.1, e.2, e.2⟩) (y - z)
  rw [show (2⁻¹ : ℂ) • H + (2⁻¹ : ℂ) • H = H by module] at m
  simpa only [Pi.mul_apply, mul_eq_zero, shift_eq_zero, hy, or_false, add_sub_cancel, Pi.zero_apply] using hn _ m

theorem eigen_add {c : ℂ} (h : shift H a θ = c • θ) (z : J → ℂ) :
    θ (z + a) = Complex.exp (π * herm H z a + π * herm H a a / 2) * (c * θ z) := by
  rw [show c * θ z = _ from (congrFun h z).symm, shift_apply, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]

theorem riemann (h1 : ∀ z, AnalyticAt ℂ θ z) (h2 : ∀ z, AnalyticAt ℂ θ' z)
    (e : ∀ b ∈ scale L 2, ∃ c : ℂ, c * c = 1 ∧ shift (4 • H) b θ = c • θ ∧ shift (4 • H) b θ' = c • θ') (w : J → ℂ) :
    (fun u => θ ((2⁻¹ : ℂ) • (u + w)) * θ' ((2⁻¹ : ℂ) • (u - w))) ∈ theta L (2 • H) ∧
      (fun v => θ ((2⁻¹ : ℂ) • (w + v)) * θ' ((2⁻¹ : ℂ) • (w - v))) ∈ theta L (2 • H) := by
  constructor <;>
    refine ⟨fun z => ((h1 _).fun_comp (by fun_prop)).fun_mul ((h2 _).fun_comp (by fun_prop)), fun a ha => funext fun z => ?_⟩ <;>
    obtain ⟨c, hc, e, e'⟩ := e ((2⁻¹ : ℂ) • a) (by simpa [mem_scale]) <;> rw [shift_apply]
  · rw [add_right_comm z, add_sub_right_comm z, smul_add _ _ a, smul_add _ _ a, eigen_add e, eigen_add e',
      mul_mul_mul_comm (Complex.exp _) (c * _), mul_mul_mul_comm c, hc, one_mul, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    convert one_mul (_ : ℂ); convert Complex.exp_zero
    simp only [herm_nsmul, sub_eq_add_neg]; simp; ring
  · rw [show w - z = w - (z + a) + a by abel, ← add_assoc w, smul_add _ _ a, smul_add _ _ a, eigen_add e, eigen_add e']
    have k (A B C x y : ℂ) (h : A + B = C) :
      Complex.exp A * (Complex.exp B * (c * x) * y) = x * (Complex.exp C * (c * y)) := by rw [← h, Complex.exp_add]; ring
    apply k; simp only [herm_nsmul, sub_eq_add_neg]; simp; ring

theorem exists_eigen (h : IsPol L H) (h0 : θ ≠ 0) (e : ∀ a ∈ L, ∃ c : ℂ, c * c = 1 ∧ shift H a θ = c • θ) :
    ∃ x, ∀ a ∈ L, heisenbergCommutator H a x * heisenbergCommutator H a x = 1 ∧ shift H a θ = heisenbergCommutator H a x • θ := by
  choose! χ h1 e using e
  obtain ⟨x, hx⟩ := exists_heisenbergCommutator_eq_character h.lat h.pos χ (fun a ha => by rcases mul_self_eq_one_iff.1 (h1 a ha) with e | e <;> simp [e])
    fun a ha b hb => smul_left_injective ℂ h0 (by
      have := shift_shift (a := a) (b := b) (θ := θ) h.pos.1
      rw [h.phase_eq_one ha hb, one_smul, e _ (add_mem ha hb), e b hb, map_smul, e a ha, smul_smul, mul_comm] at this
      exact this.symm)
  exact ⟨x, fun a ha => hx a ha ▸ ⟨h1 a ha, e a ha⟩⟩

theorem mul_eq (h : IsPol L H) : theta L (2 • H) * theta L (2 • H) = theta L (4 • H) := by
  have h' := pol_half h
  refine le_antisymm (Submodule.mul_le.2 fun a ha b hb => add_smul 2 2 H ▸ mul_mem_theta ha hb) ?_
  refine theta_le_of_eigen (L' := scale L 2) (h.nsmul (by simp)) (fun a ha => by rw [mem_scale, two_smul]; exact add_mem ha ha)
    (fun a ha => by rwa [mem_scale, two_smul] at ha) (fun a ha => mem_dual.1 (le_dual h' ha)) fun θ hθ e => ?_
  rcases eq_or_ne θ 0 with rfl | h0
  · exact zero_mem _
  obtain ⟨y, hy⟩ := exists_eigen h' h0 e
  obtain ⟨G, hG, G0⟩ := exists_ne_zero h' y
  have R := riemann (L := L) (θ' := shift (4 • H) y G) hθ.1 (analytic_shift hG.1) fun b hb =>
    ⟨_, (hy b hb).1, (hy b hb).2, by rw [shift_comm h'.pos.1, hG.2 b hb]⟩
  obtain ⟨x, b, hb, -, hs⟩ := tensor (h.nsmul two_ne_zero) dense_univ
  rw [← Submodule.smul_mem_iff _ (show shift (4 • H) y G 0 ≠ 0 by rwa [Ne, shift_eq_zero, zero_add])]
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _
    (Complex.exp (-(π * herm (2 • H) (x i) (x i) / 2))) (Submodule.mul_mem_mul (R (x i)).2 (hb i).2) using 1
  ext z
  have := congrFun (hs _ (R z).1) z
  rw [sub_self, smul_zero, show (2⁻¹ : ℂ) • (z + z) = z by module, mul_comm] at this
  refine this.trans ?_
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, normalisedValue, smul_eq_mul, mul_assoc]

end ArtinSoluble.Z.K.Th
