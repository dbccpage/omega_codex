import Gln.ArtinConjecture.AllFields.Complexes.Boundary.TwoFrames.CapProduct
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LeviFactorisation
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ParabolicZeta
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd
open Matrix Ch ArtinAllFields.Cx
open Zeta (Hyp)
variable {p n : ℕ} [Fact p.Prime] [NeZero n] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (b : Bool)
  {S : Set (Pl K)} (H : Hyp n R X S) (χ : (Af K)ˣ →* Rˣ) (S' : Set (Pl K))

variable (n X) in
def triInv : Set (Mat K (n + 1) (n + 1)) := {y ∈ tri n X b | ∃ x : GA K (n + 1), idem S' • x.val = idem S' • y}

structure IsTwo (τ₀ : List (GeneralLinearOver K (n + 1)) → (GA K (n + 1) → H.W) → GA K (n + 1) → H.W)
    (τ : Mat K (n + 1) (n + 1) → List (GeneralLinearOver K (n + 1) ⊕ GeneralLinearOver K (n + 1)) → (GA K (n + 1) → H.W) → GA K (n + 1) → H.W) : Prop where
  cocycle : (EndSystem b H χ).IsCocycle (MiddleSystem₂ b H χ S') id id (deg K * n) fun s => τ₀ (s.map Vx.g)
  htpy : Htpy R (-(deg K * n : ℕ)) (toMid b H χ S') ((EndSystem b H χ).cap _ id (deg K * n) fun s => τ₀ (s.map Vx.g))
  lin : ∀ y s, LinOn ((EndSystem b H χ).sub []) (τ y s)
  left : ∀ y s, τ y (s.map .inl) = τ₀ s
  mem : ∀ y ∈ triInv n X b S', ∀ s, ∀ f ∈ (EndSystem b H χ).sub [], τ y s f ∈ (MiddleSystem₂ b H χ S').sub []
  null : ∀ y ∈ triInv n X b S', ∀ s t, t ≠ [] → ∀ f ∈ (EndSystem b H χ).sub t, f ∈ (EndSystem b H χ).null t → τ y s f ∈ (MiddleSystem₂ b H χ S').null t
  closed : ∀ y ∈ triInv n X b S', ∀ s, ∀ f ∈ (EndSystem b H χ).sub [], cob (τ y · f) s = 0
  smooth : ∀ s, ∀ f ∈ (EndSystem b H χ).sub [], IsLocallyConstant fun y : triInv n X b S' => τ y s f
  eqv : ∀ y ∈ triInv n X b S', ∀ (γ δ : par (endSub n K b)) s, ∀ f ∈ (EndSystem b H χ).sub [],
    τ (X.mvMat (γ, δ) y) (s.map (Sum.map (γ.1 * ·) (δ.1 * ·))) ((EndSystem b H χ).ρ γ f) = (MiddleSystem₂ b H χ S').ρ γ (τ y s f)
  right : ∀ y ∈ triInv n X b S', ∀ s, ∀ f ∈ (EndSystem b H χ).sub [], ∀ la : (Af K)ˣ → R, IsClassFn S' la → ∀ ν : (SubspaceFlagVertex K (n + 1) → Set (GA K (n + 1))) → ℤ,
    (fun a => ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) stdTest la f (a, y)) ∈ (EndSystem b H χ).sub [] →
    τ y (s.map .inr) (fun a => ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) stdTest la f (a, y)) =
      fun a => ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) stdTest la (τ₀ s f) (a, y)

variable {H χ S'}

theorem Ok.exists_two (h : Ok H χ S') : ∃ τ₀ τ, IsTwo b H χ S' τ₀ τ := by
  obtain ⟨T, hT, e⟩ := Two.midCap_eq b h
  have d := Two.red_dist (R := R) hT
  obtain ⟨v, vl, vr⟩ : ∃ v : Mat K (n + 1) (n + 1) → GeneralLinearOver K (n + 1) ⊕ GeneralLinearOver K (n + 1) → GA K (n + 1),
      (∀ y g, v y (.inl g) = X.cellFr b g) ∧ ∀ y g, v y (.inr g) = (Two.un S' y)⁻¹ * X.cellFr b g :=
    ⟨fun y => Sum.elim (X.cellFr b) fun g => (Two.un S' y)⁻¹ * X.cellFr b g, by simp⟩
  have um {y} (m : y ∈ triInv n X b S') : Two.un S' y ∈ Md.adelicParabolic₂ n X b := m.2.elim fun g r => Two.unitLift_mem_parabolic (g := g) r.symm m.1
  have vm {y} (m : Two.un S' y ∈ Md.adelicParabolic₂ n X b) (i) : v y i ∈ Md.adelicParabolic₂ n X b := by
    cases i
    · rw [vl]; exact Two.fr_mem _
    · rw [vr]; exact mul_mem (inv_mem m) (Two.fr_mem _)
  refine ⟨fun s => Two.middleCapLocal S' (Two.red R T (s.map (X.cellFr b))), fun y s => Two.middleCapLocal S' (Two.red R T (s.map (v y))), {
    cocycle := Two.isCocycle h hT
    htpy := by rw [toMid, e]; exact Htpy.refl _
    lin := fun _ _ => Two.linOn_middleCapLocal h (d _)
    left := fun y s => by simp only [List.map_map, Function.comp_def, vl]
    mem := fun _ _ _ f hf => Two.middleCapLocal_mem_sub h hf (d _) (by simp [Shares])
    null := fun _ _ _ _ ne _ => Two.middleCapLocal_mem_null h (d _) ne
    closed := fun y _ s f hf => Two.coboundary_middleCapLocal_eq_zero h hf hT (v y) s
    smooth := fun s f hf => ?_
    eqv := fun y m γ δ s f hf => ?_
    right := fun y m s f hf la hl ν k => ?_ }⟩
  · refine Two.isLocallyConstant_middleCapLocal h hf (fun _ => d _) (Two.red_smooth hT h.step.nil (fun y : triInv n X b S' => v y) ?_ (fun y => vm (um y.2)) s)
    obtain ⟨L, c, r⟩ := Tr.exists_lift (N := n + 1) h.lev.finite
    have : Continuous fun y : triInv n X b S' => Two.un S' y.1 := by
      have := ((Lc.continuous_part S').comp' c).comp' (continuous_subtype_val.subtype_mk
        fun y : triInv n X b S' => y.2.2.elim fun g r => Tr.Rel.invOn (g := g) r.symm)
      simpa only [← Two.unitLift_eq_part (r _)] using this
    rintro (g | g) <;> simp only [vl, vr]
    exacts [continuous_const, (continuous_inv.comp' this).mul_const _]
  · obtain ⟨g, r⟩ : ∃ g, Tr.Rel S' y g := m.2.imp fun _ r => r.symm
    have u := Two.unitLift_eq_part (r.mv X (γ.1, δ.1))
    simp only [_root_.map_mul, map_inv, ← Two.unitLift_eq_part r] at u
    refine Two.middleCapLocal_equivariant h hf hT γ (vm (um m)) (vm ?_) ?_ s
    · rw [u]; exact mul_mem (mul_mem (Md.part_mem_adelicParabolic₂ _ (Md.emb_mem δ)) (um m)) (inv_mem (Md.part_mem_adelicParabolic₂ _ (Md.emb_mem γ)))
    · rintro (g | g) <;> simp only [Sum.map_inl, Sum.map_inr, vl, vr, u, Two.fr_mul, _root_.map_mul, map_inv, part_part, Set.inter_self,
        _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  · obtain ⟨g, r⟩ : ∃ g, Tr.Rel S' y g := m.2.imp fun _ r => r.symm
    rw [Two.middleCapLocal_eq_localTrace h k hT (List.forall_mem_map.2 fun i _ => vm (um m) i), Two.middleCapLocal_eq_localTrace h hf hT (List.forall_mem_map.2 fun i _ => Two.fr_mem i)]
    funext a
    rw [← Two.localTrace_zetaKernel_comm₂ (Two.zdata h.lev h.step.nil hl) d (Two.inv_off h hf) (Two.fin_lat h hf) (Two.isSchwartz_slice_of_mem_parabolic h hf)
      (r.congr (by rw [Two.unitLift_eq_part r, part_part, Set.inter_self])) (um m)]
    simp only [List.map_map, Function.comp_def, vr]

end ArtinAllFields.Bd
