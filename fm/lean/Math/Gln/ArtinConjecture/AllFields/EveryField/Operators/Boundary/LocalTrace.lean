import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LocalTrace.DistributionCap
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.MiddleSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.ParabolicZeta
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (b : Bool)
  {S : Set (Pl K)} (H : Hyp n n' R X S b) (χ : Kˣ →* R) (S' : Set (Pl K))

abbrev Hyp.tr (s : List (SubspaceFlagVertex K (n + n'))) := Two.red R H.T ((s.map Vx.g).map (cellFr X b))

def toMid := (FaceEndSystem H).cap (H.FaceMiddleSystem S') id (deg K * (n * n')) fun s => Two.distributionMidCap S' (H.tr b s)

variable (n n' X) in
def triInv : Set (Mat K (n + n') (n + n')) := {y ∈ tri n n' X b | ∃ x : GA K (n + n'), idem S' • x.val = idem S' • y}

structure IsTwo (τ₀ : List (GeneralLinearOver K (n + n')) → (GA K (n + n') → H.W) → GA K (n + n') → H.W)
    (τ : Mat K (n + n') (n + n') → List (GeneralLinearOver K (n + n') ⊕ GeneralLinearOver K (n + n')) → (GA K (n + n') → H.W) → GA K (n + n') → H.W) : Prop where
  cocycle : (FaceEndSystem H).IsCocycle (H.FaceMiddleSystem S') id id (deg K * (n * n')) fun s => τ₀ (s.map Vx.g)
  htpy : Htpy R (-(deg K * (n * n') : ℕ)) (toMid b H S') ((FaceEndSystem H).cap _ id (deg K * (n * n')) fun s => τ₀ (s.map Vx.g))
  lin : ∀ y s, LinOn ((FaceEndSystem H).sub []) (τ y s)
  left : ∀ y s, τ y (s.map .inl) = τ₀ s
  mem : ∀ y ∈ triInv n n' X b S', ∀ s, ∀ f ∈ (FaceEndSystem H).sub [], τ y s f ∈ (H.FaceMiddleSystem S').sub []
  null : ∀ y ∈ triInv n n' X b S', ∀ s t, t ≠ [] → ∀ f ∈ (FaceEndSystem H).sub t, f ∈ (FaceEndSystem H).null t → τ y s f ∈ (H.FaceMiddleSystem S').null t
  closed : ∀ y ∈ triInv n n' X b S', ∀ s, ∀ f ∈ (FaceEndSystem H).sub [], cob (τ y · f) s = 0
  smooth : ∀ s, ∀ f ∈ (FaceEndSystem H).sub [], IsLocallyConstant fun y : triInv n n' X b S' => τ y s f
  eqv : ∀ y ∈ triInv n n' X b S', ∀ (γ δ : par (endSub n n' K b)) s, ∀ f ∈ (FaceEndSystem H).sub [],
    τ (X.mvMat (γ, δ) y) (s.map (Sum.map (γ.1 * ·) (δ.1 * ·))) ((FaceEndSystem H).ρ γ f) = (H.FaceMiddleSystem S').ρ γ (τ y s f)
  right : ∀ y ∈ triInv n n' X b S', ∀ s, ∀ f ∈ (FaceEndSystem H).sub [], ∀ la : (Af K)ˣ → R, IsTwFn S' χ la → ∀ ν : (SubspaceFlagVertex K (n + n') → Set (GA K (n + n'))) → ℤ,
    (fun a => ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) stdTest la f (a, y)) ∈ (FaceEndSystem H).sub [] →
    τ y (s.map .inr) (fun a => ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) stdTest la f (a, y)) =
      fun a => ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) stdTest la (τ₀ s f) (a, y)

variable {H S'}

theorem Hyp.Ok.exists_two (h : H.Ok S') : ∃ τ₀ τ, IsTwo b H χ S' τ₀ τ := by
  have hT := h.trace
  have d := Two.red_dist (R := R) hT
  obtain ⟨v, vl, vr⟩ : ∃ v : Mat K (n + n') (n + n') → GeneralLinearOver K (n + n') ⊕ GeneralLinearOver K (n + n') → GA K (n + n'),
      (∀ y g, v y (.inl g) = cellFr X b g) ∧ ∀ y g, v y (.inr g) = (Two.un S' y)⁻¹ * cellFr X b g :=
    ⟨fun y => Sum.elim (cellFr X b) fun g => (Two.un S' y)⁻¹ * cellFr X b g, by simp⟩
  have um {y} (m : y ∈ triInv n n' X b S') : Two.un S' y ∈ Md.adelicParabolic n n' X b := m.2.elim fun g r => Two.un_mem_adelicParabolic (g := g) r.symm m.1
  have vm {y} (m : Two.un S' y ∈ Md.adelicParabolic n n' X b) (i) : v y i ∈ Md.adelicParabolic n n' X b := by
    cases i
    · rw [vl]; exact Two.fr_mem _
    · rw [vr]; exact mul_mem (inv_mem m) (Two.fr_mem _)
  refine ⟨fun s => Two.distributionMidCap S' (Two.red R H.T (s.map (cellFr X b))), fun y s => Two.distributionMidCap S' (Two.red R H.T (s.map (v y))), {
    cocycle := Two.isCocycle h hT
    htpy := Htpy.refl _
    lin := fun _ _ => Two.linOn_distributionMidCap h (d _)
    left := fun y s => by simp only [List.map_map, Function.comp_def, vl]
    mem := fun _ _ _ f hf => Two.distributionMidCap_mem_sub h hf (d _) (by simp [Shares])
    null := fun _ _ _ _ ne _ => Two.distributionMidCap_mem_null h (d _) ne
    closed := fun y _ s f hf => Two.cob_distributionMidCap_eq_zero h hf hT (v y) s
    smooth := fun s f hf => ?_
    eqv := fun y m γ δ s f hf => ?_
    right := fun y m s f hf la hl ν k => ?_ }⟩
  · refine Two.isLocallyConstant_distributionMidCap h hf (fun _ => d _) (Two.red_smooth hT h.nil (fun y : triInv n n' X b S' => v y) ?_ (fun y => vm (um y.2)) s)
    obtain ⟨L, c, r⟩ := Tr.exists_lift (N := n + n') h.lev.finite
    have : Continuous fun y : triInv n n' X b S' => Two.un S' y.1 := by
      have := ((Lc.continuous_part S').comp' c).comp' (continuous_subtype_val.subtype_mk
        fun y : triInv n n' X b S' => y.2.2.elim fun g r => Tr.Rel.invOn (g := g) r.symm)
      simpa only [← Two.un_eq_part_of_rel (r _)] using this
    rintro (g | g) <;> simp only [vl, vr]
    exacts [continuous_const, (continuous_inv.comp' this).mul_const _]
  · obtain ⟨g, r⟩ : ∃ g, Tr.Rel S' y g := m.2.imp fun _ r => r.symm
    have u := Two.un_eq_part_of_rel (r.mv X (γ.1, δ.1))
    simp only [_root_.map_mul, map_inv, ← Two.un_eq_part_of_rel r] at u
    refine Two.distributionMidCap_equivariant h hf hT γ (vm (um m)) (vm ?_) ?_ s
    · rw [u]; exact mul_mem (mul_mem (Md.part_mem_adelicParabolic _ (Md.emb_mem δ)) (um m)) (inv_mem (Md.part_mem_adelicParabolic _ (Md.emb_mem γ)))
    · rintro (g | g) <;> simp only [Sum.map_inl, Sum.map_inr, vl, vr, u, Two.fr_mul, _root_.map_mul, map_inv, part_part, Set.inter_self,
        _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  · obtain ⟨g, r⟩ : ∃ g, Tr.Rel S' y g := m.2.imp fun _ r => r.symm
    rw [Two.distributionMidCap_eq_localTrace h k hT (List.forall_mem_map.2 fun i _ => vm (um m) i), Two.distributionMidCap_eq_localTrace h hf hT (List.forall_mem_map.2 fun i _ => Two.fr_mem i)]
    funext a
    rw [← Two.localTrace_zetaKernel_comm (Two.zdata h.lev h.nil hl) d (Two.inv_off h hf) (Two.fin_lat h hf) (Two.isSchwartz_slice h hf)
      (r.congr (by rw [Two.un_eq_part_of_rel r, part_part, Set.inter_self])) (um m)]
    simp only [List.map_map, Function.comp_def, vr]

end ArtinAllFields.EF.Op.Bd
