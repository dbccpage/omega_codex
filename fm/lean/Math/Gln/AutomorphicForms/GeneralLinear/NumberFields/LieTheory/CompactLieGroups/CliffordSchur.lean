import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Function Topology Matrix
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique.CliffP

variable {G : Cpt} {K : Subgroup G} {d : ℕ} (ρ : Rep G d)

theorem mul_star (g : G) : (ρ g).1 * (ρ g).1ᴴ = 1 := (ρ g).2.2
theorem star_mul (g : G) : (ρ g).1ᴴ * (ρ g).1 = 1 := (ρ g).2.1

def commutingSubgroup (M : Mat d) : Subgroup G where
  carrier := {g | Commute M (ρ g).1}
  one_mem' := by show Commute M _; rw [val_one]; exact .one_right M
  mul_mem' a b := by show Commute M _; rw [val_mul]; exact a.mul_right b
  inv_mem' {g} a := by
    show M * _ = _ * M
    rw [val_inv, ← one_mul (M * _), ← star_mul ρ g, mul_assoc, ← mul_assoc _ M, ← (a : M * _ = _), mul_assoc M, mul_star, mul_one]

theorem comm_star {M : Mat d} (h : ∀ x ∈ K, Commute M (ρ x).1) : ∀ x ∈ K, Commute Mᴴ (ρ x).1 := fun x m => by
  have := congrArg conjTranspose (h _ (inv_mem m)).eq
  simp only [val_inv, conjTranspose_mul, conjTranspose_conjTranspose] at this
  exact this.symm

theorem first [n : K.Normal] (g : G) (top : Subgroup.zpowers g ⊔ K = ⊤) (irr : IrrOn Set.univ ρ) (ne : tr ρ g ≠ 0) : IrrOn K ρ := by
  have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast irr.1.ne'
  have all : ∀ M, Commute M (ρ g).1 → (∀ x ∈ K, Commute M (ρ x).1) → ∃ c : ℂ, M = c • 1 := fun M a b => irr.2 M fun y _ =>
    (top.symm.le.trans (sup_le (Subgroup.zpowers_le.2 (show g ∈ commutingSubgroup ρ M from a)) b : _ ≤ commutingSubgroup ρ M)) trivial
  let C : Submodule ℂ (Mat d) :=
    { carrier := {M | (∀ x ∈ K, Commute M (ρ x).1) ∧ M.trace = 0}
      add_mem' := fun a b => ⟨fun x m => (a.1 x m).add_left (b.1 x m), by rw [trace_add, a.2, b.2, add_zero]⟩
      zero_mem' := ⟨fun _ _ => .zero_left _, trace_zero _ _⟩
      smul_mem' := fun c _ a => ⟨fun x m => (a.1 x m).smul_left c, by rw [trace_smul, a.2, smul_zero]⟩ }
  let φ : Mat d →ₗ[ℂ] Mat d := (LinearMap.mulRight ℂ (ρ g).1ᴴ).comp (LinearMap.mulLeft ℂ (ρ g).1)
  have tφ : ∀ M : Mat d, ((ρ g).1 * M * (ρ g).1ᴴ).trace = M.trace := fun M => by rw [trace_mul_cycle, star_mul, one_mul]
  have inv : ∀ M ∈ C, φ M ∈ C := fun M a => ⟨fun x m => by
    have e := (a.1 _ (n.conj_mem' x m g)).eq
    simp only [val_mul, val_inv] at e
    show (ρ g).1 * M * (ρ g).1ᴴ * _ = _ * ((ρ g).1 * M * (ρ g).1ᴴ)
    calc _ = (ρ g).1 * (M * ((ρ g).1ᴴ * (ρ x).1 * (ρ g).1)) * (ρ g).1ᴴ := by simp only [mul_assoc, mul_star, mul_one]
      _ = _ := by rw [e]; simp only [← mul_assoc, mul_star, one_mul], (tφ M).trans a.2⟩
  refine ⟨irr.1, fun M hM => ⟨M.trace / d, ?_⟩⟩
  by_contra hne
  have : Nontrivial C := ⟨⟨M - (M.trace / d) • 1, fun x m => (hM x m).sub_left ((Commute.one_left _).smul_left _), by
    simp [div_mul_cancel₀ _ d0]⟩, 0, fun e => hne (sub_eq_zero.1 (congrArg Subtype.val e))⟩
  obtain ⟨ζ, hζ⟩ := Module.End.exists_eigenvalue (φ.restrict inv)
  obtain ⟨⟨B, b⟩, hB⟩ := hζ.exists_hasEigenvector
  have B0 : B ≠ 0 := fun e => hB.2 (Subtype.ext e)
  have e : (ρ g).1 * B * (ρ g).1ᴴ = ζ • B := congrArg Subtype.val hB.apply_eq_smul
  have cm : ∀ M : Mat d, (ρ g).1 * M * (ρ g).1ᴴ = M → Commute M (ρ g).1 := fun M h => by
    show _ = _
    conv_lhs => rw [← h, mul_assoc, star_mul, mul_one]
  have t0 : (Bᴴ * B).trace ≠ 0 := by
    open scoped ComplexOrder in exact fun h => B0 (trace_conjTranspose_mul_self_eq_zero_iff.1 h)
  have e2 : (ρ g).1 * (Bᴴ * B) * (ρ g).1ᴴ = (star ζ * ζ) • (Bᴴ * B) :=
    calc _ = ((ρ g).1 * B * (ρ g).1ᴴ)ᴴ * ((ρ g).1 * B * (ρ g).1ᴴ) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]; rw [← mul_assoc (ρ g).1ᴴ, star_mul, one_mul]
      _ = _ := by rw [e, conjTranspose_smul, smul_mul_smul_comm]
  have z1 : star ζ * ζ = 1 := by
    have := congrArg trace e2
    rw [tφ, trace_smul, smul_eq_mul] at this
    exact mul_right_cancel₀ t0 (by rw [← this, one_mul])
  obtain ⟨c, hc⟩ := all (Bᴴ * B) (cm _ (by rw [e2, z1, one_smul])) fun x m => (comm_star ρ b.1 x m).mul_left (b.1 x m)
  have c0 : c ≠ 0 := by rintro rfl; simp [hc] at t0
  have l : (c⁻¹ • Bᴴ) * B = 1 := by rw [smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have e3 : (ρ g).1 * B = ζ • (B * (ρ g).1) := by rw [← smul_mul_assoc, ← e, mul_assoc, star_mul, mul_one]
  have : tr ρ g = ζ * tr ρ g :=
    calc tr ρ g = ((c⁻¹ • Bᴴ) * ((ρ g).1 * B)).trace := by rw [trace_mul_comm, mul_assoc, mul_eq_one_comm.1 l, mul_one, tr]
      _ = _ := by rw [e3, mul_smul_comm, ← mul_assoc, l, one_mul, trace_smul, smul_eq_mul, tr]
  obtain rfl : ζ = 1 := mul_right_cancel₀ ne (by rw [← this, one_mul])
  obtain ⟨a, rfl⟩ := all B (cm _ (by rw [e, one_smul])) b.1
  have := b.2
  simp [d0] at this
  simp [this] at B0

theorem second [n : K.Normal] (irr : IrrOn K ρ) (σ : Rep G d) (e : ∀ x ∈ K, σ x = ρ x) : ∃ s : G →ₜ* Circle, K ≤ componentMapKernel s ∧ ∀ g, tr σ g = s g * tr ρ g := by
  have : ∀ g, ∃ c : ℂ, ((ρ g)⁻¹ * σ g).1 = c • 1 := fun g => irr.2 _ fun x m => by
    have : Commute ((ρ g)⁻¹ * σ g) (ρ x) := by
      have := e _ (n.conj_mem x m g)
      simp only [map_mul, map_inv, e x m] at this
      show _ = _
      rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 this]; group
    exact congrArg Subtype.val this.eq
  choose c hc using this
  let o : Fin d := ⟨0, irr.1⟩
  have inj : ∀ {a b : ℂ}, a • (1 : Mat d) = b • 1 → a = b := fun h => by simpa using congrFun (congrFun h o) o
  have h : ∀ g, (σ g).1 = c g • (ρ g).1 := fun g => by
    rw [← mul_one (ρ g).1, ← mul_smul_comm, ← hc]
    exact congrArg Subtype.val (mul_inv_cancel_left (ρ g) (σ g)).symm
  have un : ∀ g (a : ℂ), (σ g).1 = a • (ρ g).1 → c g = a := fun g a k => inj (by rw [← mul_star ρ g, ← smul_mul_assoc, ← smul_mul_assoc, ← h, k])
  have nm : ∀ g, ‖c g‖ = 1 := fun g => by
    have := star_mul σ g
    rw [h, conjTranspose_smul, smul_mul_smul_comm, star_mul] at this
    have := inj (this.trans (one_smul _ _).symm)
    rw [Complex.star_def, Complex.conj_mul'] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact_mod_cast this)
  have ct : Continuous c := by
    have : c = fun g => ((ρ g)⁻¹ * σ g).1 o o := funext fun g => by simp [hc]
    rw [this]
    exact (continuous_subtype_val.comp (ρ.continuous.inv.mul σ.continuous)).matrix_elem o o
  refine ⟨⟨MonoidHom.mk' (fun g => ⟨c g, mem_sphere_zero_iff_norm.2 (nm g)⟩) fun a b => Circle.ext (un _ _ ?_), ct.subtype_mk _⟩,
    fun x m => Circle.ext (un _ _ (by rw [e x m]; exact (one_smul _ _).symm)), fun g => by rw [tr, h, trace_smul]; rfl⟩
  rw [val_mul, val_mul, h, h, smul_mul_smul_comm]; rfl

end GeneralLinearForms.Unique.CliffP

namespace GeneralLinearForms.Unique
open CliffP

theorem s_cliff (h1 : St_char) : St_cliff := by
  intro G K _ d ρ
  refine ⟨fun g _ => first ρ g, fun c irr f h e => ?_⟩
  obtain ⟨σ, rfl⟩ := h.rep (d := d) (by rw [e 1 K.one_mem, tr_one])
  obtain ⟨B, hB⟩ := (h1 (G.sub K c)).2.2.2 d (σ.comp (incl K)) (ρ.comp (incl K)) (funext fun x => e x.1 x.2)
  obtain ⟨s, k, t⟩ := second ρ irr ⟨(MulAut.conj B).toMonoidHom.comp σ.toMonoidHom, (continuous_const.mul σ.continuous).mul continuous_const⟩
    fun x m => (hB ⟨x, m⟩).symm
  refine ⟨s, k, fun g => .trans ?_ (t g)⟩
  show _ = (B.1 * (σ g).1 * star B.1).trace
  rw [trace_mul_cycle, B.2.1, one_mul, tr]

end GeneralLinearForms.Unique
