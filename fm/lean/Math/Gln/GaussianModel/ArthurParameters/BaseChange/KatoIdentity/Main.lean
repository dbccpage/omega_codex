import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Density

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place arch)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v : Place E} (ℓ : Tame v)
  (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) {g χ : ι → ℂˣ}

theorem shift_add {μ ν} (p : Contracts C μ) (q : Contracts C ν) : shift G ℓ π (μ + ν) = shift G ℓ π μ * shift G ℓ π ν :=
  KatoIdentity.shift_add G ℓ π p.isDominant q.isDominant

theorem exists_module {φ} (e : ∀ μ, Contracts C μ → shift G ℓ π μ φ = (char μ χ).1 • φ) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ φ ∈ V ∧ ∀ x, ∀ y ∈ V, coset π (iwahori G ℓ) x y ∈ V := KatoIdentity.exists_module G ℓ π fun μ p => by
  have ne := zpow_ne_zero (∑ i, μ i) (pow_ne_zero ℓ.d (Nat.cast_ne_zero (R := ℂ) |>.2 (Spectrum.absNorm_ne_zero v)))
  refine ⟨.mk0 _ (inv_ne_zero ne) * char μ χ, ?_⟩
  rw [Units.val_mul, mul_smul, ← e μ p, shift, _root_.smul_apply, Units.val_mk0, inv_smul_smul₀ ne, KatoIdentity.step]

theorem exists_const (t : ∀ i, (χ i).1 = v.asIdeal.absNorm ^ ℓ.d) {φ}
    (e : ∀ μ, Contracts C μ → shift G ℓ ((automorphic G E).comp (G.place v)) μ φ = (char μ χ).1 • φ) : ∃ c : ℂ, φ = Lp.const 2 (G.measure E) c := by
  have ne := pow_ne_zero ℓ.d (Nat.cast_ne_zero (R := ℂ) |>.2 (Spectrum.absNorm_ne_zero v))
  have : (char C.reg χ).1 = ((v.asIdeal.absNorm : ℂ) ^ ℓ.d) ^ ∑ i, C.reg i := by
    simp only [char, MonoidHom.mk'_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val, t]
    exact Finset.univ.induction (by simp) (by simp +contextual [zpow_add₀ ne])
  specialize e _ C.A_reg_pos
  rw [shift, _root_.smul_apply, ← this, ← KatoIdentity.step] at e
  exact KatoIdentity.exists_const G v (KatoIdentity.rep_eq_self G ℓ (KatoIdentity.localRep G v) (smul_right_injective _ (Units.ne_zero _) e))

variable (v) in
theorem isClosed_spectrum : IsClosed {g | G.InSpectrum v g} := by
  simp only [KatoIdentity.inSpectrum_iff]
  exact (isCompact_joint _).isClosed.preimage (KatoIdentity.setting G v).continuous_ω

variable {G ℓ}

theorem inSpectrum_turn (w : C.Weyl) : G.InSpectrum v (turn g w) ↔ G.InSpectrum v g := by simp only [KatoIdentity.inSpectrum_iff, KatoIdentity.Setting.ω_turn]

theorem mem_closure_occurs (h : G.InSpectrum v g) : ∃ w : C.Weyl, turn g w ∈ closure {χ | Dominant χ ∧ ∀ ℓ : Tame v, Occurs G ℓ (χ ^ ℓ.d)} :=
  KatoIdentity.mem_closure_occurs G v h

theorem Occurs.inSpectrum (h : Occurs G ℓ χ) (dom : Dominant χ) (one : ℓ.d = 1) (full : ∀ s, Valued.v s.1 = 1 → s ∈ ℓ.S) : G.InSpectrum v χ :=
  h.elim fun _ h => KatoIdentity.inSpectrum_of_eigen G v h.2 dom one full

end ArthurParameters.Change
