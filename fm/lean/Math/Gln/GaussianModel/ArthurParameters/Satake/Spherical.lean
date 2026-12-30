import Gln.GaussianModel.ArthurParameters.Satake.ChamberHecke
import Gln.GaussianModel.ArthurParameters.Spectrum.Eigenvector
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LocalParabolic

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open NumberField IsDedekindDomain Chevalley _root_.ArthurParameters.Bound _root_.ArthurParameters.Spectrum
variable {ι n m E X : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {C : Cartan ι} {G : Chevalley C n}
  [Field E] [NumberField E] {v : HeightOneSpectrum (𝓞 E)} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {g : ι → ℂˣ}

theorem isForm {ρ} {ξ : X} (h : G.IsForm v g ρ ξ) (D : Disc (v.adicCompletionIntegers E) (v.adicCompletion E)) [D.IsField]
    [Finite (_ ⧸ Ideal.span {D.t})] {f : Chamber G D → X} (e : ∀ x : G.points _, f x = ρ x ξ) : IsForm v.asIdeal.absNorm g (hop ·) f := by
  have a : Associated (disc v).t D.t := associated_of_dvd_dvd (of_not_not (mt (disc v).isUnit_iff.2 Disc.IsField.not_isUnit)) (of_not_not (mt D.isUnit_iff.2 Disc.IsField.not_isUnit))
  have card : residues D = v.asIdeal.absNorm := by rw [← Induce.card_residues v, Ideal.span_singleton_eq_span_singleton.2 a]
  have val : Valued.v D.τ.1 = WithZero.exp (-1 : ℤ) := by
    obtain ⟨u, e⟩ := a
    rw [← valued_disc v, ← D.map_t, ← (disc v).map_t, ← e, map_mul, map_mul]
    exact (congrArg _ (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u.isUnit)).trans (mul_one _)
  have hJ (k) : k ∈ G.integral v ↔ k.1 ∈ G.hyper D := by rw [hyper_eq, scheme_eq_points]; rfl
  obtain ⟨W, wave, hecke⟩ := h.hecke
  refine card ▸ isForm_of_hecke hJ (G.finite_doubleCoset v) (isPlaneWave_mul_of_mem_integral wave) (fun w x ⟨u, hu, i, hi, eq⟩ => ?_) h.fixed (QuotientGroup.forall_mk.2 hecke) e
  obtain ⟨k, mem, e⟩ := exists_integral G v (mul_mem (G.lift_mem_hyper D w.lin) (G.I_le_hyper D hi))
  exact card ▸ wave x u w.shift D.τ k mem (G.isUnipotent_iff.2 hu) val (by simp [eq, e, affLift, mul_assoc])

theorem Cuts.trace_inv {V : DualRep C m} {P l} {D : List C.Node} {x : Mat D D} (cuts : Cuts l x V P) (h : G.InSpectrum v g) :
    (V.torus g⁻¹ * P).trace = starRingEnd ℂ (V.torus g * P).trace := by
  obtain ⟨X, _, _, ρ, ξ, h⟩ := h.exists_form
  have big := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have : Finite (_ ⧸ Ideal.span {(disc v).t}) := Nat.finite_of_card_ne_zero (by rw [Induce.card_residues]; omega)
  have out (x : G.points _) : ρ (x : Chamber G (disc v)).out ξ = ρ x ξ := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul ((G.I (disc v)).subgroupOf _) x; simp [e, h.fixed _ ((G.mem_integral_hyper v).2 (G.I_le_hyper _ k.2))]
  let f : equivariant (disc v) (.id _) ρ := ⟨(ρ ·.out ξ), fun γ => QuotientGroup.forall_mk.2 fun x => (out (γ * x)).trans (by simp [out])⟩
  have one : f.1 ↑(1 : G.points (v.adicCompletion E)) = ξ := (out 1).trans (by simp)
  have form := isForm_hops (f := f) (isForm h _ out)
  have form' := form.adjoint (by omega) (fun a => innerₛₗ ℂ (a.1 ↑(1 : G.points (v.adicCompletion E))) ∘ₗ .proj ↑(1 : G.points (v.adicCompletion E)) ∘ₗ (equivariant (disc v) (.id _) ρ).subtype)
    (fun _ _ => inner_conj_symm ..) (by simp [one, h.norm]) fun _ => inner_heckeOperator_symm h.unitary
  obtain ⟨a, _, pos, -, ⟨c, -, eig⟩, -⟩ := cuts.character big
  have := smul_left_injective ℂ (m := f) (fun z => by simpa [← one, z] using h.norm) ((eig _ _ _ _ form).symm.trans (eig _ _ _ _ form'))
  rw [mul_left_cancel₀ (by simpa using pos.ne') this, cuts.real]; simp

end ArthurParameters.Satake
