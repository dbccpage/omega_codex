import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.SphericalWhittakerFunction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.LocalZetaIntegral

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem diagonal_const_one₄ {R : Type} [CommRing R] : (dg fun _ : Fin n => (1 : Rˣ)) = 1 := by
  refine Units.ext ?_
  show Matrix.diagonal _ = 1
  rw [← Matrix.diagonal_one]; rfl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → AdelicAnalysis.St_dif → SymmetricFunctions.LocalIwasawaDecomposition₃ → MirabolicExpansion.CoefficientFourierRelation → MirabolicExpansion.St_fac → SphericalWhittakerShintaniFormula := by
  intro hb hc _ _ _ hchar cusp hmat co1 co2 dif iwa co4 fac k _ _ _ _ v c f φ b ϖ hUn hϖ hCl hS
  have Bs := hb k
  have C := hc k f.n
  have A := co1 k f.n c
  obtain ⟨D, hD⟩ := dif k
  obtain ⟨hcf, -⟩ := id hCl
  have pr : b.prod ≠ 0 := by
    obtain ⟨η, -, -, h⟩ := (hchar k).1 ⟨f.n, f.pos, φ, hcf⟩
    have := (h v b hS).2
    intro e; rw [e, norm_zero] at this; exact zero_ne_one this
  obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hCl
  have base : Base c D ({v}ᶜ : Set (Pl k)) (fun _ : Fin f.n => (1 : (Ad k)ˣ)) := fun i => ⟨by simp, fun w _ => by simp, fun _ w hw => by
    have e : w = v := by simpa using hw
    subst e
    have : (rt (fun _ : Fin f.n => (1 : (Ad k)ˣ)) i) = 1 := by unfold rt; split_ifs <;> simp
    rw [this, Units.val_one, mul_one]
    exact hUn.2 D hD w hw⟩
  obtain ⟨s, hs⟩ := fac k f.n c D v ϖ b hD hϖ pr
  have hs' := fun g hg => hs φb ({v}ᶜ) (fun _ => 1) g (cl_inv hCl) hS (by simp) base hg
  simp only [diagonal_const_one₄, one_mul] at hs'
  have W3 : ∀ y, gv v y = 1 → ∀ l, co c 0 ⇑φb (y * finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 ⇑φb y := fun y hy l => by
    rw [comm_v C hy]
    exact (hs' y (by rw [hy]; exact one_mem _)).2 l
  have cu : IsCuspidalFunction₂ ⇑φb := (cusp k f.n _).1 hcf
  have ne : co c 0 ⇑φb ≠ 0 := (co4 k f.n c φb hUn.1 cu).2 fun e => hcf.ne (by rw [e]; rfl)
  obtain ⟨g, hg⟩ : ∃ g, co c 0 ⇑φb g ≠ 0 := by
    by_contra h
    push Not at h
    exact ne (funext h)
  obtain ⟨y, hy⟩ : ∃ y, y = g * (finitePlaceEmbedding v (gv v g))⁻¹ := ⟨_, rfl⟩
  have yv : gv v y = 1 := by rw [hy, map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel]
  have ge : g = y * finitePlaceEmbedding v (gv v g) := by rw [hy, inv_mul_cancel_right]
  obtain ⟨l, ⟨u, κ, hu, hκ, hd⟩, -⟩ := iwa k v f.n ϖ hϖ (gv v g)
  have y0 : co c 0 ⇑φb y ≠ 0 := fun e => hg (by
    obtain ⟨u1, -⟩ := unipotent_localEmbedding₂ Bs v hu
    rw [ge, hd, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← A.rt]
    have : (fun x => φb (x * finitePlaceEmbedding v κ)) = ⇑φb := funext fun x => hS.2.1 κ hκ x
    rw [this, comm_v C yv, mul_assoc, (co2 k f.n c φb (cl_inv hCl) 0).2.1 _ _ (((hmat (Ad k) f.n).z0 _).2.2.1.1 u1), W3 y yv, e]
    simp)
  obtain ⟨P, s0⟩ := (hs' y (by rw [yv]; exact one_mem _)).1 y0
  exact ⟨s, P, s0, W3, y, yv, y0⟩

end GeneralLinearForms.Proofs₂.SphericalWhittakerFunction₂
