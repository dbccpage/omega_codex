import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.ExactStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory

theorem exists_embedding_norm_sub_lt {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (z : ℂ_[l]) (ε : ℝ)
    (hε : 0 < ε) : ∃ c : Ω, ‖b.j c - z‖ < ε := by
  have hd : DenseRange (algebraMap (PadicAlgCl l) ℂ_[l]) := by
    have := UniformSpace.Completion.denseRange_coe (α := PadicAlgCl l)
    convert this using 1
    ext x; exact (PadicComplex.coe_eq l x).symm
  rw [Metric.denseRange_iff] at hd
  obtain ⟨a, ha⟩ := hd z ε hε
  have h1 : IsAlgebraic ℚ_[l] a := Algebra.IsAlgebraic.isAlgebraic a
  have halg : IsAlgebraic ℚ_[l] (algebraMap (PadicAlgCl l) ℂ_[l] a) :=
    h1.algHom (IsScalarTower.toAlgHom ℚ_[l] (PadicAlgCl l) ℂ_[l])
  obtain ⟨c, hc⟩ := ((b.ok.2.2.2) _).2 halg
  refine ⟨c, ?_⟩
  rw [hc, ← dist_eq_norm, dist_comm]; exact ha

theorem co_c_mul_eq_mul_co {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (s : S) (x : K)
    (j : Fin (r + 1)) (n : ℤ) : L.co (L.c s * x) j n = s * L.co x j n := by
  have h := L.mu (L.c s) x j n
  have h2 : (fun i => L.co (L.c s) j i * L.co x j (n - i)) = fun i => if i = 0 then s * L.co x j n else 0 := by
    funext i; rw [L.cs]; split_ifs with hi <;> simp [hi]
  rw [h2] at h
  exact h.unique (hasSum_ite_eq 0 _)

theorem padicComplex_norm_hasSum_le {ι : Type} {l : ℕ} [Fact l.Prime] {f : ι → ℂ_[l]} {s : ℂ_[l]} {η : ℝ} (hη : 0 ≤ η)
    (h : HasSum f s) (hf : ∀ i, ‖f i‖ ≤ η) : ‖s‖ ≤ η := by
  rw [← h.tsum_eq]; exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hη hf

section V
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem iota_polarCoeff_eq_coe (X : ModelInDiscsAtInfinity M τ C) (p : PolarIndex r) (j : Fin (r + 1)) (n : ℤ) :
    C.ι (D.a p j n) = ((D.a p j n : IntegerSubring₃ k) : ℂ_[l]) := by
  rw [X.pl.2.1]; rfl

theorem const_mem_regularOffDiscs (s : ℂ_[l]) : C.c s ∈ C.A := by
  rw [(C.ft _).1]; intro j n
  have hco : ∀ p, po (C.co (C.c s)) p = 0 := by
    intro p; simp only [po, C.cs]
    rw [if_neg (by omega)]
  simp only [hco, zero_mul]
  convert hasSum_zero using 1
  rw [C.cs, C.cs]; split_ifs <;> simp_all

theorem expansion_basisFun_mem (X : ModelInDiscsAtInfinity M τ C) (p : PolarIndex r) : X.ex (X.fn p) ∈ C.A := by
  rw [(C.ft _).1]
  intro j n
  have hco : C.co (X.ex (X.fn p)) = fun j n => ((D.a p j n : IntegerSubring₃ k) : ℂ_[l]) := X.xp.2.1 p
  rw [hco]
  simp only [iota_polarCoeff_eq_coe X]
  by_cases hp : p ∈ D.Γ
  · have h0 : D.a p = 0 := (D.ec p).1 hp
    simp [h0, po]
  · have hterm : ∀ p', po (fun j n => ((D.a p j n : IntegerSubring₃ k) : ℂ_[l])) p' * ((D.a p' j n : IntegerSubring₃ k) : ℂ_[l]) =
        if p' = p then ((D.a p j n : IntegerSubring₃ k) : ℂ_[l]) else 0 := by
      intro p'
      by_cases hp' : p' ∈ D.Γ
      · have h0 : D.a p' = 0 := (D.ec p').1 hp'
        have hne : p' ≠ p := fun h => hp (h ▸ hp')
        simp [h0, hne]
      · have h1 := (D.ec p).2.2.1 p' hp' hp
        have : po (fun j n => ((D.a p j n : IntegerSubring₃ k) : ℂ_[l])) p' = ((po (D.a p) p' : IntegerSubring₃ k) : ℂ_[l]) := rfl
        rw [this, h1]; split_ifs with h <;> simp [h]
    have hv : (((D.a p j n : IntegerSubring₃ k) : ℂ_[l]) - if n = 0 then ((D.a p 0 0 : IntegerSubring₃ k) : ℂ_[l]) else 0) =
        ((D.a p j n : IntegerSubring₃ k) : ℂ_[l]) := by rw [(D.ec p).2.1]; simp
    rw [hv]
    convert hasSum_ite_eq p ((D.a p j n : IntegerSubring₃ k) : ℂ_[l]) using 1
    funext p'; exact hterm p'

end V
end PadicSections.G.LocalCurveModels.Q
