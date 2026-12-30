import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.CharpolyStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.UnitNonvanishing
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.PoleBoundCriterion
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem co_mul_uniform_monomial {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]
    (C : PolarGapLaurentChart D ℂ_[l] K) (N : ℤ) (y : K) (j : Fin (r + 1)) (n : ℤ) :
    C.co (y * Q.mo C (fun _ => N)) j n = C.co y j (n - N) := by
  have rf : C.co (Q.mo C (fun _ => N)) = fun _ => Pi.single N 1 := by
    unfold Q.mo
    exact co_of_eq_of_bounded C.toLr _ ⟨1, fun j i => by
      by_cases h : i = N
      · subst h; simp
      · simp [Pi.single_apply, h]⟩
      (fun j => tendsto_atBot_zero_of_eventually_zero _ N (fun i hi => by simp [Pi.single_apply, show i ≠ N by omega]))
  rw [mul_comm, co_mul_of_single_support C.toLr j N (fun i hi => by rw [rf]; simp [Pi.single_apply, hi]) n, rf]
  simp

theorem existsMulWithPolesAtCentres_holds : ExistsMulWithPolesAtCentres := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X w hw hwA
  have : IsAlgClosed Ω := b.ok.1.1
  have hF : IsFunField Ω F := M.ff.1
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨g, hg, -⟩ := riemannRoch_exists_section_basePointFree (K := Ω) hF
  obtain ⟨Ew, hEw⟩ := hdiv w hw
  set D0 : HDiv Ω F := ∑ j, Finsupp.single (X.Q j 0) (1 : ℤ) with hD0
  set En : HDiv Ω F := Finsupp.mapRange (fun n : ℤ => min n 0) (by simp) Ew with hEn
  have hEn0 : ∀ P, En P ≤ 0 := fun P => by simp [hEn]
  have hEn1 : ∀ P, En P ≤ Ew P := fun P => by simp [hEn]
  set N : ℕ := g + (-En.deg).toNat with hN
  have hdegD0 : D0.deg = ((r + 1 : ℕ) : ℤ) := by
    change degHom Ω F D0 = _
    rw [hD0, map_sum]
    change ∑ j : Fin (r + 1), HDiv.deg (Finsupp.single (X.Q j 0) (1 : ℤ)) = _
    simp [divisor_deg_single₃, hdeg1]
  have hdeg : (g : ℤ) ≤ (En + N • D0).deg := by
    rw [divisor_deg_add₄]
    change (g : ℤ) ≤ En.deg + degHom Ω F (N • D0)
    rw [map_nsmul]
    change (g : ℤ) ≤ En.deg + N • D0.deg
    rw [hdegD0, nsmul_eq_mul]
    have h1 : (N : ℤ) ≤ (N : ℤ) * ((r + 1 : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by omega
      nlinarith
    have h2 : (g : ℤ) ≤ En.deg + N := by rw [hN]; push_cast; omega
    linarith
  obtain ⟨h, Eh, ⟨hh0, hEh⟩, hge⟩ := hg (En + N • D0) hdeg
  rw [Finsupp.le_def] at hge
  refine ⟨h, hh0, ?_, N, ?_⟩
  · have hle : 0 ≤ Eh + N • D0 := by
      rw [Finsupp.le_def]
      intro P
      have := hge P
      rw [Finsupp.add_apply, Finsupp.add_apply] at this
      rw [Finsupp.add_apply]
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      linarith [hEn0 P]
    exact ((Q.PoleBoundCriterion.mem_A_and_mul_monomial_mem_B_iff X N ⟨hh0, hEh⟩).2 hle).1
  · have hEhw : IsDivOf Ω F (h * w) (Eh + Ew) := fun V t ht => by
      rw [map_mul, hEh V t ht, hEw V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]
    have hle2 : 0 ≤ (Eh + Ew) + N • D0 := by
      rw [Finsupp.le_def]
      intro P
      have := hge P
      rw [Finsupp.add_apply, Finsupp.add_apply] at this
      rw [Finsupp.add_apply, Finsupp.add_apply]
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      linarith [hEn1 P]
    have hB := ((Q.PoleBoundCriterion.mem_A_and_mul_monomial_mem_B_iff X N ⟨mul_ne_zero hh0 hw, hEhw⟩).2 hle2).2
    have hpo := ((C.ft _).2.1).1 hB
    intro j n hn
    have e := congrFun hpo (j, (-(n + N) - 1).toNat)
    unfold po at e
    rw [co_mul_uniform_monomial] at e
    have ei : -((((-(n + (N : ℤ)) - 1).toNat : ℕ) : ℤ) + 1) - (N : ℤ) = n := by omega
    rw [ei] at e
    exact e
end PadicSections.G.LocalCurveModels
