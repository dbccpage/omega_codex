import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.UnipotentFixedVectors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
open Matrix
noncomputable section
namespace GT
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
namespace Loc
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem sup_n {A : Type} [CommRing A] (x : A) : SymplecticTransfer.supA (n x).val = x := by
  simp [SymplecticTransfer.supA, Fin.sum_univ_two, n]
theorem uniT_n {A : Type} [CommRing A] (x : A) : SymplecticTransfer.UniT (n x) := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp_all [n]
theorem noFix_of_generic {ρ : Rp (GLv (Fin 2) v)} (hg : ρ.Good) {ψ : AddChar (Fv K v) Circle} (hψ : ψ ≠ 1)
    (hG : AutomorphicRepresentationsGL.Generic ρ ψ) : NoFix ρ := by
  by_contra hf
  obtain ⟨W, ⟨Λ, hΛ, y, rfl⟩, hne⟩ := hG
  have h1 : ‖((SymplecticTransfer.unif v : (Fv K v)ˣ) : Fv K v)‖ < 1 := by
    rw [SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)
  have fx := fix_sl hg.1 hg.2 (SymplecticTransfer.unif v) h1 hf
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (by ext x; simp [h x])
  have z : ∀ y', Λ y' = 0 := fun y' => by
    have := hΛ (n x) (uniT_n x) y'
    rw [fx, sup_n] at this
    have e : (1 - (ψ x : ℂ)) * Λ y' = 0 := by linear_combination this
    refine (mul_eq_zero.1 e).resolve_left fun h => hx ?_
    exact Circle.ext (by simpa using (sub_eq_zero.1 h).symm)
  exact hne (funext fun g => z _)
theorem n_mem_K {x : Fv K v} (h : ‖x‖ ≤ 1) : n x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [n, h]
  · have : (n x)⁻¹ = n (-x) := Units.ext rfl
    rw [this]
    fin_cases i <;> fin_cases j <;> simp [n, h]
end Loc
theorem noF : NoF := fun K _ _ π v ρ h => by
  obtain ⟨e, he⟩ := (LocalHarmonicAnalysis.locAll.1 K 2 π v).2.2.1 ρ h
  have s := RankinSelbergTheory.Main.sha K 2 π v (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) two_pos (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
  have nf := Loc.noFix_of_generic s.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) s.2
  refine fun y hy => e.map_eq_zero_iff.1 (nf _ fun x => ?_)
  rw [← he, hy]
theorem strict : Strict := fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 => Loc.strict' h1 h2 h3 h4 h5
theorem heckeTFromHeckeU_holds : HeckeTFromHeckeU := fun _ K _ _ v ρ ι _ b ϖ a y g nf lb rb u y0 kf e => by
  have : SecondCountableTopology (GLv (Fin 2) v) := SymplecticTransfer.glSecondCountable
  obtain ⟨ω, hω⟩ := WhittakerFunctionals.schur_gen ρ.π g.1 g.2 (ρ.π (diag ϖ ϖ)) fun h => by
    rw [← map_mul, ← map_mul]
    congr 1
    refine Loc.g2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  exact Loc.hecke_eigenvalue_norm_le_two_sqrt nf lb rb u y0 (fun x hx => kf _ (Loc.n_mem_K hx)) hω e
end GT
