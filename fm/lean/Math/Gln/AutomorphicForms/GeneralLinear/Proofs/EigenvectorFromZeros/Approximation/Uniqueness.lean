import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.ColumnLemmas
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximationUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.GluingUnipotentInvariance

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem mul_mem_YP_of_qs {S : Finset (Pl k)} {y g : G k (m + 1)} (hy : IsUnipotentFromRow m y) (hg : g ∈ CentreMirabolicLocus S) : y * g ∈ CentreMirabolicLocus S := by
  have e : ∀ b : Fin (m + 1), b.val < m → y.val (Fin.last m) b = 0 := fun b hb => by
    rw [hy (Fin.last m) b (by simp) (Fin.le_last b), if_neg (fun e => by rw [← e] at hb; simp at hb)]
  refine ⟨?_, fun u hu => ?_⟩
  · rw [map_mul]; exact centreMirabolic_mul₂ (fun b hb => show pinf (y.val (Fin.last m) b) = 0 by rw [e b hb, map_zero]) hg.1
  · rw [map_mul]; exact centreMirabolic_mul₂ (fun b hb => show pv u (y.val (Fin.last m) b) = 0 by rw [e b hb, map_zero]) (hg.2 u hu)

theorem centreMirabolicSet_of_trivialOnSet {S : Finset (Pl k)} {g : G k (m + 1)} (hg : g ∈ Y1 S) : g ∈ CentreMirabolicLocus S :=
  ⟨hg.1, fun u hu b hb => by rw [hg.2 u hu, Units.val_one, Matrix.one_apply_ne (fun e => by rw [← e] at hb; simp at hb)]⟩

theorem main : AdelicBasicFactsHold → WhittakerRays.St_expand → St_dens → St_uniq := by
  intro kit expand dens k _ _ _ _ m S M c Θ hc hM cΘ hI hL hZ hW
  have C := kit.cmp k (m + 1)
  have qu : ∀ h : G k m, IsUnipotentFromRow m (uh h) := fun h => (((kit.mat (Ad k) (m + 1)).up m m.le_succ h).2.1 m le_rfl).2 fun a _ ha => absurd a.isLt (by omega)
  have inv : ∀ γ g, Θ (rat γ * g) = Θ g := fun γ g => hI γ g fun a _ h => absurd a.isLt (by omega)
  have s1 : ∀ g ∈ CentreMirabolicLocus S, Θ g = 0 := fun g hg => by
    have z : (fun h : G k m => co c 0 Θ (up m.le_succ h * g)) = fun _ => 0 := funext fun h => hW _ (mul_mem_YP_of_qs (qu h) hg)
    have := expand k m c (CentreMirabolicLocus S) Θ hc (fun y g hy hg => mul_mem_YP_of_qs hy hg) cΘ (fun γ g _ => inv γ g) hZ g hg
      (by rw [z]; exact ⟨continuous_const, 0, fun _ _ => ⟨1, 0, fun _ _ _ _ _ => by simp⟩⟩)
    rw [this, z]; simp [sumOverUnipotentCosets]
  have s2 : ∀ g, Ofs S g → Θ g = 0 := fun g hg => by
    by_contra hne
    obtain ⟨r, y, g', κ, hU, -, hy, n, e⟩ := dens k m S M g hM hg {x | Θ x ≠ 0} ((isOpen_ne.preimage cΘ).mem_nhds hne)
    refine hU ?_
    rw [← hL κ g' ⟨n.1, fun u hu => absurd (Set.mem_univ u) hu, n.2.2⟩, ← e, inv]
    exact s1 y (centreMirabolicSet_of_trivialOnSet hy)
  funext g
  obtain ⟨γ, hC⟩ := ((kit.weakApproximation₄ k (m + 1) S M).2.2 g).1
  obtain ⟨κ, i3, f3⟩ := C.ex 1 (fun u => if u ∈ S then gv u (rat γ * g) else 1) (by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with u hu
    rw [if_neg (by simpa using hu)]; exact one_mem _)
  have n' : Near Set.univ 0 M κ := ⟨by rw [i3, Units.val_one, sub_self, norm_zero], fun u hu => absurd (Set.mem_univ u) hu, fun u => by
    by_cases hu : u ∈ S
    · rw [f3, if_pos hu]; exact hC u hu
    · rw [f3, if_neg hu]; exact ⟨one_mem _, fun a b => by simp⟩⟩
  have := s2 (rat γ * g * κ⁻¹) fun u hu => by rw [map_mul, map_inv, f3, if_pos hu, mul_inv_cancel]
  rw [← hL κ _ n', inv_mul_cancel_right, inv] at this
  exact this

end GeneralLinearForms.Proofs₂.ApproximationUniqueness
