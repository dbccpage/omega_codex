import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.Support
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section lists
variable {k : Type} [Field k] [NumberField k] {N : ℕ} {w : RamanujanSelberg.Pl k}

theorem gain_prod (m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ)) :
    ∀ l : List (Bool × GL (Fin N) (w.adicCompletion k)),
    (l.map fun p => gain m p.2).prod = ((LocalCorrespondence.lf w).q : ℝ) ^ ((l.map fun p => ∑ i, m p.2 i).sum)
  | [] => by simp
  | p :: l => by
    rw [List.map_cons, List.prod_cons, gain_prod m l, List.map_cons, List.sum_cons, zpow_add₀ (q_pos' (w := w)).ne']
    rfl

theorem card_prod_le {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ)) :
    ∀ l : List (Bool × GL (Fin N) (w.adicCompletion k)), (∀ p ∈ l, (∀ i, 0 ≤ m p.2 i) ∧ dpow w ϖ (m p.2) p.2) →
    (l.map fun p => ((Jof w p.2).card : ℝ)).prod ≤ ((l.map fun p => gain m p.2).prod) ^ (N * N)
  | [], _ => by simp
  | p :: l, h => by
    obtain ⟨h0, hd⟩ := h p List.mem_cons_self
    have ih := card_prod_le hϖ m l fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    have hc := card_reps_le hϖ hd h0 (Jof_spec w p.2)
    have hs : 0 ≤ ∑ i, m p.2 i := Finset.sum_nonneg fun i _ => h0 i
    have hc' : ((Jof w p.2).card : ℝ) ≤ gain m p.2 ^ (N * N) := by
      refine hc.trans_eq ?_
      unfold gain
      rw [← zpow_natCast, ← zpow_natCast (((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, m p.2 i)), ← _root_.zpow_mul]
      congr 1; push_cast; rw [Int.toNat_of_nonneg hs]; ring
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_pow]
    exact mul_le_mul hc' ih (List.prod_nonneg fun _ h' => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h'; positivity) (pow_nonneg (le_trans zero_le_one (gain_ge h0)) _)
end lists

section main
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem norm_basicFunction_le {Q : QS G} {n : ℕ} {t : GL (Fin (2 * n + 1)) Q.x.K} {c : ℂ} {ω : Q.x.Kˣ →* ℂˣ}
    (hω1 : ∀ z, ‖(ω z : ℂ)‖ = 1) (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) :
    ‖conjugateMaximalCompactTestFunction Q n t c ω s‖ ≤ ‖c‖ := by
  unfold conjugateMaximalCompactTestFunction
  rw [norm_mul]
  split_ifs
  · rw [hω1, mul_one]
  · rw [norm_zero, mul_zero]; exact norm_nonneg c

theorem scalesMinorBoundLeft_diagonal_conj {Q : QS G} {n : ℕ} {t : GL (Fin (2 * n + 1)) Q.x.K} (ht : t.val.IsDiag) (r : ℕ)
    {a₁ κ a₂ : GL (Fin (2 * n + 1)) Q.x.K} {β : ℝ} (hβ : 0 ≤ β)
    (h1 : ScalesMinorBoundLeft (x := Q.x) r a₁.val 1) (hκ : κ ∈ RamanujanSelberg.KO Q.w (2 * n + 1)) (h2 : ScalesMinorBoundLeft (x := Q.x) r a₂.val β) :
    MinorsBoundedBy (x := Q.x) r (t * a₁ * κ * (a₂ * t⁻¹)).val (ct t * β) := by
  have hd1 : ScalesMinorBoundLeft (x := Q.x) r t.val (∏ i, max 1 ‖t.val i i‖) := by
    have := diag_gen (x := Q.x) (r := r) (fun i => t.val i i)
    rwa [← diag_of ht] at this
  have hd2 : ScalesMinorBoundLeft (x := Q.x) r (t⁻¹).val (∏ i, max 1 ‖(t.val i i)⁻¹‖) := by
    rw [inv_val_diag ht]; exact diag_gen (x := Q.x) _
  have hk : ScalesMinorBoundLeft (x := Q.x) r κ.val 1 := scalesMinorBoundLeft_of_integral (x := Q.x) (congruent_zero_of_mem_integralGL (x := Q.x) hκ).1
  have p1 := le_trans zero_le_one (one_le_prod_max (x := Q.x) fun i => (t.val i i)⁻¹)
  have hX := scalesMinorBoundLeft_mul (x := Q.x) (mul_nonneg hβ p1)
    (scalesMinorBoundLeft_mul (x := Q.x) zero_le_one (scalesMinorBoundLeft_mul (x := Q.x) zero_le_one hd1 h1) hk) (scalesMinorBoundLeft_mul (x := Q.x) p1 h2 hd2)
  have := hX 1 1 zero_le_one (minorBound_one_matrix r)
  rw [Matrix.mul_one] at this
  simp only [Units.val_mul, Matrix.mul_assoc] at this ⊢
  refine fun I J => (this I J).trans_eq ?_
  unfold ct; ring
end main
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
