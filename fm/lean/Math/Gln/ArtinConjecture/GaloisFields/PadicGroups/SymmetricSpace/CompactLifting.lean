import Gln.ArtinConjecture.GaloisFields.PadicGroups.SymmetricSpace.LocalSections
set_option autoImplicit false
open MeasureTheory Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.NormalisedInvariantMeasureExistence
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {N : ℕ}

theorem continuous_conjMatrix₃ : Continuous fun A : Matrix (Fin N) (Fin N) Q.x.K => Q.entrywiseConjugate A :=
  continuous_id.matrix_map Q.cont

theorem act_cont (h : Matrix (Fin N) (Fin N) Q.x.K) : Continuous fun s : Q.BorelMatrixSpace N => Q.act s h :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem Ψ_cont : Continuous (Ψ Q N) := by
  have : Ψ Q N = fun g => (g⁻¹).val * Q.entrywiseConjugate g.val := funext (Ψ_val Q)
  rw [this]
  exact Units.continuous_coe_inv.matrix_mul ((continuous_conjMatrix₃ Q).comp Units.continuous_val)

theorem ι_cont : Continuous (ι Q N) := SymplecticTransfer.glMap_cont Q.e.cont

theorem f_bound (R : ℝ) : ∃ M : ℝ, ∀ a, ‖Q.e.f a‖ ≤ R → ‖a‖ ≤ M := by
  have hc := Q.e.cont
  rw [Metric.continuous_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc 0 (1 / (|R| + 1)) (by positivity)
  refine ⟨1 / δ, fun a ha => ?_⟩
  by_contra hlt
  push Not at hlt
  have ha0 : a ≠ 0 := by
    rintro rfl; simp at hlt; linarith [one_div_pos.2 hδ]
  have h1 : dist a⁻¹ 0 < δ := by
    rw [dist_zero_right, norm_inv]
    have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
    rw [inv_lt_comm₀ hpos hδ]; rwa [one_div] at hlt
  have h2 := hδ' _ h1
  rw [map_zero, dist_zero_right, map_inv₀, norm_inv] at h2
  have hpos : 0 < ‖Q.e.f a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ Q.e.f.injective).2 ha0)
  rw [inv_lt_comm₀ hpos (by positivity), one_div, inv_inv] at h2
  linarith [le_abs_self R]

def box (x : LocalCorrespondence.LF) (M : ℝ) : Set (x.G N) := {g | ∀ i j, ‖g.val i j‖ ≤ M ∧ ‖(g⁻¹).val i j‖ ≤ M}

theorem box_compact (x : LocalCorrespondence.LF) (M : ℝ) : IsCompact (box (N := N) x M) := by
  have hS : IsCompact {A : Matrix (Fin N) (Fin N) x.K | ∀ i j, ‖A i j‖ ≤ M} := by
    have := isCompact_univ_pi fun _ : Fin N => isCompact_univ_pi fun _ : Fin N =>
      isCompact_closedBall (0 : x.K) M
    have e : {A : Matrix (Fin N) (Fin N) x.K | ∀ i j, ‖A i j‖ ≤ M} =
        (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N => Metric.closedBall (0 : x.K) M) :=
      Set.ext fun A => ⟨fun h i _ j _ => by simpa [Metric.mem_closedBall, dist_zero_right] using h i j,
        fun h i j => by simpa [Metric.mem_closedBall, dist_zero_right] using h i trivial j trivial⟩
    rw [e]; exact this
  convert (SymplecticTransfer.gl_closedEmb (ι := Fin N) (A := x.K)).isCompact_preimage (hS.prod hS) using 1
  ext g; simp only [box, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod]
  exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩, fun h i j => ⟨h.1 i j, h.2 i j⟩⟩

theorem compact_bounded (x : LocalCorrespondence.LF) {C : Set (x.G N)} (hC : IsCompact C) : ∃ M, C ⊆ box x M := by
  let f : x.G N → ℝ := fun g => ∑ i, ∑ j, (‖g.val i j‖ + ‖(g⁻¹).val i j‖)
  have hf : Continuous f := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (SymplecticTransfer.gl_entry_cont i j).norm.add (SymplecticTransfer.gl_inv_entry_cont i j).norm
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  have key : ∀ g ∈ C, ∀ i j, ‖g.val i j‖ + ‖(g⁻¹).val i j‖ ≤ R := fun g hg i j => by
    have h1 : f g ≤ R := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hR g hg)
    refine le_trans ?_ h1
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (‖g.val i j‖ + ‖(g⁻¹).val i j‖))
      (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => ‖g.val i j‖ + ‖(g⁻¹).val i j‖)
      (fun j _ => by positivity) (Finset.mem_univ j)
  refine ⟨R, fun g hg i j => ⟨?_, ?_⟩⟩
  · linarith [key g hg i j, norm_nonneg ((g⁻¹).val i j)]
  · linarith [key g hg i j, norm_nonneg (g.val i j)]

theorem ι_preimage_compact {C : Set (Q.x.G N)} (hC : IsCompact C) : IsCompact (ι Q N ⁻¹' C) := by
  obtain ⟨R, hR⟩ := compact_bounded Q.x hC
  obtain ⟨M, hM⟩ := f_bound Q R
  refine (box_compact Q.y M).of_isClosed_subset (hC.isClosed.preimage (ι_cont Q)) fun y hy i j => ⟨?_, ?_⟩
  · exact hM _ (hR hy i j).1
  · have h := (hR hy i j).2
    rw [← map_inv] at h
    exact hM _ h

theorem orbitMap_section_inv_eq (j : ℕ) (s : Matrix (Fin N) (Fin N) Q.x.K) (hs : Q.InLocalSymmetricSpace s) (hb : (bj Q j s).det ≠ 0) :
    Ψ Q N (Matrix.GeneralLinearGroup.mkOfDetNeZero (bj Q j s) hb)⁻¹ = s :=
  Ψ_sec Q s hs _ _ (sig_num Q j) (sig_den Q j) hb

theorem lift (C : Set (Q.BorelMatrixSpace N)) (hC : IsCompact C) :
    ∃ C' : Set (Q.x.G N), IsCompact C' ∧ ∀ g, Ψ Q N g ∈ C → ∃ x, ι Q N x * g ∈ C' := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isCompact_empty, fun g h => absurd h (Set.notMem_empty _)⟩
  have hcb : ∀ j : ℕ, Continuous fun s : Q.BorelMatrixSpace N => bj Q j s := fun j => by
    unfold bj; fun_prop
  let hf : Q.BorelMatrixSpace N → ℝ := fun s => ∑ j : Fin (N + 1), ‖(bj Q j s).det‖
  have hfc : Continuous hf := continuous_finsetSum _ fun j _ => ((hcb j).matrix_det).norm
  obtain ⟨s0, hs0, hmin⟩ := hC.exists_isMinOn hne hfc.continuousOn
  have hε : 0 < hf s0 := by
    obtain ⟨j, hj, hdet⟩ := exists_good Q s0
    have := Finset.single_le_sum (f := fun j : Fin (N + 1) => ‖(bj Q j s0).det‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨j, by omega⟩ : Fin (N + 1)))
    exact lt_of_lt_of_le (norm_pos_iff.2 hdet) this
  let Φ : Q.BorelMatrixSpace N → ℝ := fun s => ∑ j : Fin (N + 1), ∑ a, ∑ b,
    (‖bj Q j s a b‖ + ‖(bj Q j s).adjugate a b‖)
  have hΦ : Continuous Φ := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ =>
      ((hcb j).matrix_elem a b).norm.add (((hcb j).matrix_adjugate).matrix_elem a b).norm
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn hΦ.continuousOn
  have hent0 : ∀ s ∈ C, ∀ j : Fin (N + 1), ∀ a b,
      ‖bj Q j s a b‖ + ‖(bj Q j s).adjugate a b‖ ≤ R := fun s hs j a b => by
    have h1 : Φ s ≤ R := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hR s hs)
    refine le_trans ?_ h1
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin (N + 1) => ∑ a, ∑ b,
      (‖bj Q j s a b‖ + ‖(bj Q j s).adjugate a b‖))
      (fun j _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b,
      (‖bj Q j s a b‖ + ‖(bj Q j s).adjugate a b‖))
      (fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖bj Q j s a b‖ + ‖(bj Q j s).adjugate a b‖)
      (fun b _ => by positivity) (Finset.mem_univ b)
  have hent : ∀ s ∈ C, ∀ j : Fin (N + 1), ∀ a b,
      ‖bj Q j s a b‖ ≤ R ∧ ‖(bj Q j s).adjugate a b‖ ≤ R := fun s hs j a b => by
    have := hent0 s hs j a b
    exact ⟨by linarith [norm_nonneg ((bj Q j s).adjugate a b)], by linarith [norm_nonneg (bj Q j s a b)]⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR s0 hs0)
  set ε' := hf s0 / (N + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  refine ⟨box Q.x (max (R / ε') R), box_compact _ _, fun g hg => ?_⟩
  have hj : ∃ j : Fin (N + 1), ε' ≤ ‖(bj Q j (Ψ Q N g)).det‖ := by
    by_contra hno
    push Not at hno
    have h1 : hf (Ψ Q N g) < ∑ _j : Fin (N + 1), ε' := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun j _ => hno j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hε'] at h1
    have h2 : ((N : ℝ) + 1) * (hf s0 / (N + 1)) = hf s0 := by field_simp
    push_cast at h1
    rw [h2] at h1
    exact absurd (hmin hg) (not_le.2 h1)
  obtain ⟨j, hj⟩ := hj
  have hb : (bj Q j (Ψ Q N g)).det ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hε'0 hj)
  have hu := orbitMap_section_inv_eq Q j (Ψ Q N g) (orbitMap_mem_symmetricSpace Q g) hb
  obtain ⟨x, hx⟩ := Ψ_eq Q hu.symm
  refine ⟨x, ?_⟩
  rw [← hx]
  have hv : (Matrix.GeneralLinearGroup.mkOfDetNeZero (bj Q j (Ψ Q N g)) hb).val = bj Q j (Ψ Q N g) := rfl
  intro a b
  have hE := hent _ hg j a b
  constructor
  · rw [Matrix.coe_units_inv, hv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul,
      Ring.inverse_eq_inv', norm_inv]
    refine le_max_of_le_left ?_
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hb), div_eq_mul_inv]
    calc ‖(bj Q j (Ψ Q N g)).adjugate a b‖ ≤ R := hE.2
      _ = ε' * (R * ε'⁻¹) := by rw [mul_comm R, ← mul_assoc, mul_inv_cancel₀ hε'0.ne', one_mul]
      _ ≤ ‖(bj Q j (Ψ Q N g)).det‖ * (R * ε'⁻¹) :=
        mul_le_mul_of_nonneg_right hj (mul_nonneg hR0 (inv_nonneg.2 hε'0.le))
  · rw [inv_inv, hv]
    exact le_max_of_le_right hE.1

end ArtinGaloisProofs.NormalisedInvariantMeasureExistence
