import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.Decomposition

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Hecke FormsAsCovers.Tests.Cusp Space Sheaves Filter Finset Fibres NumberField
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair IsGauss step band)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {Ω : Set P} {Z U : P → ℝ} {S : Ω → ℝ} {t : Rule Ω} {Φ Ψ : Operator P}
variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {pr : P → Pair n} (G : Good n N) {f : Lattices n N → ℝ} {σ ε : ℝ}
variable (h : IsFamily pr) (rank : 2 ≤ frank n)
include h rank

set_option maxHeartbeats 800000 in
theorem combination_mem_fin (w : IsShort f σ) (pos : 0 < ε) : combination pr G (trim f ε) ∈ Submodule.span ℝ
    {Φ | ∃ x : Option (Fin (frank n + 1)), VanishesFarAlongLeg d (special pr G.v) (up (guideOn pr G (x.map fun j => σ + j.1 * Real.log G.v.asIdeal.absNorm))) Φ} := by
  have s := isSpecial h rank G.not_mem
  have eS := (on_legs h rank G).2.2
  have fib := s.fibre
  rw [eS] at fib
  have sm := isSmall_trim G w pos
  have sm₀ : IsSmall (trim f ε) σ := by simpa only [hecke_zero G.not_mem (w.1.trim pos.le), Nat.cast_zero, zero_mul, add_zero] using sm 0
  obtain ⟨⟨K, fine, -⟩, C, bound⟩ := And.intro (exists_fine (N := N) fib.1 (.of_forall fun _ => trivial)) (w.1.bound 1)
  choose W fines _ using fun x => exists_fine (N := N) (fib.window (G.windows.linear x)).1 (.of_forall fun _ => trivial)
  have pW (x) := (fines x).piecewise (fib.window (G.windows.linear x)) sm₀
  have dL (σ) := G.linked_div fib.1 h.dets σ
  choose r one δ pδ near far using fun j : ℕ => ((eventually_ge_atTop 1).and (exists_branch_cutoff (R := C / ε) fib fine fines sm₀ (fun g ne => (le_div_iff₀ pos).2 <|
    le_trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_left (le_of_not_ge fun s => ne (by
      simp only [trim, min_eq_right (abs_le.1 s).2, max_eq_right (abs_le.1 s).1, sub_self])) (extent_pos _).le) (bound.le g)) (sm j) (dL _) (G.linked_under fib.1 _))).exists
  have pδ' (j) := sub_piecewise (pδ j) (sub_piecewise (fine.piecewise fib (sm j)) (sum_piecewise (I := {x | G.codim x = j}) fib.div pW))
  choose Φ lΦ using fun j => exists_lift d s.1 eS (pδ j)
  choose Ψ lΨ using fun j => exists_lift d s.1 eS (pδ' j)
  have dZ := mem_div (G.flat fib.1).1.1
  have slow {x : ℝ} {p : sharp pr} (l : 1 ≤ x) (a : 0 < G.S _ (fun p => (pr p).chain) p) (b : 0 < G.Z _ (fun p => (pr p).chain) p - x * G.S _ (fun p => (pr p).chain) p) :
      G.S _ (fun p => (pr p).chain) p = G.Z' _ (fun p => (pr p).chain) p := (min_choice ..).resolve_left ((le_mul_of_one_le_left a.le l).trans_lt (sub_pos.1 b)).ne
  rw [← sub_add_cancel (combination pr G (trim f ε)) (∑ j : Fin (frank n + 1), G.coeff j • (Φ j - Ψ j))]
  refine add_mem (Submodule.subset_span ⟨none, ?_⟩) (sum_mem fun j _ => Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨some j, ?_⟩) (Submodule.subset_span ⟨none, ?_⟩)))
  · obtain ⟨x, one, z⟩ := exists_leg fib W sm₀
    rw [Option.map_none, guide_none]
    refine vanishingSubmodule_of_lift (F := G.Z _ (fun p => (pr p).chain) - x • G.Z' _ fun p => (pr p).chain) s.1 eS
      (sum_piecewise (I := univ) fib.div fun x => smul_piecewise (pW x) (G.coeff (G.codim x))) ?_ dZ (by simpa only [Finset.sum_apply, Pi.smul_apply, Hecke.total] using z)
      ((eventually_ge_atTop x).mono fun y l => ⟨1, zero_le_one, fun p a b => ?_⟩)
    · have k (j : ℕ) : (fun T => Fibres.test pr T (hecke G.v j (trim f ε)) (special pr G.v), Hecke.total (on _ (special pr G.v)) (hecke G.v j (trim f ε)) K) ∈
        lifts d (sharp pr) (special pr G.v) := mem_lifts.2 (s.inner_charts K ⟨(sm j).1, (sm j).2⟩)
      convert sum_mem (t := univ) fun (j : Fin (frank n + 1)) _ => Submodule.smul_mem _ (G.coeff j) (sub_mem (k j) (sub_mem (lΦ j) (lΨ j))) using 1
      simp only [Prod.mk_sub_mk, Prod.smul_mk, ← prod_mk_sum, eS, sub_sub_cancel, combination, ← sum_sub_distrib, ← smul_sub]
      congr 1
      rw [← sum_fiberwise_of_maps_to (g := G.codim) (t := range (frank n + 1)) fun _ _ => mem_range_succ_iff.2 (Nat.sub_le ..), sum_range]
      exact sum_congr rfl fun j _ => by rw [smul_sum]; exact sum_congr rfl fun _ m => by rw [(mem_filter.1 m).2]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, ← slow (one.trans l) a b]; gcongr
  · have κ := Real.exp_pos (σ + j.1 * Real.log G.v.asIdeal.absNorm - step G.v / 2)
    refine vanishingSubmodule_of_lift s.1 eS (pδ j) (lΦ j) ((space _).Div.smul_mem _ (dL _)) ((mem_zero.1 (far j)).mono fun _ k _ => k) ?_
    have eq {p} := G.linked_eq (p := p) (σ := σ + j.1 * Real.log G.v.asIdeal.absNorm) fib.1
    change ∀ᶠ r : ℝ in atTop, Within _ ((1 + (Real.exp _)⁻¹) • G.linked _ pr _ - _) _
    generalize Real.exp _ = k at κ eq ⊢
    filter_upwards [eventually_ge_atTop (1 + k⁻¹), eventually_ge_atTop ((1 + k⁻¹) * (r j + 1) * (1 + k⁻¹))] with y l l'
    refine ⟨1 + k⁻¹, by positivity, fun p a b => ?_⟩
    have := one j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at b ⊢
    have : G.Z _ (fun p => (pr p).chain) p ≤ (1 + k⁻¹) * G.S _ (fun p => (pr p).chain) p := by
      obtain e | e : G.S _ (fun p => (pr p).chain) p = _ ∨ G.S _ (fun p => (pr p).chain) p = _ := min_choice ..
      · exact e.ge.trans (le_mul_of_one_le_left a.le (by simp [κ.le]))
      rw [e] at a b ⊢
      exact ((le_inv_mul_iff₀ κ).2 (not_lt.1 fun x => by rw [eq x] at b; nlinarith)).trans (by linarith)
    grw [← l', this]; linarith
  · rw [Option.map_none, guide_none]
    refine vanishingSubmodule_of_lift s.1 eS (pδ' j) (lΨ j) dZ ((mem_zero.1 (near j)).mono fun _ k _ => k) ?_
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Real.exp (σ + j.1 * Real.log G.v.asIdeal.absNorm - step G.v / 2))⁻¹] with y l l'
    refine ⟨1, zero_le_one, fun p a b => ?_⟩
    have e := slow l a b
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e] at a b ⊢
    rw [G.linked_eq fib.1 ((inv_mul_lt_iff₀ (Real.exp_pos _)).1 (by nlinarith))]
    linarith [le_mul_of_one_le_left ((G.nonneg fib.1).1 p) (one j), le_mul_of_one_le_left a.le l]

end FormsAsCovers.Summit.Hecke
