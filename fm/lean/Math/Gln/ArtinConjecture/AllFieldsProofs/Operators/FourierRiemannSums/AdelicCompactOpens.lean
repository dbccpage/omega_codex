import Mathlib
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.Lattice
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
open ArtinSoluble.Z.K (Af Pl box)
open ArtinSoluble.Z.K.Ad
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def flat (y : Matrix (Fin N) (Fin N) (Af K)) : Fin N × Fin N → Af K := fun i => y i.1 i.2

def unflattenAdelicMatrix (x : Fin N × Fin N → Af K) : Matrix (Fin N) (Fin N) (Af K) := Matrix.of fun a b => x (a, b)

theorem continuous_flat : Continuous (flat (K := K) (N := N)) := continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)

theorem continuous_unflattenAdelicMatrix : Continuous (unflattenAdelicMatrix (K := K) (N := N)) := continuous_pi fun a => continuous_pi fun b => continuous_apply (a, b)

theorem unflattenAdelicMatrix_flat (y : Matrix (Fin N) (Fin N) (Af K)) : unflattenAdelicMatrix (flat y) = y := rfl

def near (y : Matrix (Fin N) (Fin N) (Af K)) (M : ℕ) : Set (Matrix (Fin N) (Fin N) (Af K)) :=
  {z | ∀ a b, ∀ w : Pl K, val w (z a b - y a b) ≤ w.valuation K (M : K)}

theorem near_eq (y : Matrix (Fin N) (Fin N) (Af K)) (M : ℕ) : near y M = flat ⁻¹' box univ (flat y) (M : K) := by
  ext z
  simp only [near, mem_setOf_eq, mem_preimage, mem_box, flat, mem_univ, true_implies, val_eq]
  exact ⟨fun h i w => h i.1 i.2 w, fun h a b w => h (a, b) w⟩

theorem near_mem_nhds (y : Matrix (Fin N) (Fin N) (Af K)) {M : ℕ} (hM : M ≠ 0) : near y M ∈ 𝓝 y := by
  rw [near_eq]
  exact continuous_flat.continuousAt.preimage_mem_nhds ((isClopen_box _ _ (Nat.cast_ne_zero.2 hM)).2.mem_nhds (mem_box_self _ _))

theorem uniform_open {Y : Set (Matrix (Fin N) (Fin N) (Af K))} (hc : IsCompact Y) (ho : IsOpen Y) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ y ∈ Y, near y M ⊆ Y := by
  have loc : ∀ y ∈ Y, ∃ m : ℕ, m ≠ 0 ∧ near y m ⊆ Y := fun y hy => by
    have hmem : unflattenAdelicMatrix ⁻¹' Y ∈ 𝓝 (flat y) := continuous_unflattenAdelicMatrix.continuousAt.preimage_mem_nhds (ho.mem_nhds hy)
    obtain ⟨m, hm, hs⟩ := (hasBasis_box (flat y)).mem_iff.1 hmem
    exact ⟨m, hm, fun z hz => by rw [near_eq] at hz; exact hs hz⟩
  choose m hm hsub using loc
  obtain ⟨t, ht⟩ := hc.elim_nhds_subcover' (fun y hy => near y (m y hy)) fun y hy => near_mem_nhds y (hm y hy)
  refine ⟨∏ x ∈ t, m x x.2, Finset.prod_ne_zero_iff.2 fun x _ => hm x x.2, fun y hy z hz => ?_⟩
  obtain ⟨x, hx, hyx⟩ : ∃ x ∈ t, y ∈ near (x : Matrix (Fin N) (Fin N) (Af K)) (m x x.2) := by
    simpa using ht hy
  refine hsub x x.2 fun a b w => ?_
  have hd : (m x x.2 : 𝓞 K) ∣ ((∏ x ∈ t, m x x.2 : ℕ) : 𝓞 K) := Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ hx)
  have hle : w.valuation K ((∏ x ∈ t, m x x.2 : ℕ) : K) ≤ w.valuation K (m x x.2 : K) := by
    simpa using v_dvd (w := w) hd
  have e : z a b - (x : Matrix (Fin N) (Fin N) (Af K)) a b = (z a b - y a b) + (y a b - (x : Matrix (Fin N) (Fin N) (Af K)) a b) := by ring
  rw [e]
  exact ((val w).map_add _ _).trans (max_le ((hz a b w).trans hle) (hyx a b w))

theorem bounded {Y : Set (Matrix (Fin N) (Fin N) (Af K))} (hc : IsCompact Y) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ y ∈ Y, ∀ a b, ∀ w : Pl K, val w (y a b) * w.valuation K (M : K) ≤ 1 := by
  obtain ⟨M, hM, h⟩ := absorb (hc.image continuous_flat) (box_one_mem (k := K) (n := Fin N × Fin N))
  refine ⟨M, hM, fun y hy a b w => ?_⟩
  have := mem_box.1 (h _ ⟨y, hy, rfl⟩) (a, b) w trivial
  simp only [Pi.smul_apply, flat, Pi.zero_apply, sub_zero, nsmul_eq_mul, map_one] at this
  rw [map_mul, val_nat, mul_comm] at this
  exact this

theorem det_bounded {j : ℕ} (hj : j ≠ 0) {Y : Set (Matrix (Fin N) (Fin N) (Af K))} (hc : IsCompact Y)
    (hY : ∀ y ∈ Y, ∀ w : Pl K, (j : 𝓞 K) ∈ w.asIdeal → ev w y.det ≠ 0) :
    ∃ E : ℕ, ∀ y ∈ Y, ∀ w : Pl K, (j : 𝓞 K) ∈ w.asIdeal → w.valuation K ((j : K) ^ E) ≤ val w y.det := by
  set W := {w : Pl K | (j : 𝓞 K) ∈ w.asIdeal}
  have hj0 : (j : 𝓞 K) ≠ 0 := by exact_mod_cast hj
  have hW : W.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(j : 𝓞 K)}) (by simpa using hj0)).subset fun w hw => ?_
    simp only [mem_setOf_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hw
  have hjK : ∀ E : ℕ, ((j : K) ^ E) ≠ 0 := fun E => pow_ne_zero _ (by exact_mod_cast hj)
  let O : ℕ → Set (Matrix (Fin N) (Fin N) (Af K)) := fun E => ⋂ w ∈ W, {y | ¬ Valued.v (ev w y.det) ≤ w.valuation K ((j : K) ^ E)}
  have hO : ∀ E, IsOpen (O E) := fun E => hW.isOpen_biInter fun w _ =>
    ((isClopen_v w (hjK E)).1.isOpen_compl).preimage ((continuous_ev w).comp continuous_id.matrix_det)
  have hcov : Y ⊆ ⋃ E, O E := fun y hy => by
    have hev : ∀ w ∈ W, ∀ᶠ E in atTop, Valued.v (algebraMap K (w.adicCompletion K) (((j : 𝓞 K) ^ E : 𝓞 K) : K)) < Valued.v (ev w y.det) := fun w hw => by
      have hne := hY y hy w hw
      have ht := (tendsto_pow (w := w) hw).norm
      rw [norm_zero] at ht
      exact (ht.eventually (gt_mem_nhds (norm_pos_iff.2 hne))).mono fun E hE => Valued.toNormedField.norm_lt_iff.1 hE
    obtain ⟨E, hE⟩ := ((hW.eventually_all).2 hev).exists
    refine mem_iUnion.2 ⟨E, mem_iInter₂.2 fun w hw => ?_⟩
    have := hE w hw
    simp only [v_alg] at this
    simp only [mem_setOf_eq, not_le]
    simpa using this
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover O hO hcov
  refine ⟨t.sup id, fun y hy w hw => ?_⟩
  obtain ⟨E, hE, hyE⟩ : ∃ E ∈ t, y ∈ O E := by simpa using ht hy
  have h1 := not_le.1 (mem_iInter₂.1 hyE w hw)
  have hle : E ≤ t.sup id := Finset.le_sup (f := id) hE
  have h2 : w.valuation K ((j : K) ^ t.sup id) ≤ w.valuation K ((j : K) ^ E) := by
    rw [map_pow, map_pow]
    refine pow_le_pow_right_of_le_one' ?_ hle
    have := w.valuation_le_one (K := K) (j : 𝓞 K)
    simpa using this
  exact h2.trans (le_of_lt (by rw [val_eq]; exact h1))

end ArtinAllFieldsProofs.AdelicMatrixGridSums
