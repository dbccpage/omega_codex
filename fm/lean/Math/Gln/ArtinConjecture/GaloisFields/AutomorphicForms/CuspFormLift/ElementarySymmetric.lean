import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.CongruenceSubgroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Polynomial
noncomputable section
namespace ArtinGaloisProofs.ConductorFixedVector

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem ball_exp_closed (v : RamanujanSelberg.Pl k) (m : ℕ) :
    IsClosed {z : v.adicCompletion k | Valued.v z ≤ WithZero.exp (-(m : ℤ))} := by
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.hkL k 1 v).2.2.1
  have hv : Valued.v ((ϖ : v.adicCompletion k) ^ m) = WithZero.exp (-(m : ℤ)) := by
    rw [map_pow, hϖ, ← WithZero.exp_nsmul]; congr 1; simp
  have hv0 : Valued.v ((ϖ : v.adicCompletion k) ^ m) ≠ 0 := by rw [hv]; exact WithZero.exp_ne_zero
  have e : {z : v.adicCompletion k | Valued.v z ≤ WithZero.exp (-(m : ℤ))} =
      (fun z => z * ((ϖ : v.adicCompletion k) ^ m)⁻¹) ⁻¹' {z | Valued.v z ≤ 1} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_inv₀]
    rw [mul_inv_le_iff₀ (zero_lt_iff.2 hv0), one_mul, hv]
  rw [e]
  exact (Valued.isClopen_integer (v.adicCompletion k)).isClosed.preimage (continuous_id.mul continuous_const)

theorem eq_zero_of_small (v : RamanujanSelberg.Pl k) (x : v.adicCompletion k)
    (h : ∀ m : ℕ, Valued.v x ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ))) : x = 0 := by
  by_contra hx
  have h0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v x = WithZero.exp n := ⟨_, (WithZero.exp_log h0).symm⟩
  have h1 := h n.natAbs
  rw [hn, WithZero.exp_le_exp] at h1
  omega

theorem exists_lev (v : RamanujanSelberg.Pl k) (H : Set (GL (Fin r) (v.adicCompletion k))) (hH : IsOpen H)
    (h1 : (1 : GL (Fin r) (v.adicCompletion k)) ∈ H) : ∃ l : ℕ, ∀ g : GL (Fin r) (v.adicCompletion k),
      (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → g ∈ H := by
  let t : ℕ → Set (GL (Fin r) (v.adicCompletion k)) := fun m =>
    {g | ∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ))}
  have hcl : ∀ m, IsClosed (t m) := fun m => by
    have e : t m = ⋂ i, ⋂ j, (fun g : GL (Fin r) (v.adicCompletion k) => (g.val - 1) i j) ⁻¹'
        {z | Valued.v z ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ))} := by
      ext g; simp [t]
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (ball_exp_closed v (m + 1)).preimage ((Units.continuous_val.matrix_elem i j).sub continuous_const)
  have hs : IsCompact ((RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k))) ∩ Hᶜ) :=
    (ArtinGaloisProofs.ConductorCarrier.isCompact_maximalCompact₆ v).inter_right hH.isClosed_compl
  have hem : ((RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k))) ∩ Hᶜ) ∩ ⋂ m, t m = ∅ := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and, Set.mem_compl_iff]
    rintro ⟨_, hgH⟩ hall
    apply hgH
    have hg1 : g = 1 := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      have := eq_zero_of_small v ((g.val - 1) i j) (fun m => hall m i j)
      rw [Matrix.sub_apply, sub_eq_zero] at this
      simpa using this
    rw [hg1]; exact h1
  have hdir : Directed (fun x1 x2 => x1 ⊇ x2) t := fun a b => by
    refine ⟨max a b, fun g hg i j => le_trans (hg i j) ?_, fun g hg i j => le_trans (hg i j) ?_⟩
    · rw [WithZero.exp_le_exp]; push_cast; omega
    · rw [WithZero.exp_le_exp]; push_cast; omega
  obtain ⟨m, hm⟩ := hs.elim_directed_family_closed t hcl (Set.disjoint_iff_inter_eq_empty.2 hem) hdir
  refine ⟨m, fun g hg => ?_⟩
  have hlt : WithZero.exp (-(m + 1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hKO : g ∈ RamanujanSelberg.KO v r := ArtinGaloisProofs.ConductorCarrier.mem_maximalCompact_of_sub_one_small v g fun i j => lt_of_le_of_lt (hg i j) hlt
  by_contra hgH
  have hmem : g ∈ ((RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k))) ∩ Hᶜ) ∩ t m :=
    ⟨⟨hKO, hgH⟩, fun i j => by have := hg i j; push_cast; exact this⟩
  rw [hm.inter_eq] at hmem; exact hmem

theorem multiset_eq_of_esymm_eq₇ (a b : Multiset ℂ) (n : ℕ) (ha : a.card = n) (hb : b.card = n)
    (h : ∀ i ≤ n, a.esymm i = b.esymm i) : a = b := by
  have hp : (a.map fun x => X + C x).prod = (b.map fun x => X + C x).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ha, hb]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (by simpa [Nat.lt_succ_iff] using hj)]
  have hr : ∀ s : Multiset ℂ, s.map Neg.neg = (s.map fun x => X + C x).prod.roots := fun s => by
    have e : (s.map fun x => X + C x) = (s.map Neg.neg).map fun x => X - C x := by
      rw [Multiset.map_map]; congr 1; funext x; simp [sub_eq_add_neg]
    rw [e, Polynomial.roots_multiset_prod_X_sub_C]
  have := (hr a).trans (hp ▸ (hr b).symm)
  exact Multiset.map_injective neg_injective this

end ArtinGaloisProofs.ConductorFixedVector
