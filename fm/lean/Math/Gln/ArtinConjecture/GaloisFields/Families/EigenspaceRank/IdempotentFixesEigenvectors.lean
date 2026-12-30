import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open Matrix
namespace ArtinGaloisProofs.GeneralisedEigenspaceDimension
open ArtinGalois.Fam

section lin
variable {R : Type} [CommRing R] {L : Type} [Field L] (yb : R →+* L)

def BaseChangedCycles₂ {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R) (i : ℕ) : Submodule L (Fin (r i) → L) :=
  LinearMap.ker ((d i).map yb).mulVecLin

def BaseChangedBoundaries₂ {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R) : ∀ i : ℕ, Submodule L (Fin (r i) → L)
  | 0 => ⊥
  | j + 1 => LinearMap.range ((d j).map yb).mulVecLin

variable {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R)

theorem mem_baseChangedCycles_iff {i : ℕ} {x : Fin (r i) → L} : x ∈ BaseChangedCycles₂ yb d i ↔ (d i).map yb *ᵥ x = 0 := by
  simp [BaseChangedCycles₂]

theorem mem_baseChangedBoundaries_succ_iff {j : ℕ} {x : Fin (r (j + 1)) → L} : x ∈ BaseChangedBoundaries₂ yb d (j + 1) ↔ ∃ w, (d j).map yb *ᵥ w = x := by
  simp [BaseChangedBoundaries₂]

theorem mem_baseChangedBoundaries_zero_iff {x : Fin (r 0) → L} : x ∈ BaseChangedBoundaries₂ yb d 0 ↔ x = 0 := by
  simp [BaseChangedBoundaries₂]

theorem map_mul' {a b c : Type} [Fintype b] (M : Matrix a b R) (N : Matrix b c R) :
    (M * N).map yb = M.map yb * N.map yb := Matrix.map_mul

theorem map_sub' {a b : Type} (M N : Matrix a b R) : (M - N).map yb = M.map yb - N.map yb := by
  ext; simp

theorem map_add' {a b : Type} (M N : Matrix a b R) : (M + N).map yb = M.map yb + N.map yb := by
  ext; simp

theorem mem_Zl_of_mem_Bl (hd : ∀ i, d (i + 1) * d i = 0) {i : ℕ} {x : Fin (r i) → L} (hx : x ∈ BaseChangedBoundaries₂ yb d i) :
    x ∈ BaseChangedCycles₂ yb d i := by
  cases i with
  | zero => rw [mem_baseChangedBoundaries_zero_iff] at hx; subst hx; exact (BaseChangedCycles₂ yb d 0).zero_mem
  | succ j =>
    obtain ⟨w, rfl⟩ := (mem_baseChangedBoundaries_succ_iff yb d).1 hx
    rw [mem_baseChangedCycles_iff, mulVec_mulVec, ← map_mul', hd]
    simp

variable {r' : ℕ → ℕ} (d' : ∀ i, Matrix (Fin (r' (i + 1))) (Fin (r' i)) R)

theorem cm_Z (f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R) (hf : ∀ i, d' i * f i = f (i + 1) * d i) {i : ℕ}
    {x : Fin (r i) → L} (hx : x ∈ BaseChangedCycles₂ yb d i) : (f i).map yb *ᵥ x ∈ BaseChangedCycles₂ yb d' i := by
  rw [mem_baseChangedCycles_iff] at hx ⊢
  rw [mulVec_mulVec, ← map_mul', hf, map_mul', ← mulVec_mulVec, hx, mulVec_zero]

theorem cm_B (f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R) (hf : ∀ i, d' i * f i = f (i + 1) * d i) {i : ℕ}
    {x : Fin (r i) → L} (hx : x ∈ BaseChangedBoundaries₂ yb d i) : (f i).map yb *ᵥ x ∈ BaseChangedBoundaries₂ yb d' i := by
  cases i with
  | zero => rw [mem_baseChangedBoundaries_zero_iff] at hx ⊢; rw [hx, mulVec_zero]
  | succ j =>
    obtain ⟨w, rfl⟩ := (mem_baseChangedBoundaries_succ_iff yb d).1 hx
    exact (mem_baseChangedBoundaries_succ_iff yb d').2 ⟨(f j).map yb *ᵥ w, by
      rw [mulVec_mulVec, mulVec_mulVec, ← map_mul', ← map_mul', hf]⟩

theorem sub_mem_Bl_of_chainHomotopic {t t' : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (h : ChainHomotopic d t t') {i : ℕ} {x : Fin (r i) → L}
    (hx : x ∈ BaseChangedCycles₂ yb d i) : (t i).map yb *ᵥ x - (t' i).map yb *ᵥ x ∈ BaseChangedBoundaries₂ yb d i := by
  obtain ⟨k, h0, hs⟩ := h
  rw [mem_baseChangedCycles_iff] at hx
  rw [← sub_mulVec, ← map_sub']
  cases i with
  | zero => rw [mem_baseChangedBoundaries_zero_iff, h0, map_mul', ← mulVec_mulVec, hx, mulVec_zero]
  | succ j =>
    rw [hs j, map_add', add_mulVec, map_mul', map_mul']
    have h2 : ((k (j + 1)).map yb * (d (j + 1)).map yb) *ᵥ x = 0 := by rw [← mulVec_mulVec, hx, mulVec_zero]
    rw [h2, add_zero]
    exact (mem_baseChangedBoundaries_succ_iff yb d).2 ⟨(k j).map yb *ᵥ x, by rw [mulVec_mulVec]⟩

end lin

section quot
variable {L : Type} [Field L]

theorem comm_list {A : Type} [Ring A] [Algebra L A] (x : A) :
    ∀ l : List (A × L), (∀ p ∈ l, Commute x p.1) → Commute x (l.map fun p => p.2 • p.1).sum
  | [], _ => by simp
  | p :: l, h => by
    rw [List.map_cons, List.sum_cons]
    exact ((h p (List.mem_cons.2 (Or.inl rfl))).smul_right p.2).add_right
      (comm_list x l fun q hq => h q (List.mem_cons.2 (Or.inr hq)))

theorem nil_sum {Q : Type} [AddCommGroup Q] [Module L Q] (q : Q) :
    ∀ (l : List (Module.End L Q × L)), (∀ p ∈ l, ∀ p' ∈ l, Commute p.1 p'.1) → (∀ p ∈ l, ∃ m, (p.1 ^ m) q = 0) →
    ∃ M, ((l.map fun p => p.2 • p.1).sum ^ M) q = 0
  | [], _, _ => ⟨1, by simp⟩
  | p :: l, hc, hn => by
    obtain ⟨M, hM⟩ := nil_sum q l
      (fun a ha b hb => hc a (List.mem_cons.2 (Or.inr ha)) b (List.mem_cons.2 (Or.inr hb)))
      (fun a ha => hn a (List.mem_cons.2 (Or.inr ha)))
    obtain ⟨m, hm⟩ := hn p (List.mem_cons.2 (Or.inl rfl))
    have hcS : Commute (p.2 • p.1) (l.map fun p => p.2 • p.1).sum := by
      apply Commute.smul_left
      exact comm_list p.1 l fun q hq => hc p (List.mem_cons.2 (Or.inl rfl)) q (List.mem_cons.2 (Or.inr hq))
    refine ⟨m + M, ?_⟩
    rw [List.map_cons, List.sum_cons, hcS.add_pow, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul]
    by_cases hkm : m ≤ k
    · rw [(hcS.pow_pow k (m + M - k)).eq, Module.End.mul_apply]
      have : ((p.2 • p.1) ^ k) q = 0 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
        have hA : ((p.2 • p.1) ^ m) q = 0 := by rw [smul_pow, LinearMap.smul_apply, hm, smul_zero]
        rw [add_comm, pow_add, Module.End.mul_apply, hA, map_zero]
      rw [this, map_zero, smul_zero]
    · have : ((l.map fun p => p.2 • p.1).sum ^ (m + M - k)) q = 0 := by
        have e : m + M - k = (m + M - k - M) + M := by omega
        rw [e, pow_add, Module.End.mul_apply, hM, map_zero]
      rw [Module.End.mul_apply, this, map_zero, smul_zero]

theorem sum_sub_alg {A : Type} [Ring A] [Algebra L A] :
    ∀ l : List (A × L × L), (l.map fun p => p.2.1 • (p.1 - algebraMap L A p.2.2)).sum =
      (l.map fun p => p.2.1 • p.1).sum - algebraMap L A (l.map fun p => p.2.1 * p.2.2).sum
  | [] => by simp
  | p :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_sub_alg l, smul_sub, map_add, Algebra.smul_def p.2.1 (algebraMap L A p.2.2), ← map_mul]
    abel

theorem core_Q {Q : Type} [AddCommGroup Q] [Module L Q] (P : Module.End L Q) (hP : P * P = P)
    (l : List (Module.End L Q × L × L)) (hc : ∀ p ∈ l, ∀ p' ∈ l, Commute p.1 p'.1)
    (hPs : P = (l.map fun p => p.2.1 • p.1).sum) (hlam : (l.map fun p => p.2.1 * p.2.2).sum ≠ 0) (q : Q)
    (hq : ∀ p ∈ l, ∃ m, ((p.1 - algebraMap L (Module.End L Q) p.2.2) ^ m) q = 0) : P q = q := by
  set c := (l.map fun p => p.2.1 * p.2.2).sum with hcdef
  have hPw : P (q - P q) = 0 := by
    rw [map_sub, ← Module.End.mul_apply, hP, sub_self]
  have hcomP : ∀ p ∈ l, Commute (p.1 - algebraMap L (Module.End L Q) p.2.2) P := by
    intro p hp
    have h1 := comm_list p.1 (l.map fun p => (p.1, p.2.1)) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hc p hp b hb)
    rw [List.map_map] at h1
    rw [hPs]
    exact Commute.sub_left h1 (Algebra.commute_algebraMap_left _ _)
  let l' : List (Module.End L Q × L) := l.map fun p => (p.1 - algebraMap L (Module.End L Q) p.2.2, p.2.1)
  obtain ⟨M, hM⟩ := nil_sum (q - P q) l'
    (by
      intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      have h1 : Commute a'.1 (b'.1 - algebraMap L (Module.End L Q) b'.2.2) :=
        (hc a' ha' b' hb').sub_right (Algebra.commute_algebraMap_right _ _)
      exact h1.sub_left (Algebra.commute_algebraMap_left _ _))
    (by
      intro a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨m, hm⟩ := hq a' ha'
      refine ⟨m, ?_⟩
      dsimp only
      rw [map_sub, hm, ← Module.End.mul_apply, ((hcomP a' ha').pow_left m).eq, Module.End.mul_apply, hm,
        map_zero, sub_zero])
  have hS : (l'.map fun p => p.2 • p.1).sum = P - algebraMap L _ c := by
    rw [hPs, hcdef, ← sum_sub_alg]
    simp [l', List.map_map, Function.comp_def]
  have hSw : ∀ k : ℕ, (((l'.map fun p => p.2 • p.1).sum) ^ k) (q - P q) = (-c) ^ k • (q - P q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hS] at ih ⊢
      rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, hPw, Module.algebraMap_end_apply, zero_sub,
        ← neg_smul, map_smul, ih, smul_smul, pow_succ']
  rw [hSw M] at hM
  have hc0 : (-c) ^ M ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hlam)
  have := (smul_eq_zero.1 hM).resolve_left hc0
  exact (sub_eq_zero.1 this).symm

end quot
end ArtinGaloisProofs.GeneralisedEigenspaceDimension
