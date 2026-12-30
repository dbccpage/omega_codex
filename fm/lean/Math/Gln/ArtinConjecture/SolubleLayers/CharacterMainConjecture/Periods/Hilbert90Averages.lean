import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedDescent
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂.Hilbert90Averages
open Filter
variable {T G : Type} [CommRing T] [Group G] (Z : ℕ → Subgroup G) [∀ f, Fintype (G ⧸ Z f)] (σ : G → T →+* T) (x : ℕ → T) (ν : G → T)

def seq : ℕ → T
  | 0 => 1
  | n + 1 => ∑ q : G ⧸ Z n, ν q.out * σ q.out (x n * seq n)

variable {Z σ x ν}

theorem stable (tr : ∀ n, ∑ q : G ⧸ Z n, σ q.out (x n) = 1) {a : T} (fix : ∀ g, σ g a = a) {n : ℕ}
    (h : ∀ g, a ∣ ν g * σ g (seq Z σ x ν n) - seq Z σ x ν n) : ∀ᶠ m in atTop, a ∣ seq Z σ x ν m - seq Z σ x ν n := by
  refine eventually_atTop.2 ⟨n, Nat.le_induction (by simp) fun m _ ih => ?_⟩
  rw [seq, ← one_mul (seq Z σ x ν n), ← tr m, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun q _ => ?_
  have := map_dvd (σ q.out) ih
  rw [fix, map_sub] at this
  exact ((dvd_add (this.mul_left (ν q.out)) (h q.out)).mul_left (σ q.out (x m))).trans (Eq.dvd (by rw [map_mul]; ring))

theorem exists_lim [∀ f, (Z f).Normal] (hZ : Antitone Z) (mul : ∀ g h y, σ (g * h) y = σ g (σ h y)) (hom : ∀ g h, ν (g * h) = ν g * ν h) (const : ∀ g h, σ g (ν h) = ν h)
    (inv : ∀ n, ∀ z ∈ Z n, σ z (x n) = x n) (tr : ∀ n, ∑ q : G ⧸ Z n, σ q.out (x n) = 1) (a : T) (_ : IsAdicComplete (.span {a}) T)
    (fix : ∀ g, σ g a = a) (cont : ∀ k : ℕ, ∃ n, ∀ z ∈ Z n, a ^ k ∣ ν z - 1) (one : ∀ g, a ∣ ν g - 1) :
    ∃ X, (∀ g, ν g * σ g X = X) ∧ a ∣ 1 - X ∧ ∀ k : ℕ, ∀ᶠ m in atTop, a ^ k ∣ seq Z σ x ν m - X := by
  have fixk (k : ℕ) (g) : σ g (a ^ k) = a ^ k := by rw [map_pow, fix]
  have sm (n) : ∀ z ∈ Z n, σ z (x n * seq Z σ x ν n) = x n * seq Z σ x ν n := by
    induction n with
    | zero => simpa [seq] using inv 0
    | succ n ih =>
      intro z hz
      rw [map_mul, inv _ z hz, seq, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
      rw [map_mul (σ z), const, ← mul, show z * q.out = q.out * (q.out⁻¹ * z * q.out) by group, mul,
        ih _ (Subgroup.Normal.conj_mem' inferInstance z (hZ n.le_succ hz) _)]
  choose n hn using cont
  have app (k g) : a ^ k ∣ ν g * σ g (seq Z σ x ν (n k + 1)) - seq Z σ x ν (n k + 1) := by
    rw [seq]
    have sm := sm (n k)
    generalize x (n k) * _ = w at sm ⊢
    rw [map_sum, Finset.mul_sum, ← Equiv.sum_comp (MulAction.toPerm g) fun q : G ⧸ Z (n k) => ν q.out * σ q.out w, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun q _ => ?_
    obtain ⟨z, m, e⟩ : ∃ z ∈ Z (n k), g * q.out = (g • q).out * z := ⟨_, QuotientGroup.eq.1 (PadicHodge.V.out_smul _ g q), by simp⟩
    rw [map_mul, const, ← mul, ← mul_assoc, ← hom, e, hom, mul, sm z m, MulAction.toPerm_apply, ← sub_mul, ← mul_sub_one]
    exact ((hn k z m).mul_left _).mul_right _
  have st := fun k => stable tr (fixk k) (app k)
  obtain ⟨X, hX⟩ := PadicHodge.prec_dvd a (fun k => seq Z σ x ν (n k + 1)) fun k => by
    obtain ⟨m, u, v⟩ := ((st k).and (st (k + 1))).exists
    simpa using dvd_sub u ((pow_dvd_pow a k.le_succ).trans v)
  have lim (k : ℕ) : ∀ᶠ m in atTop, a ^ k ∣ seq Z σ x ν m - X := (st k).mono fun m u => by simpa using dvd_sub u (hX k)
  refine ⟨X, fun g => sub_eq_zero.1 (PadicHodge.haus_dvd a fun k => ?_), ?_, lim⟩
  · have := map_dvd (σ g) (hX k)
    rw [fixk, map_sub] at this
    exact (dvd_sub (dvd_add (this.mul_left (ν g)) (app k g)) (hX k)).trans (Eq.dvd (by ring))
  · obtain ⟨m, u, v⟩ := ((lim 1).and (stable (ν := ν) (n := 0) tr fix (by simpa [seq] using one))).exists
    rw [pow_one] at u
    simpa [seq] using dvd_sub u v

end ArtinSoluble.P.DeRhamPeriods₂.Hilbert90Averages
