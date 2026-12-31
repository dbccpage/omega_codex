import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.InertiaGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspWeights.InertiaClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section
namespace PadicSections.G.Structure₂
open HE InertiaGroupOfValuation
variable {K : Type} [Field K] {s : ValuationSubring (Cl K)} {l : ℕ}

theorem pow_mem (W : Subgroup (GK K)) (hW : IsOpen (W : Set (GK K))) (a : GK K) : ∃ N, N ≠ 0 ∧ a ^ N ∈ W := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have := W.quotient_finite_of_isOpen hW
  obtain ⟨N, h1, -, h2⟩ := W.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite a
  exact ⟨N, h1.ne', h2⟩

theorem prime_to (hp : l.Prime) (P : Subgroup (GK K)) (hP : ∀ a ∈ P, ∀ x, (a ^ l) x = x → a x = x)
    {a : GK K} (ha : a ∈ P) (W : Set (GK K)) (hW : W ∈ nhds 1) : ∃ m, ¬ l ∣ m ∧ a ^ m ∈ W := by
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) _).1 hW
  obtain ⟨N, hN, h⟩ := pow_mem _ E.fixingSubgroup_isOpen a
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN l hp.ne_one
  refine ⟨m, hm, hsub ?_⟩
  clear hN
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih ((IntermediateField.mem_fixingSubgroup_iff E _).2 fun x hx => hP _ (P.pow_mem ha _) x ?_)
    rw [← pow_mul, mul_right_comm, ← pow_succ]
    exact (IntermediateField.mem_fixingSubgroup_iff E _).1 h x hx

theorem pw (ρ : ℕ → Cl K) (hρ : ∀ n, ρ (n + 1) ^ l = ρ n) (m r : ℕ) : ρ (m + r) ^ l ^ r = ρ m := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', pow_mul, ← add_assoc, hρ, ih]

theorem apply_div_pow_eq_one_iff {g : GK K} {x y : Cl K} {N : ℕ} (hx : x ≠ 0) (h : x ^ N = y) : (g x / x) ^ N = 1 ↔ g y = y := by
  rw [div_pow, ← map_pow, h, div_eq_one_iff_eq (h ▸ pow_ne_zero _ hx)]

theorem pow_apply_eq_pow_mul_of_fixed {τ : GK K} {x z : Cl K} (hz : τ z = z) (h : τ x = z * x) (j : ℕ) : (τ ^ j) x = z ^ j * x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hz, h]; ring

theorem gen (hp : l.Prime) (hl : s.valuation (l : Cl K) = 1) (ρ : ℕ → Cl K) (hρ : ∀ n, ρ (n + 1) ^ l = ρ n)
    (hn : ∀ n, ρ n ≠ 0) (h0 : ∀ g : GK K, g (ρ 0) = ρ 0) (I : Subgroup (GK K)) (hI : I ≤ ValuationInertiaSubgroup₂ s) :
    ∃ τ ∈ I, ∀ g ∈ I, ∀ n, ∃ j : ℕ, (τ ^ j) (ρ n) = g (ρ n) := by
  classical
  have := Fact.mk hp
  by_cases hex : ∃ n, ∃ g ∈ I, g (ρ n) ≠ ρ n
  swap
  · push Not at hex
    exact ⟨1, I.one_mem, fun g hg n => ⟨0, (hex n g hg).symm⟩⟩
  obtain ⟨τ, hτ, hne⟩ := Nat.find_spec hex
  have hmin : ∀ n < Nat.find hex, ∀ g ∈ I, g (ρ n) = ρ n := fun n h g hg => by
    by_contra e; exact Nat.find_min hex h ⟨g, hg, e⟩
  generalize Nat.find hex = n₀ at hne hmin
  obtain _ | m := n₀
  · exact absurd (h0 τ) hne
  refine ⟨τ, hτ, fun g hg n => ?_⟩
  rcases lt_or_ge n (m + 1) with h | h
  · exact ⟨0, (hmin n h g hg).symm⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 := pw ρ hρ (m + 1) r
  have e2 : ρ (m + 1 + r) ^ l ^ (r + 1) = ρ m := by rw [pow_succ, pow_mul, e1, hρ]
  have hx := hn (m + 1 + r)
  generalize ρ (m + 1 + r) = x at *
  have a1 := (apply_div_pow_eq_one_iff (g := τ) hx e2).2 (hmin m m.lt_succ_self τ hτ)
  have a2 := (apply_div_pow_eq_one_iff (g := τ) hx e1).not.2 hne
  have a3 := (apply_div_pow_eq_one_iff (g := g) hx e2).2 (hmin m m.lt_succ_self g hg)
  have a4 := IsPrimitiveRoot.orderOf (τ x / x)
  rw [orderOf_eq_prime_pow a2 a1] at a4
  have : NeZero (l ^ (r + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨j, -, hj⟩ := a4.eq_pow_of_pow_eq_one a3
  refine ⟨j, ?_⟩
  rw [pow_apply_eq_pow_mul_of_fixed (root_in (s := s) (by simp [hl]) a1 (hI hτ)) (div_mul_cancel₀ _ hx).symm, hj, div_mul_cancel₀ _ hx]

theorem str (hp : l.Prime) (hl : s.valuation (l : Cl K) = 1) (t : K) (ht : t ≠ 0)
    (hv : ∀ c : K, c ≠ 0 → ∃ z : ℤ, s.valuation (algebraMap K (Cl K) c) = s.valuation (algebraMap K (Cl K) t) ^ z)
    (H : Subgroup (GK K)) (hH : IsOpen (H : Set (GK K))) :
    ∃ (P : Subgroup (GK K)) (τ : GK K), P ≤ H ⊓ ValuationInertiaSubgroup₂ s ∧ τ ∈ H ⊓ ValuationInertiaSubgroup₂ s ∧
      (∀ g ∈ H, (∀ a, g a ∈ s ↔ a ∈ s) → ∀ a ∈ P, g⁻¹ * a * g ∈ P) ∧
      (∀ φ ∈ H, ∀ p n, Fr p φ s n → (τ ^ p ^ n)⁻¹ * (φ * τ * φ⁻¹) ∈ P) ∧
      (∀ a ∈ P, ∀ W ∈ nhds (1 : GK K), ∃ m, ¬ l ∣ m ∧ a ^ m ∈ W) ∧
      ∀ S : Subgroup (GK K), IsClosed (S : Set (GK K)) → P ≤ S → τ ∈ S → H ⊓ ValuationInertiaSubgroup₂ s ≤ S := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  choose rt hrt using fun x : Cl K => IsAlgClosed.exists_pow_nat_eq x hp.pos
  let ρ : ℕ → Cl K := fun n => rt^[n] (algebraMap K _ t)
  have hρ : ∀ n, ρ (n + 1) ^ l = ρ n := fun n => by simp only [ρ, Function.iterate_succ_apply', hrt]
  have hρ0 : ρ 0 = algebraMap K _ t := rfl
  clear_value ρ
  rw [← hρ0] at hv
  have hρ' : ∀ n, ρ n ^ l ^ n = ρ 0 := fun n => by simpa using pw ρ hρ 0 n
  have h00 : ρ 0 ≠ 0 := by simpa [hρ0] using ht
  have hn : ∀ n, ρ n ≠ 0 := fun n e => h00 (by rw [← hρ' n, e, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have h0 : ∀ g : GK K, g (ρ 0) = ρ 0 := fun g => by rw [hρ0, AlgEquiv.commutes]
  have hc : ∀ (g : GK K) n, ∃ z, z ^ l ^ n = 1 ∧ g (ρ n) = z * ρ n := fun g n =>
    ⟨_, (apply_div_pow_eq_one_iff (hn n) (hρ' n)).2 (h0 g), (div_mul_cancel₀ _ (hn n)).symm⟩
  have hlv : ∀ n, s.valuation ((l ^ n : ℕ) : Cl K) = 1 := fun n => by simp [hl]
  obtain ⟨τ, hτ, hg⟩ := gen hp hl ρ hρ hn h0 (H ⊓ ValuationInertiaSubgroup₂ s) inf_le_right
  obtain ⟨P, hP⟩ : ∃ P : Subgroup (GK K), ∀ a, a ∈ P ↔ a ∈ H ⊓ ValuationInertiaSubgroup₂ s ∧ ∀ n, a (ρ n) = ρ n :=
    ⟨(H ⊓ ValuationInertiaSubgroup₂ s) ⊓ ⨅ n, MulAction.stabilizer (GK K) (ρ n), fun a => by
      rw [Subgroup.mem_inf, Subgroup.mem_iInf]; rfl⟩
  have hinv : ∀ (g h : GK K) x, h x = g x → (g⁻¹ * h) x = x := fun g h x e => by
    rw [AlgEquiv.mul_apply, e, ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  refine ⟨P, τ, fun a ha => ((hP a).1 ha).1, hτ, fun g hgH hgs a ha => ?_, fun φ hφ p n hF => ?_,
    fun a ha => prime_to hp P (fun b hb x => ?_) ha, fun S hS hPS hτS g hgI => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := (hP a).1 ha
    refine (hP _).2 ⟨⟨H.mul_mem (H.mul_mem (H.inv_mem hgH) h1) hgH, conj hgs h2⟩, fun n => ?_⟩
    obtain ⟨z, hz, e⟩ := hc g n
    rw [mul_assoc]
    refine hinv _ _ _ ?_
    rw [AlgEquiv.mul_apply, e, map_mul, h3, root_in (hlv n) hz h2]
  · refine (hP _).2 ⟨mul_mem (inv_mem (Subgroup.pow_mem _ hτ _))
      ⟨H.mul_mem (H.mul_mem hφ hτ.1) (H.inv_mem hφ), conj (stab_inv hF.2.1) hτ.2⟩, fun m => hinv _ _ _ ?_⟩
    obtain ⟨z, hz, e⟩ := hc φ⁻¹ m
    obtain ⟨y, hy, e'⟩ := hc τ m
    rw [pow_apply_eq_pow_mul_of_fixed (root_in (hlv m) hy hτ.2) e', AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, map_mul,
      root_in (hlv m) hz hτ.2, e', mul_left_comm, map_mul, apply_rootOfUnity_eq_pow (hlv m) hy hF.2.2, ← e, ← AlgEquiv.mul_apply,
      mul_inv_cancel]; rfl
  · obtain ⟨⟨-, h2⟩, h3⟩ := (hP b).1 hb
    exact step hp hl h2 fun y hy => key hp ρ hρ' hv h00 h2 h3 hy
  · let C : ℕ → Set (GK K) := fun n => (S : Set (GK K)) ∩ (H ∩ {h | InertAt h s}) ∩ {h | h (ρ n) = g (ρ n)}
    have hC : ∀ n, IsClosed (C n) := fun n =>
      (hS.inter ((H.isClosed_of_isOpen hH).inter (AffineCurveCorrespondences.inertClosed s))).inter
        (AffineCurveCorrespondences.evClosed (ρ n) fun x => x = g (ρ n))
    obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun n h hh => ⟨hh.1, by
        have e : h (ρ (n + 1)) = g (ρ (n + 1)) := hh.2
        show h (ρ n) = g (ρ n)
        rw [← hρ n, map_pow, map_pow, e]⟩)
      (fun n => by
        obtain ⟨j, hj⟩ := hg g hgI n
        exact ⟨τ ^ j, ⟨S.pow_mem hτS j, Subgroup.pow_mem _ hτ j⟩, hj⟩) (hC 0).isCompact hC
    rw [Set.mem_iInter] at hh
    have h1 : h⁻¹ * g ∈ P := (hP _).2 ⟨mul_mem (inv_mem (hh 0).1.2) hgI, fun n => hinv _ _ _ (hh n).2.symm⟩
    simpa using S.mul_mem (hh 0).1.1 (hPS h1)

end PadicSections.G.Structure₂
