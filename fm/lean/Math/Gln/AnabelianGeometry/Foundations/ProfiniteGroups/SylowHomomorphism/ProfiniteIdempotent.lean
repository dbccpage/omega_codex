import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.ProRElements

namespace PadicSections.G.ProfiniteIntIdempotent

open PadicSections.G

theorem co {r : ℕ} (hr : r.Prime) (n : ℕ) :
    Nat.Coprime (r ^ n.factorization r) (n / r ^ n.factorization r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.coprime_ordCompl hr hn.ne').pow_left _

def u {r : ℕ} (hr : r.Prime) (n : ℕ) : ℕ := (Nat.chineseRemainder (co hr n) 1 0 : ℕ)

theorem u_spec {r : ℕ} (hr : r.Prime) (n : ℕ) :
    u hr n ≡ 1 [MOD r ^ n.factorization r] ∧ u hr n ≡ 0 [MOD n / r ^ n.factorization r] :=
  (Nat.chineseRemainder (co hr n) 1 0).2

theorem modEq_u {r : ℕ} (hr : r.Prime) {n : ℕ} {w : ℕ} (h1 : w ≡ 1 [MOD r ^ n.factorization r])
    (h0 : w ≡ 0 [MOD n / r ^ n.factorization r]) : w ≡ u hr n [MOD n] := by
  have := (Nat.modEq_and_modEq_iff_modEq_mul (co hr n)).mp
    ⟨h1.trans (u_spec hr n).1.symm, h0.trans (u_spec hr n).2.symm⟩
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at this

def eR {r : ℕ} (hr : r.Prime) : ProfiniteInteger := ⟨fun n => (u hr n : ZMod n), fun m n h => by
    rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    refine modEq_u hr ?_ ?_
    · exact Nat.ModEq.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd n.ne_zero h r) (u_spec hr n).1
    · exact Nat.ModEq.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd h r) (u_spec hr n).2⟩

theorem profiniteIdempotent_modEq {r : ℕ} (hr : r.Prime) (n : ℕ+) (k : ℕ) (hk : (k : ZMod n) = (eR hr).1 n) :
    k ≡ 1 [MOD r ^ (n : ℕ).factorization r] ∧
      k ≡ 0 [MOD (n : ℕ) / r ^ (n : ℕ).factorization r] := by
  have hk' : (k : ZMod n) = (u hr n : ZMod n) := hk
  have h : k ≡ u hr n [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hk'
  exact ⟨(Nat.ModEq.of_dvd (Nat.ordProj_dvd _ _) h).trans (u_spec hr n).1,
    (Nat.ModEq.of_dvd (Nat.ordCompl_dvd _ _) h).trans (u_spec hr n).2⟩

theorem idxPos {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (N : Subgroup G) (h : IsOpen (N : Set G)) : 0 < N.index := by
  haveI := Subgroup.quotient_finite_of_isOpen N h
  exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

end PadicSections.G.ProfiniteIntIdempotent

namespace PadicSections.G.ProfiniteIntIdempotent

open PadicSections.G

theorem powEx {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (x : G) (a : ProfiniteInteger) : ∃ y, IsProfinitePow x a y := by
  let I := {N : Subgroup G // IsOpenNormalSubgroup N ∧ 0 < N.index}
  let T : I → Set G := fun i => {y | ∃ k : ℕ, (k : ZMod i.1.index) = a.1 ⟨i.1.index, i.2.2⟩ ∧
    y⁻¹ * x ^ k ∈ i.1}
  have hTcl : ∀ i, IsClosed (T i) := by
    intro i
    haveI := i.2.1.2
    haveI : NeZero i.1.index := ⟨i.2.2.ne'⟩
    haveI : NeZero ((⟨i.1.index, i.2.2⟩ : ℕ+) : ℕ) := ⟨i.2.2.ne'⟩
    set k0 := (a.1 ⟨i.1.index, i.2.2⟩).val with hk0
    have e : T i = (fun y => y⁻¹ * x ^ k0) ⁻¹' (i.1 : Set G) := by
      ext y; constructor
      · rintro ⟨k, hk, hm⟩
        have hkk : (k : ZMod i.1.index) = (k0 : ZMod i.1.index) := by
          rw [hk, hk0]; exact (@ZMod.natCast_zmod_val _ ⟨i.2.2.ne'⟩ _).symm
        have hq : ((x ^ k : G) : G ⧸ i.1) = ((x ^ k0 : G) : G ⧸ i.1) := by
          rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, pow_eq_pow_iff_modEq]
          exact Nat.ModEq.of_dvd (orderOf_dvd_natCard _)
            ((ZMod.natCast_eq_natCast_iff _ _ _).mp hkk)
        have h2 := i.1.mul_mem hm (QuotientGroup.eq.mp hq)
        show y⁻¹ * x ^ k0 ∈ i.1
        simpa [mul_assoc] using h2
      · intro hm
        exact ⟨k0, @ZMod.natCast_zmod_val _ ⟨i.2.2.ne'⟩ _, hm⟩
    rw [e]
    exact (Subgroup.isClosed_of_isOpen i.1 i.2.1.1).preimage (by fun_prop)
  have hTne : ∀ i, (T i).Nonempty := by
    intro i
    haveI : NeZero ((⟨i.1.index, i.2.2⟩ : ℕ+) : ℕ) := ⟨i.2.2.ne'⟩
    exact ⟨x ^ (a.1 ⟨i.1.index, i.2.2⟩).val, _, @ZMod.natCast_zmod_val _ ⟨i.2.2.ne'⟩ _,
      by simp [i.1.one_mem]⟩
  have hdir : Directed (· ⊇ ·) T := by
    intro i j
    have := i.2.1.2
    have := j.2.1.2
    have hne : (i.1 ⊓ j.1).index ≠ 0 :=
      Subgroup.index_inf_ne_zero (Nat.pos_iff_ne_zero.mp i.2.2) (Nat.pos_iff_ne_zero.mp j.2.2)
    let k : I := ⟨i.1 ⊓ j.1, ⟨by rw [Subgroup.coe_inf]; exact i.2.1.1.inter j.2.1.1,
      inferInstance⟩, Nat.pos_of_ne_zero hne⟩
    have key : ∀ l : I, k.1 ≤ l.1 → T k ⊆ T l := by
      intro l hl y hy
      obtain ⟨k0, hk0, hm⟩ := hy
      refine ⟨k0, ?_, hl hm⟩
      have hd : ((⟨l.1.index, l.2.2⟩ : ℕ+) : ℕ) ∣ ((⟨k.1.index, k.2.2⟩ : ℕ+) : ℕ) :=
        Subgroup.index_dvd_of_le hl
      rw [← a.2 _ _ hd, ← hk0]
      exact (map_natCast (ZMod.castHom hd _) k0).symm
    exact ⟨k, key i inf_le_left, key j inf_le_right⟩
  have : Nonempty I := ⟨⟨⊤, ⟨by rw [Subgroup.coe_top]; exact isOpen_univ, inferInstance⟩,
    by rw [Subgroup.index_top]; exact Nat.one_pos⟩⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir hTne
    (fun i => (hTcl i).isCompact) hTcl
  exact ⟨y, fun N hN hidx => Set.mem_iInter.mp hy ⟨N, hN, hidx⟩⟩

theorem isProRElement_of_isProfinitePow_idempotent {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {r : ℕ} (hr : r.Prime) (y z : G) (h : IsProfinitePow y (eR hr) z) : IsProRElement r z := by
  intro M hM
  haveI := hM.2
  have hpos := idxPos M hM.1
  obtain ⟨k, hk, hm⟩ := h M hM hpos
  obtain ⟨-, h0⟩ := profiniteIdempotent_modEq hr ⟨M.index, hpos⟩ k hk
  refine ⟨M.index.factorization r, ?_⟩
  have ht : r ^ M.index.factorization r * (M.index / r ^ M.index.factorization r) = M.index :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hd : M.index ∣ k * r ^ M.index.factorization r := by
    exact (dvd_of_eq ht.symm).trans ((Nat.mul_dvd_mul (dvd_refl _)
      (Nat.modEq_zero_iff_dvd.mp h0)).trans (dvd_of_eq (mul_comm _ _)))
  have hq : (z : G ⧸ M) = (y : G ⧸ M) ^ k := by
    rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.mpr hm
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hq, ← pow_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans hd)

theorem congrMod {G : Type} [Group G] [TopologicalSpace G] {r : ℕ} (hr : r.Prime)
    (M : Subgroup G) (hM : IsOpenNormalSubgroup M) (hpos : 0 < M.index) (y z : G) (h : IsProfinitePow y (eR hr) z)
    (j : ℕ) (hy : y ^ (r ^ j) ∈ M) : z⁻¹ * y ∈ M := by
  haveI := hM.2
  obtain ⟨k, hk, hm⟩ := h M hM hpos
  obtain ⟨h1, -⟩ := profiniteIdempotent_modEq hr ⟨M.index, hpos⟩ k hk
  set g : G ⧸ M := (y : G ⧸ M) with hg
  have hord : orderOf g ∣ r ^ j := orderOf_dvd_of_pow_eq_one (by
    rw [hg, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hy)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hr).mp hord
  have hi2 : r ^ i ∣ r ^ M.index.factorization r := by
    have : r ^ i ∣ M.index := by rw [← hi]; exact orderOf_dvd_natCard g
    exact pow_dvd_pow r ((hr.pow_dvd_iff_le_factorization hpos.ne').mp this)
  have hkg : g ^ k = g ^ 1 := by
    rw [pow_eq_pow_iff_modEq, hi]
    exact Nat.ModEq.of_dvd hi2 h1
  have : (z : G ⧸ M) = g := by
    rw [← pow_one g, ← hkg, hg, ← QuotientGroup.mk_pow]; exact QuotientGroup.eq.mpr hm
  exact QuotientGroup.eq.mp this

end PadicSections.G.ProfiniteIntIdempotent
