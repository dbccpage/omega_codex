import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.PoitouTateCriterion
import Gln.Functoriality.SmallRank.GroupTheory.ResidualImage.CliffordStatement
section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

lemma fix_mu {r : ℕ} (hr : r.Prime) {ζ : Qb} (hζ : IsPrimitiveRoot ζ r) {h : G} (hh : h ζ = ζ)
    {e : Qb} (he : e ^ r = 1) : h e = e := by
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one he
  rw [map_pow, hh]

lemma galOver_N {F k L : Fld} (hL : GalOver F L) (hk : F ≤ k) {r : ℕ} (hr : r.Prime) {ζ : Qb}
    (hζ : IsPrimitiveRoot ζ r) : GalOver k (k ⊔ L ⊔ IntermediateField.adjoin ℚ {ζ}) := by
  refine ⟨le_sup_left.trans le_sup_left, fun g hg h hh => ?_⟩
  rw [Gal_sup, Gal_sup] at hh ⊢
  refine ⟨⟨(Gal k).mul_mem (mul_mem hg hh.1.1) (inv_mem hg), hL.2 g (Gal_anti hk hg) h hh.1.2⟩, ?_⟩
  refine mem_Gal_adjoin.2 ?_
  have := fix_mu hr hζ (mem_Gal_adjoin.1 hh.2) (e := g⁻¹ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

lemma exists_t (hC : Chebotarev) {k N : Fld} [NumberField k] [FiniteDimensional ℚ N] (hN : k ≤ N)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (y : Qb) :
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ Q) ∧ SplitAt Q k N ∧
      (y ∉ N → ∃ φ ∈ Dec Q ⊓ Gal k, φ y ≠ y) := by
  have := fd_adjoin y
  obtain ⟨N', hf, hle, hn⟩ := exists_normal (N ⊔ IntermediateField.adjoin ℚ {y})
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ Gal N, y ∉ N → g y ≠ y := by
    by_cases h : y ∈ N
    · exact ⟨1, one_mem _, fun h' => (h' h).elim⟩
    · by_contra! hc
      exact h (mem_of_fixed fun g hg => (hc g hg).2)
  have h1 : N ≤ N' := le_sup_left.trans hle
  obtain ⟨Q, hQ, hQB, hI, φ, hφ, hφg⟩ := hC k N' hf ⟨hN.trans h1, fun g _ h hh => hn g h hh⟩ g
    (Gal_anti hN hg) B hB
  have hφN : φ ∈ Gal N := by
    simpa using mul_mem hg (inv_mem (Gal_anti h1 hφg))
  refine ⟨Q, hQ, hQB, fun d hd => ?_, fun hy => ⟨φ, ⟨frob_Dec hφ, hφ.1⟩, fun e => hgy hy ?_⟩⟩
  · obtain ⟨j, i, hi, n, hn, rfl⟩ := cyc N hN hφ hd.2 hd.1
    exact mul_mem (mul_mem (pow_mem hφN j) (Gal_anti h1 (hI hi))) hn
  · have := mem_Gal_adjoin.1 (Gal_anti (le_sup_right.trans hle) hφg)
    rw [← e]; conv_rhs => rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    rw [e]

lemma exists_over {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    ∃ (P : Ideal Zb) (_ : P.IsMaximal), placeUnderMaximalIdeal₃ k P = v := by
  have := v.isMaximal
  obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) v.asIdeal
  exact ⟨P, hP, HeightOneSpectrum.ext h.over.symm⟩

lemma pow_mem_of {M : Type} [Group M] {H : Subgroup M} {a m : M}
    (ha : ∀ h ∈ H, a⁻¹ * h * a⁻¹⁻¹ ∈ H) (hm : m ∈ H) (n : ℕ) : (a ^ n)⁻¹ * (a * m) ^ n ∈ H := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := mul_mem (ha _ ih) hm
    convert this using 1
    rw [pow_succ, pow_succ]; group

theorem step (hC : Chebotarev) (hX : Criterion) {F k L : Fld} [FiniteDimensional ℚ k]
    [FiniteDimensional ℚ L] (hL : GalOver F L) (hFk : F ≤ k) (hk : NumberField.IsTotallyReal k)
    (B R : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (hR : ∀ p ∈ R, p.Prime) (hd : Disjoint B R)
    {r : ℕ} (hrB : r ∈ B) (hRL : ∀ p ∈ R, UnramIn p L) :
    ∃ k' : Fld, SolStep k k' ∧ NumberField.IsTotallyReal k' ∧
      (∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ B, (p : Zb) ∈ P → SplitAt P k k') ∧
      (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal k ≤ Gal k' ∨ SplitAt P k L) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ R, (p : Zb) ∈ P → ∀ n : ℕ,
        (∀ g ∈ Dec P ⊓ Gal k, g ^ (r * n) ∈ Gal L) → ∀ g ∈ Dec P ⊓ Gal k', g ^ n ∈ Gal L := by
  classical
  have := nf k
  have hr := hB r hrB
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have := fd_adjoin ζ
  have hN := galOver_N hL hFk hr hζ
  set N := k ⊔ L ⊔ IntermediateField.adjoin ℚ {ζ} with hNd
  have hBR : ∀ p ∈ B ∪ R, p.Prime := fun p hp => (Finset.mem_union.1 hp).elim (hB p) (hR p)
  obtain ⟨S, hS⟩ := exists_places k (B ∪ R) hBR
  obtain ⟨U, hU⟩ := vFinite k r hr.pos S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hr.pos
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hC hN.1 (B ∪ R) hBR (y u)
  have hplc : ∀ (P : Ideal Zb) [P.IsMaximal] (p : ℕ), (p : 𝓞 k) ∈ (placeUnderMaximalIdeal₃ k P).asIdeal ↔ (p : Zb) ∈ P :=
    fun P _ p => nat_mem_under k P p
  let T := U.image fun u => placeUnderMaximalIdeal₃ k (Q u)
  have hST : Disjoint S T := Finset.disjoint_left.2 fun v hv hT => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨p, hp, h⟩ := (hS _).1 hv
    exact hQB u p hp ((hplc _ _).1 h)
  have hrP : ∀ (P : Ideal Zb) [P.IsMaximal], ∀ p ∈ R, (p : Zb) ∈ P → ∀ q ∈ B, (q : Zb) ∉ P :=
    fun P hP p hp h q hq h' => Finset.disjoint_left.1 hd hq
      (prime_unique hP.ne_top (hR p hp) (hB q hq) h h' ▸ hp)
  obtain ⟨ξ, ho, hre, hun, hfr⟩ := hX k r hr S T hST
    (fun v hv => (hS v).2 ⟨r, Finset.mem_union_left _ hrB, hv⟩)
    (fun v => if ∃ p ∈ R, (p : 𝓞 k) ∈ v.asIdeal then 1 else 0) (by
      intro u hu hT
      obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
      have hyN : y u₀ ∈ N := by
        by_contra hc
        obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
        obtain ⟨z, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
        refine hne (fix_of_loc (hQB u₀ r (Finset.mem_union_left _ hrB)) u₀
          (z / loc _ b) ?_ (hy u₀) hφ.2 hφ.1 fun e he => NumberField.RingOfIntegers.ext ?_)
        · rw [div_pow, ← hz, map_mul, map_pow, mul_div_cancel_right]
        · exact fix_mu hr hζ (mem_Gal_adjoin.1 (Gal_anti le_sup_right (hQs u₀ hφ)))
            (congrArg (fun x : Zb => (x : Qb)) he)
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hv
      · obtain ⟨p, hp, hv⟩ := hv
        obtain ⟨P, hP, rfl⟩ := exists_over v
        rw [hplc] at hv
        rw [one_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine dvd_ord hN (fun g hg => ?_) _ (y := y u₀ * ((b : k) : Qb))
          (mul_mem hyN (hN.1 (b : k).2)) (by rw [mul_pow, hy]; simp)
        rw [hNd, Gal_sup, Gal_sup]
        refine ⟨⟨hg.2, hRL p hp P hP hv hg.1⟩, mem_Gal_adjoin.2 ?_⟩
        exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (hrP P p hp hv r hrB)
          hζ.toInteger_isPrimitiveRoot.pow_eq_one hg.1)
      · simp)
  obtain ⟨k', hs, hk', hm⟩ := cut_field hk ξ ho hre
  have := hs.2.1
  have hI : ∀ (P : Ideal Zb) [P.IsMaximal], placeUnderMaximalIdeal₃ k P ∉ T → Ine P ⊓ Gal k ≤ Gal k' :=
    fun P hP h g hg => (hm ⟨g, hg.2⟩).2 (hun _ h P hP rfl ⟨g, hg.2⟩ hg.1)
  have hSm : ∀ (P : Ideal Zb) [P.IsMaximal], ∀ p ∈ B ∪ R, (p : Zb) ∈ P → placeUnderMaximalIdeal₃ k P ∈ S :=
    fun P _ p hp h => (hS _).2 ⟨p, hp, (hplc _ _).2 h⟩
  refine ⟨k', hs, hk', fun P hP p hp h g hg => ?_, fun P hP => ?_,
    fun P hP p hp h n hn g hg => ?_⟩
  · have h1 := hSm P p (Finset.mem_union_left _ hp) h
    obtain ⟨φ, hφ⟩ := exists_frob k P
    obtain ⟨j, i, hi, m, hm', rfl⟩ := cyc k' hs.1 hφ hg.2 hg.1
    have h2 := hfr _ h1 P hP rfl ⟨φ, hφ.1⟩ hφ
    rw [if_neg (fun ⟨q, hq, h'⟩ => hrP P q hq ((hplc _ _).1 h') p hp h)] at h2
    exact mul_mem (mul_mem (pow_mem ((hm ⟨φ, hφ.1⟩).2 h2) j)
      (hI P (Finset.disjoint_left.1 hST h1) hi)) hm'
  · by_cases h : placeUnderMaximalIdeal₃ k P ∈ T
    · obtain ⟨u, -, e⟩ := Finset.mem_image.1 h
      have := hQ u
      obtain ⟨g, hg, rfl⟩ := trans_primes k (Q u) P (congrArg HeightOneSpectrum.asIdeal e)
      refine Or.inr fun d hd => ?_
      have h1 : g⁻¹ * d * g ∈ Dec (Q u) := by
        rw [mem_Dec, mul_smul, mul_smul, mem_Dec.1 hd.1, inv_smul_smul]
      have h2 := hN.2 g hg _ (hQs u ⟨h1, (Gal k).mul_mem (mul_mem (inv_mem hg) hd.2) hg⟩)
      have h3 : g * (g⁻¹ * d * g) * g⁻¹ = d := by group
      exact Gal_anti (le_sup_right.trans le_sup_left) (h3 ▸ h2)
    · exact Or.inl (hI P h)
  · have h1 := hSm P p (Finset.mem_union_right _ hp) h
    obtain ⟨φ, hφ⟩ := exists_frob k P
    obtain ⟨j, i, hi, m, hm', rfl⟩ := cyc (k' ⊔ L) (hs.1.trans le_sup_left) hφ
      (Gal_anti hs.1 hg.2) hg.1
    have h2 := hfr _ h1 P hP rfl ⟨φ, hφ.1⟩ hφ
    rw [if_pos ⟨p, hp, (hplc _ _).2 h⟩] at h2
    rw [Gal_sup] at hm'
    have h3 : φ ^ j ∈ Gal k' := by
      simpa using (Gal k').mul_mem ((Gal k').mul_mem hg.2 ((Gal k').inv_mem hm'.1))
        ((Gal k').inv_mem (hI P (Finset.disjoint_left.1 hST h1) hi))
    have h4 := (hm (⟨φ, hφ.1⟩ ^ j)).1 h3
    rw [map_pow, h2, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_one, ZMod.natCast_eq_zero_iff] at h4
    obtain ⟨j, rfl⟩ := h4
    have h5 := hn (φ ^ j) ⟨pow_mem (frob_Dec hφ) j, pow_mem hφ.1 j⟩
    have h6 := pow_mem_of (H := Gal L) (a := φ ^ (r * j))
      (hL.2 _ (inv_mem (pow_mem (Gal_anti hFk hφ.1) _)))
      (mul_mem (hRL p hp P hP h hi.1) hm'.2) n
    have h7 : (φ ^ (r * j)) ^ n = (φ ^ j) ^ (r * n) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [h7] at h6
    simpa [mul_assoc] using mul_mem h5 h6

end CharactersWithLocalConditions
end
section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

structure Inv (F L : Fld) (S B R : Finset ℕ) (k : Fld) (n : ℕ) : Prop where
  tower : Relation.ReflTransGen SolStep F k
  le : F ≤ k
  fd : FiniteDimensional ℚ k
  tr : NumberField.IsTotallyReal k
  sB : ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ B, (p : Zb) ∈ P → SplitAt P F k
  sS : ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ S, (p : Zb) ∈ P → SplitAt P k L
  ram : ∀ P : Ideal Zb, P.IsMaximal → UnramAt P k ∨ SplitAt P k L ∨ ∃ p ∈ R, (p : Zb) ∈ P
  exp : ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ R, (p : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal k, g ^ n ∈ Gal L

lemma SplitAt.mono {P : Ideal Zb} {k k' L : Fld} (h : SplitAt P k L) (hk : k ≤ k') :
    SplitAt P k' L := fun _ hg => h ⟨hg.1, Gal_anti hk hg.2⟩

lemma induct (hC : Chebotarev) (hX : Criterion) {F L : Fld} [FiniteDimensional ℚ L]
    (hL : GalOver F L) (S B R : Finset ℕ) (hB : ∀ p ∈ S ∪ B, p.Prime) (hR : ∀ p ∈ R, p.Prime)
    (hd : Disjoint (S ∪ B) R) (hRL : ∀ p ∈ R, UnramIn p L) (n : ℕ) :
    n ≠ 0 → (∀ r, r.Prime → r ∣ n → r ∈ S ∪ B) → ∀ k, Inv F L S B R k n →
      ∃ k', Inv F L S B R k' 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn hp k h
  by_cases h1 : n = 1
  · exact ⟨k, h1 ▸ h⟩
  obtain ⟨r, hr, m, rfl⟩ := Nat.exists_prime_and_dvd h1
  have := h.fd
  obtain ⟨k', hs, ht, a1, a2, a3⟩ := step hC hX hL h.le h.tr (S ∪ B) R hB hR hd
    (hp r hr (dvd_mul_right _ _)) hRL
  have hm : m ≠ 0 := (mul_ne_zero_iff.1 hn).2
  refine ih m (lt_mul_left (Nat.pos_of_ne_zero hm) hr.one_lt) hm
    (fun q hq hq' => hp q hq (hq'.mul_left _)) k'
    ⟨h.tower.tail hs, h.le.trans hs.1, hs.2.1, ht, fun P hP p hp' hP' g hg => ?_,
      fun P hP p hp' hP' => (h.sS P hP p hp' hP').mono hs.1, fun P hP => ?_,
      fun P hP p hp' hP' => a3 P hP p hp' hP' m (h.exp P hP p hp' hP')⟩
  · exact a1 P hP p (Finset.mem_union_right _ hp') hP' ⟨hg.1, h.sB P hP p hp' hP' hg⟩
  · rcases h.ram P hP with h2 | h2 | h2
    · rcases a2 P hP with h3 | h3
      · exact Or.inl fun g hg => h3 ⟨hg, h2 hg⟩
      · exact Or.inr (Or.inl (h3.mono hs.1))
    · exact Or.inr (Or.inl (h2.mono hs.1))
    · exact Or.inr (Or.inr h2)

lemma relfinrank_eq {F L : Fld} [FiniteDimensional ℚ L] (h : F ≤ L) :
    F.relfinrank L = (Gal L).relIndex (Gal F) ∧ F.relfinrank L ≠ 0 := by
  have h1 := IntermediateField.finrank_bot_mul_relfinrank h
  have h0 : Module.finrank ℚ L ≠ 0 := Module.finrank_pos.ne'
  have h2 := Subgroup.relIndex_mul_index (Gal_anti h)
  rw [Gal, Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index,
    ← IntermediateField.finrank_eq_fixingSubgroup_index, ← h1, mul_comm] at h2
  rw [← h1] at h0
  exact ⟨(Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero_iff.1 h0).1) h2).symm,
    (mul_ne_zero_iff.1 h0).2⟩

theorem lemma91_of (hC : Chebotarev) (hA : ExtensionWithPrescribedCompletions) (hX : Criterion) : ExistsSolubleTotallyRealTower := by
  classical
  intro F L hfd hL hF S l p₀ p₁ hS hl hp₀ hp₁ hram hlS hlF
  have : FiniteDimensional ℚ F := Module.Finite.of_injective
    (IntermediateField.inclusion hL.1).toLinearMap (IntermediateField.inclusion hL.1).injective
  have := nf F
  obtain ⟨hn, hn0⟩ := relfinrank_eq hL.1
  set D := ({l, p₀, p₁} ∪ (F.relfinrank L).primeFactors) \ S with hD
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => by
    simp only [hD, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Nat.mem_primeFactors] at hp
    rcases hp.1 with (rfl | rfl | rfl) | h <;> simp [*]
  have hSD : ∀ p ∈ S ∪ D, p.Prime := fun p hp => (Finset.mem_union.1 hp).elim (hS p) (hDp p)
  have hnorm : ((Gal L).subgroupOf (Gal F)).Normal := ⟨fun h hh g => hL.2 g g.2 h hh⟩
  have : Finite (Gal F ⧸ (Gal L).subgroupOf (Gal F)) :=
    Nat.finite_of_card_ne_zero (by rw [hn] at hn0; exact hn0)
  have := Fintype.ofFinite (Gal F ⧸ (Gal L).subgroupOf (Gal F))
  choose Q hQ hQB _ φ hφ hφg using fun c : Gal F ⧸ (Gal L).subgroupOf (Gal F) =>
    hC F L hfd hL c.out c.out.2 (S ∪ D) hSD
  choose y hy hyQ using fun c => @exists_prime_under (Q c) (hQ c)
  let B := D ∪ Finset.univ.image y
  have hBS : ∀ p ∈ B, p.Prime ∧ p ∉ S := fun p hp => by
    rcases Finset.mem_union.1 hp with h | h
    · exact ⟨hDp p h, (Finset.mem_sdiff.1 h).2⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hy c, fun h => hQB c _ (Finset.mem_union_left _ h) (hyQ c)⟩
  have hSB : ∀ p ∈ S ∪ B, p.Prime := fun p hp =>
    (Finset.mem_union.1 hp).elim (hS p) (fun h => (hBS p h).1)
  obtain ⟨T, hT⟩ := exists_places F (S ∪ B) hSB
  obtain ⟨E, hE, hEr, hEl⟩ := hA F hF T (fun v => if ∃ p ∈ S, (p : 𝓞 F) ∈ v.asIdeal then L else F)
    (fun v _ => by
      by_cases h : ∃ p ∈ S, (p : 𝓞 F) ∈ v.asIdeal
      · rw [if_pos h]; exact ⟨hfd, hL⟩
      · rw [if_neg h]
        exact ⟨inferInstance, le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩)
  have := hE.2.1
  have sB : ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ B, (p : Zb) ∈ P → SplitAt P F E :=
    fun P hP p hp h g hg => by
      have := hEl (placeUnderMaximalIdeal₃ F P) ((hT _).2 ⟨p, Finset.mem_union_right _ hp, (nat_mem_under F P p).2 h⟩)
        P hP rfl
      rw [if_neg (fun ⟨q, hq, h'⟩ => (hBS p hp).2 (prime_unique hP.ne_top (hS q hq) (hBS p hp).1
        ((nat_mem_under F P q).1 h') h ▸ hq))] at this
      exact (this.ge hg).2
  have sS : ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ S, (p : Zb) ∈ P → SplitAt P E L :=
    fun P hP p hp h g hg => by
      have := hEl (placeUnderMaximalIdeal₃ F P) ((hT _).2 ⟨p, Finset.mem_union_left _ hp, (nat_mem_under F P p).2 h⟩)
        P hP rfl
      rw [if_pos ⟨p, hp, (nat_mem_under F P p).2 h⟩] at this
      exact (this.le hg).2
  have hL' : ∀ p : ℕ, p.Prime → p ∉ S → p ≠ l → UnramIn p L := fun p h1 h2 h3 => by
    by_contra h; exact h2 (hram p h1 h3 h)
  have hBE : ∀ p ∈ B, UnramIn p E := fun p hp P hP h g hg => by
    refine sB P hP p hp h ⟨Ine_le_Dec P hg, ?_⟩
    by_cases e : p = l
    · exact hlF P hP (e ▸ h) hg
    · exact Gal_anti hL.1 (hL' p (hBS p hp).1 (hBS p hp).2 e P hP h hg)
  obtain ⟨m, hm, hmE⟩ := ram_finite E
  let R := m.primeFactors.filter fun p => p ∉ S ∧ ¬ UnramIn p E
  have hlB : l ∈ B := Finset.mem_union_left _ (by simp [hD, hlS])
  obtain ⟨F', h⟩ := induct hC hX hL S B R hSB
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
    (Finset.disjoint_left.2 fun p hp hp' => (Finset.mem_union.1 hp).elim
      (Finset.mem_filter.1 hp').2.1 (fun h => (Finset.mem_filter.1 hp').2.2 (hBE p h)))
    (fun p hp => hL' p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
      (Finset.mem_filter.1 hp).2.1 (fun e => (Finset.mem_filter.1 hp).2.2 (hBE p (e ▸ hlB))))
    (F.relfinrank L) hn0 (fun r hr hr' => by
      by_cases h : r ∈ S
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [hD, h, hr, hr', hn0])))
    E ⟨.single hE, hE.1, this, hEr, sB, sS, fun P hP => by
      by_cases h : UnramAt P E
      · exact Or.inl h
      · obtain ⟨p, hp, hp'⟩ := exists_prime_mem hm (by_contra fun h' => h (hmE P h'))
        by_cases e : p ∈ S
        · exact Or.inr (Or.inl (sS P hP p e hp'))
        · exact Or.inr (Or.inr ⟨p, Finset.mem_filter.2 ⟨hp, e, fun h' => h (h' P hP hp')⟩, hp'⟩),
      fun P _ p _ _ g hg => by
        rw [hn]
        exact ((Gal L).subgroupOf (Gal F)).pow_index_mem ⟨g, Gal_anti hE.1 hg.2⟩⟩
  refine ⟨F', h.tower, h.tr, fun g hg => ?_,
    fun p hp P hP h' => h.sB P hP p (Finset.mem_union_left _ hp) h', fun P hP h' => ?_⟩
  · let c : Gal F ⧸ (Gal L).subgroupOf (Gal F) := (⟨g, hg⟩ : Gal F)
    have := hQ c
    refine ⟨φ c, h.sB (Q c) (hQ c) (y c) (Finset.mem_union_right _ (by simp)) (hyQ c)
      ⟨frob_Dec (hφ c), (hφ c).1⟩, ?_⟩
    have h2 : (c.out : G)⁻¹ * g ∈ Gal L := (QuotientGroup.eq (s := (Gal L).subgroupOf (Gal F)) (a := c.out)
      (b := ⟨g, hg⟩)).1 (c.out_eq')
    simpa [mul_assoc] using mul_mem (hφg c) h2
  · rcases h' with ⟨p, hp, h'⟩ | h'
    · exact h.sS P hP p hp h'
    · rcases h.ram P hP with h2 | h2 | ⟨p, hp, h2⟩
      · exact (h' h2).elim
      · exact h2
      · exact fun g hg => by simpa using h.exp P hP p hp h2 g hg

theorem lemma91 (hC : Chebotarev) (hA : ExtensionWithPrescribedCompletions) (hPT : PoitouTate) : ExistsSolubleTotallyRealTower :=
  lemma91_of hC hA (criterion_of_PT hPT)

end CharactersWithLocalConditions
end
section

namespace CharactersWithLocalConditions
open Subgroup
open scoped commutatorElement

lemma comm_le {A : Type} [Group A] {H X : Subgroup A} (h : H ≤ X ⊔ center A) : ⁅H, H⁆ ≤ ⁅X, X⁆ := by
  rw [commutator_le]
  intro a ha b hb
  obtain ⟨x, hx, z, hz, rfl⟩ := mem_sup_of_normal_right.1 (h ha)
  obtain ⟨y, hy, w, hw, rfl⟩ := mem_sup_of_normal_right.1 (h hb)
  have h1 := mem_center_iff.1 hz
  have h2 := mem_center_iff.1 hw
  have : ⁅x * z, y * w⁆ = ⁅x, y⁆ := by
    simp only [commutatorElement_def, mul_inv_rev]
    calc x * z * (y * w) * (z⁻¹ * x⁻¹) * (w⁻¹ * y⁻¹)
        = x * (z * (y * w)) * z⁻¹ * x⁻¹ * w⁻¹ * y⁻¹ := by group
      _ = x * y * (w * x⁻¹) * w⁻¹ * y⁻¹ := by rw [← h1]; group
      _ = x * y * x⁻¹ * y⁻¹ := by rw [← h2]; group
  rw [this]; exact commutator_mem_commutator hx hy

lemma comm_le_self {A : Type} [Group A] (X : Subgroup A) : ⁅X, X⁆ ≤ X :=
  commutator_le.2 fun _ ha _ hb => mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

theorem step8 : FixedPointGroupSandwich := by
  intro A _ F N Γ Γ₀ l hl hfin hN hX hS hLang hZ hdet h0 hn h1 h2
  set X := F.eqLocus (MonoidHom.id A)
  have e0 : ⁅Γ₀, Γ₀⁆ = N := le_antisymm (hX ▸ comm_le h2) (hN ▸ comm_le h1)
  have hNX : N ≤ X := hX ▸ comm_le_self X
  have hconj : ∀ g ∈ Γ, ∀ n ∈ N, g * n * g⁻¹ ∈ N := fun g hg n hn' => by
    have h3 : Γ₀.map (MulAut.conj g).toMonoidHom ≤ Γ₀ := by
      rintro _ ⟨h, hh, rfl⟩; exact hn g hg h hh
    have h4 := commutator_mono h3 h3
    rw [← map_commutator, e0] at h4
    exact h4 ⟨n, hn', rfl⟩
  have hΓ : ∀ g ∈ Γ, ∃ x, F x = x ∧ ∃ z ∈ center A, g = x * z := fun g hg => by
    have hd : g⁻¹ * F g ∈ center A := hS (mem_centralizer_iff.2 fun n hn' => by
      have a1 : F n = n := hNX hn'
      have a2 : F (g * n * g⁻¹) = g * n * g⁻¹ := hNX (hconj g hg n hn')
      rw [map_mul, map_mul, map_inv, a1] at a2
      calc n * (g⁻¹ * F g) = g⁻¹ * (g * n * g⁻¹) * F g := by group
        _ = g⁻¹ * F g * n := by rw [← a2]; group)
    obtain ⟨z, hz, e⟩ := hLang _ hd
    refine ⟨g * z⁻¹, ?_, z, hz, by group⟩
    rw [map_mul, map_inv, show F g = g * (z⁻¹ * F z) by rw [← e]; group]; group
  have hΓ' : Γ ≤ X ⊔ center A := fun g hg => by
    obtain ⟨x, hx, z, hz, rfl⟩ := hΓ g hg
    exact mul_mem_sup hx hz
  refine ⟨le_antisymm (hX ▸ comm_le hΓ') (e0 ▸ commutator_mono h0 h0), ?_⟩
  have : (N.subgroupOf Γ).Normal := ⟨fun n hn' g => hconj g g.2 n hn'⟩
  have := Fact.mk hl
  rw [Nat.coprime_comm, hl.coprime_iff_not_dvd]
  intro hd
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := Γ ⧸ N.subgroupOf Γ) l hd
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨x, hx, z, hz, e⟩ := hΓ g g.2
  obtain ⟨a, ha, ha'⟩ := hdet x hx
  obtain ⟨b, hb, hb'⟩ := hZ z hz
  have h5 : (g : Γ ⧸ N.subgroupOf Γ) ^ (a * b) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf, coe_pow, e,
      (show Commute x z from mem_center_iff.1 hz x).mul_pow, mul_comm a b, pow_mul z, hb', one_pow,
      mul_one, mul_comm b a, pow_mul]
    exact pow_mem ha' b
  have h6 := orderOf_dvd_of_pow_eq_one h5
  rw [hc] at h6
  exact hl.one_lt.ne' ((Nat.Coprime.mul_left ha hb).symm.eq_one_of_dvd h6)

theorem step9 : CyclotomicSubgroupIndexBound := by
  intro Γ X B C _ _ _ _ _ _ N Γ' H _ i p l hi hp hN hS hB hl hH
  suffices h : N ≤ Γ' from
    ⟨h.trans hH, hl.coprime_dvd_left (relIndex_dvd_index_of_le (h.trans hH))⟩
  let f : N →* Γ ⧸ Γ' := (QuotientGroup.mk' Γ').comp N.subtype
  have htop : ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆ = ⊤ := by
    apply map_injective N.subtype_injective
    rw [map_commutator, ← MonoidHom.range_eq_map, range_subtype, hN]
  rcases hS.eq_bot_or_eq_top_of_normal (f.ker.map (QuotientGroup.mk' (center N)))
    (Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)) with h | h
  · exfalso
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
    have h1 : Nat.card (N ⧸ center N) ≤ Nat.card f.range := by
      rw [← index_ker]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero) (index_dvd_of_le h)
    let Y := f.range.comap p
    have h2 : (⁅Y, Y⁆ : Subgroup X).map p = f.range := by
      rw [map_commutator, map_comap_eq_self_of_surjective hp, MonoidHom.range_eq_map,
        ← map_commutator, htop]
    have h3 : ∀ y ∈ (⁅Y, Y⁆ : Subgroup X), (i y).2 = 1 := fun y hy => by
      have : (⁅Y, Y⁆ : Subgroup X) ≤ ((MonoidHom.snd B C).comp i).ker :=
        commutator_le.2 fun a _ b _ => by
          rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
            mul_comm]
      exact this hy
    have h4 : Function.Injective fun y : (⁅Y, Y⁆ : Subgroup X) => (i y).1 := fun a b e =>
      Subtype.ext (hi (Prod.ext e ((h3 _ a.2).trans (h3 _ b.2).symm)))
    have := Finite.of_injective _ h4
    have h5 := Nat.card_le_card_of_injective _ h4
    have h6 := Nat.card_le_card_of_surjective _ (p.subgroupMap_surjective ⁅Y, Y⁆)
    rw [h2] at h6
    omega
  · have h1 : (⊤ : Subgroup N) ≤ f.ker ⊔ center N := by
      have := congrArg (comap (QuotientGroup.mk' (center N))) h
      rw [comap_map_eq, QuotientGroup.ker_mk', comap_top] at this
      exact this.ge
    have h2 := (comm_le h1).trans (comm_le_self _)
    rw [htop] at h2
    intro n hn
    exact (QuotientGroup.eq_one_iff _).1 (h2 (mem_top (⟨n, hn⟩ : N)))

open Polynomial in
theorem step1 : DistinctEigenvaluesPermutedCyclically := by
  classical
  intro k V _ _ _ _ m t q ζ x φ ht hζ hq hm hV hev hc W hx hφ
  let μ : ℕ → k := fun j => ζ ^ q ^ j
  have hμ : ∀ i j, μ i = μ j ↔ (q : ZMod t) ^ i = (q : ZMod t) ^ j := fun i j => by
    have := hζ.isOfFinOrder ht.ne_zero
    simp only [μ]
    rw [this.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff]; simp
  have hinj : Function.Injective fun j : Fin m => μ j := fun i j e =>
    Fin.ext (pow_injOn_Iio_orderOf (hq ▸ i.2) (hq ▸ j.2) ((hμ _ _).1 e))
  have hspan : ∀ u : Fin m → V, (∀ j : Fin m, Module.End.HasEigenvector (x : V →ₗ[k] V) (μ j) (u j)) →
      Submodule.span k (Set.range u) = ⊤ := fun u hu =>
    (Module.End.eigenvectors_linearIndependent' _ _ hinj u hu).span_eq_top_of_card_eq_finrank'
      (by simp [hV])
  rw [or_iff_not_imp_left]
  intro hW
  obtain ⟨j, w, hw, hw'⟩ : ∃ j, ∃ w ∈ W, Module.End.HasEigenvector (x : V →ₗ[k] V) (μ j) w := by
    by_contra! hn
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have key : ∀ s : Finset (Fin m), aeval (x : Module.End k V) (∏ j ∈ s, (X - C (μ j))) w ∈ W ∧
        aeval (x : Module.End k V) (∏ j ∈ s, (X - C (μ j))) w ≠ 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using ⟨hw, hw0⟩
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, map_mul, Module.End.mul_apply]
        generalize aeval (x : Module.End k V) (∏ j ∈ s, (X - C (μ j))) w = y at ih
        have e : aeval (x : Module.End k V) (X - C (μ a)) y = x y - μ a • y := by simp
        rw [e]
        exact ⟨W.sub_mem (hx y ih.1) (W.smul_mem _ ih.1), fun h => hn a y ih.1
          ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 h), ih.2⟩⟩
    choose u hu using fun j : Fin m => (hev j).exists_hasEigenvector
    have : aeval (x : Module.End k V) (∏ j : Fin m, (X - C (μ j))) = 0 :=
      LinearMap.ext_on_range (hspan u hu) fun j => by
        rw [Module.End.aeval_apply_of_hasEigenvector (hu j), eval_prod,
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [μ])]
        simp
    exact (key Finset.univ).2 (by rw [this]; rfl)
  have hmap : W.map (φ : V →ₗ[k] V) = W := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨w, hw, rfl⟩; exact hφ w hw) (φ.finrank_map_eq W)
  have hall : ∀ i, ∃ w ∈ W, Module.End.HasEigenvector (x : V →ₗ[k] V) (μ (j + i)) w := fun i => by
    induction i with
    | zero => exact ⟨w, hw, hw'⟩
    | succ i ih =>
      obtain ⟨w, hw, h⟩ := ih
      rw [← hmap] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      refine ⟨v, hv, Module.End.mem_eigenspace_iff.2 (φ.injective ?_), fun e => h.2 (by simp [e])⟩
      have h1 := h.pow_apply q
      have h2 : φ (x v) = (x ^ q) (φ v) := by rw [← hc]; simp
      have h3 : (x ^ q) (φ v) = ((x : Module.End k V) ^ q) (φ v) := by
        simp [LinearEquiv.pow_apply, Module.End.pow_apply]
      change φ (x v) = _
      rw [h2, h3, map_smul, ← add_assoc]
      simp only [μ, pow_succ, pow_mul]
      exact h1
  have hall' : ∀ i : Fin m, ∃ w ∈ W, Module.End.HasEigenvector (x : V →ₗ[k] V) (μ i) w := fun i => by
    obtain ⟨w, hw, h⟩ := hall (i + m * j - j)
    have : j ≤ i + m * j := le_add_left (Nat.le_mul_of_pos_left j hm)
    rw [Nat.add_sub_cancel' this, (hμ _ i).2 (by
      rw [pow_add, pow_mul, show (q : ZMod t) ^ m = 1 from hq ▸ pow_orderOf_eq_one _]; simp)] at h
    exact ⟨w, hw, h⟩
  choose u hu hu' using hall'
  rw [eq_top_iff, ← hspan u hu', Submodule.span_le]
  rintro _ ⟨i, rfl⟩; exact hu i

end CharactersWithLocalConditions
end
section

namespace CharactersWithLocalConditions
open Module

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def Stab (Δ : Subgroup (V ≃ₗ[k] V)) (W : Submodule k V) : Prop := ∀ d ∈ Δ, ∀ w ∈ W, d w ∈ W

lemma Stab.map {Γ Δ : Subgroup (V ≃ₗ[k] V)} (hn : ∀ g ∈ Γ, ∀ d ∈ Δ, g * d * g⁻¹ ∈ Δ)
    {W : Submodule k V} (h : Stab Δ W) {g} (hg : g ∈ Γ) : Stab Δ (W.map (g : V →ₗ[k] V)) := by
  rintro d hd _ ⟨w, hw, rfl⟩
  exact ⟨_, h _ (hn _ (inv_mem hg) d hd) w hw, by simp⟩

lemma iSup_map_top {Γ : Subgroup (V ≃ₗ[k] V)}
    (hΓ : ∀ W : Submodule k V, (∀ g ∈ Γ, ∀ w ∈ W, g w ∈ W) → W = ⊥ ∨ W = ⊤)
    {W : Submodule k V} (hW : W ≠ ⊥) : ⨆ g : Γ, W.map (g.1 : V →ₗ[k] V) = ⊤ := by
  refine (hΓ _ fun g hg w hw => ?_).resolve_left fun h => hW ?_
  · have : (⨆ g : Γ, W.map (g.1 : V →ₗ[k] V)).map (g : V →ₗ[k] V) ≤
        ⨆ g : Γ, W.map (g.1 : V →ₗ[k] V) := by
      rw [Submodule.map_iSup]
      refine iSup_le fun h => le_iSup_of_le (⟨g, hg⟩ * h) ?_
      rw [← Submodule.map_comp]; rfl
    exact this ⟨w, hw, rfl⟩
  · rw [eq_bot_iff, ← h]
    exact le_iSup_of_le 1 fun w hw => ⟨w, hw, rfl⟩

lemma exists_line [FiniteDimensional k V] {Γ Δ : Subgroup (V ≃ₗ[k] V)} (hp : (finrank k V).Prime)
    (hΓ : ∀ W : Submodule k V, (∀ g ∈ Γ, ∀ w ∈ W, g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hn : ∀ g ∈ Γ, ∀ d ∈ Δ, g * d * g⁻¹ ∈ Δ) {W : Submodule k V} (h : Stab Δ W) (h0 : W ≠ ⊥)
    (h1 : W ≠ ⊤) : ∃ W : Submodule k V, Stab Δ W ∧ finrank k W = 1 := by
  obtain ⟨W₀, ⟨hs, hb⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun W => Stab Δ W ∧ W ≠ ⊥) (fun W : Submodule k V => finrank k W) ⟨W, h, h0⟩
  replace hmin : ∀ U, Stab Δ U ∧ U ≠ ⊥ → finrank k W₀ ≤ finrank k U := fun U hU =>
    (le_total _ _).elim id (hmin hU)
  obtain ⟨U, ⟨hU, hd⟩, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := Submodule k V))
    {U | Stab Δ U ∧ finrank k W₀ ∣ finrank k U} ⟨⊥, fun d _ w hw => by simp_all, by simp⟩
  have hU' : U = ⊤ := by
    rw [eq_top_iff, ← iSup_map_top hΓ hb, iSup_le_iff]
    intro g
    by_contra hg
    have hs' := hs.map hn g.2
    have hr := g.1.finrank_map_eq W₀
    have hi : U ⊓ W₀.map (g.1 : V →ₗ[k] V) = ⊥ := by
      by_contra hi
      have := hmin (U ⊓ W₀.map (g.1 : V →ₗ[k] V)) ⟨fun d hd w hw => ⟨hU d hd w hw.1, hs' d hd w hw.2⟩, hi⟩
      have h2 := Submodule.finrank_lt_finrank_of_lt
        (inf_lt_right.2 hg : U ⊓ W₀.map (g.1 : V →ₗ[k] V) < _)
      omega
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq U (W₀.map (g.1 : V →ₗ[k] V))
    rw [hi, finrank_bot, add_zero, hr] at h3
    refine hmax (U ⊔ W₀.map (g.1 : V →ₗ[k] V)) ⟨fun d hd w hw => ?_, h3 ▸ hd.add dvd_rfl⟩
      (left_lt_sup.2 hg)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    exact Submodule.add_mem_sup (hU d hd a ha) (hs' d hd b hb)
  rw [hU', finrank_top] at hd
  refine ⟨W₀, hs, (hp.eq_one_or_self_of_dvd _ hd).resolve_right fun e => ?_⟩
  have := hmin W ⟨h, h0⟩
  have := Submodule.finrank_lt h1
  omega

def eig (Δ : Subgroup (V ≃ₗ[k] V)) (χ : Δ →* k) : Submodule k V where
  carrier := {v | ∀ d : Δ, d.1 v = χ d • v}
  add_mem' ha hb d := by rw [map_add, ha, hb, smul_add]
  zero_mem' d := by simp
  smul_mem' c v hv d := by rw [map_smul, hv, smul_comm]

lemma eig_indep (Δ : Subgroup (V ≃ₗ[k] V)) : iSupIndep (eig Δ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv h0 i hi
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom Δ k) s (fun i => φ (v i)) ?_ i hi
  ext d
  have := congrArg (fun x => φ (d.1 x)) h0
  simp only [map_sum, map_zero] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  exact Finset.sum_congr rfl fun j hj => by rw [hv j hj d]; simp [mul_comm]

lemma exists_eig {Δ : Subgroup (V ≃ₗ[k] V)} {W : Submodule k V} (h : Stab Δ W)
    (h1 : finrank k W = 1) : ∃ χ, eig Δ χ ≠ ⊥ := by
  obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.1 h1
  choose c hc using fun d : Δ => hw ⟨d.1 w, h d d.2 w w.2⟩
  have hc' : ∀ d : Δ, d.1 w = c d • (w : V) := fun d => (congrArg Subtype.val (hc d)).symm
  have hw1 : (w : V) ≠ 0 := fun e => hw0 (Subtype.ext e)
  refine ⟨⟨⟨c, smul_left_injective k hw1 ?_⟩, fun a b => smul_left_injective k hw1 ?_⟩,
    (Submodule.ne_bot_iff _).2 ⟨w, hc', hw1⟩⟩
  · simp only; rw [← hc']; simp
  · simp only; rw [← hc', mul_comm, mul_smul, ← hc', ← map_smul, ← hc']; rfl

lemma eig_map {Γ Δ : Subgroup (V ≃ₗ[k] V)} (hn : ∀ g ∈ Γ, ∀ d ∈ Δ, g * d * g⁻¹ ∈ Δ) (χ : Δ →* k)
    {g} (hg : g ∈ Γ) : ∃ χ', (eig Δ χ).map (g : V →ₗ[k] V) = eig Δ χ' := by
  let c : Δ →* Δ := MonoidHom.codRestrict ((MulAut.conj g⁻¹).toMonoidHom.comp Δ.subtype) Δ
    fun d => hn _ (inv_mem hg) d d.2
  have hc : ∀ (d : Δ) v, (c d).1 v = g.symm (d.1 (g v)) := fun d v => rfl
  refine ⟨χ.comp c, ?_⟩
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩ d
    have := congrArg g (hw (c d))
    simpa [hc] using this
  · intro hv
    refine ⟨g.symm v, fun d => ?_, by simp⟩
    let d' : Δ := ⟨g * d * g⁻¹, hn g hg d d.2⟩
    have e : c d' = d := Subtype.ext (by simp [c, d', mul_assoc])
    have := congrArg g.symm (hv d')
    rw [MonoidHom.comp_apply, e, map_smul] at this
    rw [← this]; simp [d']

theorem clifford : Clifford := by
  classical
  intro k V _ _ _ _ Γ Δ hp hΓ hn
  rw [or_iff_not_imp_left]
  intro h
  push Not at h
  obtain ⟨W, h, h0, h1⟩ := h
  obtain ⟨W, h, h1⟩ := exists_line hp hΓ hn h h0 h1
  obtain ⟨χ, hχ⟩ := exists_eig h h1
  have hI := eig_indep Δ
  have hr : ∀ ψ, (∃ g ∈ Γ, (eig Δ χ).map (g : V →ₗ[k] V) = eig Δ ψ) →
      finrank k (eig Δ ψ) = finrank k (eig Δ χ) := by
    rintro ψ ⟨g, -, e⟩; rw [← e, g.finrank_map_eq]
  have hne : ∀ ψ, (∃ g ∈ Γ, (eig Δ χ).map (g : V →ₗ[k] V) = eig Δ ψ) → eig Δ ψ ≠ ⊥ :=
    fun ψ h e => hχ (by rw [← Submodule.finrank_eq_zero, ← hr ψ h, e, finrank_bot])
  have hf : {ψ | ∃ g ∈ Γ, (eig Δ χ).map (g : V →ₗ[k] V) = eig Δ ψ}.Finite :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep hI).subset hne
  set T := hf.toFinset
  have hT : ∀ ψ, ψ ∈ T ↔ ∃ g ∈ Γ, (eig Δ χ).map (g : V →ₗ[k] V) = eig Δ ψ := fun ψ => by simp [T]
  have hsum : ∀ s : Finset (Δ →* k), s ⊆ T →
      finrank k (s.sup (eig Δ) : Submodule k V) = s.card * finrank k (eig Δ χ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hs
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq (eig Δ a) (s.sup (eig Δ))
      have h4 : eig Δ a ⊓ s.sup (eig Δ) = ⊥ := by
        refine (Disjoint.mono_right (Finset.sup_le fun b hb => ?_) (hI a)).eq_bot
        exact le_iSup₂_of_le (f := fun j (_ : j ≠ a) => eig Δ j) b (fun e => ha (e ▸ hb)) le_rfl
      rw [h4, finrank_bot, add_zero, ih ((Finset.subset_insert _ _).trans hs),
        hr a ((hT a).1 (hs (Finset.mem_insert_self _ _)))] at h3
      rw [Finset.sup_insert, h3, Finset.card_insert_of_notMem ha]; ring
  have htop : T.sup (eig Δ) = ⊤ := by
    rw [eq_top_iff, ← iSup_map_top hΓ hχ, iSup_le_iff]
    intro g
    obtain ⟨ψ, e⟩ := eig_map hn χ g.2
    rw [e]; exact Finset.le_sup ((hT ψ).2 ⟨g, g.2, e⟩)
  have h5 := hsum T le_rfl
  rw [htop, finrank_top] at h5
  rcases hp.eq_one_or_self_of_dvd _ (Dvd.intro_left _ h5.symm) with e | e
  · refine Or.inr ⟨T.image (eig Δ), ?_, ?_, by rw [Finset.sup_image]; exact htop, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, h5, e, mul_one]
      exact fun a ha b hb => hI.injOn (hne a ((hT a).1 ha)) (hne b ((hT b).1 hb))
    · intro l hl
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hl
      rw [hr ψ ((hT ψ).1 hψ), e]
    · intro g hg l hl
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨h, hh, e'⟩ := (hT ψ).1 hψ
      obtain ⟨ψ', e''⟩ := eig_map hn ψ hg
      refine Finset.mem_image.2 ⟨ψ', (hT _).2 ⟨g * h, mul_mem hg hh, ?_⟩, e''.symm⟩
      rw [← e'', ← e', ← Submodule.map_comp]; rfl
    · intro l hl l' hl'
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨ψ', hψ', rfl⟩ := Finset.mem_image.1 hl'
      obtain ⟨h, hh, e'⟩ := (hT ψ).1 hψ
      obtain ⟨h', hh', e''⟩ := (hT ψ').1 hψ'
      refine ⟨h' * h⁻¹, mul_mem hh' (inv_mem hh), ?_⟩
      rw [← e'', ← e', ← Submodule.map_comp]
      congr 1; ext v; simp
  · have := Submodule.eq_top_of_finrank_eq e
    exact Or.inl fun d hd => ⟨χ ⟨d, hd⟩, fun v => (this.ge Submodule.mem_top : v ∈ eig Δ χ) ⟨d, hd⟩⟩

end CharactersWithLocalConditions
end
section

namespace CharactersWithLocalConditions

theorem step5 : EqualNormWeightsInOrbit := by
  intro E _ _ O R μ hO hμ hR
  by_contra h
  have hc : Convex ℝ {x : E | inner ℝ μ x < R ^ 2} :=
    convex_halfSpace_lt (innerₛₗ ℝ μ).isLinear _
  have := convexHull_min (fun x hx => by
    have h1 : 0 < ‖μ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => h (e ▸ hx))
    have h2 := norm_sub_sq_real μ x
    rw [hO x hx, hR] at h2
    change inner ℝ μ x < R ^ 2
    nlinarith) hc hμ
  simp only [Set.mem_setOf_eq, real_inner_self_eq_norm_sq, hR] at this
  exact lt_irrefl _ this

theorem step6even : OrbitEvenOfNormalTwoSubgroup := by
  intro W X _ _ _ N hN l hp ⟨n, hn, hl⟩
  have : Finite (MulAction.orbit W l) := Finite.finite_mulAction_orbit l
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hp.card_modEq_card_fixedPoints (MulAction.orbit W l)
  have : IsEmpty (MulAction.fixedPoints N (MulAction.orbit W l)) := ⟨fun ⟨⟨_, w, rfl⟩, hx⟩ => by
    have := congrArg Subtype.val (hx ⟨w * n * w⁻¹, hN.conj_mem n hn w⟩)
    change (w * n * w⁻¹) • w • l = w • l at this
    rw [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff] at this
    exact hl this⟩
  rw [Nat.card_of_isEmpty (α := MulAction.fixedPoints N _), Nat.modEq_zero_iff_dvd] at h
  exact even_iff_two_dvd.2 h

theorem step6D : EvenSignChangeMovesVector := by
  intro k l hk hl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨Pi.mulSingle i (-1) * Pi.mulSingle j (-1), ?_, fun h => hi ?_⟩
  · simp [Finset.prod_mul_distrib, Finset.prod_pi_mulSingle']
  · have := congrFun h i
    simp [Pi.mulSingle_eq_of_ne hj.symm] at this
    simp only [Pi.zero_apply]; linarith

theorem step6E : ESixOrbitIndicesNotPrime := by
  refine ⟨fun m hm h => ?_, by decide, by decide, by decide, by decide⟩
  rcases h with h | h | h | h <;>
  · rcases hm.eq_one_or_self_of_dvd _ h with e | e
    · omega
    · subst e; norm_num at hm

theorem step6A : SymmetricOrbitPrimeLength := by
  classical
  intro k m l hm h
  let _ : MulAction (Equiv.Perm (Fin k)) (Fin k → ℝ) := arrowAction
  have e : {μ : Fin k → ℝ | ∃ σ : Equiv.Perm (Fin k), μ = l ∘ σ} =
      MulAction.orbit (Equiv.Perm (Fin k)) l := by
    ext μ
    exact ⟨fun ⟨σ, h⟩ => ⟨σ⁻¹, h.symm⟩, fun ⟨σ, h⟩ => ⟨σ⁻¹, h.symm⟩⟩
  have h1 : m ∣ k.factorial := by
    rw [← h, e, ← MulAction.index_stabilizer]
    simpa [Fintype.card_perm] using (MulAction.stabilizer (Equiv.Perm (Fin k)) l).index_dvd_card
  have h2 := (hm.dvd_factorial).1 h1
  have hfin : {μ : Fin k → ℝ | ∃ σ : Equiv.Perm (Fin k), μ = l ∘ σ}.Finite :=
    Set.finite_of_ncard_ne_zero (h ▸ hm.ne_zero)
  obtain ⟨a, b, hab⟩ : ∃ a b, l a ≠ l b := by
    by_contra! hc
    have : {μ : Fin k → ℝ | ∃ σ : Equiv.Perm (Fin k), μ = l ∘ σ} = {l} := by
      ext μ
      exact ⟨fun ⟨σ, h⟩ => h.trans (funext fun x => hc _ _), fun h => ⟨1, h⟩⟩
    rw [this, Set.ncard_singleton] at h
    exact hm.one_lt.ne h
  let f : Fin k → Equiv.Perm (Fin k) := fun x =>
    if l x ≠ l a then Equiv.swap a x else if x = a then 1 else Equiv.swap x b
  have hf : Function.Injective fun x => l ∘ f x := by
    intro x y hxy
    have h1 := congrFun hxy x
    have h2 := congrFun hxy y
    have h3 := congrFun hxy a
    simp only [f, Function.comp] at h1 h2 h3
    split_ifs at h1 h2 h3 <;> simp only [Equiv.swap_apply_def, Equiv.Perm.one_apply] at * <;> grind
  have h3 := Set.ncard_le_ncard_of_injOn (s := Set.univ) (fun x => l ∘ f x)
    (fun x _ => (⟨f x, rfl⟩ : _ ∈ {μ : Fin k → ℝ | ∃ σ : Equiv.Perm (Fin k), μ = l ∘ σ}))
    hf.injOn hfin
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  omega

theorem step7q : TypeAIsogenyDiagramAutomorphism := by
  intro n q d hq h
  have adj : ∀ a b : Fin n, (a : ℕ) + 1 = b → q a = q b := fun a b hab => by
    have h1 := h a b
    have h2 : d b ≠ d a := fun e => by have := d.injective e; omega
    have h3 : b ≠ a := fun e => by omega
    have := hq a
    have := hq b
    simp only [CartanMatrix.A, Matrix.of_apply, if_neg h2, if_neg h3] at h1
    split_ifs at h1 <;> omega
  have all : ∀ (i : ℕ) (a b : Fin n), (a : ℕ) + i = b → q a = q b := fun i => by
    induction i with
    | zero => intro a b e; rw [Fin.ext e]
    | succ i ih => intro a b e; rw [ih a ⟨a + i, by omega⟩ rfl]; exact adj _ _ e
  have h1 : ∀ a b, q a = q b := fun a b => by
    rcases le_total (a : ℕ) b with e | e
    · exact all _ a b (Nat.add_sub_cancel' e)
    · exact (all _ b a (Nat.add_sub_cancel' e)).symm
  refine ⟨h1, fun a b => ?_⟩
  have h2 := h b a
  rw [h1 b a] at h2
  exact (mul_left_cancel₀ (by have := hq a; positivity) h2).symm

lemma bound23 (m : ℕ) : (23 : ℤ) ^ ((m + 1) * m / 2) * (∏ d ∈ Finset.Icc 2 (m + 1), ((23 : ℤ) ^ d + 1))
    * 23 ^ (m + 1) ≤ 23 ^ ((m + 1) ^ 2) * (23 ^ (m + 1) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), show (m + 1 + 1) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1)
      from Nat.triangle_succ (m + 1), show (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + (m + 1) + (m + 1) + 1 by ring]
    simp only [pow_succ _ (m + 1), pow_add _ _ (m + 1), pow_succ _ (_ + (m + 1))]
    have hy : (1 : ℤ) ≤ 23 ^ (m + 1) := one_le_pow₀ (by norm_num)
    have hX : (0 : ℤ) ≤ 23 ^ ((m + 1) ^ 2) := by positivity
    generalize (23 : ℤ) ^ (m + 1) = y at *
    generalize (23 : ℤ) ^ ((m + 1) ^ 2) = X at *
    generalize (23 : ℤ) ^ ((m + 1) * m / 2) = a at *
    generalize (∏ d ∈ Finset.Icc 2 (m + 1), ((23 : ℤ) ^ d + 1)) = b at *
    have h1 := mul_le_mul_of_nonneg_right ih (show 0 ≤ y * 23 * (y * 23 + 1) by positivity)
    have h2 : 0 ≤ X * y * 23 * (21 * y + 1) := by positivity
    nlinarith

theorem step7n : ProjectiveGroupOrderFieldBound := by
  intro m q t e hm hq he h1 h2
  by_contra! hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hq' : (q : ℤ) ≤ 23 := by exact_mod_cast hc
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have he' : ∀ d : ℕ, |e ^ d| = 1 := fun d => by rcases he with rfl | rfl <;> simp
  have h3 : ∏ d ∈ Finset.Icc 2 (m + 1), ((q : ℤ) ^ d - e ^ d) ≤
      ∏ d ∈ Finset.Icc 2 (m + 1), ((23 : ℤ) ^ d + 1) := Finset.prod_le_prod₀
    (fun d _ => by linarith [one_le_pow₀ (n := d) hq1, (abs_le.1 (he' d).le).2])
    (fun d _ => by linarith [pow_le_pow_left₀ (by positivity) hq' d, (abs_le.1 (he' d).le).1])
  have h0 : 0 ≤ ∏ d ∈ Finset.Icc 2 (m + 1), ((q : ℤ) ^ d - e ^ d) := Finset.prod_nonneg
    (fun d _ => by linarith [one_le_pow₀ (n := d) hq1, (abs_le.1 (he' d).le).2])
  have h4 := mul_le_mul (pow_le_pow_left₀ (by positivity) hq' ((m + 1) * m / 2)) h3 h0
    (by positivity)
  have h5 := bound23 m
  have h6 : (23 : ℤ) ^ ((m + 1) ^ 2) < t := by exact_mod_cast h1
  rw [Nat.add_sub_cancel] at h2
  have h7 := mul_lt_mul_of_pos_right (h6.trans_le (h2.trans h4))
    (show (0 : ℤ) < 23 ^ (m + 1) by positivity)
  have h8 : (0 : ℤ) < 23 ^ ((m + 1) ^ 2) := by positivity
  nlinarith

end CharactersWithLocalConditions
end
