import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DegreesDigitsReciprocityWeil
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt.CyclotomicIntegers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.KummerGaloisDescent
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.WeilDegreesDigits ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_of_fix {L : IntermediateField ℚ_[p] (PadicAlgCl p)} {z : PadicAlgCl p}
    (h : ∀ s ∈ L.fixingSubgroup, s z = z) : z ∈ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  exact h

theorem fix_adjoin {S : Set (PadicAlgCl p)} {s : PadicAbsoluteGaloisGroup₂ p} (h : ∀ z ∈ S, s z = z) {z : PadicAlgCl p}
    (hz : z ∈ IntermediateField.adjoin ℚ_[p] S) : s z = z := by
  have hS : S ⊆ IntermediateField.fixedField (Subgroup.zpowers s) := fun y hy => by
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hst : s ∈ MulAction.stabilizer (PadicAbsoluteGaloisGroup₂ p) y := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    have := zpow_mem hst k
    rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
  have := (IntermediateField.adjoin_le_iff.2 hS) hz
  rw [IntermediateField.mem_fixedField_iff] at this
  exact this s (Subgroup.mem_zpowers s)

theorem vg (𝒦 : PField p) (π : PadicAlgCl p) (hπ : IsUnifL 𝒦 π) (l : PadicAlgCl p) (M : ℕ) (hM : 0 < M)
    (hl : l ^ M = π) (c : PadicAlgCl p)
    (hc : c ∈ IntermediateField.adjoin ℚ_[p] ((𝒦 : Set (PadicAlgCl p)) ∪ insert l (digits p))) (c0 : c ≠ 0) :
    ∃ k : ℤ, ‖c‖ = ‖l‖ ^ k := by
  obtain ⟨π𝒦, π0, π1, πmax⟩ := hπ
  have lM : ‖l‖ ^ M = ‖π‖ := by rw [← norm_pow, hl]
  have l0 : 0 < ‖l‖ := by
    rcases (norm_nonneg l).eq_or_lt with h | h
    · rw [← h, zero_pow hM.ne'] at lM; linarith
    · exact h
  have l1 : ‖l‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ (n := M) h
    linarith
  let O : Set (PadicAlgCl p) := {a | a ∈ 𝒦 ∧ ‖a‖ ≤ 1}
  let S : Set (PadicAlgCl p) := O ∪ insert l (digits p)
  let A := Subring.closure S
  have lA : l ∈ A := Subring.subset_closure (Or.inr (Set.mem_insert _ _))
  have OA : ∀ a ∈ O, a ∈ A := fun a ha => Subring.subset_closure (Or.inl ha)
  have DA : ∀ a ∈ digits p, a ∈ A := fun a ha => Subring.subset_closure (Or.inr (Set.mem_insert_of_mem _ ha))
  have le : ∀ a ∈ A, ‖a‖ ≤ 1 := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | rfl | hx
      exacts [hx.2, l1.le, digit_le hx]
    | zero => simp
    | one => simp
    | add x y _ _ a b => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | neg x _ a => simpa using a
    | mul x y _ _ a b => rw [norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
  have dvd : ∀ b ∈ 𝒦, ‖b‖ < 1 → ∃ c ∈ A, b = l * c := fun b hb b1 => by
    have π0' : π ≠ 0 := norm_pos_iff.1 π0
    refine ⟨l ^ (M - 1) * (b / π), mul_mem (pow_mem lA _) (OA _ ⟨div_mem hb π𝒦, ?_⟩), ?_⟩
    · rw [norm_div, div_le_one π0]; exact πmax b hb b1
    · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hM), hl]
      field_simp
  have teich : ∀ a ∈ O, ∃ t ∈ digits p, t ∈ 𝒦 ∧ ‖a - t‖ < 1 := fun a ha => by
    obtain ⟨t, ht, at1⟩ := exists_digit ha.2
    refine ⟨t, ht, mem_of_fix fun s hs => ?_, at1⟩
    have sa : s a = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs a ha.1
    obtain ⟨n, n0, e⟩ := ht
    refine digit_eq ⟨n, n0, by rw [← map_pow, e]⟩ ⟨n, n0, e⟩ ?_
    have : s t - t = (s t - s a) + (a - t) := by rw [sa]; ring
    rw [this, ← map_sub]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ at1)
    rw [PadicHodge.norm_gal, norm_sub_rev]; exact at1
  let I : Ideal A := Ideal.span {⟨l, lA⟩}
  have memI : ∀ b ∈ 𝒦, ‖b‖ < 1 → ∀ hb : b ∈ A, (⟨b, hb⟩ : A) ∈ I := fun b hb b1 hbA => by
    obtain ⟨c, hc, e⟩ := dvd b hb b1
    exact Ideal.mem_span_singleton'.2 ⟨⟨c, hc⟩, Subtype.ext (show c * l = b by rw [e, mul_comm])⟩
  have np : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']; exact Padic.norm_p_lt_one
  have pr : ∀ a (ha : a ∈ A), Ideal.Quotient.mk I ⟨a, ha⟩ ∈ ArtinSoluble.L.Blk.Tilt.per p (A ⧸ I) := fun a ha => by
    rcases subsingleton_or_nontrivial (A ⧸ I) with _ | _
    · exact ⟨1, one_pos, Subsingleton.elim _ _⟩
    have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem,
        show (p : A) = ⟨(p : PadicAlgCl p), natCast_mem A p⟩ from Subtype.ext (by simp)]
      exact memI _ (natCast_mem 𝒦 p) np _)
    change _ ∈ ArtinSoluble.L.Blk.Tilt.perRing p (A ⧸ I)
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | rfl | ⟨n, n0, h⟩
      · obtain ⟨t, ⟨n, n0, e⟩, t𝒦, at1⟩ := teich x hx
        have tA : t ∈ A := DA t ⟨n, n0, e⟩
        have : Ideal.Quotient.mk I ⟨x, Subring.subset_closure (Or.inl hx)⟩ = Ideal.Quotient.mk I ⟨t, tA⟩ := by
          rw [Ideal.Quotient.eq]
          exact memI (x - t) (sub_mem hx.1 t𝒦) at1 (sub_mem (OA x hx) tA)
        rw [this]
        exact ⟨n, n0, by rw [← map_pow]; exact congrArg _ (Subtype.ext e)⟩
      · rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; exact zero_mem _
      · exact ⟨n, n0, by rw [← map_pow]; exact congrArg _ (Subtype.ext h)⟩
    | zero => exact (ArtinSoluble.L.Blk.Tilt.perRing p (A ⧸ I)).zero_mem
    | one => exact (ArtinSoluble.L.Blk.Tilt.perRing p (A ⧸ I)).one_mem
    | add x y _ _ a b => exact (ArtinSoluble.L.Blk.Tilt.perRing p (A ⧸ I)).add_mem a b
    | neg x _ a => exact (ArtinSoluble.L.Blk.Tilt.perRing p (A ⧸ I)).neg_mem a
    | mul x y _ _ a b => exact (ArtinSoluble.L.Blk.Tilt.perRing p (A ⧸ I)).mul_mem a b
  have val : ∀ a ∈ A, a ≠ 0 → ∃ k : ℕ, ‖a‖ = ‖l‖ ^ k := fun a ha a0 => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 a0) l1
    clear a0
    induction N generalizing a with
    | zero => exact absurd (le a ha) (by simpa using hN)
    | succ N ih =>
      rcases (le a ha).eq_or_lt with h | h
      · exact ⟨0, by simpa⟩
      obtain ⟨n, n0, e⟩ := pr a ha
      rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at e
      obtain ⟨c, hc⟩ := e
      have e : (c : PadicAlgCl p) * l = a ^ p ^ n - a := congrArg Subtype.val hc
      have lt : ‖a ^ p ^ n‖ < ‖-a‖ := by
        rw [norm_pow, norm_neg]
        exact pow_lt_self_of_lt_one₀ ((pow_pos l0 _).trans hN) h (Nat.one_lt_pow n0.ne' hp.out.one_lt)
      have e2 : ‖a‖ = ‖(c : PadicAlgCl p)‖ * ‖l‖ := by
        rw [← norm_mul, e, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne,
          max_eq_right lt.le, norm_neg]
      obtain ⟨k, hk⟩ := ih c c.2 (by rw [e2, pow_succ] at hN; exact lt_of_mul_lt_mul_right hN l0.le)
      exact ⟨k + 1, by rw [e2, hk, pow_succ]⟩
  have K𝒦 : ∀ a ∈ 𝒦, a ∈ Subfield.closure S := fun a ha => by
    by_cases h1 : ‖a‖ ≤ 1
    · exact Subfield.subset_closure (Or.inl ⟨ha, h1⟩)
    · push Not at h1
      rw [← inv_inv a]
      refine inv_mem (Subfield.subset_closure (Or.inl ⟨inv_mem ha, ?_⟩))
      rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ h1).le
  have hc' : c ∈ Subfield.closure S := by
    have hc2 : c ∈ (IntermediateField.adjoin ℚ_[p]
        ((𝒦 : Set (PadicAlgCl p)) ∪ insert l (digits p))).toSubfield := hc
    rw [IntermediateField.adjoin_toSubfield] at hc2
    refine (Subfield.closure_le.2 ?_) hc2
    rintro y (⟨z, rfl⟩ | hy | rfl | hy)
    · exact K𝒦 _ (IntermediateField.algebraMap_mem 𝒦 z)
    · exact K𝒦 y hy
    · exact Subfield.subset_closure (Or.inr (Set.mem_insert _ _))
    · exact Subfield.subset_closure (Or.inr (Set.mem_insert_of_mem _ hy))
  obtain ⟨x, hx, y, hy, rfl⟩ := Subfield.mem_closure_iff.1 hc'
  have x0 : x ≠ 0 := by rintro rfl; simp at c0
  have y0 : y ≠ 0 := by rintro rfl; simp at c0
  obtain ⟨i, hi⟩ := val x hx x0
  obtain ⟨j, hj⟩ := val y hy y0
  exact ⟨(i : ℤ) - j, by rw [norm_div, hi, hj, zpow_sub₀ l0.ne', zpow_natCast, zpow_natCast]⟩


theorem fix_iff_dvd (s : PadicAbsoluteGaloisGroup₂ p) {n : ℕ} (hn : 0 < n) {t : PadicAlgCl p} (ht : IsPrimitiveRoot t (p ^ n)) :
    s t = t ↔ (p : ℤ_[p]) ^ n ∣ (epsL s : ℤ_[p]) - 1 := by
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' hp.out.one_lt⟩
  have : NeZero (p ^ n) := ⟨(pow_pos hp.out.pos n).ne'⟩
  have spec := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p) s) t ht.pow_eq_one
  have e1 : (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p) s) t = s t := rfl
  rw [e1] at spec
  have key : PadicInt.toZModPow n (epsL s : ℤ_[p]) = 1 ↔ (p : ℤ_[p]) ^ n ∣ (epsL s : ℤ_[p]) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  rw [← key, spec]
  change t ^ (PadicInt.toZModPow n (epsL s : ℤ_[p])).val = t ↔ _
  constructor
  · intro h
    have h' : t ^ (PadicInt.toZModPow n (epsL s : ℤ_[p])).val = t ^ 1 := by rw [pow_one]; exact h
    have h2 := ht.pow_inj (ZMod.val_lt _) (Nat.one_lt_pow hn.ne' hp.out.one_lt) h'
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow n (epsL s : ℤ_[p])), h2, Nat.cast_one]
  · intro h; rw [h, ZMod.val_one, pow_one]

theorem σF_fix (s : PadicAbsoluteGaloisGroup₂ p) (x : PadicHodge.Fl p)
    (h : ∀ n, PadicHodge.σC s ((PreTilt.untilt (((frobeniusEquiv (PadicHodge.Fl p) p).symm^[n]) x) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) =
      ((PreTilt.untilt (((frobeniusEquiv (PadicHodge.Fl p) p).symm^[n]) x) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p])) :
    PadicHodge.σF s x = x := by
  refine Perfection.ext fun n => ?_
  have c : Perfection.coeff (ModP (PadicHodge.PadicComplexIntegers₃ p) p) p n x =
      Ideal.Quotient.mk _ (PreTilt.untilt (((frobeniusEquiv (PadicHodge.Fl p) p).symm^[n]) x)) := by
    rw [PreTilt.mk_untilt_eq_coeff_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]
    try rfl
  change PadicHodge.σP s (Perfection.coeff (ModP (PadicHodge.PadicComplexIntegers₃ p) p) p n x) = _
  rw [c]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (h n))

theorem kummerPlain (𝒦 : PField p) (h : Plain 𝒦) (π : PadicAlgCl p) (hπ : IsUnifL 𝒦 π) (x : PadicHodge.Fl p)
    (hx : ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p])) : KPlainAt 𝒦 x := by
  classical
  have hπ' := hπ
  obtain ⟨π𝒦, πpos, πlt, -⟩ := hπ'
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have coe_eq : ∀ z : PadicAlgCl p, (z : ℂ_[p]) = algebraMap (PadicAlgCl p) ℂ_[p] z := fun _ => rfl
  have coe_inj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  let y : ℕ → PadicHodge.Fl p := fun n => ((frobeniusEquiv (PadicHodge.Fl p) p).symm^[n]) x
  have ypow : ∀ n, ((PreTilt.untilt (y n) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) ^ p ^ n = (π : ℂ_[p]) := fun n => by
    rw [← hx, ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n]; rfl
  have ex : ∀ n, ∃ r : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] r = ((PreTilt.untilt (y n) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) :=
    fun n => by
      have hi : IsIntegral (PadicAlgCl p) ((PreTilt.untilt (y n) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) :=
        ⟨X ^ p ^ n - C π, monic_X_pow_sub_C _ (pow_pos hp.out.pos n).ne', by
          rw [eval₂_sub, eval₂_X_pow, eval₂_C, ypow n, coe_eq, sub_self]⟩
      exact hi.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  choose ρ hρ using ex
  have ρpow : ∀ n, ρ n ^ p ^ n = π := fun n => coe_inj (by rw [map_pow, hρ, ypow, coe_eq])
  have ρsucc : ∀ n, ρ (n + 1) ^ p = ρ n := fun n => coe_inj (by
    rw [map_pow, hρ, hρ]
    have e : y n = frobenius (PadicHodge.Fl p) p (y (n + 1)) := by
      change y n = frobenius (PadicHodge.Fl p) p (((frobeniusEquiv (PadicHodge.Fl p) p).symm^[n + 1]) x)
      rw [Function.iterate_succ_apply', frobenius_apply_frobeniusEquiv_symm]
    rw [e, frobenius_def, map_pow]; rfl)
  have ρ0 : ρ 0 = π := by simpa using ρpow 0
  have π0 : π ≠ 0 := norm_pos_iff.1 πpos
  have ρne : ∀ n, ρ n ≠ 0 := fun n e => π0 (by rw [← ρpow n, e, zero_pow (pow_pos hp.out.pos n).ne'])
  have nρ : ∀ n, 0 < ‖ρ n‖ ∧ ‖ρ n‖ < 1 := fun n => by
    refine ⟨norm_pos_iff.2 (ρne n), ?_⟩
    by_contra c
    push Not at c
    have : 1 ≤ ‖ρ n‖ ^ p ^ n := one_le_pow₀ c
    rw [← norm_pow, ρpow] at this
    exact absurd πlt (not_lt.2 this)
  obtain ⟨ζ₂, hζ₂⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 2)
  obtain ⟨ζp, hζpdef⟩ : ∃ z, z = ζ₂ ^ p := ⟨_, rfl⟩
  have hζ : IsPrimitiveRoot ζp p := by rw [hζpdef]; exact hζ₂.pow (pow_pos hp.out.pos 2) (by ring)
  have hζ1 : IsPrimitiveRoot ζp (p ^ 1) := by rwa [pow_one]
  have ζ₂0 : ζ₂ ≠ 0 := hζ₂.ne_zero (pow_pos hp.out.pos 2).ne'
  have ζp0 : ζp ≠ 0 := by rw [hζpdef]; exact pow_ne_zero _ ζ₂0
  have ζp𝒦 : ζp ∈ 𝒦 := mem_of_fix fun s hs => (fix_iff_dvd s one_pos hζ1).2 (by rw [pow_one]; exact h.mu s hs)
  have fixdig : ∀ s : PadicAbsoluteGaloisGroup₂ p, HasDeg s 0 ↔ ∀ z ∈ digits p, s z = z := fun s => by
    simp only [hasDeg_iff, pow_zero, pow_one]
  obtain ⟨τ, hτ, τ0, τ2⟩ := h.ex
  have τζ : τ ζ₂ ≠ ζ₂ := fun e => τ2 ((fix_iff_dvd τ two_pos hζ₂).1 e)
  have zp_eq : ∀ a b : ℕ, ((a : ZMod p) = b) ↔ ζp ^ a = ζp ^ b := fun a b => by
    have red : ∀ c : ℕ, ζp ^ c = ζp ^ (c % p) := fun c => by
      conv_lhs => rw [← Nat.mod_add_div c p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [ZMod.natCast_eq_natCast_iff', red a, red b]
    exact ⟨fun e => by rw [e], fun e => hζ.pow_inj (Nat.mod_lt _ hp.out.pos) (Nat.mod_lt _ hp.out.pos) e⟩
  let F : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p) :=
    fun n => IntermediateField.adjoin ℚ_[p] ((𝒦 : Set (PadicAlgCl p)) ∪ insert (ρ n) (digits p))
  have mono : Monotone F := monotone_nat_of_le_succ fun n => IntermediateField.adjoin_le_iff.2 (by
    rintro z (hz | rfl | hz)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl hz)
    · have hm : ρ (n + 1) ∈ F (n + 1) := IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_insert _ _))
      have := pow_mem hm p
      rw [ρsucc n] at this
      exact this
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_insert_of_mem _ hz)))
  let InfiniteAdeleSpace := IntermediateField.adjoin ℚ_[p] ((𝒦 : Set (PadicAlgCl p)) ∪ (Set.range ρ ∪ digits p))
  have notin : ζ₂ ∉ InfiniteAdeleSpace := by
    intro hz
    have hle : InfiniteAdeleSpace ≤ ⨆ n, F n := IntermediateField.adjoin_le_iff.2 (by
      rintro z (hz | ⟨n, rfl⟩ | hz)
      · exact le_iSup F 0 (IntermediateField.subset_adjoin _ _ (Or.inl hz))
      · exact le_iSup F n (IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_insert _ _)))
      · exact le_iSup F 0 (IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_insert_of_mem _ hz))))
    have hU : ((⨆ n, F n : IntermediateField ℚ_[p] (PadicAlgCl p)) : Set (PadicAlgCl p)) = ⋃ n, (F n : Set _) :=
      IntermediateField.coe_iSup_of_directed mono.directed_le
    have hex : ∃ N, ζ₂ ∈ F N := by
      have := (Set.ext_iff.1 hU ζ₂).1 (hle hz)
      simpa using this
    obtain ⟨N, hN, hmin⟩ : ∃ N, ζ₂ ∈ F N ∧ ∀ m < N, ζ₂ ∉ F m :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    have fix𝒦 : ∀ z ∈ 𝒦, τ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun e => τζ ?_
      rw [e] at hN
      refine fix_adjoin ?_ hN
      rintro z (hz | rfl | hz)
      · exact fix𝒦 z hz
      · rw [ρ0]; exact fix𝒦 _ π𝒦
      · exact (fixdig τ).1 τ0 z hz
    have hK : ζ₂ ∉ F m := hmin m (Nat.lt_succ_self m)
    have mK : ∀ z ∈ (𝒦 : Set (PadicAlgCl p)) ∪ insert (ρ m) (digits p), z ∈ F m :=
      fun z hz => IntermediateField.subset_adjoin _ _ hz
    have 𝒦K : ∀ z ∈ 𝒦, z ∈ F m := fun z hz => mK z (Or.inl hz)
    have ζpK : ζp ∈ F m := 𝒦K _ ζp𝒦
    have ρmK : ρ m ∈ F m := mK _ (Or.inr (Set.mem_insert _ _))
    have rp : ρ (m + 1) ^ p = ρ m := ρsucc m
    have r0 : ρ (m + 1) ≠ 0 := ρne (m + 1)
    have fixK : ∀ σ ∈ (F m).fixingSubgroup, ∀ z ∈ F m, σ z = z :=
      fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
    have ker : ∀ σ ∈ (F m).fixingSubgroup, σ (ρ (m + 1)) = ρ (m + 1) → σ ζ₂ = ζ₂ := fun σ hσ hr => by
      refine fix_adjoin ?_ hN
      rintro z (hz | rfl | hz)
      · exact fixK σ hσ z (𝒦K z hz)
      · exact hr
      · exact fixK σ hσ z (mK z (Or.inr (Set.mem_insert_of_mem _ hz)))
    have rK : ρ (m + 1) ∉ F m := fun hrK => hK (IntermediateField.adjoin_le_iff.2 (by
      rintro z (hz | rfl | hz)
      · exact 𝒦K z hz
      · exact hrK
      · exact mK z (Or.inr (Set.mem_insert_of_mem _ hz))) hN)
    obtain ⟨σ₀, hσ₀, hσ₀r⟩ : ∃ σ ∈ (F m).fixingSubgroup, σ (ρ (m + 1)) ≠ ρ (m + 1) := by
      by_contra c
      push Not at c
      exact rK (mem_of_fix c)
    have ratio : ∀ σ ∈ (F m).fixingSubgroup, ∀ w : PadicAlgCl p, w ≠ 0 → w ^ p ∈ F m →
        ∃ a < p, σ w = ζp ^ a * w := fun σ hσ w w0 wK => by
      have h1 : (σ w / w) ^ p = 1 := by
        rw [div_pow, ← map_pow, fixK σ hσ _ wK, div_self (pow_ne_zero _ w0)]
      obtain ⟨a, ha, e⟩ := hζ.eq_pow_of_pow_eq_one h1
      exact ⟨a, ha, by rw [e, div_mul_cancel₀ _ w0]⟩
    have powk : ∀ σ ∈ (F m).fixingSubgroup, ∀ (w : PadicAlgCl p) (a : ℕ), σ w = ζp ^ a * w →
        ∀ k : ℕ, (σ ^ k) w = ζp ^ (a * k) * w := by
      intro σ hσ w a e k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, AlgEquiv.mul_apply, e, map_mul, map_pow, ih, fixK _ (pow_mem hσ k) _ ζpK]
        ring
    have rpK : ρ (m + 1) ^ p ∈ F m := by rw [rp]; exact ρmK
    have ζ₂pK : ζ₂ ^ p ∈ F m := by rw [← hζpdef]; exact ζpK
    obtain ⟨a₀, -, ea₀⟩ := ratio σ₀ hσ₀ _ r0 rpK
    obtain ⟨b₀, -, eb₀⟩ := ratio σ₀ hσ₀ _ ζ₂0 ζ₂pK
    have a₀0 : (a₀ : ZMod p) ≠ 0 := by
      intro e
      apply hσ₀r
      rw [ea₀, (zp_eq a₀ 0).1 (by rw [e, Nat.cast_zero]), pow_zero, one_mul]
    set j := ((b₀ : ZMod p) * (a₀ : ZMod p)⁻¹).val with hj
    have hjmod : ((j : ℕ) : ZMod p) = (b₀ : ZMod p) * (a₀ : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
    have cfix : ∀ σ ∈ (F m).fixingSubgroup, σ (ζ₂ / ρ (m + 1) ^ j) = ζ₂ / ρ (m + 1) ^ j := fun σ hσ => by
      obtain ⟨a, -, ea⟩ := ratio σ hσ _ r0 rpK
      obtain ⟨b, -, eb⟩ := ratio σ hσ _ ζ₂0 ζ₂pK
      set k := ((a : ZMod p) * (a₀ : ZMod p)⁻¹).val with hkdef
      have hk : ((k : ℕ) : ZMod p) = (a : ZMod p) * (a₀ : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
      have e1 : (σ₀ ^ k) (ρ (m + 1)) = σ (ρ (m + 1)) := by
        rw [powk σ₀ hσ₀ _ a₀ ea₀ k, ea, (zp_eq (a₀ * k) a).1
          (by rw [Nat.cast_mul, hk, mul_comm, mul_assoc, inv_mul_cancel₀ a₀0, mul_one])]
      have hψ : σ⁻¹ * σ₀ ^ k ∈ (F m).fixingSubgroup := mul_mem (inv_mem hσ) (pow_mem hσ₀ k)
      have e2 : (σ⁻¹ * σ₀ ^ k) (ρ (m + 1)) = ρ (m + 1) := by
        rw [AlgEquiv.mul_apply, e1, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
      have e3 := ker _ hψ e2
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, powk σ₀ hσ₀ _ b₀ eb₀ k, eb] at e3
      have e4 : ζp ^ (b₀ * k) = ζp ^ b := mul_right_cancel₀ ζ₂0 e3
      have e5 : ((b : ℕ) : ZMod p) = (b₀ : ZMod p) * k := by
        rw [(zp_eq b (b₀ * k)).2 e4.symm, Nat.cast_mul]
      have e6 : ζp ^ (a * j) = ζp ^ b := (zp_eq _ _).1 (by
        rw [Nat.cast_mul, hjmod, e5, hk]; ring)
      rw [map_div₀, map_pow, ea, eb, mul_pow, ← pow_mul, e6]
      exact mul_div_mul_left _ _ (pow_ne_zero _ ζp0)
    have cK : ζ₂ / ρ (m + 1) ^ j ∈ F m := mem_of_fix cfix
    have j0 : j ≠ 0 := by
      intro e
      rw [e, pow_zero, div_one] at cK
      exact hK cK
    have jp : j < p := ZMod.val_lt _
    obtain ⟨k, hk⟩ := vg 𝒦 π hπ (ρ m) (p ^ m) (pow_pos hp.out.pos m) (ρpow m) _ cK
      (div_ne_zero ζ₂0 (pow_ne_zero _ r0))
    have nζ : ‖ζ₂‖ = 1 := by
      have : ‖ζ₂‖ ^ p ^ 2 = 1 := by rw [← norm_pow, hζ₂.pow_eq_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp.out.pos 2).ne').1 this
    have nr : ‖ρ m‖ = ‖ρ (m + 1)‖ ^ p := by rw [← rp, norm_pow]
    have hr01 := nρ (m + 1)
    have e : ‖ρ (m + 1)‖ ^ (-(j : ℤ)) = ‖ρ (m + 1)‖ ^ ((p : ℤ) * k) := by
      rw [zpow_neg, zpow_natCast, zpow_mul, zpow_natCast, ← nr, ← hk, norm_div, nζ, norm_pow, one_div]
    have e' := zpow_right_injective₀ hr01.1 hr01.2.ne e
    have hdvd : p ∣ j := by
      have : (p : ℤ) ∣ (j : ℤ) := ⟨-k, by rw [mul_neg]; linarith⟩
      exact_mod_cast this
    exact j0 (Nat.eq_zero_of_dvd_of_lt hdvd jp)
  obtain ⟨s, hs, hsζ⟩ : ∃ s ∈ InfiniteAdeleSpace.fixingSubgroup, s ζ₂ ≠ ζ₂ := by
    by_contra c
    push Not at c
    exact notin (mem_of_fix c)
  have fixs := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs
  refine { toPlain := h, kummer := ⟨s, ?_, ?_, ?_, ?_⟩ }
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
      fixs z (IntermediateField.subset_adjoin _ _ (Or.inl hz))
  · exact (fixdig s).2 fun z hz => fixs z (IntermediateField.subset_adjoin _ _ (Or.inr (Or.inr hz)))
  · refine σF_fix s x fun n => ?_
    have fρ : s (ρ n) = ρ n := fixs _ (IntermediateField.subset_adjoin _ _ (Or.inr (Or.inl ⟨n, rfl⟩)))
    change PadicHodge.σC s ((PreTilt.untilt (y n) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = ((PreTilt.untilt (y n) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p])
    rw [← hρ n, ← coe_eq, PadicHodge.σC_coe, fρ]
  · exact fun e => hsζ ((fix_iff_dvd s two_pos hζ₂).2 e)

end ArtinAllFieldsProofs.KummerGaloisDescent
