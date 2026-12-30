import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_galois_stabilizer (z : Qb p) : IsOpen {g : G0 p | g z = z} :=
  stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) z

theorem exists_coprime_pow_fixes_rootsOfUnity {G : Subgroup (G0 p)} {h : G0 p} (hh : h ∈ ProPResidual₃ p G) (n : ℕ) [NeZero n] :
    ∃ N, ¬ p ∣ N ∧ ∀ u : Qb p, u ^ n = 1 → (h ^ N) u = u := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  obtain ⟨e, N, hN, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := (ZMod n)ˣ)).ne' p (Fact.out : p.Prime).ne_one
  have key : ∀ g : G0 p, hζ.autToPow ℚ_[p] g = 1 ↔ g ζ = ζ := by
    intro g
    rw [← hζ.autToPow_spec ℚ_[p] g]
    have hf : IsOfFinOrder ζ := hζ.isOfFinOrder (NeZero.ne n)
    conv_rhs => rhs; rw [← pow_one ζ]
    rw [hf.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one, Units.val_eq_one]
  let r : G →* (ZMod n)ˣ := (powMonoidHom N).comp ((hζ.autToPow ℚ_[p]).comp G.subtype)
  obtain ⟨h', h1, rfl⟩ := hh
  have h2 : h' ∈ r.ker := by
    refine (Subgroup.mem_sInf.1 h1) _ ⟨inferInstance, ?_, ?_⟩
    · refine Subgroup.isOpen_of_mem_nhds (g := 1) _ (Filter.mem_of_superset
        (((isOpen_galois_stabilizer ζ).preimage continuous_subtype_val).mem_nhds (by simp)) fun g hg => ?_)
      have : hζ.autToPow ℚ_[p] g.1 = 1 := (key _).2 hg
      simp [r, this]
    · rw [Subgroup.index_ker]
      refine IsPGroup.iff_card.1 ?_
      rintro ⟨_, g, rfl⟩
      refine ⟨e, Subtype.ext ?_⟩
      simp [r, ← pow_mul, mul_comm N, ← hc]
  have h3 : (h'.1 ^ N) ζ = ζ := by
    rw [← key, map_pow]; simpa [r] using h2
  refine ⟨N, hN, fun u hu => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hu
  rw [map_pow]; exact congrArg (· ^ i) h3

theorem exists_coprime_pow_mem_stabilizer {G : Subgroup (G0 p)} {h : G0 p} (hh : h ∈ ProPResidual₃ p G) (z : Qb p) (hz : ∃ n, ¬ p ∣ n ∧ z ^ n = p) :
    ∃ M, ¬ p ∣ M ∧ h ^ M ∈ MulAction.stabilizer (G0 p) z := by
  obtain ⟨n, hn, hz⟩ := hz
  haveI : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨N, hN, h1⟩ := exists_coprime_pow_fixes_rootsOfUnity hh n
  have hp : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_pow (NeZero.ne n)] at hz; exact hp hz.symm
  refine ⟨N * n, (Fact.out : p.Prime).not_dvd_mul hN hn, ?_⟩
  rw [pow_mul]
  generalize h ^ N = x at h1
  obtain ⟨u, hu⟩ : ∃ u, x z = u * z := ⟨x z / z, by field_simp⟩
  have hun : u ^ n = 1 := by
    have := congrArg (· ^ n) hu
    simp only [← map_pow, mul_pow, hz, map_natCast] at this
    exact mul_right_cancel₀ hp (by rw [← this, one_mul])
  have : ∀ k, (x ^ k) z = u ^ k * z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, h1 u hun, hu]; ring
  show (x ^ n) z = z
  rw [this, hun, one_mul]

theorem tameStatement_holds : TM := by
  intro p _ G _ H hH hc A _ θ hθ hp hW
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 hc.isCompact
  have hk : IsCompact {g : H | θ g = 1}ᶜ := (hθ.isOpen_fiber 1).isClosed_compl.isCompact
  obtain ⟨t, ht⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (hk)
    (fun z : {z : Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = p} => (↑) ⁻¹' (MulAction.stabilizer (G0 p) z.1 : Set (G0 p)))
    (fun z => (Subgroup.isClosed_of_isOpen _ (isOpen_galois_stabilizer z.1)).preimage continuous_subtype_val) (by
      refine Set.eq_empty_of_forall_notMem fun g hg => hg.1 (hW ?_)
      exact (mem_fixingSubgroup_iff _).2 fun z hz => Set.mem_iInter.1 hg.2 ⟨z, hz⟩)
  ext h
  choose M hM hM' using fun z : {z : Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = p} => exists_coprime_pow_mem_stabilizer (hH h.2) z.1 z.2
  have h1 : θ (h ^ ∏ z ∈ t, M z) = 1 := by
    by_contra hne
    refine Set.eq_empty_iff_forall_notMem.1 ht _ ⟨hne, Set.mem_iInter₂.2 fun z hz => ?_⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem M hz
    show ((h ^ ∏ z ∈ t, M z : H) : G0 p) ∈ MulAction.stabilizer (G0 p) z.1
    rw [hc, Subgroup.coe_pow, pow_mul]
    exact pow_mem (hM' z) c
  obtain ⟨n, hn⟩ := hp h
  rw [map_pow] at h1
  have hco : (p ^ n).Coprime (∏ z ∈ t, M z) :=
    (Nat.Coprime.prod_right fun z _ => (Fact.out : p.Prime).coprime_iff_not_dvd.2 (hM z)).pow_left n
  exact (pow_eq_one_iff_of_coprime hco).1 ⟨hn, h1⟩

theorem tameStatement_of_lemmas : L1 → L3 → TM := fun _ _ => tameStatement_holds
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
