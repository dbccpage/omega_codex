import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
variable (q : ℕ) [Fact q.Prime]

theorem norm_algEquiv_padicAlgCl (σ : PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q) (z : PadicAlgCl q) : ‖σ z‖ = ‖z‖ :=
  (spectralNorm_eq_of_equiv σ z).symm

def padicAlgClUnitBall : Subring (PadicAlgCl q) where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

instance isInvariantSubring_padicAlgCl_integers : IsInvariantSubring (PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q) (padicAlgClUnitBall q) where
  smul_mem := fun σ {z} hz => by
    show ‖σ z‖ ≤ 1
    rw [norm_algEquiv_padicAlgCl]; exact hz

def padicAlgClOpenUnitBall : Ideal (padicAlgClUnitBall q) where
  carrier := {z | ‖z.1‖ < 1}
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a.1 b.1).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c {a} ha => by
    show ‖c.1 * a.1‖ < 1
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (norm_nonneg _) ha

theorem mem_padicAlgClOpenUnitBall_iff (z : padicAlgClUnitBall q) : z ∈ padicAlgClOpenUnitBall q ↔ ‖z.1‖ < 1 := Iff.rfl

instance fbQ_prime : (padicAlgClOpenUnitBall q).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one, mem_padicAlgClOpenUnitBall_iff]; simp
  mem_or_mem' := fun {a b} h => by
    by_contra hc
    rw [mem_padicAlgClOpenUnitBall_iff, mem_padicAlgClOpenUnitBall_iff, not_or, not_lt, not_lt] at hc
    have : ‖a.1 * b.1‖ < 1 := h
    rw [norm_mul] at this
    nlinarith [hc.1, hc.2]

theorem norm_prime_padicAlgCl_lt_one : ‖(q : PadicAlgCl q)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)), norm_algebraMap']
  exact Padic.norm_p_lt_one

instance charP_padicAlgCl_residue : CharP (padicAlgClUnitBall q ⧸ padicAlgClOpenUnitBall q) q := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk (padicAlgClOpenUnitBall q)), Ideal.Quotient.eq_zero_iff_mem, mem_padicAlgClOpenUnitBall_iff]
  simpa using norm_prime_padicAlgCl_lt_one q

theorem padic_norm_pow_prime_sub_lt_one (a : ℚ_[q]) (ha : ‖a‖ ≤ 1) : ‖a ^ q - a‖ < 1 := by
  let b : ℤ_[q] := ⟨a, ha⟩
  have : b ^ q - b ∈ RingHom.ker (PadicInt.toZMod (p := q)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at this
  exact this

theorem exists_frobenius_padicAlgCl : ∃ σ : PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q, ∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ q‖ < 1 := by
  let G := PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q
  let A := FixedPoints.subring (padicAlgClUnitBall q) G
  let : TopologicalSpace (padicAlgClUnitBall q) := ⊥
  have : DiscreteTopology (padicAlgClUnitBall q) := ⟨rfl⟩
  have : ContinuousSMul G (padicAlgClUnitBall q) := by
    refine continuousSMul_iff_stabilizer_isOpen.2 fun x => ?_
    convert stabilizer_isOpen_of_isIntegral (K := ℚ_[q]) x.1 using 1
    ext g
    exact Subtype.ext_iff
  have : Algebra.IsInvariant A (padicAlgClUnitBall q) G := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  let P := (padicAlgClOpenUnitBall q).under A
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  let φ : (padicAlgClUnitBall q ⧸ padicAlgClOpenUnitBall q) →ₐ[A ⧸ P] (padicAlgClUnitBall q ⧸ padicAlgClOpenUnitBall q) :=
    { frobenius (padicAlgClUnitBall q ⧸ padicAlgClOpenUnitBall q) q with
      commutes' := by
        intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        show (Ideal.Quotient.mk (padicAlgClOpenUnitBall q) a.1) ^ q = Ideal.Quotient.mk (padicAlgClOpenUnitBall q) a.1
        rw [← map_pow, Ideal.Quotient.eq, mem_padicAlgClOpenUnitBall_iff]
        have : a.1.1 ∈ (⊥ : IntermediateField ℚ_[q] (PadicAlgCl q)) :=
          (InfiniteGalois.mem_bot_iff_fixed _).2 fun g => congrArg Subtype.val (a.2 g)
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 this
        have h1 : ‖c‖ ≤ 1 := by
          have : ‖a.1.1‖ ≤ 1 := a.1.2
          rwa [← hc, norm_algebraMap'] at this
        show ‖a.1.1 ^ q - a.1.1‖ < 1
        rw [← hc, ← map_pow, ← map_sub, norm_algebraMap']
        exact padic_norm_pow_prime_sub_lt_one q c h1 }
  have hφ : Function.Bijective φ := by
    refine ⟨frobenius_inj _ q, fun b => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq b.1 (Nat.pos_of_ne_zero hq)
    have : ‖r‖ ≤ 1 := by
      have hb : ‖b.1‖ ≤ 1 := b.2
      rw [← hr, norm_pow] at hb
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hq).1 hb
    refine ⟨Ideal.Quotient.mk _ ⟨r, this⟩, ?_⟩
    show (Ideal.Quotient.mk (padicAlgClOpenUnitBall q) _) ^ q = _
    rw [← map_pow]; congr 1; exact Subtype.ext hr
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P (padicAlgClOpenUnitBall q)
    (AlgEquiv.ofBijective φ hφ)
  refine ⟨g.1, fun z hz => ?_⟩
  have := DFunLike.congr_fun hg (Ideal.Quotient.mk _ ⟨z, hz⟩)
  have h2 : Ideal.Quotient.mk (padicAlgClOpenUnitBall q) (g.1 • (⟨z, hz⟩ : padicAlgClUnitBall q)) = (Ideal.Quotient.mk (padicAlgClOpenUnitBall q) ⟨z, hz⟩) ^ q := this
  rw [← map_pow, Ideal.Quotient.eq, mem_padicAlgClOpenUnitBall_iff] at h2
  exact h2

theorem norm_frobenius_pow_sub_lt_one (σ : PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q) (h : ∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ q‖ < 1) (n : ℕ)
    (z : PadicAlgCl q) (hz : ‖z‖ ≤ 1) : ‖(σ ^ n) z - z ^ q ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ‖z ^ q ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have h2 := h _ h1
    rw [← norm_algEquiv_padicAlgCl q σ, map_sub] at ih
    have e : (σ ^ (n + 1)) z - z ^ q ^ (n + 1) = (σ ((σ ^ n) z) - σ (z ^ q ^ n)) + (σ (z ^ q ^ n) - (z ^ q ^ n) ^ q) := by
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ q, pow_mul]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih h2)

theorem exists_pow_fixes_finite_set (σ : PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q) (T : Set (PadicAlgCl q)) (hT : T.Finite) :
    ∃ n, 1 ≤ n ∧ ∀ z ∈ T, (σ ^ n) z = z := by
  have := hT.to_subtype
  let E := IntermediateField.adjoin ℚ_[q] T
  have : FiniteDimensional ℚ_[q] E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have ho : IsOpen (E.fixingSubgroup : Set (PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q)) := E.fixingSubgroup_isOpen
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have : E.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := E.fixingSubgroup)) σ
  exact ⟨n, hn, fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h z (IntermediateField.subset_adjoin _ _ hz)⟩
end FinitelyGeneratedFields
end ProPGrothendieck
