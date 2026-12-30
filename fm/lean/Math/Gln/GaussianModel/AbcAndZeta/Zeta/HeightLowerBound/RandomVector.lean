import Gln.ForMathlib.NumberField.House.SmallResidue
import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.Main
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField ModP Module Filter DigitProfile
  LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ ι : Type} [Fintype κ]

theorem exists_forall_uniformMod (ω : Basis κ ℤ (𝓞 L)) (ι : Type) [Fintype ι] {S : Finset ℕ}
    (pos : 0 ∉ S) : ∃ U : SampleSpace → ι → 𝓞 L, IsLocal U ∧
      (∀ i o, house (U o i : L) ≤ (∑ k, house (ω k : L)) * ∑ m ∈ S, (m : ℝ)) ∧
      ∀ m ∈ S, UniformMod (ω.power ι) m U := by
  have (m : S) : NeZero m.1 := ⟨ne_of_mem_of_not_mem m.2 pos⟩
  obtain ⟨E, hE, -⟩ := (IsLocal.const ()).exists_uniform_independent (∀ m : S, ι × κ → ZMod m)
  let ρ {m} := boxRep (q := m) (ω.power ι)
  refine ⟨fun o => ∑ m, ρ (E o m), hE.isLocal.comp fun x => ∑ m, ρ (x m), fun i o => ?_,
    fun m hm => ?_⟩
  · have short (m) : house (ρ (E o m) i : L) ≤ (∑ k, house (ω k : L)) * m :=
      house_le_of_abs_repr_le fun k => abs_repr_boxRep_le (ω.power ι) (E o m) (i, k)
    rw [← S.sum_coe_sort, Finset.mul_sum]
    grw [← short, ← house_sum_le_sum_house]
    simp
  · lift m to S using hm
    have given := uniformMod_boxRep (ω.power ι) (hE.apply m) (hE.splitAt m).independent
    simp only [Fintype.sum_eq_add_sum_subtype_ne _ m]
    exact (given.add (T := fun o => ∑ j : {j // j ≠ m}, ρ (E o j))
      fun _ _ eq => Finset.sum_congr rfl fun j _ => congrArg ρ (congrFun eq j)).unconditional

variable [IsGalois ℚ L] [DecidableEq Gal(L/ℚ)] [Fintype ι] [DecidableEq ι] {v : PadicPoint (𝓞 L)}
  {e : Gal(L/ℚ) → ℕ}

theorem exists_digitPoint_coneAdd_info_eq {ω : Basis Gal(L/ℚ) ℤ (𝓞 L)} {Q : ℝ}
    (house_le : (2 * ∑ k, house (ω k : L) + 1) ^ 2 ≤ Q) {b q : ℕ} (hq : q ≠ 0)
    (sq_le : b * b ≤ q) {N : ℝ≥0} (sum_le : ∑ τ, e τ ≤ (N : ℝ) * Fintype.card Gal(L/ℚ))
    {g : ι × Gal(L/ℚ) → ℝ → ℕ} (stack : ∀ k, IsIndicatorSum v.p (e k.2) (g k)) :
    letI a k := ofCount _ (stack k).measurable
    ∃ V : SampleSpace → ι → 𝓞 L,
      (∀ i o, house (V o i : L) ≤ Q * (q * Real.exp (N * Real.log v.p))) ∧
      (∀ m ∈ insert q (Finset.Ioc 0 b), UniformMod (ω.power ι) m V) ∧
      HasFullNorm X a ((SplittingHoms.galois.pi ι).hom ∘ V) ∧
        ∃ (α β : Type) (E : SampleSpace → α) (Z : SampleSpace → β), Uniform (pair E Z) ∧
        V.FactorsThrough (pair E Z) ∧ (coordMod (ω.power ι) q ∘ V).FactorsThrough Z ∧
          (SplittingHoms.galois.pi ι).digitPoint X a V ∔ info X Z = info X (pair E Z) := by
  obtain ⟨U, ⟨I, hI⟩, U_le, uniform⟩ :=
    exists_forall_uniformMod ω ι (S := insert q (.Ioc 0 b)) (by simp [hq.symm])
  have sides := calc ∑ m ∈ insert q (Finset.Ioc 0 b), m
    _ ≤ q + ∑ m ∈ Finset.Ioc 0 b, m := by by_cases q ∈ Finset.Ioc 0 b <;> simp [*]
    _ ≤ q + b * b := by simpa using (Finset.Ioc 0 b).sum_le_card_nsmul id b (by grind)
    _ ≤ q + q := by grw [sq_le]
  have reads : U.FactorsThrough (pattern I) := Discrete.dependsOn_iff_factorsThrough.1 hI
  choose lift residue lift_le using exists_toZModPow_smul_eq ω v sum_le
  obtain ⟨E, hE : Uniform E, off : Independent E (pattern I)⟩ :=
    (isLocal_pattern I).exists_uniform_independent (∀ k : ι × Gal(L/ℚ), ZMod (v.p ^ e k.2))
  let W (o i) := lift fun τ => E o (i, τ)
  have factors : W.FactorsThrough E := fun _ _ eq => by simp only [W, eq]
  have residues : Uniform fun o (k : ι × Gal(L/ℚ)) => v.toZModPow (e k.2) (k.2 • W o k.1) := by
    simpa only [W, residue]
  have fresh : Independent W (pattern I) := off.mono factors .rfl
  set t := Real.exp (N * Real.log v.p)
  set s := ∑ k, house (ω k : L)
  have one_le : 1 ≤ t := Real.one_le_exp (by positivity)
  have nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ => house_nonneg _
  have W_le (i o) : house (W o i : L) ≤ (2 * s) ^ 2 * t := lift_le _
  have size (i o) : house ((U + q • W) o i : L) ≤ Q * (q * t) :=
    calc _ ≤ house (U o i : L) + q * house (W o i : L) := by
          grw [show (q : ℝ) = house (q : L) by simp [house], ← house_mul_le, ← house_add_le]
          simp
      _ ≤ s * (q + q) + q * ((2 * s) ^ 2 * t) := by
          grw [U_le, W_le, ← Nat.cast_sum, sides, Nat.cast_add]
      _ ≤ (2 * s + (2 * s) ^ 2) * (q * t) := by linear_combination 2 * s * q * one_le
      _ ≤ Q * (q * t) := by
          gcongr
          linarith
  have given (m hm) : UniformMod (ω.power ι) m (U + q • W) W :=
    ((uniform m hm).of_independent (fresh.mono .rfl reads).symm).add (.comp_left .rfl (q • ·))
  refine ⟨U + q • W, size, fun m hm => (given m hm).unconditional, ?_⟩
  set a := fun k => ofCount _ (stack k).measurable
  let ζ := (SplittingHoms.galois.pi ι).digitPoint X a
  have indicator : IsIndicator a := fun _ _ _ => by grind [ofCount_apply]
  have hW : HasFullNorm X a ((SplittingHoms.galois.pi ι).hom ∘ W) :=
    (hasFullNorm_ofCount_and_reduce_eq X v stack
      (fresh.left.comp (SplittingHoms.galois.pi ι).hom) residues).1
  have entropy_eq : entropy E = profileMass a :=
    (entropy_eq_profileInner v.prime.out stack hE).trans indicator.profileInner_self
  have full : ζ W = info X E :=
    hW.digitPoint_eq_info_of_entropy_eq_profileMass indicator hE (factors.comp_left _) entropy_eq
  have absorbs : ζ (U + q • W) ∔ info X (pattern I) = ζ W ∔ info X (pattern I) := by
    simpa only [one_smul] using
      SplittingHoms.digitPoint_add_smul_coneAdd_info hW fresh reads hq indicator.le_one
  have long : ‖ζ (U + q • W)‖ = ‖ζ W‖ := by rw [← dist_coneAdd_self, absorbs, dist_coneAdd_self]
  have isLocal : IsLocal (U + q • W) := .add ⟨I, hI⟩ (fresh.left.comp (q • ·))
  have hV : HasFullNorm X a ((SplittingHoms.galois.pi ι).hom ∘ (U + q • W)) :=
    (hasFullNorm_and_reduce_eq hW.isCompactlySupported (isLocal.comp _)
      (congr($long ^ 2).trans hW.norm_sq_eq).ge).1
  have known : (U + q • W).FactorsThrough (pair E (pattern I)) := fun _ _ eq => by
    simp [reads (congrArg Prod.snd eq), factors (congrArg Prod.fst eq)]
  have class_known : (coordMod (ω.power ι) q ∘ (U + q • W)).FactorsThrough (pattern I) :=
    fun _ _ eq => by simp only [comp, Pi.add_apply, Pi.smul_apply, coordMod_add_smul, reads eq]
  exact ⟨hV, _, _, E, pattern I, uniform_pair_iff.2 ⟨hE, uniform_pattern I, off⟩,
    known, class_known,
    by rw [absorbs, full, info_pair off]⟩

end FiltrationCone
