import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.ClassicalWeights
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec Filter Topology Function IsLocalRing
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu IsCont)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K) (𝒱 : Weight N)

theorem clear_den {O C X : Type} [CommRing O] [Field C] {ι : O →+* C} (inj : Injective ι) {P : (X → O) → Prop} {B : Set (X → C)} (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (c : O) f, P f → P (c • f)) (mem : ∀ b ∈ B, ∃ f, P f ∧ ι ∘ f = b) (f)
    (h : ι ∘ f ∈ Submodule.span C B) : ∃ c : O, c ≠ 0 ∧ P (c • f) := by
  have := inj.isDomain ι
  obtain ⟨π, one, mul⟩ : ∃ π : C →+ FractionRing O, π 1 = 1 ∧ ∀ a x, π (a * ι x) = π a * algebraMap O _ x := by
    let _ := (IsFractionRing.lift (K := FractionRing O) inj).toAlgebra
    obtain ⟨π, e⟩ := Module.Projective.exists_dual_eq_one (FractionRing O) (one_ne_zero (α := C))
    exact ⟨π.toAddMonoidHom, e, fun a x => by rw [mul_comm a, mul_comm _ (algebraMap O _ x), ← IsFractionRing.lift_algebraMap (K := FractionRing O) inj]; exact π.map_smul _ a⟩
  have key {b} (h : b ∈ Submodule.span C B) : ∀ a, ∃ c : O, c ≠ 0 ∧ ∃ g, P g ∧ ∀ k, algebraMap O _ (g k) = algebraMap O _ c * π (a * b k) := by
    induction h using Submodule.span_induction with intro a
    | mem b m =>
      obtain ⟨f, h, rfl⟩ := mem b m
      obtain ⟨⟨r, c⟩, e⟩ := IsLocalization.surj (nonZeroDivisors O) (π a)
      exact ⟨c, nonZeroDivisors.coe_ne_zero c, _, smul r f h, fun k => by simp [mul, ← e]; ring⟩
    | zero => exact ⟨1, one_ne_zero, 0, zero, by simp⟩
    | add _ _ _ _ h k =>
      obtain ⟨⟨c, n, g, h, e⟩, c', n', g', h', e'⟩ := And.intro (h a) (k a)
      exact ⟨_, mul_ne_zero n n', _, add _ _ (smul c' _ h) (smul c _ h'), fun k => by simp [e, e', mul_add]; ring⟩
    | smul c _ _ h => simpa only [mul_assoc, Pi.smul_apply, smul_eq_mul] using h (a * c)
  obtain ⟨c, n, g, h, e⟩ := key h 1
  obtain rfl : g = c • f := funext fun k => IsFractionRing.injective O (FractionRing O) (by rw [e, comp_apply, mul, one]; simp)
  exact ⟨c, n, h⟩

theorem sum_eq_zero {O Z M P : Type} [CommRing O] [IsDomain O] [CharZero O] [CommGroup Z] [AddCommGroup M] [Module O M] [AddCommGroup P] [Module O P]
    [Module.IsTorsionFree O P] (ρ : Representation O Z M) (H : Subgroup Z) [Fintype (Z ⧸ H)] [HasEnoughRootsOfUnity O (Monoid.exponent (Z ⧸ H))]
    (B : M →ₗ[O] M →ₗ[O] P) (hB : ∀ ϰ : Z →* Oˣ, (∀ z ∈ H, ϰ z = 1) → ∀ f g, (∀ z, (ϰ z : O) • ρ z f = f) → (∀ z, (ϰ z : O) • ρ z g = g) → B f g = 0)
    {f g} (hf : ∀ z ∈ H, ρ z f = f) (hg : ∀ z ∈ H, ρ z g = g) : ∑ q : Z ⧸ H, B (ρ q.out f) (ρ q.out⁻¹ g) = 0 := by
  classical
  have := Fintype.ofFinite (Z ⧸ H →* Oˣ)
  have out {f} (hf : ∀ z ∈ H, ρ z f = f) (z : Z) : ρ z f = ρ (z : Z ⧸ H).out f := by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H z
    simp [e, hf _ h.2]
  have eig {f} (hf : ∀ z ∈ H, ρ z f = f) (ϰ : Z ⧸ H →* Oˣ) (z : Z) : (ϰ z : O) • ρ z (∑ q, (ϰ q : O) • ρ q.out f) = ∑ q, (ϰ q : O) • ρ q.out f := by
    rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (.mulLeft (z : Z ⧸ H)) _ _ fun q => ?_
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, out hf]; simp [mul_smul]
  have orth (q : Z ⧸ H) : ∑ ϰ : Z ⧸ H →* Oˣ, (ϰ q : O) = if q = 1 then (Fintype.card (Z ⧸ H →* Oˣ) : O) else 0 := by
    split_ifs with h
    · simp [h]
    obtain ⟨ϰ, n⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ O h
    exact sum_hom_units_eq_zero ((Units.coeHom O).comp (.eval q)) fun e => n (Units.ext (DFunLike.congr_fun e ϰ))
  have z : ∑ ϰ : Z ⧸ H →* Oˣ, ∑ q, ∑ r, (ϰ (q * r) : O) • B (ρ q.out f) (ρ r.out g) = 0 := Fintype.sum_eq_zero _ fun ϰ => by
    rw [← hB (ϰ.comp (QuotientGroup.mk' H)) (fun z m => by simp [(QuotientGroup.eq_one_iff z).2 m]) _ _ (eig hf ϰ) (eig hg ϰ), B.map_sum₂]
    simp only [B.map_smul₂]; simp [Finset.smul_sum, mul_smul]
  refine (smul_eq_zero_iff_right (Nat.cast_ne_zero (R := O).2 (Fintype.card_ne_zero (α := Z ⧸ H →* Oˣ)))).1 ?_
  rw [← z, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, out hg]
  simp only [← Finset.sum_smul, orth, mul_eq_one_iff_inv_eq]; simp

theorem algebraMap_OK_eq (a : NormalClosureIntegers K) : algebraMap _ ℂ_[p] a = algebraMap (PadicAlgCl p) _ a.1 := rfl

theorem alg_Z2 [HasQuad K] (z) : algebraMap _ ℂ_[p] (algebraMap (Z2 p) (NormalClosureIntegers K) z) = inc z := by
  rw [algebraMap_OK_eq, show (algebraMap (Z2 p) (NormalClosureIntegers K) z).1 = z.1 from rfl]; rfl

variable (K) in
theorem exists_ring [HasQuad K] (n : ℕ) [NeZero n] : ∃ (O : Type) (_ : CommRing O) (_ : IsLocalRing O) (_ : IsNoetherianRing O)
    (_ : IsAdicComplete (maximalIdeal O) O) (_ : PComplete p O) (_ : Algebra (Z2 p) O) (ι : O →+* ℂ_[p]) (j : NormalClosureIntegers K →+* O), IsLocalHom j ∧ IsPoint ι ∧
    Injective ι ∧ (∀ z, ι (algebraMap _ O z) = inc z) ∧ ι.comp j = algebraMap _ _ ∧ HasEnoughRootsOfUnity O n := by
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  obtain ⟨L, _, le, m⟩ : ∃ L : PField p, FiniteDimensional ℚ_[p] L ∧ K ≤ L ∧ ζ ∈ L :=
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ)
    ⟨K ⊔ .adjoin ℚ_[p] {ζ}, inferInstance, le_sup_left, le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self _ ζ)⟩
  have le : NormalClosureIntegers K ≤ NormalClosureIntegers L := fun x h => WeightCharacter.mem_OK_iff.2 ((WeightCharacter.mem_OK_iff.1 h).imp_left (IntermediateField.normalClosure_mono K L le ·))
  obtain ⟨j, e⟩ : ∃ j : NormalClosureIntegers K →+* NormalClosureIntegers L, ∀ a, (j a).1 = a.1 := ⟨Subring.inclusion le, Subring.coe_inclusion le⟩
  have hj (a) : algebraMap (NormalClosureIntegers L) ℂ_[p] (j a) = algebraMap (NormalClosureIntegers K) _ a := (algebraMap_OK_eq _).trans ((congrArg _ (e a)).trans (algebraMap_OK_eq a).symm)
  obtain ⟨_, hz⟩ : ∃ _ : Algebra (Z2 p) (NormalClosureIntegers L), algebraMap (Z2 p) (NormalClosureIntegers L) = j.comp (algebraMap (Z2 p) _) := ⟨_, RingHom.algebraMap_toAlgebra _⟩
  exact ⟨NormalClosureIntegers L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ‹_›, algebraMap _ _, j,
    ⟨fun a h => WeightCharacter.isUnit_iff.2 (e a ▸ WeightCharacter.isUnit_iff.1 h)⟩, isPoint_of_norm (fun z => (WeightCharacter.norm_alg z).trans_le (WeightCharacter.mem_OK_iff.1 z.2).2)
      fun z h => (WeightCharacter.norm_alg z).trans_lt (not_le.1 (WeightCharacter.isUnit_iff.not.1 h)), (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective,
    fun _ => by rw [hz, RingHom.comp_apply, hj, alg_Z2], RingHom.ext fun a => by rw [RingHom.comp_apply, hj],
    ⟨⟨ζ, WeightCharacter.mem_OK_iff.2 ⟨L.le_normalClosure m, (r.isOfFinOrder (NeZero.ne n)).norm_eq_one.le⟩⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 r⟩, inferInstance⟩

theorem monom_mem {x} (h : x ∈ OverconvergentVectorExistence.compactSubgroupGL K N) (m D) : monom m D x ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range := by
  have E (σ) {z : K} (h : ‖z‖ ≤ 1) : embIn ℂ_[p] σ z ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range := ⟨⟨_, WeightCharacter.emb_mem σ h⟩, rfl⟩
  simp only [monom, algHom_apply, ← map_zpow₀]
  exact Subring.mul_mem _ (prod_mem fun σ _ => E σ (by rw [norm_zpow, h.2, one_zpow]))
    (prod_mem fun σ _ => prod_mem fun i _ => prod_mem fun j _ => pow_mem (E σ (((OverconvergentVectorExistence.compactSubgroupGL K N).inv_mem h).1 i j)) _)

theorem continuous_monom (m D) : Continuous (monom (K := K) (N := N) m D) :=
  (Units.continuous_val.comp ((algHom D).continuous.comp Matrix.GeneralLinearGroup.continuous_det)).mul <| continuous_finsetProd _ fun σ _ =>
    continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      ((cEmb σ).toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_coe_inv.matrix_elem i j)).pow _

end ArtinAllFields.EF.An.ClassicalWeights
