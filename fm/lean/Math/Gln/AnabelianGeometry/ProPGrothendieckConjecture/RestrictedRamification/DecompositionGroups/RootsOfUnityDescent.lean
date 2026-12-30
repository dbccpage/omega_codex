import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.PrimesAbove
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.UnitsNearOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.OrdersModP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowers

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem smul_prod_out_smul_eq_transfer_mul {G R Z : Type} [Group G] [CommRing R] [MulSemiringAction G R] [CommGroup Z] {A : Subgroup G} [A.FiniteIndex] [Fintype (G ⧸ A)] (e : Z →* R)
    (he : ∀ (g : G) t, g • e t = e t) (φ : A →* Z) {b : R} (h : ∀ x : A, x.1 • b = e (φ x) * b) (g : G) :
    g • ∏ q : G ⧸ A, q.out • b = e (φ.transfer g) * ∏ q : G ⧸ A, q.out • b := by
  rw [cl_t0 φ _ Quotient.out_eq', map_prod, ← Finset.prod_mul_distrib, Finset.smul_prod', ← Equiv.prod_comp (toPerm g⁻¹)]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← he q.out, ← smul_mul', ← h, ← mul_smul, ← mul_smul, mul_inv_cancel_left]; rfl
section
variable {p : ℕ} [hp : Fact p.Prime] (F : Type) {N : Type} [Field F] [Field N] [Algebra F N] (e : Multiplicative (ZMod p) →* 𝓞 N)
def lpE : Prop := Function.Injective e ∧ (∀ z : N, z ^ p = 1 → ∃ t, (e t : N) = z) ∧ ∀ (g : N ≃ₐ[F] N) t, g • e t = e t
variable {F e}
theorem lp_e {ζ : F} (z : IsPrimitiveRoot ζ p) : ∃ e : Multiplicative (ZMod p) →* 𝓞 N, lpE F e ∧ ∀ t, (e t : N) = algebraMap F N ζ ^ t.toAdd.val := by
  have z' := z.map_of_injective (algebraMap F N).injective
  refine ⟨(AddChar.zmodChar p z'.toInteger_isPrimitiveRoot.pow_eq_one).toMonoidHom, ⟨fun a b h => ZMod.val_injective p (z'.toInteger_isPrimitiveRoot.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h),
    fun y h => ?_, fun g t => RingOfIntegers.ext ((map_pow g _ _).trans (congrArg (· ^ _) (g.commutes ζ)))⟩, fun _ => rfl⟩
  obtain ⟨j, j1, rfl⟩ := z'.eq_pow_of_pow_eq_one h
  exact ⟨ofAdd j, show algebraMap F N ζ ^ (j : ZMod p).val = _ by rw [ZMod.val_cast_of_lt j1]⟩
variable [NumberField F] [IsAlgClosure F N] (he : lpE F e)
include he
omit [NumberField F] in
theorem lp_k1 {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (i : A →* (N ≃ₐ[F] N)) (c : Continuous i) {a : 𝓞 N} (a0 : a ≠ 0) (h : ∀ x, i x • a = a) :
    ∃ b, b ^ p = a ∧ ∃ φ ∈ ContinuousCharactersModN p A, ∀ x, i x • b = e (φ x) * b := by
  have := IsAlgClosure.isAlgClosed F (K := N)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a : N) hp.out.pos
  obtain ⟨b, rfl⟩ : ∃ b : 𝓞 N, b ^ p = a := ⟨⟨y, .of_pow hp.out.pos (hy ▸ a.isIntegral_coe)⟩, RingOfIntegers.ext hy⟩
  have b0 : b ≠ 0 := ne_zero_pow hp.out.ne_zero a0
  have b1 : (b : N) ≠ 0 := by simpa using b0
  have : ∀ x, ∃ t, i x • b = e t * b := fun x => by
    obtain ⟨t, o⟩ := he.2.1 (i x b / b) (by
      rw [div_pow, ← map_pow, show i x (b ^ p) = b ^ p from congrArg (fun z : 𝓞 N => (z : N)) (h x), div_self (pow_ne_zero _ b1)])
    exact ⟨t, RingOfIntegers.ext ((div_eq_iff b1).1 o.symm)⟩
  choose j k using this
  refine ⟨b, rfl, .mk' j fun g g' => he.1 (mul_right_cancel₀ b0 ?_), Subgroup.isOpen_mono (H₁ := (stabilizer _ (b : N)).comap i)
    (fun g o => he.1 (mul_right_cancel₀ b0 ?_)) ((stabilizer_isOpen_of_isIntegral (K := F) (b : N)).preimage c), k⟩
  · rw [← k, map_mul, mul_smul, k g', smul_mul', he.2.2, k g, map_mul]; ring
  · rw [map_one, one_mul]; exact (k g).symm.trans (RingOfIntegers.ext o)
theorem exists_ne_zero_eigenvector_of_character {ψ} (c : ψ ∈ ContinuousCharactersModN p (N ≃ₐ[F] N)) : ∃ b : 𝓞 N, b ≠ 0 ∧ ∀ g, g • b = e (ψ g) * b := by
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap F N).injective
  have ef : ∀ (g : N ≃ₐ[F] N) t, g (e t) = e t := fun g t => congrArg (fun z : 𝓞 N => (z : N)) (he.2.2 g t)
  obtain ⟨b, b0, h⟩ := kummer_intermediate_field F N ⊥ (fun g => ((algebraMap (𝓞 N) N).toMonoidHom.comp e).toHomUnits (ψ g)) (IsLocallyConstant.comp (f := ψ) ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    Filter.mem_of_superset ((IsOpen.preimage (continuous_const_mul g⁻¹) c).mem_nhds (by simp)) fun x i => (inv_mul_eq_one.1 (by simpa using i)).symm) _) fun g _ h _ => by simp [ef]
  have al : IsAlgebraic ℤ b := (IsFractionRing.isAlgebraic_iff ℤ ℚ N).2 ((Algebra.IsAlgebraic.trans ℚ F N).1 b)
  obtain ⟨d, d0, hd⟩ := al.exists_integral_multiple
  refine ⟨⟨_, hd⟩, fun o => smul_ne_zero d0 b0 (congrArg (fun z : 𝓞 N => (z : N)) o), fun g => RingOfIntegers.ext ?_⟩
  change g (d • b) = e (ψ g) * (d • b)
  rw [map_zsmul, h g (by simp), mul_smul_comm]; rfl
theorem lp_k2 {A : Type} [Group A] [TopologicalSpace A] (i : A →* (N ≃ₐ[F] N)) (c : Topology.IsEmbedding i) {φ} (h : φ ∈ ContinuousCharactersModN p A) : ∃ b : 𝓞 N, b ≠ 0 ∧ ∀ x, i x • b = e (φ x) * b := by
  have := isProfiniteGroup_galoisGroup F N
  obtain ⟨U, ψ, o1, o2⟩ := exists_character_extension_openSubgroup i c h
  obtain ⟨E, hE, eE⟩ := exists_finiteDimensional_fixingSubgroup_eq _ U.isOpen
  have : NumberField E := NumberField.of_module_finite F E
  have : IsAlgClosure E N := ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩
  have mem : ∀ x, rs E x ∈ U.toSubgroup := fun x => eE ▸ range_galoisRestrictScalars E ▸ ⟨x, rfl⟩
  obtain ⟨b, b0, k⟩ := exists_ne_zero_eigenvector_of_character (F := E) ⟨he.1, he.2.1, fun g => he.2.2 (rs E g)⟩ (ψ := ψ.comp ((rs E).codRestrict U.toSubgroup mem))
    (Subgroup.isOpen_mono (H₁ := (ψ.ker.map U.toSubgroup.subtype).comap (rs E)) (fun y ⟨u, u1, u2⟩ => (congrArg ψ (Subtype.ext u2.symm)).trans u1) (isOpen_comap_galoisRestrictScalars E (ψ.ker.map U.toSubgroup.subtype) (U.isOpen.isOpenMap_subtype_val _ o1)))
  refine ⟨b, b0, fun x => ?_⟩
  obtain ⟨m, q⟩ := o2 x
  obtain ⟨g, r⟩ : i x ∈ (rs E).range := by rw [range_galoisRestrictScalars, eE]; exact m
  rw [← q]
  exact ((congrArg (· • b) r.symm).trans (k g)).trans (congrArg (fun y => e (ψ y) * b) (Subtype.ext r))
theorem lp_ram {ψ} (c : ψ ∈ ContinuousCharactersModN p (N ≃ₐ[F] N)) : ∃ n : ℕ, n ≠ 0 ∧ ∀ m, n ∣ m → ∃ d, Fd m ψ d := by
  obtain ⟨b, b0, k⟩ := exists_ne_zero_eigenvector_of_character he c
  obtain ⟨n, n0, dv⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) b).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero b0)
  refine ⟨p * n.natAbs, mul_ne_zero hp.out.ne_zero (by simpa using n0), fun m l => ((frobeniusExistence_holds F N).2 _ m ψ).2 fun q a o g i => he.1 ?_⟩
  replace l : ((p * n.natAbs : ℕ) : 𝓞 N) ∉ q := fun x => o (q.mem_of_dvd (Nat.cast_dvd_cast l) x)
  rw [Nat.cast_mul] at l
  refine rootOfUnity_eq_of_sub_mem_prime a.isPrime hp.out.ne_zero (fun x => l (q.mul_mem_right _ x)) (by rw [← map_pow, multiplicative_zmod_pow_self, map_one]) (by simp) ((a.isPrime.mem_or_mem (y := b) ?_).resolve_right fun x => l (q.mul_mem_left _ (q.mem_of_dvd ?_ x)))
  · rw [sub_mul, ← k, map_one, one_mul]; exact i b
  · exact dv.trans (by rw [Nat.cast_natAbs]; exact Int.cast_dvd_cast _ _ (self_dvd_abs n))
end
section
variable {p : ℕ} {D H : Type} [Group D] [TopologicalSpace D] [Group H] [TopologicalSpace H] [IsTopologicalGroup D] [IsTopologicalGroup H]
omit [IsTopologicalGroup D] [IsTopologicalGroup H] in
theorem lp_desc [CompactSpace D] [T2Space H] (π : D →* H) (c : Continuous π) (s : Function.Surjective π) {φ} (h : φ ∈ ContinuousCharactersModN p D) (k : π.ker ≤ φ.ker) : ∃ ψ ∈ ContinuousCharactersModN p H, ψ.comp π = φ := by
  have e := π.liftOfRightInverse_comp _ (Function.rightInverse_surjInv s) ⟨φ, k⟩
  refine ⟨_, ?_, e⟩
  rw [ContinuousCharactersModN, Set.mem_ofPred_eq, ← (c.isClosedMap.isQuotientMap c s).isOpen_preimage]
  convert (show IsOpen (φ.ker : Set D) from h) using 1
  ext x
  exact (DFunLike.congr_fun e x).congr_left
variable [Fact p.Prime]
def lpQ (B : (H →* Multiplicative (ZMod p)) → (H →* Multiplicative (ZMod p)) → ZMod p) : Prop := ∀ α ∈ ContinuousCharactersModN p H, (α ≠ 1 → ∃ β ∈ ContinuousCharactersModN p H, B α β ≠ 0) ∧ ∀ β ∈ ContinuousCharactersModN p H, (B α β = 0 ↔ IsTransferFromKernel α β) ∧
  ∀ α' ∈ ContinuousCharactersModN p H, B (α * α') β = B α β + B α' β ∧ B β (α * α') = B β α + B β α'
theorem lp_down [CompactSpace D] [T2Space H] (π : D →* H) (c : Continuous π) (s : Function.Surjective π) (k : ∀ A : Subgroup D, π.ker ≤ A → ∀ φ ∈ ContinuousCharactersModN p A, ∀ x : A, π x = 1 → φ x = 1)
    {B} (h : lpQ (p := p) (H := D) B) : lpQ fun α β => B (α.comp π) (β.comp π) := by
  have u : ∀ {α}, α ∈ ContinuousCharactersModN p H → α.comp π ∈ ContinuousCharactersModN p D := fun o => IsOpen.preimage c o
  intro α a
  refine ⟨fun n => ?_, fun β b => ⟨((h _ (u a)).2 _ (u b)).1.trans ?_, fun α' a' => ((h _ (u a)).2 _ (u b)).2 _ (u a')⟩⟩
  · obtain ⟨β, b, o⟩ := (h _ (u a)).1 fun e => n ((MonoidHom.cancel_right s).1 e)
    obtain ⟨β, b', rfl⟩ := lp_desc π c s b fun x o => k ⊤ le_top (β.comp (Subgroup.subtype _)) (IsOpen.preimage continuous_subtype_val b) ⟨x, trivial⟩ o
    exact ⟨β, b', o⟩
  let π' : (α.comp π).ker →* α.ker := π.subgroupComap α.ker
  have c' : Continuous π' := (c.comp continuous_subtype_val).subtype_mk _
  have t : ∀ φ : α.ker →* Multiplicative (ZMod p), (φ.comp π').transfer = φ.transfer.comp π := fun φ => cl_t1 _ φ π s (fun _ => Iff.rfl) fun _ => rfl
  refine ⟨fun ⟨φ, f, e⟩ => ?_, fun ⟨φ, f, e⟩ => ⟨φ.comp π', IsOpen.preimage c' f, e ▸ t φ⟩⟩
  have : CompactSpace (α.comp π).ker := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (u a)).isCompact
  obtain ⟨φ, f', rfl⟩ := lp_desc π' c' (π.subgroupComap_surjective_of_surjective _ s) f fun x o =>
    k _ (fun y (i : π y = 1) => (congrArg α i).trans α.map_one) φ f x (congrArg Subtype.val o)
  exact ⟨φ, f', (MonoidHom.cancel_right s).1 ((t φ).symm.trans e)⟩
end
end ProPGrothendieck.RestrictedRamification.B
