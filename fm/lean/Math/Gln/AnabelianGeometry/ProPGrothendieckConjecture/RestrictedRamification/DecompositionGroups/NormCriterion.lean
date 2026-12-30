import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.RootsOfUnityDescent

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {m : ℕ} {F N A : Type} [Field F] [NumberField F] [Field N] [Algebra F N] [CommGroup A] {w : Ideal (𝓞 N)} {a : 𝓞 N} {d d' : Ideal (𝓞 F) → A} {z z' : A}
theorem lp_lm (h : Lo m d w a z) (h' : Lo m d' w a z') : Lo m (d * d') w a (z * z') := by
  obtain ⟨r, h⟩ := h
  obtain ⟨r', h'⟩ := h'
  exact ⟨r + r', fun ν I t x y => (om_mul_fun d d' I).trans (congrArg₂ _ (h ν I t (lr_mono le_self_add x) fun u i j => lr_mono le_self_add (y u i j))
    (h' ν I t (lr_mono le_add_self x) fun u i j => lr_mono le_add_self (y u i j)))⟩
theorem local_value_inv (h : Lo m d w a z) : Lo m d⁻¹ w a z⁻¹ := h.imp fun _ h ν I t x y => (idealExtension_map invMonoidHom d I).trans (congrArg _ (h ν I t x y))
variable {K : Type} [Field K] [Algebra K N] (σ : N ≃ₐ[K] N) (τ : 𝓞 F ≃+* 𝓞 F) (h1 : ∀ x, σ • algebraMap _ (𝓞 N) x = algebraMap _ _ (τ x))
  (c : (N ≃ₐ[F] N) →* (N ≃ₐ[F] N)) (h2 : ∀ g (z : 𝓞 N), c g • σ • z = σ • g • z)
omit [NumberField F] in
include h2 in
theorem lp_ci (g) (q : Ideal (𝓞 N)) : c g • σ • q = σ • g • q := by
  ext z
  obtain ⟨z, rfl⟩ := MulAction.surjective σ z
  obtain ⟨z, rfl⟩ := MulAction.surjective g z
  simp only [Ideal.smul_mem_pointwise_smul_iff]
  rw [← h2]
  simp only [Ideal.smul_mem_pointwise_smul_iff]
include h1 h2
theorem frobenius_values_comp_map {ψ : (N ≃ₐ[F] N) →* A} (h : Fd m ψ d) : Fd m (ψ.comp c) fun q => d (q.map τ) := fun g q a b f => by
  have e : (σ • q).comap (algebraMap (𝓞 F) _) = (q.comap (algebraMap _ _)).map τ := by
    ext x
    obtain ⟨x, rfl⟩ := τ.surjective x
    rw [Ideal.mem_comap, ← h1, Ideal.smul_mem_pointwise_smul_iff, Ideal.apply_mem_of_equiv_iff, Ideal.mem_comap]
  beta_reduce
  rw [← e]
  refine h (c g) _ (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ σ)) (fun o => b (inv_smul_smul σ q ▸ (place_smul₅ σ⁻¹ ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ σ), o⟩).2)) fun z => ?_
  obtain ⟨z, rfl⟩ := MulAction.surjective σ z
  have n : Ideal.absNorm ((q.comap (algebraMap (𝓞 F) _)).map τ) = Ideal.absNorm (q.comap (algebraMap (𝓞 F) _)) := (Nat.card_congr (Ideal.quotientEquiv _ _ τ rfl).toEquiv).symm
  simp only [h2, e, n, ← smul_pow', ← smul_sub, Ideal.smul_mem_pointwise_smul_iff]
  exact f z
theorem local_value_map_of_smul (s : σ • w = w) (h : Lo m d w (σ • a) z) : Lo m (fun q => d (q.map τ)) w a z := by
  obtain ⟨r, h⟩ := h
  have nb : ∀ {I : Ideal (𝓞 F)}, I ≠ ⊥ → I.map τ ≠ ⊥ := fun o => mt (Ideal.map_eq_bot_iff_of_injective τ.injective).1 o
  refine ⟨r, fun ν I ⟨⟨t1, t2⟩, J, n, t3, t4⟩ x y => Eq.trans ?_ (h (τ ν) (I.map τ) ⟨⟨nb t1, ?_⟩, J.map τ, n, ?_, ?_⟩ ?_ fun u i j => ?_)⟩
  · rw [← idealExtension_eq_of_map_mul (fun I => om d (I.map τ)) (by rw [Ideal.map_top, idealExtension_top₂]) (fun I J a b => by rw [Ideal.map_mul, idealExtension_mul₂ _ (nb a) (nb b)]) t1]
    exact om_congr_of_isMaximal fun q a _ => (om_of_isMaximal d (Ideal.map_isMaximal_of_equiv τ)).symm
  · simpa [Ideal.map_sup, Ideal.map_span, Ideal.map_top] using congrArg (Ideal.map τ) t2
  · simpa [Ideal.map_mul, Ideal.map_span] using congrArg (Ideal.map τ) t3
  · simpa using Ideal.mem_map_of_mem τ t4
  · simpa only [s, h1] using lr_smul σ x
  · have := lr_smul σ (y (σ⁻¹ • u) (place_smul₅ _ i) fun ⟨g, (e : g • w = _)⟩ => j ⟨c g, show c g • w = u by rw [← s, lp_ci σ c h2, e, smul_inv_smul]⟩)
    rwa [smul_inv_smul, smul_one, h1] at this
end
section
variable (rm : ReciprocityAllExponents) (lj : LocalCompatibilityAllPowers) (lr : LR) {p m : ℕ} [Fact p.Prime] {F N : Type} [Field F] [NumberField F] [Field N] [Algebra F N] [IsAlgClosure F N]
  (p2 : p ≠ 2) (pm : p ∣ m) (m0 : m ≠ 0) (hz : ∃ ζ : F, IsPrimitiveRoot ζ p) {w : Ideal (𝓞 N)} (pw : IsPlaceOver₃ m w)
include rm lj lr p2 pm m0 hz pw
theorem lp_s0 {ψ} (c : ψ ∈ ContinuousCharactersModN p (N ≃ₐ[F] N)) {d} (f : Fd m ψ d) : ComponentsTrivialAt m d ∅ ∧ ∃ R : 𝓞 N → Multiplicative (ZMod p), ((∀ a ∈ NonzeroDecompositionFixedIntegers F w, R a = 1) ↔ stabilizer _ w ≤ ψ.ker) ∧
    ∀ a ∈ NonzeroDecompositionFixedIntegers F w, (∀ z, Lo m d w a z ↔ z = R a) ∧ ∀ b ∈ NonzeroDecompositionFixedIntegers F w, R (a * b) = R a * R b := by
  have r1 := rm p m F N p2 pm m0 hz 1
  have r2 := lj p m F N p2 pm m0 hz 1
  unfold ReciprocityModPrimePower at r1
  unfold Lc at r2
  rw [pow_one] at r1 r2
  obtain ⟨r, h⟩ := r1 ψ c d f
  have l : ComponentsTrivialAt m d ∅ := ⟨r, fun ν I t x => h ν I t fun v _ => x v id⟩
  obtain ⟨R, -, k⟩ := lr p m F N p2 pm m0 hz _ d l
  obtain ⟨k1, _, k2⟩ := k w pw
  refine ⟨l, R w, k1.symm.trans ⟨r2 ψ c d w f pw, fun o => ⟨r, fun ν I t x => h ν I t fun v i => x v fun j => i fun w' b j' g i' => ?_⟩⟩,
    fun a i => ⟨(k2 a i).1, fun b j => ((k2 a i).2.2 b j).1⟩⟩
  have := pw.1
  obtain ⟨s, rfl⟩ := gal_trans F N w w' (j'.trans j).symm
  simpa using o (show s⁻¹ * g * s ∈ stabilizer _ w by rw [mem_stabilizer_iff, mul_smul, mul_smul, i', inv_smul_smul])
theorem lp_c2 {ψ ψ'} (c : ψ ∈ ContinuousCharactersModN p (N ≃ₐ[F] N)) (c' : ψ' ∈ ContinuousCharactersModN p (N ≃ₐ[F] N)) {d d'} (f : Fd m ψ d) (f' : Fd m ψ' d') (e : ∀ g : N ≃ₐ[F] N, g • w = w → ψ g = ψ' g)
    {a} (i : a ∈ NonzeroDecompositionFixedIntegers F w) {z z'} (l : Lo m d w a z) (l' : Lo m d' w a z') : z = z' := by
  obtain ⟨-, R, r1, r2⟩ := lp_s0 rm lj lr p2 pm m0 hz pw ((continuousCharacterSubgroup p _).mul_mem c ((continuousCharacterSubgroup p _).inv_mem c')) (d := d * d'⁻¹)
    fun g q x y j => congrArg₂ (· * ·⁻¹) (f g q x y j) (f' g q x y j)
  exact mul_inv_eq_one.1 ((((r2 a i).1 _).1 (lp_lm l (local_value_inv l'))).trans (r1.2 (fun g o => mul_inv_eq_one.2 (e g o)) a i))
theorem norm_eq_one_iff_character_trivial (le : ExtensionAndNorm) {ψ} (c : ψ ∈ ContinuousCharactersModN p (N ≃ₐ[F] N)) {d} (f : Fd m ψ d) {U : Subgroup (N ≃ₐ[F] N)} (o : IsOpen (U : Set (N ≃ₐ[F] N))) {A : Subgroup (stabilizer (N ≃ₐ[F] N) w)}
    [A.FiniteIndex] [Fintype (_ ⧸ A)] (e : ∀ g, g ∈ A ↔ g.1 ∈ U) (R : 𝓞 N → Multiplicative (ZMod p)) (r : ∀ a ∈ NonzeroDecompositionFixedIntegers F w, Lo m d w a (R a)) :
    (∀ a : 𝓞 N, a ≠ 0 → (∀ x : A, x.1 • a = a) → R (∏ q : _ ⧸ A, q.out • a) = 1) ↔ ∀ x ∈ A, ψ x = 1 := by
  classical
  obtain ⟨E, hE, rfl⟩ := exists_finiteDimensional_fixingSubgroup_eq _ o
  have : NumberField E := NumberField.of_module_finite F E
  have : IsAlgClosure E N := ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩
  obtain ⟨-, R', r1, r2⟩ := lp_s0 rm lj lr p2 pm m0 (hz.elim fun _ z => ⟨_, z.map_of_injective (algebraMap F E).injective⟩) pw (ψ := ψ.comp (rs E)) (isOpen_comap_galoisRestrictScalars E _ c) (normFrobeniusCompatibility_of frobeniusExistence_holds F N E _ m ψ d f).1
  have u : ∀ P : (N ≃ₐ[F] N) → Prop, (∀ x : A, P x.1) ↔ ∀ g : N ≃ₐ[E] N, g • w = w → P (rs E g) := fun P => ⟨fun h g i => h ⟨⟨rs E g, i⟩, (e _).2 (range_galoisRestrictScalars E ▸ ⟨g, rfl⟩)⟩, fun h x => by
    obtain ⟨g, i⟩ : x.1.1 ∈ (rs E).range := range_galoisRestrictScalars E ▸ (e _).1 x.2
    exact i ▸ h g (show rs E g • w = w from i ▸ x.1.2)⟩
  have inj : Function.Injective fun q : _ ⧸ A => q.out.1 := Subtype.val_injective.comp Quotient.out_injective
  have v : ∀ a ∈ NonzeroDecompositionFixedIntegers E w, R (∏ q : _ ⧸ A, q.out • a) = R' a := fun a i => by
    refine ((r2 a i).1 _).1 (((le p m F N p2 pm m0 hz _ E w (Finset.univ.image fun q : _ ⧸ A => q.out.1) pw).2 d (lp_s0 rm lj lr p2 pm m0 hz pw c f).1).2
      (Finset.forall_mem_image.2 fun q _ => q.out.2) (fun g j => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨g, j⟩ : stabilizer _ w) : _ ⧸ A)), (e _).1 (QuotientGroup.eq.1 (Quotient.out_eq' _))⟩, ?_⟩) a i _ ?_)
    · rintro s ⟨s1, s2⟩
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 s1
      rw [← QuotientGroup.eq.2 ((e (q.out⁻¹ * ⟨g, j⟩)).2 s2), QuotientGroup.out_eq']
    rw [Finset.prod_image inj.injOn]
    refine r _ ⟨Finset.prod_ne_zero_iff.2 fun q _ => (smul_ne_zero_iff_ne _).2 i.1, fun g j => ?_⟩
    exact (smul_prod_out_smul_eq_transfer_mul (A := A) (Z := Multiplicative (ZMod p)) 1 (by simp) 1 (by simpa using (u (· • a = a)).2 i.2) ⟨g, j⟩).trans (one_mul _)
  refine Iff.trans ?_ ((u (ψ · = 1)).symm.trans Subtype.forall)
  exact Iff.trans ⟨fun h a i => v a i ▸ h a i.1 ((u (· • a = a)).2 i.2), fun h a i j => (v a ⟨i, (u (· • a = a)).1 j⟩).trans (h a ⟨i, (u (· • a = a)).1 j⟩)⟩ r1
end
end ProPGrothendieck.RestrictedRamification.B
