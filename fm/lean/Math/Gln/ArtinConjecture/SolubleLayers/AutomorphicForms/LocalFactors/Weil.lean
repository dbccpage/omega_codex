import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinSoluble.X.D10.Weil
open C.Zeta (emb grp emb_eq_iff emb_onto)

section
variable {K : Type} [Field K] [NumberField K] {k : (K →+* ℂ) → ℤ} {n : ℕ}

theorem prod_norm {c : ℤ} (h : ∀ τ, k τ + k (ComplexEmbedding.conjugate τ) = c) (u : (𝓞 K)ˣ) : ∏ τ : K →+* ℂ, ‖τ u‖ ^ k τ = 1 := by
  have one : ∏ τ : K →+* ℂ, ‖τ u‖ = 1 := by
    have := congrArg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ (u : K))
    simp only [eq_ratCast, Complex.norm_ratCast, ← Rat.cast_abs, Units.norm, Rat.cast_one, norm_prod] at this
    exact (Fintype.prod_bijective RingHom.toRatAlgHom ⟨fun _ _ e => congrArg AlgHom.toRingHom e, fun f => ⟨f, rfl⟩⟩ _ _ fun _ => rfl).trans this.symm
  have e : ∏ τ : K →+* ℂ, ‖τ u‖ ^ k (ComplexEmbedding.conjugate τ) = ∏ τ : K →+* ℂ, ‖τ u‖ ^ k τ :=
    Fintype.prod_bijective _ (ComplexEmbedding.involutive_conjugate K).bijective _ _ fun τ => by simp
  rw [← pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero, sq]
  nth_rw 2 [← e]
  rw [← Finset.prod_mul_distrib, ← one_zpow c, ← one, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun τ _ => by rw [← zpow_add₀ (by simp), h]

variable (K n) in
def cong : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ where
  carrier := {x | x ∈ QuaternionJacquetLanglands.HeckeCharacterExtension₃.UnitIdeles₂ K ∧ ∀ v, Valued.v (AutomorphicRepresentationsGL.ev v x.1 - 1) ≤ v.valuation K n}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {x y} a b := ⟨mul_mem a.1 b.1, fun v => by
    have : Valued.v (AutomorphicRepresentationsGL.ev v x.1) = 1 := QuaternionJacquetLanglands.HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 a.1 v
    rw [Units.val_mul, map_mul, ← sub_add_sub_cancel _ (AutomorphicRepresentationsGL.ev v x.1), ← mul_sub_one]
    exact Valuation.map_add_le _ (by rw [map_mul, this, one_mul]; exact b.2 v) (a.2 v)⟩
  inv_mem' {x} a := ⟨inv_mem a.1, fun v => by
    have : Valued.v (AutomorphicRepresentationsGL.ev v x.1) = 1 := QuaternionJacquetLanglands.HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 a.1 v
    rw [← one_mul (Valued.v _), ← this, ← map_mul, mul_sub_one, ← map_mul, x.mul_inv, map_one, Valuation.map_sub_swap]; exact a.2 v⟩

theorem isOpen_cong (h : n ≠ 0) : IsOpen (cong K n : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) := by
  have o : IsOpen {x : AutomorphicRepresentationsGL.FiniteAdeles₄ K | ∀ v, Valued.v (AutomorphicRepresentationsGL.ev v x) ≤ 1} := RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _
  have c : Continuous fun x : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ => (x.1 - 1) * algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (n : K)⁻¹ :=
    (Units.continuous_val.fun_sub continuous_const).fun_mul continuous_const
  convert (QuaternionJacquetLanglands.HeckeCharacterExtension₃.isOpen_unitIdeles (K := K)).inter (o.preimage c) using 1
  refine Set.ext fun x => and_congr_right' (forall_congr' fun v => ?_)
  have (a : K) : Valued.v (AutomorphicRepresentationsGL.ev v (algebraMap K _ a)) = v.valuation K a := WeilDeligneTheory.F.val_alg v a
  simp only [map_mul, this, map_sub, map_one, map_inv₀]
  rw [mul_inv_le_iff₀ (by simpa [zero_lt_iff]), one_mul]

theorem exists_hecke (n0 : n ≠ 0) (h : ∀ u : (𝓞 K)ˣ, (n : 𝓞 K) ∣ u.1 - 1 → ∏ τ : K →+* ℂ, τ u ^ k τ = 1) :
    ∃ η : AutomorphicRepresentationsGL.Hecke K, LocalCoefficients.Alg η (-k) ∧ ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∉ v.asIdeal → η.Unr v := by
  have val (v) (a : K) : Valued.v (AutomorphicRepresentationsGL.ev v (algebraMap K _ a)) = v.valuation K a := WeilDeligneTheory.F.val_alg v a
  have int (a : Kˣ) (m : QuaternionJacquetLanglands.HeckeCharacterExtension₃.io K a ∈ cong K n) : ∃ y : 𝓞 K, (y : K) = a :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun v => ((val v a).symm.trans (QuaternionJacquetLanglands.HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 m.1 v)).le
  obtain ⟨l, hl⟩ : ∃ l : TotallyRealModularity.PrescribedInfinityComponent.ArchimedeanUnits K →* ℂˣ, ∀ x : AutomorphicRepresentationsGL.IdeleGroup₃ K, l x.1 = ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ x ^ k τ :=
    ⟨∏ τ, (WeilDeligneTheory.R.archimedeanComponentAt τ).comp (.inl _ _) ^ k τ, fun x => MonoidHom.finsetProd_apply ..⟩
  obtain ⟨η, inf, fin⟩ := TotallyRealModularity.PrescribedInfinityComponent.exists_hecke_extension_prescribed_infinity l ((continuous_finsetProd _ fun τ _ => ((WeilDeligneTheory.R.iAt_cont τ).comp (Continuous.prodMk_left 1)).zpow (k τ)).congr
      fun x => (hl (x, 1)).symm) (cong K n).subtype 1 _ (isOpen_cong n0) fun a x b hb e => by
    have m : QuaternionJacquetLanglands.HeckeCharacterExtension₃.io K a ∈ cong K n := eq_inv_of_mul_eq_one_left ((mul_assoc _ _ _).symm.trans e) ▸ inv_mem (mul_mem x.2 hb)
    obtain ⟨y, hy⟩ := int a m
    obtain ⟨z, hz⟩ := int a⁻¹ (by rw [map_inv]; exact inv_mem m)
    obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, (t : K) = (a - 1) / n := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun v => by
      rw [map_div₀, ← val v (_ - _), map_sub, map_sub, map_one, map_one]; exact div_le_one_of_le₀ (m.2 v) zero_le
    have := h (.mkOfMulEqOne y z (RingOfIntegers.ext (by simp [hy, hz]))) ⟨t, RingOfIntegers.ext (by simp [hy, ht, mul_div_cancel₀, n0])⟩
    have pr (τ) : (WeilDeligneTheory.R.archimedeanComponentAt τ (AutomorphicRepresentationsGL.principalIdele₂ K a) : ℂ) = τ a := WeilDeligneTheory.R.archimedeanComponentAt_principal τ a
    rw [hl]; ext; simpa [hy, pr] using this.symm
  refine ⟨η, fun x e _ => ?_, fun v hv u hu => (η.loc_apply v u).trans (fin ⟨(AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u).2, ?_⟩)⟩
  · simp only [Pi.neg_apply, neg_neg, ← hl, ← inf, ← e]
  have one : Valued.v u.1 = 1 := le_antisymm (Valued.toNormedField.norm_le_one_iff.1 hu.le) (Valued.toNormedField.one_le_norm_iff.1 hu.ge)
  suffices ∀ w, Valued.v (AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 u.1)) = 1 ∧ Valued.v (AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 u.1) - 1) ≤ w.valuation K n from
    ⟨QuaternionJacquetLanglands.HeckeCharacterExtension₃.mem_unitIdeles_iff₃.2 fun w => (this w).1, fun w => (this w).2⟩
  intro w
  obtain ne | rfl := ne_or_eq w v
  · simp [AutomorphicRepresentationsGL.ev_update_ne ne]
  rw [AutomorphicRepresentationsGL.ev_update_self, ← map_natCast (algebraMap (𝓞 K) K), w.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.2 hv]
  exact ⟨one, Valuation.map_sub_le _ one.le (map_one _).le⟩
end

open IntermediateField in
theorem eq_zero {y : AlgebraicIntegers₃} (h : ∀ g : GQ, ‖Qb.toC (g y)‖ < 1) : y = 0 := by_contra fun ne => by
  have := adjoin.finiteDimensional (K := ℚ) (y.isIntegral_coe.tower_top)
  have : NumberField ℚ⟮(y : Qb)⟯ := {}
  obtain ⟨σ, le⟩ := exists_conjugate_one_le_norm (K := ℚ⟮(y : Qb)⟯) (α := ⟨AdjoinSimple.gen ℚ (y : Qb), coe_isIntegral_iff.1 y.isIntegral_coe⟩)
    fun e => ne (RingOfIntegers.ext congr(($e).1.1))
  obtain ⟨g, rfl⟩ := emb_onto _ σ
  exact (h g).not_ge le

variable (K : IntermediateField ℚ Qb) [NumberField K] {M : Subgroup GQ} {a : GQ → ℤ} {c : ℤ} (le : grp K ≤ M)
  (cm : ∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ M) (inv : ∀ g, ∀ h ∈ M, a (g * h) = a g) (sum : ∀ g, a g + a (Qb.conj * g) = c)
include le cm inv sum

theorem exists_weights {n : ℕ} (hn : 2 < n) : ∃ k : (K →+* ℂ) → ℤ, (∀ g, k (emb K g) = a g) ∧
    ∀ u : (𝓞 K)ˣ, (n : 𝓞 K) ∣ u.1 - 1 → ∏ τ : K →+* ℂ, τ u ^ k τ = 1 := by
  choose s hs using emb_onto K
  have sec (g h) : a (g * s (emb K h)) = a (g * h) := by simpa [mul_assoc] using inv (g * h) _ (le ((emb_eq_iff K).1 (hs (emb K h)).symm))
  refine ⟨fun τ => a (s τ), sec 1, fun u d => ?_⟩
  let f (g : GQ) : 𝓞 K →+* AlgebraicIntegers₃ := RingOfIntegers.mapRingHom ((g : Qb →+* Qb).comp (algebraMap K Qb))
  let ξ : AlgebraicIntegers₃ˣ := ∏ τ, Units.map (f (s τ)).toMonoidHom u ^ a (s τ)
  have ev (g : GQ) : Qb.toC (g ξ.1) = ∏ τ, emb K (g * s τ) u ^ a (s τ) :=
    let F : AlgebraicIntegers₃ˣ →* ℂ := (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap AlgebraicIntegers₃ Qb))).toMonoidHom.comp (Units.coeHom _)
    (map_prod F _ _).trans (Finset.prod_congr rfl fun τ _ => map_zpow F _ _)
  have mem (x : AlgebraicIntegers₃ˣ) : x ∈ (Units.map (Ideal.Quotient.mk (.span {(n : AlgebraicIntegers₃)})).toMonoidHom).ker ↔ (n : AlgebraicIntegers₃) ∣ x.1 - 1 :=
    Units.ext_iff.trans ((Ideal.Quotient.mk_eq_one_iff_sub_mem x.1).trans Ideal.mem_span_singleton)
  obtain ⟨y, hy⟩ := (mem ξ).1 (prod_mem fun τ _ => zpow_mem ((mem _).2 (by simpa using map_dvd (f (s τ)) d)) _)
  clear_value ξ
  suffices y = 0 by rw [this, mul_zero, sub_eq_zero] at hy; simpa [hy, hs] using (ev 1).symm
  refine eq_zero fun g => ?_
  have one : ‖Qb.toC (g ξ.1)‖ = 1 := by
    rw [ev, norm_prod, ← prod_norm (k := fun τ => a (g⁻¹ * s τ)) (c := c) ((emb_onto K).forall.2 fun h => ?_) u]
    · refine Fintype.prod_bijective (fun τ => emb K (g * s τ)) (Finite.injective_iff_bijective.1 fun σ τ e => ?_) _ _ fun τ => by simp [sec]
      rw [← hs σ, ← hs τ, emb_eq_iff]; simpa [mul_assoc] using (emb_eq_iff K).1 e
    rw [show ComplexEmbedding.conjugate (emb K h) = emb K (Qb.conj * h) from RingHom.ext fun _ => (Qb.toComplex_conj _).symm, sec, sec, ← sum (g⁻¹ * h),
      ← inv (Qb.conj * (g⁻¹ * h)) _ (mul_mem (inv_mem (cm (h⁻¹ * g))) (cm h⁻¹))]
    congr 2; group
  have e : Qb.toC (g ξ.1) - 1 = n * Qb.toC (g y) := by simpa using congrArg (fun x : AlgebraicIntegers₃ => Qb.toC (g x)) hy
  have := norm_sub_le (Qb.toC (g ξ.1)) 1
  rw [e, one, norm_one, norm_mul, Complex.norm_natCast] at this
  have : (2 : ℝ) < n := mod_cast hn
  nlinarith

theorem exists_form {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2) (ι : ℂ →+* ℂ_[p]) : ∃ (α : Z.Form) (χ : GQ → ℂ_[p]),
    α.G = K.fixingSubgroup ∧ α.IsPadicAvatar ι χ ∧ Z.IsChar α.G {v | v.char = p} χ ∧ ∀ g, α.wt g = {a g} := by
  obtain ⟨k, wt, un⟩ := exists_weights K le cm inv sum (hp.1.two_le.lt_of_ne' odd)
  obtain ⟨η, al, unr⟩ := exists_hecke hp.1.ne_zero un
  obtain ⟨χ, av⟩ := Z.exists_padicAvatar ι al
  exact ⟨.ofHecke al, χ, rfl, (Z.Form.isHecke_ofHecke al).isPadicAvatar_iff.2 av,
    ⟨av.char.cont, av.char.one, av.char.mul, fun v ne => (av.unr_iff ne).1 (unr _ fun m => ne (QPlace.char_eq_of_mem hp.1
      (map_natCast (algebraMap (𝓞 K) AlgebraicIntegers₃) p ▸ m)))⟩, fun g => congrArg singleton (wt g)⟩

end ArtinSoluble.X.D10.Weil
