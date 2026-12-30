import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.IntegersOfSmallNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part04

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
open scoped Pointwise

private theorem cyclotomicInertia_in (p k : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharZero L] [IsCyclotomicExtension {p ^ k} ℚ L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (hp : (p : 𝓞 L) ∈ Q) (σ : L ≃ₐ[ℚ] L) : σ ∈ Q.inertia (L ≃ₐ[ℚ] L) := by
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ k) ℚ L
  have ht := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
  have hz : hζ.toInteger ^ p ^ k = 1 := by
    exact Subtype.ext hζ.pow_eq_one
  have hch : CharP (𝓞 L ⧸ Q) p := by
    refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact hp
  have key : ∀ y : 𝓞 L, y ^ p ^ k = 1 → Ideal.Quotient.mk Q y = 1 := by
    intro y hy
    have : (Ideal.Quotient.mk Q y - 1) ^ p ^ k = 0 := by
      rw [sub_pow_char_pow, ← map_pow, hy]; simp
    exact sub_eq_zero.1 (pow_eq_zero_iff (NeZero.ne _) |>.1 this)
  intro x
  change σ • x - x ∈ Q
  rw [← Ideal.Quotient.eq]
  have hx : x ∈ Algebra.adjoin ℤ {hζ.toInteger} := ht ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.1 hy, key _ hz, key _ (by rw [← smul_pow', hz, smul_one])]
  | algebraMap r =>
    congr 1
    exact map_intCast (MulSemiringAction.toRingHom _ _ σ) r
  | add a b _ _ ha hb => rw [smul_add, map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [smul_mul', map_mul, map_mul, ha, hb]

private theorem exists_mem_inertia_cyclotomicCharacter_eq (p k : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (w : Ideal (𝓞 Ω)) (hw : w.IsMaximal) (hpw : (p : 𝓞 Ω) ∈ w)
    (u : (ZMod (p ^ k))ˣ) : ∃ g ∈ w.inertia (Ω ≃ₐ[ℚ] Ω), PadicInt.toZModPow k (cy p ℚ Ω g : ℤ_[p]) = u := by
  have hp : p.Prime := Fact.out
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ k)
  set L := IntermediateField.adjoin ℚ {ζ} with hL
  have : IsCyclotomicExtension {p ^ k} ℚ L := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hF : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p ^ k} ℚ L
  have hG : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p ^ k} ℚ L
  have : NumberField L := {}
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod (p ^ k) L).symm u
  have hσ := cyclotomicInertia_in p k L (w.comap (algebraMap (𝓞 L) (𝓞 Ω))) (by rw [Ideal.mem_comap, map_natCast]; exact hpw) σ
  obtain ⟨g, hg, hgσ⟩ := (@thIS ℚ Ω _ _ _ _ _ L hF hG w hw).ge hσ
  refine ⟨g, hg, ?_⟩
  let z : L := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have h1 := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq (p ^ k) L σ (x := z) (Subtype.ext hζ.pow_eq_one)
  have h2 := cyclotomicCharacter.spec p (n := k) (MulSemiringAction.toRingAut (Ω ≃ₐ[ℚ] Ω) Ω g) ζ hζ.pow_eq_one
  have h3 : g ζ = (σ z : Ω) := by
    rw [← hgσ]; exact (@AlgEquiv.restrictNormal_commutes ℚ _ Ω Ω _ _ _ _ g L _ _ _ _ _ _ hG.to_normal z).symm
  rw [h1] at h3
  simp only [σ, MulEquiv.apply_symm_apply] at h3
  apply ZMod.val_injective
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h2.symm.trans h3)

theorem exists_algEquiv_eq_comp_of_normal₂ {Ω C : Type} [Field Ω] [Algebra ℚ Ω] [Normal ℚ Ω] [Field C] (τ τ' : Ω →+* C) : ∃ g : Ω ≃ₐ[ℚ] Ω, τ' = τ.comp g := by
  let := (τ.comp (algebraMap ℚ Ω)).toAlgebra
  let := τ.toAlgebra
  have : IsScalarTower ℚ Ω C := IsScalarTower.of_algebraMap_eq' rfl
  let ψ : Ω →ₐ[ℚ] C := { τ' with commutes' := fun r => RingHom.congr_fun (Subsingleton.elim (τ'.comp (algebraMap ℚ Ω)) (τ.comp (algebraMap ℚ Ω))) r }
  exact ⟨AlgHom.restrictNormal' ψ Ω, RingHom.ext fun x => (AlgHom.restrictNormal_commutes ψ Ω x).symm⟩

private theorem nonempty_ringHom_isAlgClosed_of_isAlgebraic (Ω C : Type) [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] [Field C] [CharZero C] [IsAlgClosed C] : Nonempty (Ω →+* C) :=
  ⟨(IsAlgClosed.lift (R := ℚ) (S := Ω) (M := C)).toRingHom⟩

theorem padic_log_lemma_five : PlacesOfPadicEmbeddings := by
  intro p _ Ω _ i _
  have hp : p.Prime := Fact.out
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain rfl : i = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  refine ⟨fun τ => ⟨_, (isMaximal_and_prime_mem_of_embedding (Ov_olI_one τ)).1, (isMaximal_and_prime_mem_of_embedding (Ov_olI_one τ)).2, Ov_olI_one τ⟩, exists_algEquiv_eq_comp_of_normal₂, fun w hw hpw => ⟨?_, fun u => ?_⟩⟩
  · obtain ⟨τ⟩ := nonempty_ringHom_isAlgClosed_of_isAlgebraic Ω ℂ_[p]
    obtain ⟨h1, h2⟩ := isMaximal_and_prime_mem_of_embedding (Ov_olI_one τ)
    have hq : Prime (p : 𝓞 ℚ) := by
      rw [← map_natCast Rat.ringOfIntegersEquiv.symm, MulEquiv.prime_iff]
      exact Nat.prime_iff_prime_int.1 hp
    have hm : (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal := ((Ideal.span_singleton_prime hq.ne_zero).2 hq).isMaximal (by simpa using hp.ne_zero)
    have e : ∀ v : Ideal (𝓞 Ω), v.IsMaximal → (p : 𝓞 Ω) ∈ v → Ideal.span {(p : 𝓞 ℚ)} = v.comap (algebraMap (𝓞 ℚ) (𝓞 Ω)) := fun v _ h =>
      hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ((Ideal.span_singleton_le_iff_mem _).2 (by rwa [Ideal.mem_comap, map_natCast]))
    obtain ⟨g, hg⟩ := gal_trans ℚ Ω w _ ((e w hw hpw).symm.trans (e _ h1 h2))
    refine ⟨τ.comp g, fun z => ?_⟩
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), ← hg]
    rfl
  · have := isProfiniteGroup_galoisGroup ℚ Ω
    have hχ : Continuous (cy p ℚ Ω) := cyclotomicCharacter.continuous p ℚ Ω
    have hc := ((isClosed_inertia_absoluteGalois ℚ Ω w).isCompact.image (Units.continuous_val.comp hχ)).isClosed
    obtain ⟨g, hg, e⟩ : (u : ℤ_[p]) ∈ (Units.val ∘ cy p ℚ Ω) '' (w.inertia (Ω ≃ₐ[ℚ] Ω)) := by
      rw [← hc.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
      obtain ⟨g, hg, e⟩ := exists_mem_inertia_cyclotomicCharacter_eq p k Ω w hw hpw (Units.map (PadicInt.toZModPow k).toMonoidHom u)
      exact ⟨_, ⟨g, hg, rfl⟩, by rw [dist_eq_norm]; exact ((toZModPow_eq_iff_norm_sub_le₃ k _ _).1 e.symm).trans_lt hk⟩
    exact ⟨g, Ideal.inertia_le_stabilizer w hg, Units.ext e⟩
end ProPGrothendieck.MeasureValuedCocycles
