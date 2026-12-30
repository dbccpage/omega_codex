import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.Galois
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.NormCharacterOnUnits
open LocalCorrespondence

theorem pow_surj {n : ℕ} (hn : n ≠ 0) : Function.Surjective fun z : ℂˣ => z ^ n := fun z => by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (Nat.pos_of_ne_zero hn)
  have hw0 : w ≠ 0 := fun h => z.ne_zero (by rw [← hw, h, zero_pow hn])
  exact ⟨Units.mk0 w hw0, Units.ext (by simpa using hw)⟩

theorem char_extend {G : Type} [CommGroup G] (H : Subgroup G) (φ : H →* ℂˣ) :
    ∃ μ : G →* ℂˣ, ∀ z : H, μ z = φ z := by
  letI : RootableBy ℂˣ ℕ := rootableByOfPowLeftSurj _ _ fun hn => pow_surj hn
  letI : RootableBy ℂˣ ℤ := Group.rootableByIntOfRootableByNat ℂˣ
  letI : DivisibleBy (Additive ℂˣ) ℤ :=
    { div := fun a n => Additive.ofMul (RootableBy.root a.toMul n)
      div_zero := fun a => congrArg Additive.ofMul (RootableBy.root_zero a.toMul)
      div_cancel := fun a hn => congrArg Additive.ofMul (RootableBy.root_cancel a.toMul hn) }
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive H.subtype) (fun a b e => Subtype.ext e) (MonoidHom.toAdditive φ)
  exact ⟨MonoidHom.toAdditive.symm h, fun z => DFunLike.congr_fun hh (Additive.ofMul z)⟩

attribute [local irreducible] res

variable {x y : LocalCorrespondence.LF} {j : LocalCorrespondence.Ext x y} {n : ℕ} (hu : ArtinGalois.EllipticWhittakerLocal.UnrExt j n)
include hu

set_option maxHeartbeats 800000 in
theorem gal_data : ∃ (G : Type) (_ : Fintype G) (t : G → (y.K ≃+* y.K)),
    (∀ g a, t g (j.f a) = j.f a) ∧ (∀ g z, ‖z‖ ≤ 1 → ‖t g z‖ ≤ 1) ∧
    (∀ g z, ‖z‖ ≤ 1 → ‖(t g).symm z‖ ≤ 1) ∧ (∀ z, ∑ g, (t g).symm z = ∑ g, t g z) ∧
    (∀ z, j.f (j.nm z) = ∏ g, t g z) ∧ (∀ z, j.f (j.tr z) = ∑ g, t g z) ∧
    ∃ θ : y.K, ‖θ‖ ≤ 1 ∧ ∑ g, t g θ = 1 := by
  letI := j.f.toAlgebra
  haveI : Module.Finite x.K y.K := Module.finite_of_finrank_pos (by
    have h : Module.finrank x.K y.K = n := hu.1
    have := hu.2.1
    omega)
  haveI : IsGalois x.K y.K := galois hu
  obtain ⟨B, hB, hB1, -⟩ := basis_ex hu
  have hfix : ∀ g : y.K ≃ₐ[x.K] y.K, ∀ i, g (B i) ^ y.q = g (B i) := fun g i => by rw [← map_pow, hB]
  have hint : ∀ g : y.K ≃ₐ[x.K] y.K, ∀ z, ‖z‖ ≤ 1 → ‖g z‖ ≤ 1 := fun g z hz => by
    conv_lhs => rw [← B.sum_repr z, map_sum]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun i _ => ?_
    rw [Algebra.smul_def, map_mul, g.commutes, norm_mul]
    exact mul_le_one₀ (f_le (hB1 z hz i)) (norm_nonneg _) (fix_le (hfix g i))
  refine ⟨y.K ≃ₐ[x.K] y.K, inferInstance, fun g => g.toRingEquiv, fun g a => g.commutes a, hint,
    fun g => hint g.symm, fun z => Equiv.sum_comp (Equiv.inv (y.K ≃ₐ[x.K] y.K)) fun g => g z,
    fun z => Algebra.norm_eq_prod_automorphisms x.K z, fun z => trace_eq_sum_automorphisms z, ?_⟩
  let M : Submonoid y.K :=
    { carrier := {z | ‖z‖ ≤ 1}
      one_mem' := le_of_eq norm_one
      mul_mem' := fun {a b} ha hb => (norm_mul a b).trans_le (mul_le_one₀ ha (norm_nonneg b) hb) }
  let ψ : (y.K ≃ₐ[x.K] y.K) → (M →* IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F)) := fun g =>
    { toFun := fun z => res (g z)
      map_one' := by simp [res_one]
      map_mul' := fun a b => by simp [res_mul (hint g a a.2) (hint g b b.2)] }
  have hinj : Function.Injective ψ := fun g g' h => by
    have hb : ∀ i, g (B i) = g' (B i) := fun i => by
      refine fix_uniq (hfix g i) (hfix g' i) ((res_eq_iff (fix_le (hfix g i)) (fix_le (hfix g' i))).1 ?_)
      have h1 := DFunLike.congr_fun h ⟨B i, fix_le (hB i)⟩
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk] at h1
      exact h1
    exact AlgEquiv.toLinearMap_injective (B.ext hb)
  have hli := (linearIndependent_monoidHom M _).comp ψ hinj
  obtain ⟨z, hz⟩ : ∃ z : M, ∑ g : y.K ≃ₐ[x.K] y.K, res (g (z : y.K)) ≠ 0 := by
    by_contra! hall
    have := Fintype.linearIndependent_iff.1 hli (fun _ => 1) (funext fun z => by
      simp only [Function.comp_apply, one_smul, Finset.sum_apply, Pi.zero_apply]
      exact hall z) AlgEquiv.refl
    exact one_ne_zero this
  have hi : ∀ g ∈ (Finset.univ : Finset (y.K ≃ₐ[x.K] y.K)), ‖g (z : y.K)‖ ≤ 1 := fun g _ => hint g _ z.2
  rw [← res_sum _ _ hi, Ne, res_eq_zero (SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one hi), not_lt] at hz
  have heq := le_antisymm (SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one hi) hz
  rw [← trace_eq_sum_automorphisms] at heq hz
  set c := Algebra.trace x.K y.K (z : y.K) with hc
  change ‖j.f c‖ = 1 at heq
  have h0 : j.f c ≠ 0 := fun e => by simp [e] at heq
  refine ⟨z * (j.f c)⁻¹, ?_, ?_⟩
  · rw [norm_mul, norm_inv, heq, inv_one, mul_one]; exact z.2
  · have hg : ∀ g : y.K ≃ₐ[x.K] y.K, g.toRingEquiv ((z : y.K) * (j.f c)⁻¹) = g z * (j.f c)⁻¹ := fun g => by
      rw [map_mul, map_inv₀, show g.toRingEquiv (j.f c) = j.f c from g.commutes c]
      rfl
    rw [Finset.sum_congr rfl fun g _ => hg g, ← Finset.sum_mul, ← trace_eq_sum_automorphisms, ← hc]
    exact mul_inv_cancel₀ h0

theorem unif_map {ϖ : x.Kˣ} {ϖ' : y.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (h' : RamanujanSelberg.Unif y.v ϖ') :
    ‖j.f ϖ‖ = ‖(ϖ' : y.K)‖ := by
  letI := j.f.toAlgebra
  have hx : ‖(ϖ : x.K)‖ = (x.q : ℝ)⁻¹ := unif_norm h
  have hy : ‖(ϖ' : y.K)‖ = (y.q : ℝ)⁻¹ := unif_norm h'
  refine le_antisymm (hy ▸ lt_one_le (f_lt (hx ▸ inv_lt_one_of_one_lt₀ (q1 x)))) ?_
  obtain ⟨B, hB, -, hB2⟩ := basis_ex hu
  conv_lhs => rw [← B.sum_repr (ϖ' : y.K)]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (norm_nonneg _) fun i _ => ?_
  have hc := lt_one_le (hB2 (ϖ' : y.K) (hy ▸ inv_lt_one_of_one_lt₀ (q1 y)) i)
  have h1 : ‖B.repr (ϖ' : y.K) i / (ϖ : x.K)‖ ≤ 1 := by
    rw [norm_div, hx, div_le_one (inv_pos.2 (by linarith [q1 x]))]; exact hc
  rw [Algebra.smul_def]
  show ‖j.f (B.repr (ϖ' : y.K) i) * B i‖ ≤ _
  rw [← mul_div_cancel₀ (B.repr (ϖ' : y.K) i) ϖ.ne_zero, map_mul, norm_mul, norm_mul, mul_assoc]
  exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (f_le h1) (norm_nonneg _) (fix_le (hB i)))

end ArtinGaloisProofs.NormCharacterOnUnits
