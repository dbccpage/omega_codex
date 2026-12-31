import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.IndependentUnitsModulo
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RootsOfUnityFixers

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem ax_chi {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ} [NeZero n] {ζ : Ω} (hζ : IsPrimitiveRoot ζ n)
    {g : Ω ≃ₐ[K] Ω} {b : ℕ} (h : g ζ = ζ ^ b) : (hζ.autToPow K g : ZMod n) = b := by
  rw [← hζ.autToPow_spec K g, pow_eq_pow_mod b hζ.pow_eq_one] at h
  have := hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ (NeZero.pos n)) h
  rw [← ZMod.natCast_zmod_val (hζ.autToPow K g : ZMod n), this, ZMod.natCast_mod]

theorem auxiliary_character : AuxiliaryCharacterLemma := by
  intro p hp K Ω _ _ _ _ _ r ψ S g₀ _ hS
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨M, hM, hfree⟩ := ax_free K Ω ψ.ker (by rw [Subgroup.index_ker]; exact Nat.card_pos.ne')
  let N : (Ω ≃ₐ[K] Ω) × Ideal (𝓞 Ω) → ℕ := fun x => Ideal.absNorm (x.2.comap (algebraMap (𝓞 K) (𝓞 Ω)))
  have hN : ∀ x ∈ S, 2 ≤ N x := fun x hx => by
    have := (hS x hx).1
    have hm : (x.2.comap (algebraMap (𝓞 K) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal x.2
    have h0 : N x ≠ 0 := fun h => ringOfIntegers_ne_bot_of_isMaximal hm (Ideal.absNorm_eq_zero_iff.1 h)
    have h1 : N x ≠ 1 := fun h => hm.ne_top (Ideal.absNorm_eq_one_iff.1 h)
    omega
  obtain ⟨n, hn, hnc, a, ha⟩ := exists_units_zmod_independent_mod_prime_pow hp.out r S N hN (M := M * ∏ x ∈ S, N x)
    (mul_ne_zero hM (Finset.prod_ne_zero_iff.2 fun x hx => by have := hN x hx; omega))
  have : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  obtain ⟨h, hh, hz⟩ := hfree n _ hn (Nat.Coprime.coprime_mul_right_right hnc) (ZMod.val_coe_unit_coprime ((hζ.autToPow K g₀)⁻¹ * a))
  have hta : hζ.autToPow K (g₀ * h) = a := by
    have : hζ.autToPow K h = (hζ.autToPow K g₀)⁻¹ * a :=
      Units.ext ((ax_chi hζ (hz ζ hζ.pow_eq_one)).trans (ZMod.natCast_zmod_val _))
    rw [map_mul, this, mul_inv_cancel_left]
  refine ⟨n, g₀ * h, hn, by rw [map_mul, MonoidHom.mem_ker.1 hh, mul_one], fun x hx => ?_⟩
  have hnq : (n : 𝓞 Ω) ∉ x.2 := fun e => by
    have h1 : n.Coprime (N x) := (Nat.Coprime.coprime_mul_left_right hnc).coprime_dvd_right (Finset.dvd_prod_of_mem _ hx)
    have h2 : (N x : 𝓞 Ω) ∈ x.2 := by
      have := Ideal.mem_comap.1 (Ideal.absNorm_mem (x.2.comap (algebraMap (𝓞 K) (𝓞 Ω))))
      rwa [map_natCast] at this
    obtain ⟨u, v, huv⟩ := h1.cast (R := 𝓞 Ω)
    exact (hS x hx).1.ne_top ((Ideal.eq_top_iff_one _).2 (huv ▸ x.2.add_mem (x.2.mul_mem_left u e) (x.2.mul_mem_left v h2)))
  refine ⟨hnq, fun i j hij => ?_⟩
  let z : 𝓞 Ω := ⟨ζ, hζ.isIntegral (Nat.pos_of_ne_zero hn)⟩
  have hz1 : z ^ n = 1 := RingOfIntegers.ext hζ.pow_eq_one
  have hx1 : x.1 • z = z ^ N x := ax_root hnq (by rw [← smul_pow', hz1, smul_one]) (by rw [← pow_mul, mul_comm, pow_mul, hz1, one_pow])
    ((hS x hx).2.2 z)
  have hx2 : x.1 ζ = ζ ^ N x := congrArg (fun y : 𝓞 Ω => (y : Ω)) hx1
  have h1 : hζ.autToPow K ((g₀ * h) ^ i * x.1 ^ j) = 1 :=
    Units.ext ((ax_chi hζ (b := 1) ((hij ζ hζ.pow_eq_one).trans (pow_one ζ).symm)).trans Nat.cast_one)
  rw [map_mul, map_zpow, map_zpow, hta] at h1
  obtain ⟨⟨i, rfl⟩, j, rfl⟩ := ha x hx _ (ax_chi hζ hx2) i j h1
  have he : ∀ y : Multiplicative (ZMod (p ^ r)), y ^ ((p ^ r : ℕ) : ℤ) = 1 := fun y => by
    have := pow_card_eq_one (x := y)
    rwa [Fintype.card_multiplicative, ZMod.card, ← zpow_natCast] at this
  rw [map_mul, map_zpow, map_zpow, zpow_mul, zpow_mul, he, he, one_zpow, one_zpow, one_mul]

end ProPGrothendieck.MeasureValuedCocycles
