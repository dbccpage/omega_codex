import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
open NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.Recip
variable {k : Type} [Field k] [NumberField k]
local notation "ιk" => algebraMap k (Af k)

variable (k) in
def IntegralFiniteAdeles₂ : Subring (Af k) where
  carrier := {x | ∀ w : Pl k, x w ∈ w.adicCompletionIntegers k}
  zero_mem' _ := zero_mem _
  one_mem' _ := one_mem _
  neg_mem' h w := neg_mem (h w)
  add_mem' h h' w := add_mem (h w) (h' w)
  mul_mem' h h' w := mul_mem (h w) (h' w)

theorem integralAdeles_eq_preimage_box : (IntegralFiniteAdeles₂ k : Set (Af k)) = (Homeomorph.funUnique Unit (Af k)).symm ⁻¹' box univ 0 1 := by
  ext x
  change (∀ w, Valued.v (x w) ≤ 1) ↔ Unit → ∀ w ∈ univ, Valued.v (x w - 0) ≤ _
  simp

theorem isCompact_integralAdeles : IsCompact (IntegralFiniteAdeles₂ k : Set (Af k)) := by rw [integralAdeles_eq_preimage_box, Homeomorph.isCompact_preimage]; exact isCompact_box _ _
theorem isClopen_integralAdeles : IsClopen (IntegralFiniteAdeles₂ k : Set (Af k)) := by rw [integralAdeles_eq_preimage_box]; exact (isClopen_box _ _ one_ne_zero).preimage (Homeomorph.continuous _)

theorem val_alg (x : k) (w : Pl k) : Valued.v (ιk x w) = w.valuation k x := w.valuedAdicCompletion_eq_valuation' x

theorem mem_integralFiniteAdeles_iff_exists {x : k} : ιk x ∈ IntegralFiniteAdeles₂ k ↔ ∃ a : 𝓞 k, a = x := by
  change (∀ w, Valued.v (ιk x w) ≤ 1) ↔ _
  simp only [val_alg]
  exact ⟨HeightOneSpectrum.mem_integers_of_valuation_le_one k x, by rintro ⟨a, rfl⟩ w; exact w.valuation_le_one a⟩

theorem near (a u : Af k) : ∀ᶠ x in 𝓝 u, a * (x - u) ∈ IntegralFiniteAdeles₂ k :=
  (isClopen_integralAdeles.2.preimage (f := fun x => a * (x - u)) ((continuous_sub_right u).const_mul a)).mem_nhds (by simp)

theorem approx (a u : Af k) : ∃ x, ιk x - u ∈ IntegralFiniteAdeles₂ k ∧ a * (ιk x - u) ∈ IntegralFiniteAdeles₂ k := by
  simpa using denseRange_algebraMap.mem_nhds ((near 1 u).and (near a u))

theorem val_le {x y : Af k} (h : x * y ∈ IntegralFiniteAdeles₂ k) (w : Pl k) : Valued.v (x w * y w) ≤ 1 := h w

attribute [local irreducible] IntegralFiniteAdeles₂

variable (G : k → k → Prop) (sub : ∀ {x y x' y'}, G x y → G x' y' → G (x - x') (y - y'))
  (mul : ∀ (a : 𝓞 k) {x y}, G x y → G (a * x) (a * y)) (int : ∀ a b : 𝓞 k, G a b) (ex : ∀ x, ∃ y, G x y)
  (bd : ∃ D ≠ 0, ∀ y, G 0 y → ∃ a : 𝓞 k, a = D * y)
include sub mul int ex bd

theorem exists_adele : ∃ β, ∀ x y, ιk y - β * ιk x ∈ IntegralFiniteAdeles₂ k → G x y := by
  let S := fun x => {β | ∀ y, ιk y - β * ιk x ∈ IntegralFiniteAdeles₂ k → G x y}
  have of : ∀ {β x y}, G x y → ιk y - β * ιk x ∈ IntegralFiniteAdeles₂ k → β ∈ S x := fun {β x y} g h y' h' => by
    obtain ⟨a, ha⟩ := (mem_integralFiniteAdeles_iff_exists (x := y - y')).1 (by rw [map_sub, ← sub_sub_sub_cancel_right _ _ (β * ιk x)]; exact sub_mem h h')
    simpa [ha] using sub g (int 0 a)
  have mono : ∀ (a : 𝓞 k) x, S x ⊆ S (a * x) := fun a x β h => by
    obtain ⟨y, hy, -⟩ := approx 0 (β * ιk x)
    exact of (mul a (h y hy)) (by rw [map_mul, map_mul, mul_left_comm, ← mul_sub]; exact mul_mem (mem_integralFiniteAdeles_iff_exists.2 ⟨a, rfl⟩) hy)
  have cl : ∀ x, IsClosed (S x) := fun x => by
    simp only [S]; rw [setOf_forall]
    exact isClosed_iInter fun y => isClosed_imp (isClopen_integralAdeles.2.preimage (f := fun β => ιk y - β * ιk x)
      (continuous_const.sub (continuous_mul_const (ιk x)))) isClosed_const
  obtain ⟨D, D0, hD⟩ := bd
  have cp : IsCompact (S 1) := ((isCompact_integralAdeles.prod isCompact_integralAdeles).image (f := fun a : Af k × Af k => ιk D⁻¹ * a.1 - a.2)
      ((continuous_fst.const_mul _).sub continuous_snd)).of_isClosed_subset (cl 1) fun β h => by
    obtain ⟨y, hy, -⟩ := approx 0 (β * ιk 1)
    exact ⟨(_, _), ⟨mem_integralFiniteAdeles_iff_exists.2 (hD y (by simpa using sub (h y hy) (int 1 0))), hy⟩, by
      dsimp only; rw [← map_mul, inv_mul_cancel_left₀ D0]; simp⟩
  obtain ⟨β, -, h⟩ := cp.inter_iInter_nonempty S cl fun t => by
    obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 k)) t
    have m0 : (m.1 : k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.coe_ne_zero m)
    obtain ⟨y, hy⟩ := ex (m.1 : k)⁻¹
    have := of (β := ιk (y * m.1)) hy (by rw [← map_mul, mul_inv_cancel_right₀ m0]; simp)
    refine ⟨_, mul_inv_cancel₀ m0 ▸ mono m _ this, mem_iInter₂.2 fun x hx => ?_⟩
    obtain ⟨a, ha : (a : k) = m.1 * x⟩ := hm x hx
    have := mono a _ this
    rwa [ha, mul_comm _ x, mul_inv_cancel_right₀ m0] at this
  exact ⟨β, fun x => mem_iInter.1 h x⟩

theorem exists_idele (ex' : ∀ y, ∃ x, G x y) (bd' : ∀ x, G x 0 → ∃ a : 𝓞 k, a = x) (b : (Af k)ˣ) :
    ∃ b' : (Af k)ˣ, ∃ U ∈ 𝓝 (0 : Af k), ∀ x y, b'⁻¹.val * ιk y - b⁻¹.val * ιk x ∈ U → G x y := by
  obtain ⟨β, h⟩ := exists_adele G sub mul int ex bd
  obtain ⟨γ, h'⟩ := exists_adele (fun y x => G x y) sub (fun a _ _ => mul a) (fun a b => int b a) ex' ⟨1, one_ne_zero, by simpa using bd'⟩
  have key : ∀ x, (β * γ - 1) * ιk x ∈ IntegralFiniteAdeles₂ k := fun x => by
    obtain ⟨y, h1, h2⟩ := approx γ (β * ιk x)
    obtain ⟨z, h3, -⟩ := approx 0 (γ * ιk y)
    have h4 := mem_integralFiniteAdeles_iff_exists.2 (bd' (z - x) (by simpa using sub (h' _ _ h3) (h _ _ h1)))
    convert sub_mem (sub_mem h4 h3) h2 using 1
    rw [map_sub]; ring
  have : β * γ - 1 = 0 := by
    generalize β * γ - 1 = δ at key
    refine DFunLike.ext _ _ fun w => by_contra fun n : δ w ≠ 0 => ?_
    obtain ⟨x, hx⟩ := w.valuation_surjective k ((Valued.v (δ w))⁻¹ * WithZero.exp 1)
    have := val_le (key x) w
    rw [map_mul, val_alg, hx, mul_inv_cancel_left₀ (by simpa)] at this
    exact absurd this (by decide)
  obtain ⟨β, rfl⟩ := IsUnit.of_mul_eq_one _ (sub_eq_zero.1 this)
  refine ⟨β * b, _, near (β * b).val 0, fun x y hx => h x y ?_⟩
  simpa [mul_sub, mul_assoc] using hx

end ArtinSoluble.Z.K.Recip
