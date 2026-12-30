import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CharacterPartsStatement

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem ramanujanPartCartierDecomposition_of (hAu0 : CurveAutomorphismProperties) (hCa0 : CartierOperatorStatement) : RamanujanPartCartierDecomposition := by
  intro p k Ω _ _ _ hp hU l _ hl C Cm hC hCm Δ G _ _ hcard j ρ hCov Δm hΔm χ s hs ho h hh hCa
  have hl' : l.Prime := Fact.out
  have hfix : ∀ g, ρ g Δm.t₀ = Δm.t₀ := fun g => by
    rw [hΔm]; exact (hCov.2.2.2.2 (j Δ.t₀)).1 ⟨Δ.t₀, rfl⟩ g
  have hsh : ∀ g x, Δm.sh (ρ g) x = ρ g x := fun g x => sh_eq_apply_of_fixes_coordinate Δm (ρ g) (hfix g) x
  have hAu : ∀ g, _ := fun g => hAu0 p k k Ω hp hU Cm hCm Δm (ρ g) (hCov.2.2.2.1 g)
  have hρOm : ∀ g, ∀ x ∈ Δm.FormsWithBoundedPoles 0, ρ g x ∈ Δm.FormsWithBoundedPoles 0 := fun g x hx => by
    rw [← hsh]; exact (hAu g).1 x hx
  have hρCa : ∀ g x, Δm.CartierOperator p (ρ g x) = ρ g (Δm.CartierOperator p x) := fun g x => by
    rw [← hsh, ← hsh]; exact (hAu g).2.2.2.1 x
  have hC0 := hCa0 p k k Ω hp hU Cm hCm Δm
  have hadd : ∀ x y, Δm.CartierOperator p (x + y) = Δm.CartierOperator p x + Δm.CartierOperator p y := hC0.2.1.1
  have hsm : ∀ f x, Δm.CartierOperator p (f ^ p * x) = f * Δm.CartierOperator p x := hC0.2.1.2.1
  let CaA : Cm.F →+ Cm.F := AddMonoidHom.mk' (Δm.CartierOperator p) hadd
  have hχN : ∀ g, χ g ^ (l ^ s) = 1 := fun g => by
    have := congrArg (fun f : G →* Ωˣ => f g) (pow_orderOf_eq_one χ)
    simpa [ho] using this
  set w : G → Ω := fun g => (((χ g)⁻¹ : Ωˣ) : Ω) with hw
  set U := (Finset.range (l ^ s)).filter (fun a => ¬ l ∣ a) with hU'
  set u : ℕ → Cm.F := fun a => ∑ g : G, (w g) ^ a • ρ g h with hu
  have hw1 : ∀ g, w g ^ (l ^ s) = 1 := fun g => by
    simp only [hw]; rw [← Units.val_pow_eq_pow_val, inv_pow, hχN, inv_one, Units.val_one]
  have hper : ∀ a, u a = u (a % l ^ s) := fun a => by
    simp only [hu]
    refine Finset.sum_congr rfl fun g _ => ?_
    conv_lhs => rw [← Nat.div_add_mod a (l ^ s), pow_add, pow_mul, hw1 g, one_pow, one_mul]
  have hdec : Δm.eh ρ (rm l s χ) h = ∑ a ∈ U, u a := by
    simp only [CoordinateDerivation₂.eh, hsh, hu]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_smul, hU', ramanujan_sum_prime_pow₂ l s hs (w g) (hw1 g)]
    rw [← Int.cast_smul_eq_zsmul Ω]
    congr 1
    have e1 : w g = 1 ↔ χ g = 1 := by
      simp only [hw]; rw [← Units.val_one, Units.val_inj, inv_eq_one]
    have e2 : w g ^ l = 1 ↔ χ g ^ l = 1 := by
      simp only [hw]; rw [← Units.val_pow_eq_pow_val, ← Units.val_one, Units.val_inj, inv_pow, inv_eq_one]
    simp only [rm]
    by_cases h1 : χ g = 1
    · have h2 : χ g ^ l = 1 := by rw [h1, one_pow]
      rw [if_pos (e1.2 h1), if_pos (e2.2 h2), if_pos h1, if_pos h2]; push_cast; ring
    · rw [if_neg (fun h' => h1 (e1.1 h')), if_neg h1]
      by_cases h2 : χ g ^ l = 1
      · rw [if_pos (e2.2 h2), if_pos h2]; push_cast; ring
      · rw [if_neg (fun h' => h2 (e2.1 h')), if_neg h2]; push_cast; ring
  have hmem : ∀ a, u a ∈ Δm.FormsWithBoundedPoles 0 := fun a =>
    Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hρOm g h hh)
  have heig : ∀ a g', ρ g' (u a) = ((χ g' : Ωˣ) : Ω) ^ a • u a := fun a g' => by
    simp only [hu, map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine (Fintype.sum_equiv (Equiv.mulLeft g'⁻¹) _ _ (fun x => ?_)).symm
    simp only [Equiv.coe_mulLeft]
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
    congr 1
    have e : ((χ (g'⁻¹ * x))⁻¹ : Ωˣ) = χ g' * (χ x)⁻¹ := by
      rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_comm]
    simp only [hw, e, Units.val_mul, mul_pow]
  have hN1 : 1 < l ^ s := Nat.one_lt_pow (by omega) hl'.one_lt
  have hcop : Nat.Coprime p (l ^ s) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl').2 (Ne.symm hl))
  obtain ⟨p', -, hp'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hN1
  have hroot : ∀ a g, (((χ g : Ωˣ) : Ω) ^ (a * p')) ^ p = ((χ g : Ωˣ) : Ω) ^ a := fun a g => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul]
    congr 1
    rw [pow_eq_pow_iff_modEq]
    have hog : orderOf (χ g) ∣ l ^ s := orderOf_dvd_of_pow_eq_one (hχN g)
    refine Nat.ModEq.of_dvd hog ?_
    show a * p' * p % l ^ s = a % l ^ s
    rw [mul_assoc, mul_comm p', Nat.mul_mod, hp', mul_one, Nat.mod_mod]
  have hCaEig : ∀ a g', ρ g' (Δm.CartierOperator p (u a)) = ((χ g' : Ωˣ) : Ω) ^ (a * p') • Δm.CartierOperator p (u a) := fun a g' => by
    rw [← hρCa, heig, ← hroot a g', Algebra.smul_def, map_pow, hsm, ← Algebra.smul_def]
  obtain ⟨g₀, hg₀⟩ := exists_orderOf_apply_eq_orderOf χ
  rw [ho] at hg₀
  have hinj : Set.InjOn (fun a => ((χ g₀ : Ωˣ) : Ω) ^ (a * p')) U := by
    intro a ha b hb hab
    simp only at hab
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, pow_eq_pow_iff_modEq,
      hg₀] at hab
    have ha' := (Finset.mem_filter.mp ha).1
    have hb' := (Finset.mem_filter.mp hb).1
    rw [Finset.mem_range] at ha' hb'
    have h2 : a * p' * p ≡ b * p' * p [MOD l ^ s] := Nat.ModEq.mul_right p hab
    have h3 : a ≡ b [MOD l ^ s] := by
      unfold Nat.ModEq at h2 ⊢
      rwa [mul_assoc, mul_comm p', Nat.mul_mod, hp', mul_one, Nat.mod_mod, mul_assoc, mul_comm p',
        Nat.mul_mod b, hp', mul_one, Nat.mod_mod] at h2
    exact Nat.ModEq.eq_of_lt_of_lt h3 ha' hb'
  have hsum0 : ∑ a ∈ U, Δm.CartierOperator p (u a) = 0 := by
    have := map_sum CaA u U
    simp only [CaA, AddMonoidHom.mk'_apply] at this
    rw [← this, ← hdec]; exact hCa
  have hz := eq_zero_of_sum_eigenvectors_eq_zero ((ρ g₀).toLinearMap) (fun a => ((χ g₀ : Ωˣ) : Ω) ^ (a * p')) U
    (fun a => Δm.CartierOperator p (u a)) hinj (fun a _ => by simpa using hCaEig a g₀) hsum0
  refine ⟨u, hdec, fun a ha => ⟨hmem a, fun g => ?_, ?_⟩⟩
  · rw [heig, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  · rw [hper a]
    apply hz (a % l ^ s)
    rw [hU', Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), fun hd => ha ?_⟩
    exact (Nat.dvd_mod_iff (dvd_pow_self l (by omega))).mp hd

end PadicSections.G.Mv
