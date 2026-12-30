import Gln.AnabelianGeometry.PadicSection.Excision.KatzLang
import Gln.AnabelianGeometry.PadicSection.Excision.Ramification
import Gln.AnabelianGeometry.PadicSection.Excision.Residue

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W Z : X.Cover} {v : ValuationSubring X.Ω} {l n : ℕ}
  [Fact l.Prime] {γ : X.Galois} {c : X.Galois → ℚ_[l]}

namespace Frobenius
open TypeTwo (residue_eq_iff residue_ne_zero_iff)
open Ramification (not_dvd_pow)

theorem valuation_eq_one (hn : n ≠ 0) {ζ : X.Ω} (hζ : ζ ^ n = 1) : v.valuation ζ = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le hn).1 (by rw [← map_pow, hζ, map_one])

variable [Algebra (AlgebraicClosure (ZMod p)) (ResidueField v)]

theorem exists_algebraMap_eq (hn : n ≠ 0) {ζ : ResidueField v} (hζ : ζ ^ n = 1) :
    ∃ a, algebraMap (AlgebraicClosure (ZMod p)) _ a = ζ :=
  Residue.exists_algebraMap_eq (.of_pow (Nat.pos_of_ne_zero hn) (hζ ▸ isAlgebraic_one))

theorem mem_of_pow_eq_one (hn : n ≠ 0) {ζ : ResidueField v} (hζ : ζ ^ n = 1) : ζ ∈ residueCurve W v := by
  obtain ⟨a, rfl⟩ := exists_algebraMap_eq hn hζ
  exact algebraMap_mem _ a

theorem residue_mem_iff (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hn : ¬ p ∣ n) {s : v}
    (h1 : v.valuation s = 1) (hs : s.1 ^ n ∈ W) :
    residue v s ∈ residueCurve W v ↔ ∀ σ ∈ decomposition W v, σ s = s := by
  rw [forall_apply_eq_iff hv hW hn (fun h => by simp [h] at h1) hs, mem_residueCurve hW, h1]
  refine ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, residue_eq_iff.1 h.symm⟩, fun ⟨f, hf, h⟩ => ?_⟩
  exact ⟨⟨f, by simpa using sub_mem s.2 (v.mem_of_valuation_le_one _ h.le)⟩, hf,
    (residue_eq_iff.2 h).symm⟩

theorem exists_action (hγ : γ ∈ decomposition Z v) : ∃ δ : RingAut (residueCurve (Z ⊔ X.geometric) v),
    ∀ (j : ℕ) (u : residueCurve (Z ⊔ X.geometric) v) (f g : v), residue v f = u → (γ ^ j) f = g →
      ((δ ^ j) u).1 = residue v g := by
  let γ' : v.decompositionSubgroup X.F := ⟨γ, hγ.2⟩
  have stable (σ : v.decompositionSubgroup X.F) (hσ : σ.1 ∈ Z.fixingSubgroup) (u)
      (hu : u ∈ residueCurve (Z ⊔ X.geometric) v) : σ • u ∈ residueCurve (Z ⊔ X.geometric) v := by
    obtain ⟨f, hf, rfl⟩ := (mem_residueCurve le_sup_right).1 hu
    exact (mem_residueCurve le_sup_right).2 ⟨σ • f, apply_mem_sup hσ hf, rfl⟩
  let δ : RingAut (residueCurve (Z ⊔ X.geometric) v) :=
    (MulSemiringAction.toRingEquiv _ (ResidueField v) γ').restrict _ _ fun u =>
      ⟨stable γ' hγ.1 u, fun h => by simpa using stable γ'⁻¹ (Subgroup.inv_mem _ hγ.1) _ h⟩
  have power (j : ℕ) (u) : ((δ ^ j) u).1 = γ' ^ j • u.1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', mul_smul, ← ih]; rfl
  refine ⟨δ, fun j u f g hf hg => ?_⟩
  rw [power, ← hf]
  exact congrArg (residue v) (show γ' ^ j • f = g from Subtype.ext hg)

theorem ne_one_of_invariant [FiniteDimensional X.F Z] (hv : X.IsTypeTwo v) (hl : p < l)
    (hγ : γ ∈ decomposition Z v) (hpro : IsProElement l γ) (hnon : X.IsNoninertial γ)
    (hc : IsCharacterOn (decomposition (Z ⊔ X.geometric) v) c)
    (h : ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, c (γ⁻¹ * σ * γ) = c σ)
    (h1 : ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, ‖c σ‖ ≤ 1) {τ : X.Galois}
    (hτ : τ ∈ decomposition (Z ⊔ X.geometric) v) : c τ ≠ 1 := fun one => by
  have prime : l.Prime := Fact.out
  have hW : X.geometric ≤ Z ⊔ X.geometric := le_sup_right
  have tame := not_dvd_pow hl.ne'
  have value (j : ℕ) := valuation_apply_of_smul_eq (pow_mem hγ j).2
  let image (j : ℕ) (f : v) : v :=
    ⟨(γ ^ j) f, v.mem_of_valuation_le_one _ ((value j f).trans_le (v.valuation_le_one f))⟩
  obtain ⟨δ, hδ⟩ := exists_action hγ
  have onRoots {n : ℕ} (hn : ¬ p ∣ n) {ζ : X.Ω} (hζ : ζ ^ n = 1) :
      ∃ z : AlgebraicClosure (ZMod p), z ^ n = 1 ∧
        ∀ j a : ℕ, (δ ^ j) (algebraMap _ _ z) = algebraMap _ _ z ^ a → (γ ^ j) ζ = ζ ^ a := by
    have n0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
    have unit := valuation_eq_one (v := v) n0 hζ
    lift ζ to v using v.mem_of_valuation_le_one _ unit.le
    have root : residue v ζ ^ n = 1 := by rw [← map_pow, show ζ ^ n = 1 from Subtype.ext hζ, map_one]
    obtain ⟨z, hz⟩ := exists_algebraMap_eq n0 root
    refine ⟨z, (algebraMap _ (ResidueField v)).injective (by rw [map_pow, hz, root, map_one]),
      fun j a eq => eq_of_pow_eq_of_valuation_lt hv.isPadic hn
        (by rw [← map_pow, pow_right_comm, hζ, map_one, one_pow]) ?_⟩
    rw [map_pow, unit, one_pow]
    refine (residue_eq_iff (a := image j ζ) (b := ζ ^ a)).1 ?_
    rw [← hδ j (algebraMap _ _ z) ζ (image j ζ) hz.symm rfl, eq, map_pow, ← hz]
    rfl
  have pro (u) : ∃ n, (δ ^ l ^ n) u = u := by
    obtain ⟨f, -, hf⟩ := (mem_residueCurve hW).1 u.2
    obtain ⟨n, hn⟩ := (Tendsto.eventually_mem hpro
      ((stabilizer_isOpen_of_isIntegral f.1).mem_nhds (one_mem _))).exists
    exact ⟨n, Subtype.ext ((hδ _ u f f hf hn).trans hf)⟩
  have unramified := isUnramifiedCharacter_of_invariant hv hl hγ hpro hnon hc h
  obtain ⟨m, ζ₀, hm, root₀, moved⟩ := hnon
  obtain ⟨z₀, -, hz₀⟩ := onRoots hm root₀
  obtain ⟨n, bound⟩ := KatzLang.exists_bound (isCurve_residueCurve Z hv) prime hl pro (c₀ := z₀)
    (mt (by simpa only [pow_one] using hz₀ 1 1) moved)
  have n0 := pow_ne_zero (n + 1) prime.ne_zero
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω (l ^ (n + 1))
  obtain ⟨s, unit, hs, kummer⟩ := hc.exists_kummer hv hW hl.ne' h1 hζ.pow_eq_one
  have s0 : s ≠ 0 := fun h => by simp [h] at unit
  lift s to v using v.mem_of_valuation_le_one _ unit.le
  let u : residueCurve (Z ⊔ X.geometric) v :=
    ⟨residue v s ^ l ^ (n + 1), (mem_residueCurve hW).2 ⟨s ^ l ^ (n + 1), hs, map_pow ..⟩⟩
  have u0 : u.1 ≠ 0 := pow_ne_zero _ (residue_ne_zero_iff.2 unit)
  have fixes : KatzLang.FixesClass δ (l ^ (n + 1)) u := fun j a ha => by
    obtain ⟨z, root, hz⟩ := onRoots (tame _) hζ.pow_eq_one
    have twist := hz j a (ha _ (by rw [← map_pow, root, map_one]))
    have invariant (j : ℕ) (σ) (hσ : σ ∈ decomposition (Z ⊔ X.geometric) v) :
        c ((γ ^ j)⁻¹ * σ * γ ^ j) = c σ := by
      induction j with
      | zero => simp
      | succ j ih => rw [← ih, ← h _ (conj_mem_decomposition (pow_mem hγ j) hσ)]; rfl
    have unit' : v.valuation ((γ ^ j) s / s ^ a) = 1 := by
      rw [map_div₀, value, map_pow, unit, one_pow, div_one]
    let t : v := ⟨_, v.mem_of_valuation_le_one _ unit'.le⟩
    refine ⟨⟨residue v t, (residue_mem_iff hv hW (tame (n + 1)) unit' ?_).2 fun σ hσ => ?_⟩,
      Subtype.ext ?_⟩
    · rw [div_pow, ← map_pow, pow_right_comm]
      exact div_mem (apply_mem_sup (pow_mem hγ j).1 hs) (pow_mem hs a)
    · have := congrArg (γ ^ j) (kummer _ (conj_mem_decomposition (pow_mem hγ j) hσ))
      simp only [invariant j σ hσ] at this
      replace this := ((γ ^ j).apply_symm_apply (σ ((γ ^ j) s))).symm.trans this
      rw [map_mul, map_pow, twist, pow_right_comm] at this
      rw [map_div₀, this, map_pow, kummer σ hσ, mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (hζ.ne_zero n0)))]
    · rw [hδ j u (s ^ l ^ (n + 1)) ((s ^ a * t) ^ l ^ (n + 1)) (map_pow ..)
        ((map_pow (γ ^ j) s.1 _).trans (congrArg (· ^ l ^ (n + 1))
          (mul_div_cancel₀ _ (pow_ne_zero a s0)).symm)), map_pow, map_mul, map_pow, mul_pow,
        pow_right_comm]
      rfl
  obtain ⟨r, hr⟩ := bound u (fun h => u0 (congrArg Subtype.val h))
    ((isUnramifiedAt_iff hW n0 unit hs rfl).1 <| unramified.isUnramifiedAt hv hW (tame _) s0 hs
      fun σ hσ h0 => by
        rw [kummer σ hσ, show (⟨c σ, _⟩ : ℤ_[l]) = (0 : ℤ_[l]) from Subtype.ext h0]
        simp) fixes
  replace hr : r.1 ^ l = u := congrArg Subtype.val hr
  have mem : residue v (s ^ l ^ n) ∈ residueCurve (Z ⊔ X.geometric) v := by
    rw [← div_mul_cancel₀ (residue v _) (ne_zero_pow prime.ne_zero (hr ▸ u0) : r.1 ≠ 0)]
    refine mul_mem (mem_of_pow_eq_one prime.ne_zero ?_) r.2
    rw [div_pow, hr, map_pow, ← pow_mul]
    exact div_self u0
  have fixed : τ (s.1 ^ l ^ n) = s.1 ^ l ^ n := (residue_mem_iff hv hW (tame 1) (by simp [unit])
    (by simpa [← pow_mul, ← pow_succ] using hs)).1 mem τ hτ
  have := Fact.mk (Nat.one_lt_pow n.succ_ne_zero prime.one_lt)
  rw [map_pow, kummer τ hτ, show (⟨c τ, _⟩ : ℤ_[l]) = (1 : ℤ_[l]) from Subtype.ext one, map_one,
    ZMod.val_one, pow_one, mul_pow, mul_eq_right₀ (pow_ne_zero _ s0)] at fixed
  exact hζ.pow_ne_one_of_pos_of_lt (pow_ne_zero n prime.ne_zero)
    (Nat.pow_lt_pow_succ prime.one_lt) fixed

end Frobenius

variable [FiniteDimensional X.F Z]

theorem eq_zero_of_invariant (hv : X.IsTypeTwo v) (hl : p < l) (hγ : γ ∈ decomposition Z v)
    (hpro : IsProElement l γ) (hnon : X.IsNoninertial γ) {c : X.Galois → ℚ_[l]}
    (hc : IsCharacterOn (decomposition (Z ⊔ X.geometric) v) c)
    (h : ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, c (γ⁻¹ * σ * γ) = c σ) :
    ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, c σ = 0 := by
  obtain ⟨_⟩ := nonempty_algebra_residueField hv.isPadic
  obtain ⟨τ, hτ, largest⟩ := hc.exists_norm_le
  have zero : c τ = 0 := by_contra fun h0 =>
    Frobenius.ne_one_of_invariant (c := fun σ => c σ / c τ) hv hl hγ hpro hnon
      (Ramification.isCharacterOn_div hc _) (fun σ hσ => by rw [h σ hσ])
      (fun σ hσ => (norm_div ..).trans_le (div_le_one_of_le₀ (largest σ hσ) (norm_nonneg _))) hτ
      (div_self h0)
  simpa [zero] using largest

end MainClauses.AnabelianReciprocity.PadicSection.Excision
