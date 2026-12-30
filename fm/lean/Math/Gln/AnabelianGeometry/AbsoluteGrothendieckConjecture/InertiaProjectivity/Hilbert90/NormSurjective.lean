import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Hilbert90.KummerGenerator

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_prod_conj_eq_of_kummer_norm {H' H'' : Subgroup (padicInertiaSubgroup p)} (hle : H'' ≤ H') {σ : padicInertiaSubgroup p} (hσ : σ ∈ H')
    {ζ α b : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) (hζF : ζ ∈ InertiaFixedElements₂ p H') (hαF : α ∈ InertiaFixedElements₂ p H'')
    {r : ℕ} (hr : r.Coprime p) (hσα : (σ : padicAbsGaloisGroup p) α = ζ ^ r * α) (hn : Nrm p H' ζ α b) :
    ∃ y ∈ InertiaFixedElements₂ p H'', ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y = b := by
  obtain ⟨g, hg, hprod⟩ := hn
  refine ⟨g.eval α, eval_mem_fixed_field_of_coeff_mem g (fun i => inertiaFixed_antitone hle (hg i)) hαF, ?_⟩
  have hc : ζ ^ r ∈ InertiaFixedElements₂ p H' := Subfield.pow_mem (fixedSubfieldOfSubgroup H') hζF r
  have h1 : ∀ j, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (g.eval α) = g.eval ((ζ ^ r) ^ j * α) := by
    intro j
    rw [galois_apply_eval_of_coeff_fixed (H'.pow_mem hσ j) g hg, pow_apply_eq_pow_mul_of_eigen₂ hσ hc hσα j]
  calc ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (g.eval α)
      = ∏ j ∈ Finset.range p, (fun z => g.eval (z * α)) ((ζ ^ r) ^ j) :=
        Finset.prod_congr rfl fun j _ => h1 j
    _ = ∏ j ∈ Finset.range p, (fun z => g.eval (z * α)) (ζ ^ j) := prod_range_pow_coprime_reindex hζ hr (fun z => g.eval (z * α))
    _ = b := hprod

theorem uniformizer_of_norm_eq {H : Subgroup (padicInertiaSubgroup p)} {π x : PadicAlgebraicClosure p} (hπ : Unif p H π) (hx : x ∈ InertiaFixedElements₂ p H)
    (hn : ‖x‖ = ‖π‖) : Unif p H x :=
  ⟨hx, hn ▸ hπ.2.1, hn ▸ hπ.2.2.1, fun y hy hy0 => by rw [hn]; exact hπ.2.2.2 y hy hy0⟩

theorem root_not {H : Subgroup (padicInertiaSubgroup p)} {π β : PadicAlgebraicClosure p} (hπ : Unif p H π) (hβ : β ^ p = π) :
    β ∉ InertiaFixedElements₂ p H := by
  intro hβF
  have hp := (Fact.out : p.Prime)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hβ
    have := hπ.2.1
    rw [← hβ, norm_zero] at this
    exact lt_irrefl _ this
  obtain ⟨k, hk⟩ := hπ.2.2.2 β hβF hβ0
  have e : ‖π‖ ^ (1 : ℤ) = ‖π‖ ^ (k * (p : ℤ)) := by
    rw [zpow_one, zpow_mul, zpow_natCast, ← hk, ← norm_pow, hβ]
  have h1 : (1 : ℤ) = k * p := zpow_right_injective₀ hπ.2.1 (ne_of_lt hπ.2.2.1) e
  have h2 : (p : ℤ) = 1 := Int.eq_one_of_mul_eq_one_left (by positivity) h1.symm
  have : p = 1 := by exact_mod_cast h2
  exact hp.one_lt.ne' this

theorem exists_prod_conj_eq_mul_zpow {H'' : Subgroup (padicInertiaSubgroup p)} {σ : padicInertiaSubgroup p} {b1 b2 : PadicAlgebraicClosure p}
    (h1 : ∃ y ∈ InertiaFixedElements₂ p H'', ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y = b1)
    (h2 : ∃ y ∈ InertiaFixedElements₂ p H'', ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y = b2) (n : ℤ) :
    ∃ y ∈ InertiaFixedElements₂ p H'', ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y = b1 * b2 ^ n := by
  obtain ⟨y1, hy1, e1⟩ := h1
  obtain ⟨y2, hy2, e2⟩ := h2
  refine ⟨y1 * y2 ^ n, Subfield.mul_mem (fixedSubfieldOfSubgroup H'') hy1 (Subfield.zpow_mem _ hy2 n), ?_⟩
  simp only [map_mul, map_zpow₀, Finset.prod_mul_distrib, Finset.prod_zpow, e1, e2]

variable (p) in
theorem normSurjectiveIndexP_of_residue_and_root (hR : ResidueRepresentativesPDivisible p) (hRo : RootStatement₂ p) : NormOrNormalizerProperty p := by
  intro hD hNU hS hH H' H'' ζ σ hO hle hN hidx hζ hζF hσ hσn b hbF hb0
  have hp := (Fact.out : p.Prime)
  obtain ⟨α, hαF, hα0, hσα, hapF, hαn⟩ := exists_kummer_generator_fixed_field hH hO hle hN hidx hζ hζF hσ hσn
  have hO' : IsOpen (H' : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_mono hle hO
  obtain ⟨π, hπ⟩ := hD H' hO'
  have hπ0 : π ≠ 0 := norm_pos_iff.1 hπ.2.1
  have hσα1 : (σ : padicAbsGaloisGroup p) α = ζ ^ 1 * α := by rw [pow_one]; exact hσα
  have huni : ∀ u, Unif p H' u →
      ∃ y ∈ InertiaFixedElements₂ p H'', ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y = u := by
    intro u hu
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq u hp.pos
    have hβF : β ^ p ∈ InertiaFixedElements₂ p H' := by rw [hβ]; exact hu.1
    have h1 : Nrm p H' ζ β (α ^ p) :=
      hNU hR hRo H' ζ u β (α ^ p) hζ hζF hu hβ hapF (pow_ne_zero _ hα0)
    have h2 : Nrm p H' ζ α (β ^ p) :=
      hS H' ζ β α hζ hζF hβF hapF (root_not hu hβ) hαn h1
    rw [hβ] at h2
    exact exists_prod_conj_eq_of_kummer_norm hle hσ hζ hζF hαF (Nat.coprime_one_left p) hσα1 h2
  obtain ⟨k, hk⟩ := hπ.2.2.2 b hbF hb0
  have hπn0 : ‖π‖ ≠ 0 := norm_ne_zero_iff.2 hπ0
  have hu : Unif p H' (b * π ^ (1 - k)) := by
    refine uniformizer_of_norm_eq hπ (Subfield.mul_mem (fixedSubfieldOfSubgroup H') hbF (Subfield.zpow_mem _ hπ.1 _)) ?_
    rw [norm_mul, norm_zpow, hk, ← zpow_add₀ hπn0]
    simp
  have h := exists_prod_conj_eq_mul_zpow (huni _ hu) (huni π hπ) (k - 1)
  have e : b * π ^ (1 - k) * π ^ (k - 1) = b := by
    rw [mul_assoc, ← zpow_add₀ hπ0]; simp
  rwa [e] at h

end

end AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
