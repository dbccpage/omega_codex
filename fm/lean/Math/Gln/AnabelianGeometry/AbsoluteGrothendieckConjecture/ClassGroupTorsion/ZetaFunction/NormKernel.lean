import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Norm

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {X : Type}

theorem pow_dvd_card_of_independent_torsion (p : ℕ) (hp : 1 ≤ p) {G : Type} [AddCommGroup G] (ρ : ℕ) (d : Fin ρ → G) (hd : ∀ i : Fin ρ, p • d i = 0)
    (hI : ∀ a : Fin ρ → ℕ, ∑ i : Fin ρ, a i • d i = 0 → ∀ i : Fin ρ, p ∣ a i) : p ^ ρ ∣ Nat.card G := by
  have : NeZero p := ⟨by omega⟩
  let f : Fin ρ → ZMod p →+ G := fun i => ZMod.lift p ⟨zmultiplesHom G (d i), by simpa using hd i⟩
  have hf : ∀ (i : Fin ρ) (n : ℕ), f i (n : ZMod p) = n • d i := fun i n => by
    rw [← Int.cast_natCast, ZMod.lift_coe]; simp
  let φ : (Fin ρ → ZMod p) →+ G := ∑ i : Fin ρ, (f i).comp (Pi.evalAddMonoidHom (fun _ : Fin ρ => ZMod p) i)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 : ∑ i : Fin ρ, (a i).val • d i = 0 := by
      rw [← ha, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hf, ZMod.natCast_zmod_val]; rfl
    ext i
    rw [← ZMod.natCast_zmod_val (a i)]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (hI _ h1 i)
  have := AddSubgroup.card_dvd_of_injective φ hinj
  simpa using this

theorem pow_dvd_card_ker_invariantClassNorm (p : ℕ) (hp : 1 ≤ p) (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (hdg : ∀ E ∈ Pr, dg E = 0)
    (hPr : ∀ E ∈ Pr, Finsupp.equivMapDomain τ E ∈ Pr) (ρ : ℕ) (D : Fin ρ → X →₀ ℤ)
    (hD : ∀ i : Fin ρ, Inv τ (D i) ∧ p • D i ∈ Pr)
    (hI : ∀ a : Fin ρ → ℕ, ∑ i : Fin ρ, a i • D i ∈ Pr → ∀ i : Fin ρ, p ∣ a i) :
    p ^ ρ ∣ Nat.card (invariantClassNorm τ Pr hPr p).ker := by
  have h0 : ∀ i : Fin ρ, dg (D i) = 0 := fun i => by
    have := hdg _ (hD i).2
    rw [zetaNorm_degree_nsmul] at this
    exact (mul_eq_zero.1 this).resolve_left (by omega)
  have h1 : ∀ i : Fin ρ, QuotientAddGroup.mk' Pr (p • D i) = 0 := fun i =>
    (QuotientAddGroup.eq_zero_iff _).2 (hD i).2
  let c : Fin ρ → InvariantDegreeZeroClasses (τ ^ p) Pr := fun i => ⟨_, D i, ⟨invariant_perm_pow (hD i).1 p, h0 i⟩, rfl⟩
  have hc : ∀ i : Fin ρ, c i ∈ (invariantClassNorm τ Pr hPr p).ker := fun i => by
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    rw [N_mk τ Pr hPr p (c i) (D i) rfl, divisorNorm_of_invariant p (hD i).1]
    exact h1 i
  let ι : (invariantClassNorm τ Pr hPr p).ker →+ (X →₀ ℤ) ⧸ Pr := (InvariantDegreeZeroClasses (τ ^ p) Pr).subtype.comp (invariantClassNorm τ Pr hPr p).ker.subtype
  have hι : ∀ i : Fin ρ, ι ⟨c i, hc i⟩ = QuotientAddGroup.mk' Pr (D i) := fun _ => rfl
  refine pow_dvd_card_of_independent_torsion p hp ρ (fun i => ⟨c i, hc i⟩) (fun i => ?_) fun a ha => hI a ?_
  · apply Subtype.ext
    apply Subtype.ext
    change ι (p • ⟨c i, hc i⟩) = 0
    rw [map_nsmul, hι, ← map_nsmul, h1]
  · have := congrArg ι ha
    rw [map_sum, map_zero] at this
    simp only [map_nsmul, hι] at this
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' Pr _ = 0
    rw [map_sum]
    simpa only [map_nsmul] using this

end
end AbsoluteGrothendieck.ClassGroupPTorsion
