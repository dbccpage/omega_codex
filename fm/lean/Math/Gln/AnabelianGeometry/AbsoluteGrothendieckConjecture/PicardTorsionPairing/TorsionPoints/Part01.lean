import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.CharZeroDivisibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.PrimeOrderPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)

theorem ch_adj (hN : Nrm_Cut) (hR : WeilReciprocity₃) (hW : Wd_Cut) (hD : TorsionPairingNondegenerate) (hA : Alg_Cut) (k : Type) [Field k]
    [IsAlgClosed k] (l : ℕ) [hl : Fact l.Prime] (h0 : (l : k) ≠ 0) (hv : ∀ (Y : Cv k) (z : J Y), ∃ w : J Y, l • w = z)
    (X : Cv k) : ∃ B : RationalTateModule l (J X) →ₗ[ℚ_[l]] RationalTateModule l (J X) →ₗ[ℚ_[l]] ℚ_[l],
    (∀ u : RationalTateModule l (J X), B u u = 0 ∧ (u ∈ IntegralTateLattice l (J X) ↔ ∀ w ∈ IntegralTateLattice l (J X), ‖B u w‖ ≤ 1)) ∧
    ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ → ∀ u w : RationalTateModule l (J X),
      B (RationalTateModuleMap l (aJ σ) u) (RationalTateModuleMap l (aJ σ) w) = (((cyclotomicCharacter k l τ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) * B u w := by
  obtain ⟨e, e1, e2, e3⟩ := hW hR k X
  obtain ⟨B, b1, b2⟩ := hA k l (J X) e h0 e1 (hv X) fun x hx hlx => by
    obtain ⟨y, ζ, h1, h2, h3⟩ := hD hN hR k l hl.out h0 hv X x hx hlx
    exact ⟨y, h1, by rw [e2 l x y ζ hl.out.one_le h2]; exact h3⟩
  exact ⟨B, b1, fun τ σ h => b2 τ (aJ σ) (e3 τ σ h)⟩

theorem torsionPoints_lemma1 (hN : Nrm_Cut) (hR : WeilReciprocity₃) (hW : Wd_Cut) (hD : TorsionPairingNondegenerate) (hA : Alg_Cut) : PicZeroTheorems.WeilPairingCharZero :=
  fun k _ _ _ l hl X => ch_adj hN hR hW hD hA k l (Nat.cast_ne_zero.2 hl.out.ne_zero)
    (fun Y => picZeroDivisibleCharZero_holds k Y l hl.out.one_le) X

theorem torsionPoints_lemma4 (hR : RiemannRochFunctionField) (hZ : ClassNumbersFromZetaFunction) (hH : FrobeniusFixedClassCount) (hP : Pad_Cut) (hG : Grp_Cut) (p : ℕ) [hp : Fact p.Prime]
    (X : Cv (Fb p)) (g : ℕ) (hg : IsRiemannGenus (Fb p) X.F g) (l : ℕ) (hl : l.Prime) (hne : ¬ p ∣ l) :
    ({x : J X | l • x = 0}.ncard = l ^ (2 * g) ∧ ∀ (m : ℕ) (x : J X), l ^ m • x = 0 → ∃ y : J X, l • y = x) ∧
      ∀ x : J X, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨n, φ, s, h0, h1, h2, h3, h4, h5⟩ := hH hR hZ p X g (PadicAlgCl l) hg
  obtain ⟨j, j1, j2⟩ := hP l s (p ^ n) (fun r => {x : J X | (φ ^ r) x = x}.ncard)
    (fun h => hne (((Nat.prime_dvd_prime_iff_eq hl hp.out).1 (hl.dvd_of_dvd_pow h)) ▸ dvd_rfl)) h2 h3
    fun r hr => (h5 r hr).2
  obtain ⟨t1, t2⟩ := (picTorsionPairing_Dic (Fb p) X l (2 * g)).1 fun r f f1 f2 => ClassGroupPTorsion.picardPRankBoundFiniteField_holds l p X.F g r f hg f1 f2
  refine ⟨hG (J X) l (2 * g) j φ h0 hl j1 (fun r hr => (h5 r hr).1) t1 t2 (h1 ▸ j2), fun x => ?_⟩
  obtain ⟨r, r1, r2⟩ := h4 x
  let U : AddSubgroup (J X) := AddMonoidHom.eqLocus (φ ^ r : AddMonoid.End (J X)) (AddMonoidHom.id (J X))
  have : Finite U := (h5 r r1).1
  exact ⟨Nat.card U, Nat.card_pos.ne', congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, r2⟩ : U)))⟩

theorem torsionPoints_lemma2 (hR : RiemannRochFunctionField) (hZ : ClassNumbersFromZetaFunction) (hH : FrobeniusFixedClassCount) (hP : Pad_Cut) (hG : Grp_Cut) : PicZeroTheorems.PicZeroTorsionCountCharP := by
  intro p _ X g n hg hn
  refine torsion_count_of_prime_torsion_count (J X) _ n (Nat.pos_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero)) fun l hl hd =>
    (torsionPoints_lemma4 hR hZ hH hP hG p X g hg l hl fun h => hn ((CharP.cast_eq_zero_iff (Fb p) p n).2 (h.trans hd))).1

theorem torsionPoints_lemma3 (hR : RiemannRochFunctionField) (hZ : ClassNumbersFromZetaFunction) (hH : FrobeniusFixedClassCount) (hP : Pad_Cut) (hG : Grp_Cut) : PicZeroDivisiblePrimeToP := by
  intro p _ X n hn
  obtain ⟨g, hg, -⟩ := ClassGroupPTorsion.riemannRochLargeDegree_holds₂ (Fb p) X.F
  refine exists_nsmul_eq_of_forall_prime_dvd n (Nat.pos_of_ne_zero (by rintro rfl; exact hn (dvd_zero p))) fun l hl hd x => ?_
  obtain ⟨h1, h2⟩ := torsionPoints_lemma4 hR hZ hH hP hG p X g hg l hl fun h => hn (h.trans hd)
  obtain ⟨m, m1, m2⟩ := h2 x
  exact exists_nsmul_eq_of_torsion_of_primary_divisible hl h1.2 m1 m2

end AbsoluteGrothendieck.PicTorsionPairing
