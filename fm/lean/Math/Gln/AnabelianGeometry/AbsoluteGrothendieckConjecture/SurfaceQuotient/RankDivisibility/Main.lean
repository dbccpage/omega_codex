import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.Depth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.InducedModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.SemilinearRank

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open Module RingTheory.Sequence
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def actionOnStableSubmodule {G : Type} [Group G] {S : Type} [CommRing S] {F : Type} [AddCommGroup F] [Module S F]
    (τ : G →* AddMonoid.End F) (K : Submodule S F) (hK : ∀ y : G, ∀ x ∈ K, τ y x ∈ K) : G →* AddMonoid.End K where
  toFun y := AddMonoidHom.mk' (fun x : K => ⟨τ y x, hK y x x.2⟩) fun a b => Subtype.ext (map_add (τ y) _ _)
  map_one' := AddMonoidHom.ext fun x => Subtype.ext (by
    change τ 1 x = x
    rw [map_one]
    rfl)
  map_mul' a b := AddMonoidHom.ext fun x => Subtype.ext (by
    change τ (a * b) x = τ a (τ b x)
    rw [map_mul]
    rfl)

theorem index_dvd_rank : Div_Cut p := by
  intro G _ S _ _ _ _ W Z θ κ xs hc hn hZW ⟨k, hk⟩ hch hreg hm hsp h1 h2
  have hi : W.index ≠ 0 := fun h0 => pow_ne_zero k (Fact.out : p.Prime).ne_zero
    (by rw [← hk, ← Subgroup.relIndex_mul_index hZW, h0, mul_zero])
  haveI : Finite (G ⧸ W) := Nat.finite_of_card_ne_zero hi
  letI := Fintype.ofFinite (G ⧸ W)
  have key : ∀ (j n : ℕ), n + j = xs.length → ∀ (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M]
      (τ : G →* AddMonoid.End M), IsSemilinearAction₂ W θ κ τ → isWeaklyRegularTake xs n M → W.index ∣ finrank S M := by
    intro j
    induction j with
    | zero =>
      intro n hj M _ _ _ τ hτ hd
      obtain rfl : n = xs.length := hj
      haveI := free_of_isWeaklyRegularTake_length hm hd
      exact index_dvd_finrank_of_card_quotient hc hτ hn hZW hk hch (by rw [hsp]; exact h1) h2
    | succ j ih =>
      intro n hj M _ _ _ τ hτ hd
      obtain ⟨r, Φ, hΦ, heq⟩ := exists_equivariant_surjective_from_induced hc hi M τ hτ
      let e := LinearEquiv.ofBijective _ (inducedModuleCosetEval_bijective (κ := κ) hc.1 r)
      haveI : Module.Finite S (inducedSemilinearModule κ r) := Module.Finite.equiv e.symm
      haveI : Module.Free S (inducedSemilinearModule κ r) := Module.Free.of_equiv e.symm
      have hF : IsWeaklyRegular (inducedSemilinearModule κ r) xs :=
        ((TensorProduct.lid S (inducedSemilinearModule κ r)).isWeaklyRegular_congr xs).1 hreg.1.isWeaklyRegular_rTensor
      have hr : finrank S (inducedSemilinearModule κ r) = W.index * r := by
        rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
          ← Nat.card_eq_fintype_card]
        rfl
      have hK : ∀ y : G, ∀ x ∈ LinearMap.ker Φ, inducedSemilinearAction hc r y x ∈ LinearMap.ker Φ := fun y x hx => by
        rw [LinearMap.mem_ker, heq, LinearMap.mem_ker.1 hx, map_zero]
      have hs := tau_semilinear hc r
      have h3 := ih (n + 1) (by omega) (LinearMap.ker Φ) (actionOnStableSubmodule (inducedSemilinearAction hc r) _ hK)
        ⟨fun y a m => Subtype.ext (hs.1 y a m), fun w m => Subtype.ext (hs.2 w m)⟩
        (isWeaklyRegularTake_succ_of_exact (Submodule.injective_subtype _) hΦ (LinearMap.exact_subtype_ker_map Φ) hF hd)
      have h4 := (LinearMap.ker Φ).finrank_quotient_add_finrank
      rw [(Φ.quotKerEquivOfSurjective hΦ).finrank_eq, hr] at h4
      exact (Nat.dvd_add_left h3).1 (h4 ▸ Dvd.intro r rfl)
  intro M _ _ _ τ hτ
  exact key xs.length 0 (zero_add _) M τ hτ fun i _ h => absurd h (Nat.not_lt_zero i)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
