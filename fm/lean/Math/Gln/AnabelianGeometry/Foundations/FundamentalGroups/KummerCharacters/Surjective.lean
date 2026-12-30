import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorValues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k'] [IsAlgClosed k']

def reducedKummerHom {l n : ℕ} [Fact l.Prime] (a : Fin n → Option k')
    (ch : {i : Fin n // i.1 ≠ 2} → MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l]) :
    MarkedLineGaloisGroup l a →* Multiplicative ({i : Fin n // i.1 ≠ 2} → ZMod l) where
  toFun σ := Multiplicative.ofAdd (fun i => PadicInt.toZMod (Multiplicative.toAdd (ch i σ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp
  map_mul' σ τ := by
    apply Multiplicative.toAdd.injective
    funext i
    simp

theorem kummerCharacter_toZMod_surjective {l n : ℕ} [Fact l.Prime] (hl0 : (l : k') ≠ 0)
    (a : Fin n → Option k') (ha : PtNorm a) (z : ℕ → k') (hz : twRoots k' l z)
    (c : {i : Fin n // i.1 ≠ 2} → k') (hc : ∀ i, a i.1 = some (c i))
    (r : {i : Fin n // i.1 ≠ 2} → ℕ → MarkedLineTower l a) (hr0 : ∀ i m, r i m ≠ 0)
    (hrs : ∀ i m, r i (m + 1) ^ l = r i m) (hr00 : ∀ i, r i 0 = tM l a - cM l a (c i))
    (ch : {i : Fin n // i.1 ≠ 2} → MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ i (σ : MarkedLineGaloisGroup l a) m, σ (r i m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch i σ))).val) * r i m) :
    Function.Surjective
      (fun σ : MarkedLineGaloisGroup l a => fun i => PadicInt.toZMod (Multiplicative.toAdd (ch i σ))) := by
  have hl : l.Prime := Fact.out
  have hb := towerBase_ratFunc (k' := k') l hl hl0
  have hex : ∀ j : {i : Fin n // i.1 ≠ 2}, ∃ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k'))
      l (ptS a), twOverSet k' (RatFunc k') {V | OverPt (a j.1) V} _ W.1 ∧
      ∃ si : MarkedLineGaloisGroup l a, twCan z W si := by
    intro j
    obtain ⟨W, hW⟩ := exists_towerPlace_comap_eq (A := AlgebraicClosure (RatFunc k')) (l := l) (ptS a)
      (RatFuncValuations.pl (pointToPlace (a j.1)))
    obtain ⟨si, hsi, -⟩ :=
      (canonical_inertia_generators k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a) hb z hz W).1
    exact ⟨W, ⟨_, (overPt_iff_eq_pointToPlace _ _).2 rfl, hW⟩, si, hsi⟩
  choose W hW si hsi using hex
  have hval : ∀ i j, Multiplicative.toAdd (ch i (si j)) = if i.1 = j.1 then 1 else 0 := fun i j =>
    kummerCharacter_inertiaGenerator_finite a ha z hz i.1 (c i) (hc i) (r i) (hr0 i) (hrs i) (hr00 i) (ch i) (hrel i)
      j.1 (c j) (hc j) (W j) (hW j) (si j) (hsi j)
  set Φ := reducedKummerHom a ch with hΦ
  have hsingle : ∀ j, Multiplicative.ofAdd (Pi.single j (1 : ZMod l)) ∈ Φ.range := by
    intro j
    refine ⟨si j, ?_⟩
    apply Multiplicative.toAdd.injective
    funext i
    show PadicInt.toZMod (Multiplicative.toAdd (ch i (si j))) =
      (Pi.single j (1 : ZMod l) : {i : Fin n // i.1 ≠ 2} → ZMod l) i
    rw [hval, Pi.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, this]
  intro v
  have hv : Multiplicative.ofAdd v ∈ Φ.range := by
    have e1 : ∀ j, (Pi.single j (v j) : {i : Fin n // i.1 ≠ 2} → ZMod l) =
        (v j).val • Pi.single j (1 : ZMod l) := by
      intro j
      funext k
      rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      split_ifs with h
      · subst h; rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · rw [smul_zero]
    have e : v = ∑ j, (v j).val • Pi.single j (1 : ZMod l) := by
      rw [← Finset.sum_congr rfl fun j _ => e1 j]
      exact (Finset.univ_sum_single v).symm
    rw [e, ofAdd_sum]
    exact Subgroup.prod_mem _ fun j _ => by
      rw [ofAdd_nsmul]; exact Subgroup.pow_mem _ (hsingle j) _
  obtain ⟨σ, hσ⟩ := hv
  exact ⟨σ, congrArg Multiplicative.toAdd hσ⟩

end HR
end G
end PadicSections
