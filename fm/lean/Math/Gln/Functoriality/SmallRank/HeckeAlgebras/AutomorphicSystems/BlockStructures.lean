import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.TameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems

theorem exists_blocks {s a : ℕ} (n : Fin s → ℕ) (hpos : ∀ j, 0 < n j) (hsum : ∑ j, n j = a) :
    ∃ β : SymplecticTransfer.Blocks a, β.r = s ∧ ∀ j : Fin s, AutomorphicTensorProduct.sz β j = n j := by
  let c : Composition a := ⟨List.ofFn n, fun {i} hi => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hi
      exact hpos j, by rw [List.sum_ofFn]; exact hsum⟩
  have hlen : c.length = s := by simp [c, Composition.length]
  have hmono : Monotone c.index := fun i i' h => by
    by_contra hc
    have h1 : c.index i' < c.index i := not_le.1 hc
    have h2 : c.sizeUpTo ((c.index i' : ℕ) + 1) ≤ c.sizeUpTo (c.index i : ℕ) :=
      c.monotone_sizeUpTo (Nat.succ_le_of_lt (Fin.lt_def.1 h1))
    have h3 := c.sizeUpTo_index_le i
    have h4 : (i' : ℕ) < c.sizeUpTo ((c.index i' : ℕ) + 1) := by simpa using c.lt_sizeUpTo_index_succ i'
    have h5 : (i : ℕ) ≤ i' := h
    omega
  have exists_place_above₆ : ∀ j : Fin c.length, (Finset.univ.filter fun i => c.index i = j).card = c.blocksFun j := fun j => by
    have : (Finset.univ.filter fun i => c.index i = j) = Finset.univ.map (c.embedding j).toEmbedding := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro rfl
        exact ⟨c.invEmbedding i, c.embedding_comp_inv i⟩
      · rintro ⟨x, rfl⟩
        exact c.index_embedding j x
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨c.length, c.index, hmono, fun j => ⟨c.embedding j ⟨0, c.one_le_blocksFun j⟩, c.index_embedding j _⟩⟩, hlen,
    fun j => ?_⟩
  have hj : (j : ℕ) < c.length := by rw [hlen]; exact j.2
  have e := exists_place_above₆ ⟨j, hj⟩
  have e2 : c.blocksFun ⟨j, hj⟩ = n j := by
    simp [c, Composition.blocksFun]
  rw [e2] at e
  rw [← e]
  unfold AutomorphicTensorProduct.sz
  congr 1
  ext i
  simp [Fin.ext_iff]

variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem residueCard_eq_absNorm₆ {w : Pl K} {P : Ideal Zb} (h : Ov w P) : TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := by
  simp only [TameTaylorWilesSystems.residueFieldCard₃, Ideal.absNorm_apply, Submodule.cardQuot_apply, h.2]

theorem loc_data (ha : 0 < a) {D : Set (Ideal Zb)} {ρb : Rep a (kl l)} {Y : PolarisedDeformation.TameTypeData l a} (hY : Y.Ok K D ρb)
    (w : Pl K) : ∃ (β : SymplecticTransfer.Blocks a) (χ : Fin a → Fv w → Ql l) (ζ : Ql l) (N : ℕ), ζ ^ l ^ N = 1 ∧
      (∀ j, IsTameChar w (χ j)) ∧ (∀ j y, ∃ n : ℕ, χ j y = ζ ^ n) ∧ ∀ P ∈ Y.T, Ov w P → β.r = Y.s P ∧
        (∀ j : Fin (Y.s P), AutomorphicTensorProduct.sz β j = Y.n P j) ∧
        ∀ (j : Fin (Y.s P)) (h : (j : ℕ) < a), χ ⟨j, h⟩ (rc w P (Y.τ P)) = Y.c P j := by
  by_cases hw : ∃ P ∈ Y.T, Ov w P
  · obtain ⟨P, hP, hov⟩ := hw
    obtain ⟨β, h1, h2⟩ := exists_blocks (Y.n P) (hY.pos P hP) (hY.sum P hP)
    obtain ⟨χ, ζ, N, hζ, ht, hv, hc⟩ := exists_chars hov (hY.gen P hP) (Y.c P) fun j => by
      rw [← residueCard_eq_absNorm₆ hov]; exact hY.root P hP j
    refine ⟨β, fun j => if h : (j : ℕ) < Y.s P then χ ⟨j, h⟩ else fun _ => 1, ζ, N, hζ, fun j => ?_, fun j y => ?_,
      fun P' hP' hov' => ?_⟩
    · by_cases h : (j : ℕ) < Y.s P
      · simpa only [dif_pos h] using ht _
      · simpa only [dif_neg h] using UnitaryFormTowers.isTameChar_one
    · by_cases h : (j : ℕ) < Y.s P
      · simpa only [dif_pos h] using hv _ y
      · simp only [dif_neg h]; exact ⟨0, by simp⟩
    · obtain rfl : P = P' := hY.reps.2 P hP P' hP' (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov hov'))
      refine ⟨h1, h2, fun j h => ?_⟩
      simp only [dif_pos j.2]
      exact hc j
  · refine ⟨⟨1, fun _ => 0, monotone_const, fun i => ⟨⟨0, ha⟩, Subsingleton.elim _ _⟩⟩, fun _ _ => 1, 1, 0, by simp,
      fun _ => UnitaryFormTowers.isTameChar_one, fun _ _ => ⟨0, by simp⟩, fun P hP hov => absurd ⟨P, hP, hov⟩ hw⟩

end HeckeEigensystems
end TameTaylorWilesSystems
