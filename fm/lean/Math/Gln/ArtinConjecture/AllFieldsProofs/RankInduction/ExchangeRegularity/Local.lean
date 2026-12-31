import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagSmoothness.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalTurnCompatibility
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical
open ArtinAllFieldsProofs.ExchangeFrameAlgebra

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

def turnLoc {R : Type} [CommRing R] (ζ : R) (P : Loc D.K n R) : Loc D.K n R :=
  ⟨P.toPar.swap D, P.t, fun v g => unipotentConj P.t (turnMat D ζ P.t v) (P.c v g)⟩

theorem turnLoc_toLoc {R : Type} [CommRing R] (ζ : R) (P : Sol D.K n R) : (P.turn D ζ).toLoc = turnLoc ζ P.toLoc := rfl

section maps
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')

theorem turnMat_map (ζ : R) (t : Fin n → R) (v) : (turnMat D ζ t v).map f = turnMat D (f ζ) (f ∘ t) v := by
  ext i k
  simp only [turnMat, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp_all <;> (split_ifs <;> simp [map_prod])

theorem turnMat_zero (t : Fin n → R) (v) : turnMat D (0 : R) t v = 1 := by
  ext i k
  simp only [turnMat, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem val_map (g : El n R) (a : ElementCoordinate n) : a.val (g.map f) = f (a.val g) := by
  cases a <;> simp [ElementCoordinate.val, Matrix.sub_apply, Matrix.one_apply, apply_ite f]

theorem val_one (a : ElementCoordinate n) : a.val (1 : El n R) = 0 := by
  cases a <;> simp [ElementCoordinate.val]

theorem turnLoc_map (ζ : R) (P : Loc D.K n R) : (turnLoc ζ P).map f = turnLoc (f ζ) (P.map f) := by
  refine Loc.ext rfl ?_ rfl ?_
  · funext v g i; simp only [turnLoc, Par.swap, Par.map_δ, Loc.map_toPar]
  · funext v g; simp only [turnLoc, Loc.map_c, Loc.map_t]
    rw [map_uconj P.t f, turnMat_map]; rfl

theorem Loc.co_map' (P : Loc D.K n R) (a) : (P.map f).co a = f (P.co a) := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩
  · rfl
  · simp [Loc.co, Par.co]
  · rfl
  · simp only [Loc.co, Loc.map_c]; exact val_map f _ a
end maps

section local_
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem groupElement_map_residue_eq_one (g : El n B) (h : ∀ a : ElementCoordinate n, a.val g ∈ maximalIdeal B) : g.map (residue B) = 1 := by
  refine El.ext ?_ (funext fun j => ?_)
  · ext i k
    have := (residue_eq_zero_iff _).2 (h (.y i k))
    simp only [ElementCoordinate.val, Matrix.sub_apply, map_sub] at this
    simp only [El.map_y, Matrix.map_apply, El.one_y]
    rw [sub_eq_zero] at this; rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · simpa [ElementCoordinate.val] using (residue_eq_zero_iff _).2 (h (.e j))

theorem turnLoc_co_mem (P : Loc D.K n B) (hP : ∀ a, P.co a ∈ maximalIdeal B) {ζ : B} (hζ : ζ ∈ maximalIdeal B) (a) :
    (turnLoc ζ P).co a ∈ maximalIdeal B := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩
  · exact hP (.par .w)
  · exact hP (.par (.δ v g _))
  · exact hP (.t j)
  · rw [← residue_eq_zero_iff]
    show residue B (a.val (unipotentConj P.t (turnMat D ζ P.t v) (P.c v g))) = 0
    rw [← val_map, map_uconj P.t, turnMat_map, (residue_eq_zero_iff _).2 hζ, turnMat_zero, one_unipotentConj,
      groupElement_map_residue_eq_one _ fun a => hP (.c v g a), val_one]

theorem turn_co_mem (P : Sol D.K n B) (hP : ∀ a, P.co a ∈ maximalIdeal B) {ζ : B} (hζ : ζ ∈ maximalIdeal B) (a) :
    (P.turn D ζ).co a ∈ maximalIdeal B := by
  rcases a with a | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩
  · exact turnLoc_co_mem P.toLoc (fun a => hP (.loc a)) hζ a
  · exact hP (.x g a)
  · exact hP (.η v i)
  · rw [← residue_eq_zero_iff]
    show residue B (a.val (groupLaw₂ P.t (P.j v) ⟨turnMat D ζ P.t v, 0⟩)) = 0
    have ht : (residue B) ∘ P.t = 0 := funext fun j => (residue_eq_zero_iff _).2 (hP (.loc (.t j)))
    have h0 : El.map (residue B) (⟨turnMat D ζ P.t v, 0⟩ : El n B) = 1 := by
      refine El.ext ?_ (funext fun j => by simp)
      simp only [El.map_y]; rw [turnMat_map, (residue_eq_zero_iff _).2 hζ, turnMat_zero]; rfl
    rw [← val_map, map_groupMul P.t, h0, groupElement_map_residue_eq_one _ fun a => hP (.j v a), one_groupMul, val_one]
end local_

theorem universalLocal_coord (a) : (uL O D.K n).co a = Ser.X O a := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩
  · rfl
  · simp [uL, Loc.co, Par.co, Loc.of, Par.of]
  · rfl
  · simp [uL, Loc.co, Loc.of, ElementCoordinate.val, ElementCoordinate.of]
  · rfl

theorem universalSolution_coord (a) : (uS O D.K n).co a = Ser.X O a := by
  rcases a with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩) | ⟨g, (⟨i, k⟩ | j)⟩ | ⟨v, i⟩ | ⟨v, (⟨i, k⟩ | j)⟩
  all_goals first | rfl | simp [uS, Sol.co, Sol.of, Loc.co, Loc.of, Par.co, Par.of, ElementCoordinate.val, ElementCoordinate.of]

theorem p_mem' {σ : Type} : (p : Ser O σ) ∈ maximalIdeal (Ser O σ) := by
  have h1 : (p : O) ∈ maximalIdeal O := IsScal.p_mem
  haveI := (AnalyticLocalRing.loc (O := O) (B := Ser O σ))
  rw [← map_natCast (algebraMap O (Ser O σ))]
  exact map_nonunit (algebraMap O (Ser O σ)) _ h1

section xch
variable {k : ℕ}

theorem exchange_eq_shift (i : Fin (k + k + 1 + 1)) : exchangeIndexMap 0 k i = sh ((k + k + 1) / 2 + 1) i := by
  have hk : (k + k + 1) / 2 = k := by omega
  have hi := i.2
  apply Fin.ext
  simp only [exchangeIndexMap, sh, Fin.val_ofNat, exchangeIntervals, hk]
  split_ifs with h1 h2
  · rw [show (i : ℕ) + k + 1 = k + 1 + i by omega]
  · rw [Nat.mod_eq_of_lt (by omega : (i : ℕ) - k - 1 < k + k + 1 + 1),
      show k + 1 + (i : ℕ) = ((i : ℕ) - k - 1) + (k + k + 1 + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · omega

theorem xMat_eq {R : Type} [CommRing R] (ζ : R) (t : Fin (k + k + 1) → R) (v : WildPrime D.K) :
    xMat 0 k (DistinguishedWildPrimes D) ζ t v = turnMat D ζ t v := by
  have hN : (Matrix.of fun i j : Fin (k + k + 1 + 1) => if 0 ≤ j.1 ∧ j.1 ≤ 0 + k ∧ i.1 = j.1 + k + 1 then
        ζ * ∏ l : Fin (k + k + 1) with (0 ≤ l.1 ∧ l.1 ≤ 0 + 2 * k) ∧ ¬ (j.1 ≤ l.1 ∧ l.1 < i.1), t l else 0 : Mat (k + k + 1) R) =
      Matrix.of fun i j => if i.1 = (k + k + 1) / 2 + 1 + j.1 then ζ * ∏ l : Fin (k + k + 1) with ¬ (j.1 ≤ l.1 ∧ l.1 < i.1), t l else 0 := by
    ext i j
    simp only [Matrix.of_apply]
    have hi := i.2
    by_cases hc : i.1 = k + 1 + j.1
    · rw [if_pos (by omega), if_pos (by omega)]
      congr 1
      exact Finset.prod_congr (Finset.filter_congr fun l _ => by have := l.2; omega) fun _ _ => rfl
    · rw [if_neg (by omega), if_neg (by omega)]
  dsimp only [xMat, turnMat]
  rw [hN]

theorem xLoc_eq {R : Type} [CommRing R] (ζ : R) (P : Loc D.K (k + k + 1) R) : xLoc 0 k (DistinguishedWildPrimes D) ζ P = turnLoc ζ P := by
  refine Loc.ext rfl ?_ rfl ?_
  · funext v g i
    simp only [xLoc, turnLoc, xPar, Par.swap]
    split_ifs
    · rw [exchange_eq_shift]
    · rfl
  · funext v g
    simp only [xLoc, turnLoc, xMat_eq]

theorem toLoc_comp_localExchange (e : ℕ) : (toLoc O D.K (k + k + 1)).comp (localExchangeSubstitution O (k + k + 1) 0 k (DistinguishedWildPrimes D) ((p : O) ^ (e + 1))) =
    (turn O D (k + k + 1) e).comp (toLoc O D.K (k + k + 1)) := by
  have ζm : ((p : 𝕃 O D.K (k + k + 1)) ^ (e + 1)) ∈ maximalIdeal _ := Ideal.pow_mem_of_mem _ p_mem' _ (Nat.succ_pos _)
  have ζm' : ((p : 𝒰 O D.K (k + k + 1)) ^ (e + 1)) ∈ maximalIdeal _ := Ideal.pow_mem_of_mem _ p_mem' _ (Nat.succ_pos _)
  have h1 : (uL O D.K (k + k + 1)).map (localExchangeSubstitution O (k + k + 1) 0 k (DistinguishedWildPrimes D) ((p : O) ^ (e + 1))) =
      turnLoc ((p : 𝕃 O D.K (k + k + 1)) ^ (e + 1)) (uL O D.K (k + k + 1)) := by
    rw [localExchangeSubstitution, xLoc_eq, map_pow, map_natCast]
    exact Loc.map_hom (turnLoc_co_mem _ (fun a => by rw [universalLocal_coord]; exact Ser.X_mem a) ζm)
  have h2 : (uS O D.K (k + k + 1)).map (turn O D (k + k + 1) e) = (uS O D.K (k + k + 1)).turn D ((p : 𝒰 O D.K (k + k + 1)) ^ (e + 1)) :=
    Sol.map_hom (turn_co_mem _ (fun a => by rw [universalSolution_coord]; exact Ser.X_mem a) ζm')
  rw [← Loc.hom_map ((toLoc O D.K _).comp (localExchangeSubstitution O (k + k + 1) 0 k (DistinguishedWildPrimes D) ((p : O) ^ (e + 1)))),
    ← Loc.hom_map ((turn O D _ e).comp (toLoc O D.K _))]
  congr 1
  calc (uL O D.K (k + k + 1)).map ⇑((toLoc O D.K _).comp (localExchangeSubstitution O (k + k + 1) 0 k (DistinguishedWildPrimes D) ((p : O) ^ (e + 1))))
      = ((uL O D.K (k + k + 1)).map (localExchangeSubstitution O (k + k + 1) 0 k (DistinguishedWildPrimes D) ((p : O) ^ (e + 1)))).map (toLoc O D.K _) := rfl
    _ = (turnLoc ((p : 𝕃 O D.K (k + k + 1)) ^ (e + 1)) (uL O D.K _)).map ((toLoc O D.K (k + k + 1) : 𝕃 O D.K (k + k + 1) →+* 𝒰 O D.K (k + k + 1))) := by
      rw [h1]; rfl
    _ = turnLoc ((p : 𝒰 O D.K (k + k + 1)) ^ (e + 1)) ((uL O D.K (k + k + 1)).map (toLoc O D.K _)) := by
      rw [turnLoc_map]; simp
    _ = ((uS O D.K (k + k + 1)).turn D ((p : 𝒰 O D.K (k + k + 1)) ^ (e + 1))).toLoc := by rw [map_toLoc]; rfl
    _ = ((uS O D.K (k + k + 1)).map (turn O D _ e)).toLoc := by rw [h2]
    _ = (uL O D.K (k + k + 1)).map ⇑((turn O D _ e).comp (toLoc O D.K _)) := by rw [Sol.map_toLoc, ← map_toLoc]; rfl
end xch

end ArtinAllFieldsProofs.LocalTurnCompatibility
