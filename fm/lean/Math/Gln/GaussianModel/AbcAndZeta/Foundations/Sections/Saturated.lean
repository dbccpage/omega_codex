import Gln.ForMathlib.Polynomial.ProjectiveLine.RationalMap
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Filtration

open Polynomial RankModule ValuedModule

namespace ParabolicBundle

variable {K : Type} [Field K] {M N : RankModule K}

section Counts

variable {e : ℕ}

theorem moduleJet_mul_localParameter (s : OnePoint K) (x : Fin e → M.Carrier) :
    letI y := (mulMatrix (localParameter s) e (e + 1)).onTuples M.Carrier x
    moduleJet s y 0 = 0 ∧ ∀ j, moduleJet s y (j + 1) = moduleJet s x j := by
  have shift := jetRow_mul_mulMatrix s (e := e) (n := 1) rfl
  simp_all [moduleJet, ← Matrix.onTuples_mul]

theorem bijective_moduleJet (s : OnePoint K) :
    Function.Bijective fun (x : Fin e → M.Carrier) (j : Fin e) => moduleJet s x j :=
  let ⟨w, right, left⟩ := isUnit_iff_exists.1 (isUnit_jetMatrix s e)
  show Function.Bijective ((jetMatrix s e e).onTuples _) from Function.bijective_iff_has_inverse.2
    ⟨w.onTuples _, fun _ => by simp [← Matrix.onTuples_mul, left],
    fun _ => by simp [← Matrix.onTuples_mul, right]⟩

theorem eq_zero_of_moduleJet_eq_zero (s : OnePoint K) {x : Fin e → M.Carrier}
    (zero : ∀ j < e, moduleJet s x j = 0) : x = 0 :=
  (bijective_moduleJet s).1 (funext fun j => by simpa [moduleJet] using zero j j.2)

theorem dim_map_localParameter (s : OnePoint K) (A : M.Sub (Fin e)) :
    dim (A.map (mulMatrix (localParameter s) e (e + 1))) = dim A := by
  refine dim_map_of_infKer_eq_bot (le_bot_iff.1 fun x hx => Sub.mem_bot.2 ?_)
  apply (bijective_moduleJet s).1
  simp [← (moduleJet_mul_localParameter s x).2, (Sub.mem_infKer.1 hx).2, moduleJet]

theorem infKer_evalMatrix_eq_map_comap (s : OnePoint K) (S : M.Sub (Fin (e + 1))) :
    S.infKer (evalMatrix s _) = (S.comap (mulMatrix (localParameter s) e (e + 1))).map
      (mulMatrix (localParameter s) e (e + 1)) := by
  ext x
  rw [Sub.mem_infKer, Sub.mem_map]
  refine ⟨fun ⟨hx, zero⟩ => ?_, ?_⟩
  ·
    obtain ⟨y, jets⟩ := (bijective_moduleJet s).2 fun j : Fin e => moduleJet s x (j + 1)
    obtain rfl : (mulMatrix (localParameter s) e (e + 1)).onTuples _ y = x := by
      apply (bijective_moduleJet s).1
      simpa [funext_iff, Fin.forall_fin_succ, moduleJet_mul_localParameter] using!
        ⟨(congrFun zero ()).symm, congrFun jets⟩
    exact ⟨y, Sub.mem_comap.2 hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Sub.mem_comap.1 hy, funext fun _ => (moduleJet_mul_localParameter s y).1⟩

theorem dim_eq_dim_comap_add_dim_map_evalMatrix (s : OnePoint K) (A : M.Sub (Fin (e + 1))) :
    dim A = dim (A.comap (mulMatrix (localParameter s) e _)) +
      dim (A.map (evalMatrix s _)) := by
  rw [← dim_map_add_dim_infKer (evalMatrix s _) A, infKer_evalMatrix_eq_map_comap, add_comm,
    dim_map_localParameter]

end Counts

theorem map_evalMatrix_comap_le {s t : OnePoint K} (ne : t ≠ s) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.comap (mulMatrix (localParameter s) e _)).map (evalMatrix t e) ≤ A.map (evalMatrix t _) := by
  grw [← Sub.map_smul_of_isUnit (.mk0 _ (valueAt_localParameter_eq_zero.not.2 ne)),
    ← evalMatrix_mul_mulMatrix (isHomogeneous_localParameter s), ← Sub.map_map,
    (Sub.gc_map_comap _).l_u_le A]

theorem map_evalMatrix_map_substitutionMatrix (φ : RationalMap K) (s : OnePoint K) {m : ℕ}
    (A : M.Sub (Fin m)) :
    (A.map (φ.substitutionMatrix m)).map (evalMatrix s _) = A.map (evalMatrix (φ s) m) := by
  obtain ⟨c, hc, mul_eq⟩ := φ.evalMatrix_mul_substitutionMatrix s m
  rw [Sub.map_map, ← Sub.map_smul_of_isUnit hc.isUnit (evalMatrix (φ s) m)]
  exact congrArg A.map mul_eq

theorem map_evalMatrix_pow_one (S : M.Sub Unit) (s : OnePoint K) :
    (S.pow (Fin 1)).map (evalMatrix s 1) = S :=
  eq_of_le_of_dim_le ((Sub.map_pow_le ..).trans_eq S.pow_unit) <| by
    simpa [dim_of_isEmpty, dim_pow] using
      (dim_eq_dim_comap_add_dim_map_evalMatrix s (S.pow (Fin 1))).le

def IsSaturatedAt (c : ∀ e, M.Sub (Fin e)) (s : OnePoint K) : Prop :=
  ∀ e, (c (e + 1)).comap (mulMatrix (localParameter s) e (e + 1)) = c e

variable {c c' : ∀ e, M.Sub (Fin e)}

namespace IsSaturatedAt

variable {s t : OnePoint K} (hc : IsSaturatedAt c s)
include hc

theorem inf (hc' : IsSaturatedAt c' s) : IsSaturatedAt (c ⊓ c') s :=
  fun e => (Sub.comap_inf ..).trans (congrArg₂ (· ⊓ ·) (hc e) (hc' e))

theorem dim_map_evalMatrix (e : ℕ) :
    dim ((c e).map (evalMatrix s e)) = dim (c e) - dim (c (e - 1)) := by
  cases e with
  | zero => simp [Subsingleton.elim (c 0) ⊥, dim_bot]
  | succ e => simp [dim_eq_dim_comap_add_dim_map_evalMatrix s (c _), hc e]

theorem exists_moduleJet_add_eq {e j : ℕ} {x} (hx : x ∈ c (e + j + 1))
    (vanish : ∀ i < j, moduleJet s x i = 0) :
    ∃ y ∈ c (e + 1), ∀ k, moduleJet s x (k + j) = moduleJet s y k := by
  induction j with
  | zero => exact ⟨x, hx, fun _ => rfl⟩
  | succ j ih =>
    have zero : x ∈ (c _).infKer (evalMatrix s _) :=
      Sub.mem_infKer.2 ⟨hx, funext fun _ => vanish 0 j.succ_pos⟩
    rw [infKer_evalMatrix_eq_map_comap, hc] at zero
    obtain ⟨y, hy, rfl⟩ := Sub.mem_map.1 zero
    simp only [Nat.forall_lt_succ_left, ← add_assoc, moduleJet_mul_localParameter s y] at vanish ⊢
    exact ih hy vanish.2

theorem monotone_map_evalMatrix (ne : t ≠ s) : Monotone fun e => (c e).map (evalMatrix t e) :=
  monotone_nat_of_le_succ fun e => hc e ▸ map_evalMatrix_comap_le ne _

end IsSaturatedAt

end ParabolicBundle
