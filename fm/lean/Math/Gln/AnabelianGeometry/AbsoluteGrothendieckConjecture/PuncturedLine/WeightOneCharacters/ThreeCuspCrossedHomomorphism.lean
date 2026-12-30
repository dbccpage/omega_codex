import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.WeightOneStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.WeightOneCharacters.ShiftFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.Hilbert90

namespace AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
noncomputable section

theorem tw_prod {G : Type} [Group G] {m : ℕ} (ξ : Fin (m + 3) → G) (h : ∀ c : Fin (m + 3), 3 ≤ c.val → ξ c = 1) :
    rel (g := 0) Fin.elim0 Fin.elim0 ξ = ξ 0 * ξ 1 * ξ 2 := by
  have e : (List.ofFn fun i : Fin m => ξ i.succ.succ.succ).prod = 1 := List.prod_eq_one fun z hz => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    exact h _ (by simp only [Fin.val_succ]; omega)
  simp only [rel, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ, List.prod_cons, e, mul_one, mul_assoc]
  rfl

theorem surfaceRelation_map {G P : Type} [Group G] [Group P] (t : G →* P) {n : ℕ} (ξ : Fin n → G) :
    rel (g := 0) Fin.elim0 Fin.elim0 (fun c : Fin n => t (ξ c)) = t (rel (g := 0) Fin.elim0 Fin.elim0 ξ) := by
  simp only [rel, List.ofFn_zero, List.prod_nil, one_mul, map_list_prod, List.map_ofFn]
  rfl

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} {x : Fin n → F}

theorem tw_uniq (hP : PreAll (g := 0) Fin.elim0 Fin.elim0 x) {P : Type} [Group P] [Finite P] (t t' : F →* P)
    (h : IsLocallyConstant t) (h' : IsLocallyConstant t') (e : ∀ c : Fin n, t (x c) = t' (x c)) : t = t' :=
  (hP.2 P Fin.elim0 Fin.elim0 (fun c : Fin n => t' (x c)) (by rw [surfaceRelation_map, hP.1, map_one])).unique
    ⟨h, fun i => i.elim0, fun i => i.elim0, e⟩ ⟨h', fun i => i.elim0, fun i => i.elim0, fun _ => rfl⟩

theorem exists_three_cusp_crossedHom (p : ℕ) [Fact p.Prime] (hP : PreAll (g := 0) Fin.elim0 Fin.elim0 x) {M : ℕ} [NeZero M]
    (L : F →* Multiplicative (ZMod M)) (hL : IsLocallyConstant L) (ξ : Fin n → ShiftSemidirectProduct M ℤ)
    (h1 : rel (g := 0) Fin.elim0 Fin.elim0 ξ = 1) (h2 : ∀ c : Fin n, shiftProjectionHom (ξ c) = L (x c)) :
    ∃ s : F → ZMod M → ℤ_[p], (∀ j : ZMod M, Continuous fun u : F => s u j) ∧
      (∀ (u v : F) (j : ZMod M), s (u * v) j = s u j + s v (j - (L u).toAdd)) ∧
      ∀ (c : Fin n) (j : ZMod M), s (x c) j = ((ξ c).r j : ℤ) := by
  have ex : ∀ k : ℕ, ∃ t : F →* ShiftSemidirectProduct M (ZMod (p ^ k)), IsLocallyConstant t ∧
      ∀ c : Fin n, t (x c) = twMap (Int.castAddHom (ZMod (p ^ k))) (ξ c) := fun k => by
    obtain ⟨t, a, -, -, b⟩ := (hP.2 (ShiftSemidirectProduct M (ZMod (p ^ k))) Fin.elim0 Fin.elim0
      (fun c : Fin n => twMap (Int.castAddHom (ZMod (p ^ k))) (ξ c)) (by rw [surfaceRelation_map, h1, map_one])).exists
    exact ⟨t, a, b⟩
  choose t t1 t2 using ex
  have tz : ∀ (k : ℕ) (u : F), (t k u).z = (L u).toAdd := fun k u => by
    rw [← tw_uniq hP (shiftProjectionHom.comp (t k)) L ((t1 k).comp shiftProjectionHom) hL fun c => by rw [MonoidHom.comp_apply, t2, ← h2]; rfl]
    rfl
  have tc : ∀ (u : F) (j : ZMod M), ∃ z : ℤ_[p], ∀ k : ℕ, PadicInt.toZModPow k z = (t k u).r j := fun u j =>
    tw_lim _ fun a b hab => by
      rw [← tw_uniq hP ((twMap (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))).toAddMonoidHom).comp (t b)) (t a)
        ((t1 b).comp (twMap (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))).toAddMonoidHom)) (t1 a) fun c => by
          rw [MonoidHom.comp_apply, t2, t2]
          exact ShiftSemidirectProduct.ext (funext fun i => map_intCast (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))) _) rfl]
      rfl
  choose s hs using tc
  refine ⟨s, fun j => tw_cont _ fun k => ?_, fun u v j => PadicInt.ext_of_toZModPow.1 fun k => ?_,
    fun c j => PadicInt.ext_of_toZModPow.1 fun k => ?_⟩
  · simp only [hs]
    exact (t1 k).comp fun z : ShiftSemidirectProduct M (ZMod (p ^ k)) => z.r j
  · rw [map_add, hs, hs, hs, map_mul, tw_mul_r, tz]
  · rw [hs, t2, map_intCast]; rfl

theorem tw_eig (p : ℕ) [Fact p.Prime] : Eig_Cut p := by
  intro F _ _ _ _ _ _ m x M ζ l hP hζ hl ha h0
  let L : F →* Multiplicative (ZMod M) := MonoidHom.mk' (fun u => Multiplicative.ofAdd (l u)) fun u v => by
    rw [ha]; rfl
  have h3 : l (x 0) + l (x 1) + l (x 2) = 0 := by
    have := surfaceRelation_map L x
    rw [hP.1, map_one, tw_prod _ fun c hc => show L (x c) = 1 from congrArg Multiplicative.ofAdd ((h0 c).2 hc)] at this
    exact this
  let ξ : Fin (m + 3) → ShiftSemidirectProduct M ℤ := fun c => ⟨fun j => if c.val = 0 then (if j = 0 then 1 else 0) else
    if c.val = 1 then (if j + l (x 0) = 0 then -1 else 0) else 0, l (x c)⟩
  have ξ2 : ∀ c : Fin (m + 3), 2 ≤ c.val → ∀ j : ZMod M, (ξ c).r j = 0 := fun c hc j => by
    simp only [ξ]; rw [if_neg (by omega), if_neg (by omega)]
  have v2 : (2 : Fin (m + 3)).val = 2 := rfl
  obtain ⟨s, s1, s2, s3⟩ := exists_three_cusp_crossedHom p hP L (hl.comp Multiplicative.ofAdd) ξ (by
    rw [tw_prod ξ fun c hc => ShiftSemidirectProduct.ext (funext (ξ2 c (by omega))) ((h0 c).2 hc)]
    refine ShiftSemidirectProduct.ext (funext fun j => ?_) h3
    rw [tw_mul_r, tw_mul_r, ξ2 2 le_rfl]
    show (if j = 0 then (1 : ℤ) else 0) + (if j - l (x 0) + l (x 0) = 0 then -1 else 0) + 0 = 0
    rw [sub_add_cancel]
    split_ifs <;> rfl) fun _ => rfl
  let i : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hi : Continuous i := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  let w : F → ℂ_[p] := fun u => ∑ j : ZMod M, i (s u j) * ζ ^ j.val
  have wm : ∀ u v : F, w (u * v) = w u + ζ ^ (l u).val * w v := fun u v => by
    simp only [w, s2, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.addRight (l u)) _ _ fun j => ?_).symm
    rw [Equiv.coe_addRight, primitiveRoot_pow_val_add₆ hζ, show (L u).toAdd = l u from rfl, add_sub_cancel_right]
    ring
  have w2 : ∀ c : Fin (m + 3), 2 ≤ c.val → w (x c) = 0 := fun c hc =>
    Finset.sum_eq_zero fun j _ => by rw [s3, ξ2 c hc, Int.cast_zero, map_zero, zero_mul]
  have w0 : w (x 0) = 1 := by
    simp only [w, s3, map_intCast]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [ξ, hj]) (by simp)]
    simp [ξ]
  have hz : ∀ a : ZMod M, a ≠ 0 → ζ ^ a.val ≠ 1 := fun a h e =>
    h ((ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ e) (ZMod.val_lt a)))
  refine ⟨w, continuous_finsetSum _ fun j _ => (hi.comp (s1 j)).mul continuous_const, wm, fun c => ?_, fun h => ?_⟩
  · by_cases hc : 3 ≤ c.val
    · have : ∀ k : ℕ, w (x c ^ (k + 1)) = 0 := fun k => by
        induction k with
        | zero => rw [zero_add, pow_one, w2 c (by omega)]
        | succ k ih => rw [pow_succ', wm, ih, w2 c (by omega), mul_zero, add_zero]
      rw [← M.natPred_add_one]
      exact this _
    · have e1 : l (x c ^ (M : ℕ)) = 0 := by
        show (L (x c ^ (M : ℕ))).toAdd = 0
        rw [map_pow, toAdd_pow]; simp
      have e2 := wm (x c) (x c ^ (M : ℕ))
      rw [← pow_succ', pow_succ, wm, e1, ZMod.val_zero, pow_zero] at e2
      have e3 : (ζ ^ (l (x c)).val - 1) * w (x c ^ (M : ℕ)) = 0 := by linear_combination -e2
      exact (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 (hz _ (mt (h0 c).1 hc)))
  · have e1 : l (x 0 * x 2 * (x 0)⁻¹ * (x 2)⁻¹) = 0 := by
      show (L _).toAdd = 0
      simp only [map_mul, map_inv]
      rw [mul_inv_cancel_comm, mul_inv_cancel]; rfl
    have e2 := wm (x 0 * x 2 * (x 0)⁻¹ * (x 2)⁻¹) (x 2 * x 0)
    rw [show x 0 * x 2 * (x 0)⁻¹ * (x 2)⁻¹ * (x 2 * x 0) = x 0 * x 2 by group, h, e1, wm, wm, w0, w2 2 le_rfl] at e2
    exact hz _ (mt (h0 2).1 (by rw [v2]; omega)) (by simpa using e2.symm)

end
end AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
