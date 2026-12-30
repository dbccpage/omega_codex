import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative PadicInt Function ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D]
theorem l3_f2 [Pf D] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 D) (z : Fin 3) : AbsoluteGenusZero.IsFreeProPOn p ⊤ (fun i : Option Unit => T.c (z.succAbove (i.elim 0 fun _ => 1)) (ofAdd 1)) := by
  have k := (AbsoluteGenusZero.layersGenusZero_holds p 0 D T ⊤ .top).2.1
  have e := AbsoluteGenusZero.isFreeProPOn_reindex_iff (p := p) (O := (⊤ : Subgroup D)) (fun i : Option Unit => AbsoluteGenusZero.standardCusp T (z.succAbove (i.elim 0 fun _ => 1))) (fun i j h => by
    have := Fin.succAbove_right_injective (AbsoluteGenusZero.l0_inj (r := 0) T h)
    rcases i with _ | i <;> rcases j with _ | j <;> simp_all) ((Finset.univ.image (AbsoluteGenusZero.standardCusp T)).erase (AbsoluteGenusZero.standardCusp T z)) (fun c => by
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨n, j, rfl⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := z) (fun h => n (h ▸ rfl))
      fin_cases k
      exacts [⟨none, rfl⟩, ⟨some (), rfl⟩]
    · rintro ⟨i, rfl⟩
      exact ⟨fun h => Fin.succAbove_ne _ _ (AbsoluteGenusZero.l0_inj (r := 0) T h), _, rfl⟩) (AbsoluteGenusZero.gn ⊤)
  have := e.1 (k.free _ (AbsoluteGenusZero.isCuspTransversal_standardCusp (r := 0) T) (AbsoluteGenusZero.standardCusp T z) (by simp))
  simpa only [AbsoluteGenusZero.generator_top_standardCusp] using this
theorem l3_val {Λ : D →* Multiplicative ℤ_[p]} (c : Continuous Λ) (φ : Multiplicative ℤ_[p] →ₜ* D) (t : ℤ_[p]) : toAdd (Λ (φ (ofAdd t))) = t * toAdd (Λ (φ (ofAdd 1))) :=
  l3_lin (f := fun t => toAdd (Λ (φ (ofAdd t)))) (continuous_toAdd.comp (c.comp (φ.continuous_toFun.comp continuous_ofAdd))) (fun s t => by simp [ofAdd_add]) t
theorem padicLine_natCast_eq_pow (φ : Multiplicative ℤ_[p] →ₜ* D) (n : ℕ) : φ (ofAdd (n : ℤ_[p])) = φ (ofAdd 1) ^ n := by
  rw [← nsmul_one, ofAdd_nsmul, map_pow]
theorem l3_fN [Pf D] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 D) (z : Fin 3) {Λ : D →* Multiplicative ℤ_[p]} (c : Continuous Λ) (hA : Λ (T.c (z.succAbove 0) (ofAdd 1)) = ofAdd 1) (hB : Λ (T.c (z.succAbove 1) (ofAdd 1)) = 1) :
    AbsoluteGenusZero.IsFreeProPOn p (l3_N Λ) fun i : Option (Unit × Fin (p ^ 1)) => i.elim (T.c (z.succAbove 0) (ofAdd 1) ^ p ^ 1) fun j =>
      T.c (z.succAbove 0) (ofAdd 1) ^ j.2.1 * T.c (z.succAbove 1) (ofAdd 1) * (T.c (z.succAbove 0) (ofAdd 1) ^ j.2.1)⁻¹ := by
  let t : (⊤ : Subgroup D) →* Multiplicative (ZMod (p ^ 1)) := MonoidHom.mk' (fun y => ofAdd (toZModPow 1 (toAdd (Λ y.1)))) fun x y => by
    simp [ofAdd_add]
  have lc : IsLocallyConstant t := ((AbsoluteGenusZero.isLocallyConstant_toZModPow₅ 1).comp_continuous (continuous_toAdd.comp (c.comp continuous_subtype_val))).comp ofAdd
  have km : ∀ x : (⊤ : Subgroup D), x ∈ t.ker ↔ (p : ℤ_[p]) ∣ toAdd (Λ x.1) := fun x => by
    rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton, ← ker_toZModPow]; rfl
  exact AbsoluteGenusZero.fs_holds p 1 D Unit ⊤ (l3_N Λ) (fun i => T.c (z.succAbove (i.elim 0 fun _ => 1)) (ofAdd 1)) t (l3_f2 T z) lc (fun i y e => by
    show ofAdd (toZModPow 1 (toAdd (Λ y.1))) = _
    rw [e]
    rcases i with _ | i
    · simp [hA]
    · simp [hB]) (Subgroup.ext fun d => ⟨fun h => ⟨⟨d, trivial⟩, (km _).2 h, rfl⟩, by
      rintro ⟨x, h, rfl⟩
      exact (km _).1 h⟩)
theorem exists_surfaceGroup_on_open_kernel [IsTopologicalGroup D] {N : Subgroup D} (o : IsOpen (N : Set D)) (pro : ∀ U : OpenSubgroup D, ∃ e, U.toSubgroup.index = p ^ e) (cA cB cZ : Multiplicative ℤ_[p] →ₜ* D) (g : D)
    (F : AbsoluteGenusZero.IsFreeProPOn p N fun i : Option (Unit × Fin (p ^ 1)) => i.elim (cA (ofAdd 1) ^ p ^ 1) fun j => cA (ofAdd 1) ^ j.2.1 * cB (ofAdd 1) * (cA (ofAdd 1) ^ j.2.1)⁻¹)
    (R : cB (ofAdd 1) * cA (ofAdd 1) = g * (cZ (ofAdd 1))⁻¹ * g⁻¹) (mA : ∀ t : ℤ_[p], cA (ofAdd (p * t)) ∈ N) (mB : ∀ (k : ℕ) (t : ℤ_[p]), cA (ofAdd 1) ^ k * cB (ofAdd t) * (cA (ofAdd 1) ^ k)⁻¹ ∈ N)
    (mZ : ∀ t : ℤ_[p], g * cZ (ofAdd (p * t)) * g⁻¹ ∈ N) {l : ℕ} (hp : p = l + 2) :
    ∃ T' : CuspidalExtension.ProPSurfaceGroup p 0 (l + 3 + 1) N, (∀ k : Fin (l + 3 + 1), k.1 < p → ∀ t, (T'.c k t : D) = cA (ofAdd 1) ^ k.1 * cB t * (cA (ofAdd 1) ^ k.1)⁻¹) ∧
      (∀ k : Fin (l + 3 + 1), k.1 = p → ∀ t, (T'.c k t : D) = cA (ofAdd (p * toAdd t))) ∧ ∀ k : Fin (l + 3 + 1), k.1 = p + 1 → ∀ t, (T'.c k t : D) = g * cZ (ofAdd (p * toAdd t)) * g⁻¹ := by
  let c' : Fin (l + 3 + 1) → Multiplicative ℤ_[p] →ₜ* N := fun k => if k.1 < p then l3_mk N cB 1 (cA (ofAdd 1) ^ k.1) (fun t => by simpa using mB k.1 t)
    else if k.1 = p then l3_mk N cA p 1 (fun t => by simpa using mA t) else l3_mk N cZ p g mZ
  have s1 : ∀ k : Fin (l + 3 + 1), k.1 < p → ∀ t, (c' k t : D) = cA (ofAdd 1) ^ k.1 * cB t * (cA (ofAdd 1) ^ k.1)⁻¹ := fun k h t => by
    simp only [c', if_pos h]
    show _ * cB (ofAdd (1 * toAdd t)) * _ = _
    rw [one_mul, ofAdd_toAdd]
  have s2 : ∀ k : Fin (l + 3 + 1), k.1 = p → ∀ t, (c' k t : D) = cA (ofAdd (p * toAdd t)) := fun k h t => by
    simp only [c', if_neg (not_lt.2 h.ge), if_pos h]
    show 1 * cA _ * 1⁻¹ = _
    simp
  have s3 : ∀ k : Fin (l + 3 + 1), k.1 = p + 1 → ∀ t, (c' k t : D) = g * cZ (ofAdd (p * toAdd t)) * g⁻¹ := fun k h t => by
    simp only [c', if_neg (show ¬ k.1 < p by omega), if_neg (show ¬ k.1 = p by omega)]
    rfl
  have one : (List.ofFn fun i => c' i (ofAdd 1)).prod = 1 := by
    refine N.subtype_injective ?_
    rw [map_list_prod, List.map_ofFn, N.subtype.map_one, List.ofFn_succ', List.ofFn_succ']
    simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, Function.comp, Subgroup.subtype_apply]
    rw [show (fun i : Fin (l + 2) => (c' i.castSucc.castSucc (ofAdd 1) : D)) = fun i => cA (ofAdd 1) ^ i.1 * cB (ofAdd 1) * (cA (ofAdd 1) ^ i.1)⁻¹ from
      funext fun i => s1 _ (by simp only [Fin.val_castSucc]; omega) _, s2 (Fin.last (l + 2)).castSucc (by simp [hp]), s3 (Fin.last (l + 3)) (by simp [hp]), toAdd_ofAdd, mul_one, padicLine_natCast_eq_pow, padicLine_natCast_eq_pow,
      show cA (ofAdd 1) ^ p = cA (ofAdd 1) ^ (l + 2) from congrArg _ hp, prod_conj_pow_mul_pow_eq_mul_pow, R, conj_pow, inv_pow, ← hp]
    group
  refine ⟨⟨Fin.elim0, Fin.elim0, c', l3_pro o pro, by rw [AbsoluteGenusZero.l0_rel]; exact one, fun G _ _ hG u v w hw => ?_⟩, s1, s2, s3⟩
  rw [AbsoluteGenusZero.l0_rel, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at hw
  have lt1 : ∀ j : Fin (p ^ 1), j.1 < l + 3 + 1 := fun j => by have := lt_of_lt_of_eq j.2 (pow_one p); omega
  obtain ⟨t, ⟨lc, ht⟩, hu⟩ := F.2 G hG (fun i => i.elim (w ⟨p, by omega⟩) fun j => w ⟨j.2.1, lt1 j.2⟩)
  have v1 : ∀ k : Fin (l + 3 + 1), k.1 ≤ p → t (c' k (ofAdd 1)) = w k := fun k hk => by
    rcases hk.lt_or_eq with h | h
    · exact ht (some ((), ⟨k.1, by rwa [pow_one]⟩)) _ (s1 k h _)
    · exact (ht none _ ((s2 k h _).trans (by rw [toAdd_ofAdd, mul_one, padicLine_natCast_eq_pow, pow_one]; rfl))).trans (congrArg w (Fin.ext h.symm))
  have v2 : ∀ k, t (c' k (ofAdd 1)) = w k := fun k => by
    by_cases h : k.1 ≤ p
    · exact v1 k h
    obtain rfl : k = Fin.last _ := Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
    have e := congrArg t one
    rw [map_list_prod, List.map_ofFn, t.map_one, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at e
    rw [show (fun i : Fin (l + 3) => (⇑t ∘ fun i => c' i (ofAdd 1)) i.castSucc) = fun i => w i.castSucc from funext fun i => v1 _ (by have := i.2; simp only [Fin.val_castSucc]; omega)] at e
    exact mul_left_cancel (e.trans hw.symm)
  refine ⟨t, ⟨lc, fun i => i.elim0, fun i => i.elim0, v2⟩, fun s hs => hu s ⟨hs.1, fun i y hy => ?_⟩⟩
  rcases i with _ | ⟨⟨⟩, j⟩
  · rw [show y = c' ⟨p, by omega⟩ (ofAdd 1) from Subtype.ext (hy.trans ((s2 ⟨p, by omega⟩ rfl _).trans (by rw [toAdd_ofAdd, mul_one, padicLine_natCast_eq_pow, pow_one]; rfl)).symm)]
    exact hs.2.2.2 _
  · rw [show y = c' ⟨j.1, lt1 j⟩ (ofAdd 1) from Subtype.ext (hy.trans (s1 ⟨j.1, lt1 j⟩ (lt_of_lt_of_eq j.2 (pow_one p)) _).symm)]
    exact hs.2.2.2 _
end ProPGrothendieck.MotivicMarkedExtensions
