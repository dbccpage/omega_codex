import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
section
variable {C R : Type} [AddCommGroup C] [CommRing R] {j : ℕ}

private abbrev levelFunctionEnd₂ (C R : Type) [CommRing R] (j : ℕ) := Module.End R (Fin (j + 1) × (Fin j → C) → R)

private def levelShiftFiltration (d : ℕ) : AddSubgroup (levelFunctionEnd₂ C R j) where
  carrier := {u | ∀ (m : ℕ) v, (∀ x : Fin (j + 1) × (Fin j → C), m + d ≤ x.1 → v x = 0) → ∀ x, m ≤ x.1 → u v x = 0}
  add_mem' := fun {a b} ha hb m v hv x hx => by simp [ha m v hv x hx, hb m v hv x hx]
  zero_mem' := fun m v hv x hx => rfl
  neg_mem' := fun {a} ha m v hv x hx => by simp [ha m v hv x hx]

omit [AddCommGroup C] in
private theorem mul_mem_levelShiftFiltration {d e : ℕ} {a b : levelFunctionEnd₂ C R j} (ha : a ∈ levelShiftFiltration d) (hb : b ∈ levelShiftFiltration e) : a * b ∈ levelShiftFiltration (d + e) :=
  fun m v hv x hx => ha m (b v) (hb (m + d) v fun y hy => hv y (by omega)) x hx

omit [AddCommGroup C] in
private theorem levelShiftFiltration_anti {d e : ℕ} (h : d ≤ e) {a : levelFunctionEnd₂ C R j} (ha : a ∈ levelShiftFiltration e) : a ∈ levelShiftFiltration d :=
  fun m v hv x hx => ha m v (fun y hy => hv y (by omega)) x hx

omit [AddCommGroup C] in
private theorem eq_zero_of_mem_levelShiftFiltration {a : levelFunctionEnd₂ C R j} (ha : a ∈ levelShiftFiltration (j + 1)) : a = 0 := by
  refine LinearMap.ext fun v => funext fun x => ha 0 v (fun y hy => ?_) x (Nat.zero_le _)
  have := y.1.2
  omega

omit [AddCommGroup C] in
private theorem list_prod_mem_levelShiftFiltration (l : List (levelFunctionEnd₂ C R j)) (h : ∀ a ∈ l, a ∈ levelShiftFiltration 1) : l.prod ∈ levelShiftFiltration l.length := by
  induction l with
  | nil => exact fun m v hv x hx => hv x hx
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, add_comm l.length]
    exact mul_mem_levelShiftFiltration (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

omit [AddCommGroup C] in
private theorem pow_sub_one_sub_nsmul_mem_levelShiftFiltration {d : ℕ} {u : levelFunctionEnd₂ C R j} (h : u - 1 ∈ levelShiftFiltration (d + 1)) (m : ℕ) :
    u ^ m - 1 - m • (u - 1) ∈ levelShiftFiltration (d + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : u ^ m - 1 ∈ levelShiftFiltration 1 := by
      have := add_mem (levelShiftFiltration_anti (by omega : 1 ≤ d + 2) ih) (nsmul_mem (levelShiftFiltration_anti (by omega : 1 ≤ d + 1) h) m)
      rwa [sub_add_cancel] at this
    have := add_mem ih (levelShiftFiltration_anti (by omega : d + 2 ≤ 1 + (d + 1)) (mul_mem_levelShiftFiltration h1 h))
    convert this using 1
    rw [pow_succ, succ_nsmul]
    noncomm_ring

omit [AddCommGroup C] in
private theorem pow_pow_eq_one_of_sub_one_mem_levelShiftFiltration {q : ℕ} (hq : (q : R) = 0) {u : levelFunctionEnd₂ C R j} (h : u - 1 ∈ levelShiftFiltration 1) : u ^ q ^ j = 1 := by
  have : ∀ d, u ^ q ^ d - 1 ∈ levelShiftFiltration (d + 1) := by
    intro d
    induction d with
    | zero => simpa using h
    | succ d ih =>
      have := pow_sub_one_sub_nsmul_mem_levelShiftFiltration ih q
      rwa [← Nat.cast_smul_eq_nsmul R, hq, zero_smul, sub_zero, ← pow_mul, ← pow_succ] at this
  exact sub_eq_zero.1 (eq_zero_of_mem_levelShiftFiltration (this j))

private def levelTranslation : Multiplicative C →* levelFunctionEnd₂ C R j where
  toFun a := LinearMap.funLeft R R fun x => (x.1, fun i => x.2 i - toAdd a)
  map_one' := by ext v x; simp [LinearMap.funLeft_apply]
  map_mul' a b := LinearMap.ext fun v => funext fun x => by simp [LinearMap.funLeft_apply, sub_sub]

private theorem pc_T_mem_pc_L_zero (a : Multiplicative C) : (levelTranslation a : levelFunctionEnd₂ C R j) ∈ levelShiftFiltration 0 := fun _ _ hv _ hx => hv _ hx

private def levelShiftOperator (t : C) : levelFunctionEnd₂ C R j where
  toFun v x := if h : x.1.1 < j then v (⟨x.1.1 + 1, by omega⟩, Function.update x.2 ⟨x.1.1, h⟩ t) else 0
  map_add' v w := by ext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' v w := by ext x; simp

omit [AddCommGroup C] in
private theorem pc_Y_mem_pc_L_one (t : C) : (levelShiftOperator t : levelFunctionEnd₂ C R j) ∈ levelShiftFiltration 1 := fun m v hv x hx => by
  change dite _ _ _ = _
  split_ifs
  · exact hv _ (by simpa using hx)
  · rfl

private theorem pc_T_conj_pc_Y_zero (t : C) : (levelTranslation (ofAdd t) * levelShiftOperator 0 * levelTranslation (ofAdd t)⁻¹ : levelFunctionEnd₂ C R j) = levelShiftOperator t := by
  refine LinearMap.ext fun v => funext fun x => ?_
  change dite _ _ _ = dite _ _ _
  split_ifs with h
  · change v _ = v _
    refine congrArg v (Prod.ext rfl (funext fun i => ?_))
    by_cases hi : i = ⟨x.1.1, h⟩
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  · rfl

omit [AddCommGroup C] in
private theorem prod_drop_pc_Y_apply (s : Fin j → C) (v) (m : ℕ) : ∀ (i : ℕ) (h : i + m = j) (w : Fin j → C), (∀ a : Fin j, a.1 < i → w a = s a) →
    ((List.ofFn fun a => (levelShiftOperator (s a) : levelFunctionEnd₂ C R j)).drop i).prod v (⟨i, by omega⟩, w) = v (Fin.last j, s) := by
  induction m with
  | zero =>
    intro i h w hw
    obtain rfl : i = j := by omega
    rw [List.drop_of_length_le (by simp)]
    have : w = s := funext fun a => hw a a.2
    subst this
    rfl
  | succ m ih =>
    intro i h w hw
    rw [List.drop_eq_getElem_cons (by simp; omega), List.prod_cons, List.getElem_ofFn]
    change dite _ _ _ = _
    have hij : i < j := by omega
    rw [dif_pos hij]
    refine ih (i + 1) (by omega) _ fun a ha => ?_
    by_cases hi : a = ⟨i, hij⟩
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      exact hw a (by have := Fin.val_ne_of_ne hi; simp at this; omega)

private def translationCongruentUnits : Submonoid ((levelFunctionEnd₂ C R j)ˣ × Multiplicative C) where
  carrier := {g | (g.1 : levelFunctionEnd₂ C R j) - levelTranslation g.2 ∈ levelShiftFiltration 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have h0 : (b.1 : levelFunctionEnd₂ C R j) ∈ levelShiftFiltration 0 := by
      have := add_mem (levelShiftFiltration_anti (Nat.zero_le _) hb) (pc_T_mem_pc_L_zero b.2)
      rwa [sub_add_cancel] at this
    have h1 := mul_mem_levelShiftFiltration (e := 1) (pc_T_mem_pc_L_zero a.2) hb
    have := add_mem (mul_mem_levelShiftFiltration (d := 1) ha h0) h1
    change _ ∈ levelShiftFiltration 1
    convert this using 1
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul]
    noncomm_ring

private theorem pow_eq_one_of_mem_translationCongruentUnits {q q' : ℕ} (hq : (q : R) = 0) (hq' : ∀ c : C, q' • c = 0) {g : (levelFunctionEnd₂ C R j)ˣ × Multiplicative C}
    (hg : g ∈ translationCongruentUnits) : g ^ (q' * q ^ j) = 1 := by
  have h2 : (g ^ q').2 = 1 := by
    change ofAdd (q' • toAdd g.2) = 1
    rw [hq']; rfl
  have h1 : ((g ^ q').1 : levelFunctionEnd₂ C R j) - levelTranslation (g ^ q').2 ∈ levelShiftFiltration 1 := pow_mem hg q'
  rw [h2, map_one] at h1
  rw [pow_mul]
  refine Prod.ext (Units.ext ?_) ?_
  · simpa using pow_pow_eq_one_of_sub_one_mem_levelShiftFiltration hq h1
  · rw [Prod.pow_snd, h2, one_pow]; rfl

omit [AddCommGroup C] in
private theorem Dl_apply_eq_mul_prod_sub_one {P : Type} [Group P] (σ : P →* levelFunctionEnd₂ C R j) (v x) (l : List P) (g : P) :
    IteratedDifference₃ l (fun g => σ g v x) g = (σ g * (l.map fun k => σ k - 1).prod) v x := by
  induction l generalizing g with
  | nil => simp [IteratedDifference₃]
  | cons k l ih =>
    change IteratedDifference₃ l _ (g * k) - IteratedDifference₃ l _ g = _
    rw [ih, ih, List.map_cons, List.prod_cons, map_mul, sub_mul, mul_sub, mul_assoc, one_mul]
    rfl
end

theorem measure_product_lemma_four : TestFunctionRealization := by
  intro p _ P _ _ _ A j k φ
  obtain ⟨N, hN⟩ := exists_level_of_isLocallyConstant φ φ.isLocallyConstant
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : ((p ^ k : ℕ) : ZMod (p ^ k)) = 0 := ZMod.natCast_self _
  have hq' : ∀ c : ZMod (p ^ N), p ^ N • c = 0 := fun c => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let E := levelFunctionEnd₂ (ZMod (p ^ N)) (ZMod (p ^ k)) j
  let D : Subgroup (Eˣ × Multiplicative (ZMod (p ^ N))) :=
    { toSubmonoid := translationCongruentUnits
      inv_mem' := fun {g} hg => by
        have := pow_eq_one_of_mem_translationCongruentUnits hq hq' hg
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show p ^ N * (p ^ k) ^ j ≠ 0 by positivity)
        rw [hn, pow_succ] at this
        rw [← eq_inv_of_mul_eq_one_left this]
        exact pow_mem (S := translationCongruentUnits) hg n }
  have hD : IsPGroup p D := fun g => ⟨N + k * j, Subtype.ext (by
    rw [pow_add, pow_mul p]; exact pow_eq_one_of_mem_translationCongruentUnits hq hq' g.2)⟩
  have : Finite E := Finite.of_injective _ DFunLike.coe_injective
  have hY : IsUnit (1 + levelShiftOperator 0 : E) := by
    refine IsUnit.of_pow_eq_one (pow_pow_eq_one_of_sub_one_mem_levelShiftFiltration hq (by simpa using pc_Y_mem_pc_L_one 0)) (by positivity)
  obtain ⟨ρ, ⟨hρ, hx, hy⟩, -⟩ := A.free.2 D hD ⟨(levelTranslation.toHomUnits (ofAdd 1), ofAdd 1), by
    change _ ∈ levelShiftFiltration 1
    simp⟩ ⟨(hY.unit, 1), by
    change _ ∈ levelShiftFiltration 1
    simpa using pc_Y_mem_pc_L_one 0⟩
  let σ : P →* E := (Units.coeHom E).comp ((MonoidHom.fst _ _).comp (D.subtype.comp ρ))
  let τ : P →* Multiplicative (ZMod (p ^ N)) := (MonoidHom.snd _ _).comp (D.subtype.comp ρ)
  let r : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ N)) := AddMonoidHom.toMultiplicative (PadicInt.toZModPow N).toAddMonoidHom
  have hr : IsLocallyConstant r := isLocallyConstant_toZModPow₉ N
  have hσ : IsLocallyConstant σ := hρ.comp fun d => (d.1.1 : E)
  have hτ : τ = r.comp A.ex.toMonoidHom := by
    refine continuous_hom_ext_of_topological_generators A.gen _ _ (hρ.comp fun d => d.1.2).continuous (hr.continuous.comp A.ex.continuous_toFun) ?_
    rintro a (rfl | rfl)
    · simp [τ, r, hx, A.xx]
    · simp [τ, r, hy, A.xy]
  have hσx : σ.comp A.x.toMonoidHom = levelTranslation.comp r := by
    let _ : TopologicalSpace E := ⊥
    have : DiscreteTopology E := ⟨rfl⟩
    refine continuous_hom_padicInt_ext_one _ _ (hσ.continuous.comp A.x.continuous_toFun) (hr.comp levelTranslation).continuous ?_
    simp [σ, r, hx]
  have hσY : ∀ t, σ (A.Y t 1) - 1 = levelShiftOperator (PadicInt.toZModPow N t) := by
    intro t
    have h1 : ∀ s, σ (A.x s) = levelTranslation (r s) := fun s => DFunLike.congr_fun hσx s
    have h2 : σ (A.y (ofAdd 1)) = 1 + levelShiftOperator 0 := by simp [σ, hy]
    rw [FreePair₂.Y, ← map_inv, map_mul, map_mul, h1, h1, h2, map_inv, ← pc_T_conj_pc_Y_zero (PadicInt.toZModPow N t), mul_add, add_mul, mul_one,
      ← map_mul, mul_inv_cancel, map_one, add_sub_cancel_left]
    rfl
  choose s hs using ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) N)
  let v : Fin (j + 1) × (Fin j → ZMod (p ^ N)) → ZMod (p ^ k) := fun x => φ fun i => s (x.2 i)
  refine ⟨fun g => σ g v (0, 0), ⟨hσ.comp fun e => e v (0, 0), fun l hl hN g _ => ?_⟩, fun t => ?_⟩
  · have := list_prod_mem_levelShiftFiltration (l.map fun k => σ k - 1) (by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      have h1 : σ a - levelTranslation (τ a) ∈ levelShiftFiltration 1 := (ρ a).2
      have h2 : A.ex.toMonoidHom a = 1 := hN a ha
      rwa [hτ, MonoidHom.comp_apply r, h2, map_one, map_one] at h1)
    rw [List.length_map, hl] at this
    rw [Dl_apply_eq_mul_prod_sub_one, eq_zero_of_mem_levelShiftFiltration this, mul_zero]
    rfl
  · rw [FreePair₂.sy, Dl_apply_eq_mul_prod_sub_one, map_one, one_mul, List.map_ofFn]
    have := prod_drop_pc_Y_apply (fun i => PadicInt.toZModPow N (t i)) v j 0 (by simp) 0 (by simp)
    rw [List.drop_zero] at this
    refine Eq.trans ?_ (this.trans (hN _ _ fun i => hs _))
    simp only [Function.comp_def, hσY]
    rfl
end ProPGrothendieck.MeasureValuedCocycles
