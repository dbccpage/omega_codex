import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.StableLineStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
section
open scoped Classical Matrix
noncomputable section
namespace ModularityOverCMFields.TateModuleLineLevels
open EllipticTateModule
variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A]

theorem zv (n : ℕ) (a : ZMod (l ^ n)) : ((a.val : ℕ) : ZMod (l ^ n)) = a := by
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  exact ZMod.natCast_zmod_val a

theorem cong {n a b : ℕ} {P : A} (hP : l ^ n • P = 0) (h : (a : ZMod (l ^ n)) = b) : a • P = b • P := by
  rw [nsmul_eq_nsmul_iff_modEq]
  exact ((ZMod.natCast_eq_natCast_iff a b _).1 h).of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hP)

theorem kill {e : ℕ → Fin 2 → A} (hb : Bas l e) (n : ℕ) (i : Fin 2) : l ^ n • e n i = 0 := by
  induction n with
  | zero => simp [hb.zero]
  | succ n ih => rw [pow_succ, mul_smul, hb.succ, ih]

def tt (e : ℕ → Fin 2 → A) (y : Fin 2 → ℤ_[l]) (n : ℕ) : A :=
  ∑ i, (PadicInt.toZModPow n (y i)).val • e n i

theorem tt_kill {e : ℕ → Fin 2 → A} (hb : Bas l e) (y : Fin 2 → ℤ_[l]) (n : ℕ) : l ^ n • tt e y n = 0 := by
  simp only [tt, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_comm, kill hb, smul_zero]

theorem tt_succ {e : ℕ → Fin 2 → A} (hb : Bas l e) (y : Fin 2 → ℤ_[l]) (n : ℕ) :
    l • tt e y (n + 1) = tt e y n := by
  simp only [tt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm, hb.succ]
  refine cong (kill hb n i) ?_
  have : NeZero (l ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  rw [zv, ZMod.natCast_val, PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]

theorem tt_map {e : ℕ → Fin 2 → A} (hb : Bas l e) {y : Fin 2 → ℤ_[l]} (f : A →+ A)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[l]} {χ : ℤ_[l]} (hM : Mx l e f M) (hy : M *ᵥ y = χ • y) (n : ℕ) :
    f (tt e y n) = (PadicInt.toZModPow n χ).val • tt e y n := by
  simp only [tt, map_sum, map_nsmul, hM n, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (PadicInt.toZModPow n) (congrFun hy j)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at h
  calc _ = (∑ i, (PadicInt.toZModPow n (M j i)).val * (PadicInt.toZModPow n (y i)).val) • e n j := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_comm]
    _ = ((PadicInt.toZModPow n χ).val * (PadicInt.toZModPow n (y j)).val) • e n j :=
        cong (kill hb n j) (by push_cast; simp only [zv]; exact h)
    _ = _ := by rw [mul_smul]

theorem tt_ord {e : ℕ → Fin 2 → A} (hb : Bas l e) {y x : Fin 2 → ℤ_[l]} (hxy : ∑ i, x i * y i = 1) (n c : ℕ)
    (h : c • tt e y n = 0) : l ^ n ∣ c := by
  have h1 := hb.free n (fun i => ((c * (PadicInt.toZModPow n (y i)).val : ℕ) : ℤ)) (by
    have h0 : ∑ i, ((c * (PadicInt.toZModPow n (y i)).val : ℕ) : ℤ) • e n i = c • tt e y n := by
      simp only [tt, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [natCast_zsmul, mul_smul]
    rw [h0, h])
  have h2 : ∀ i, (c : ZMod (l ^ n)) * PadicInt.toZModPow n (y i) = 0 := fun i => by
    have h3 : l ^ n ∣ c * (PadicInt.toZModPow n (y i)).val := by exact_mod_cast h1 i
    have h4 := (ZMod.natCast_eq_zero_iff _ (l ^ n)).2 h3
    rwa [Nat.cast_mul, zv] at h4
  have h3 : (c : ZMod (l ^ n)) = 0 := by
    have := congrArg (PadicInt.toZModPow n) hxy
    rw [map_sum, map_one] at this
    calc (c : ZMod (l ^ n)) = c * ∑ i, PadicInt.toZModPow n (x i * y i) := by rw [this, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_mul, mul_left_comm, h2, mul_zero]
  exact (ZMod.natCast_eq_zero_iff c _).1 h3

theorem tt_order {e : ℕ → Fin 2 → A} (hb : Bas l e) {y x : Fin 2 → ℤ_[l]} (hxy : ∑ i, x i * y i = 1) (n : ℕ) :
    addOrderOf (tt e y n) = l ^ n :=
  Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero (tt_kill hb y n))
    (tt_ord hb hxy n _ (addOrderOf_nsmul_eq_zero _))

def lv (e : ℕ → Fin 2 → A) (y : Fin 2 → ℤ_[l]) (n : ℕ) : Finset A :=
  (Finset.range (l ^ n)).image fun c => c • tt e y n

theorem mem_lineLevel_iff {e : ℕ → Fin 2 → A} (hb : Bas l e) {y : Fin 2 → ℤ_[l]} {n : ℕ} {T : A} :
    T ∈ lv e y n ↔ ∃ c : ℕ, T = c • tt e y n := by
  simp only [lv, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨c, -, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c % l ^ n, Nat.mod_lt _ (pow_pos (Fact.out : l.Prime).pos _), cong (tt_kill hb y n) (by simp)⟩

theorem line (hl : l ≠ 2) {e : ℕ → Fin 2 → A} (hb : Bas l e) {y x : Fin 2 → ℤ_[l]} (hxy : ∑ i, x i * y i = 1) (n : ℕ) :
    (lv e y n).card = l ^ n ∧ (0 ∈ lv e y n ∧ (∀ S ∈ lv e y n, ∀ T ∈ lv e y n, S + T ∈ lv e y n) ∧ Odd (lv e y n).card) ∧
    (∀ T ∈ lv e y n, l ^ n • T = 0) ∧ (∀ T, T ∈ lv e y n ↔ ∃ S ∈ lv e y (n + 1), T = l • S) ∧
    ∀ (f : A →+ A) (M : Matrix (Fin 2) (Fin 2) ℤ_[l]) (χ : ℤ_[l]), Mx l e f M → M *ᵥ y = χ • y →
      (∀ T ∈ lv e y n, f T ∈ lv e y n) ∧ (χ = 1 → ∀ T ∈ lv e y n, f T = T) := by
  have hp : l.Prime := Fact.out
  have hc : (lv e y n).card = l ^ n := by
    rw [lv, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb' h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb'
    have := (nsmul_eq_nsmul_iff_modEq).1 h
    rw [tt_order hb hxy] at this
    exact this.eq_of_lt_of_lt ha hb'
  have hk : ∀ T ∈ lv e y n, l ^ n • T = 0 := fun T hT => by
    obtain ⟨c, rfl⟩ := (mem_lineLevel_iff hb).1 hT
    rw [smul_comm, tt_kill hb, smul_zero]
  refine ⟨hc, ⟨(mem_lineLevel_iff hb).2 ⟨0, by simp⟩, fun S hS T hT => ?_, ?_⟩, hk, fun T => ?_, fun f M χ hM hy => ?_⟩
  · obtain ⟨a, rfl⟩ := (mem_lineLevel_iff hb).1 hS
    obtain ⟨b, rfl⟩ := (mem_lineLevel_iff hb).1 hT
    exact (mem_lineLevel_iff hb).2 ⟨a + b, by rw [add_nsmul]⟩
  · rw [hc]; exact (hp.odd_of_ne_two hl).pow
  · rw [mem_lineLevel_iff hb]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c • tt e y (n + 1), (mem_lineLevel_iff hb).2 ⟨c, rfl⟩, by rw [smul_comm, tt_succ hb]⟩
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨c, rfl⟩ := (mem_lineLevel_iff hb).1 hS
      exact ⟨c, by rw [smul_comm, tt_succ hb]⟩
  · have hf := tt_map hb f hM hy n
    constructor
    · intro T hT
      obtain ⟨c, rfl⟩ := (mem_lineLevel_iff hb).1 hT
      exact (mem_lineLevel_iff hb).2 ⟨c * (PadicInt.toZModPow n χ).val, by rw [map_nsmul, hf, mul_smul]⟩
    · rintro rfl T hT
      obtain ⟨c, rfl⟩ := (mem_lineLevel_iff hb).1 hT
      rw [map_nsmul, hf]
      congr 1
      simpa using cong (a := (PadicInt.toZModPow n (1 : ℤ_[l])).val) (b := 1) (tt_kill hb y n) (by rw [zv]; simp)

end ModularityOverCMFields.TateModuleLineLevels
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule
open scoped Classical Matrix
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas
open ModularityOverCMFields.TateModuleLineLevels

theorem gLine : StableSaturatedLineExists := by
  intro l _ H ρ ν ν' hρ hν hν' htd ⟨g₀, hg₀, hne⟩
  obtain ⟨v, hv, hcase⟩ := eigen H (fun g => (ρ g).val) (fun g => (ν g : ℤ_[l])) (fun g => (ν' g : ℤ_[l]))
    (fun a ha b hb => by simp only [hρ a ha b hb, Units.val_mul])
    (fun a ha b hb => by simp only [hν a ha b hb, Units.val_mul])
    (fun a ha b hb => by simp only [hν' a ha b hb, Units.val_mul])
    (fun g hg => (htd g hg).1) (fun g hg => (htd g hg).2) hg₀ (fun h => hne (Units.ext h))
  obtain ⟨X, c, hc, hX⟩ := compl hv
  rcases hcase with h | h
  · exact ⟨X, ν, by simp, fun g hg => conj X (ρ g) hc hX (h g hg)⟩
  · exact ⟨X, ν', by simp, fun g hg => conj X (ρ g) hc hX (h g hg)⟩

theorem gLev : StableLineFiniteLevels := by
  intro l _ k e e' ρ X χ hl ov ht hX
  obtain ⟨hb, hM⟩ := ht
  let y : Fin 2 → ℤ_[l] := fun i => (X⁻¹).val i 0
  let x : Fin 2 → ℤ_[l] := fun i => X.val 0 i
  have hxy : ∑ i, x i * y i = 1 := by
    have h : (X * X⁻¹).val 0 0 = (1 : GL (Fin 2) ℤ_[l]).val 0 0 := by rw [mul_inv_cancel]
    rw [Units.val_mul, Units.val_one, Matrix.mul_apply, Matrix.one_apply_eq] at h
    exact h
  have hy : ∀ g ∈ Gal k, (ρ g).val *ᵥ y = (χ g : ℤ_[l]) • y := fun g hg => by
    obtain ⟨h1, h0⟩ := hX g hg
    obtain ⟨N, hN⟩ : ∃ N, N = X * ρ g * X⁻¹ := ⟨_, rfl⟩
    rw [← hN] at h1 h0
    have e1 : ρ g * X⁻¹ = X⁻¹ * N := by rw [hN]; group
    funext i
    have h : (ρ g * X⁻¹).val i 0 = (X⁻¹ * N).val i 0 := by rw [e1]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, y]
    rw [h, h0, h1]; ring
  let f : ∀ g, g ∈ Gal k → (Pt (lg e) →+ Pt (lg e)) := fun g hg =>
    AddMonoidHom.mk' (act (lg e) g) (TorsionGaloisAction.act_add pointMap_additivity_holds ov hg)
  refine ⟨lv e' y, fun n => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := line hl hb hxy n
  refine ⟨c1, c2, c3, c4, fun g hg => ?_, fun g hg h1 => ?_⟩
  · exact (c5 (f g hg) _ _ (hM g hg) (hy g hg)).1
  · exact (c5 (f g hg) _ _ (hM g hg) (hy g hg)).2 (by rw [h1]; rfl)

end ModularityOverCMFields.CurveReductionLemmas
end
end
