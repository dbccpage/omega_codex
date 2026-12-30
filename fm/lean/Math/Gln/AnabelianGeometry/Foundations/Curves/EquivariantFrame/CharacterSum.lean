import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.IsotypicPartStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem fixedVectorYieldsEigenvector_geom {Ω : Type} [Field Ω] (z : Ω) (n : ℕ) (hz : z ^ n = 1) :
    ∑ b ∈ Finset.range n, z ^ b = if z = 1 then (n : Ω) else 0 := by
  split_ifs with h
  · simp [h]
  · have := geom_sum_mul z n
    rw [hz, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h)

theorem fixedVectorYieldsEigenvector_dvd (l s : ℕ) (hl : 0 < l) (hs : 1 ≤ s) :
    (Finset.range (l ^ s)).filter (fun b => l ∣ b) = (Finset.range (l ^ (s - 1))).image (fun m => l * m) := by
  have hls : l ^ s = l * l ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hb, m, rfl⟩
    exact ⟨m, by rw [hls] at hb; exact Nat.lt_of_mul_lt_mul_left hb, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨by rw [hls]; exact Nat.mul_lt_mul_of_pos_left hm hl, dvd_mul_right l m⟩

theorem fixedVectorYieldsEigenvector_sum {Ω : Type} [Field Ω] (l s : ℕ) (hl : 0 < l) (hs : 1 ≤ s) (z : Ω) (hz : z ^ l ^ s = 1) :
    ∑ b ∈ (Finset.range (l ^ s)).filter (fun b => ¬ l ∣ b), z ^ b =
      (if z = 1 then ((l ^ s : ℕ) : Ω) else 0) - (if z ^ l = 1 then ((l ^ (s - 1) : ℕ) : Ω) else 0) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (l ^ s)) (fun b => l ∣ b) (fun b => z ^ b)
  rw [fixedVectorYieldsEigenvector_geom z _ hz] at hsplit
  rw [fixedVectorYieldsEigenvector_dvd l s hl hs, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hl h)] at hsplit
  have hz' : (z ^ l) ^ l ^ (s - 1) = 1 := by
    rw [← pow_mul, ← pow_succ']
    rwa [show s - 1 + 1 = s by omega]
  simp only [pow_mul] at hsplit
  rw [fixedVectorYieldsEigenvector_geom (z ^ l) _ hz'] at hsplit
  rw [← hsplit]
  ring

theorem fixedVectorYieldsEigenvector_of : FixedVectorYieldsEigenvector := by
  intro Ω _ V _ _ Q _ _ A hA1 hAmul l _ s χ hQ hs hord S hS ω hω hω0 hε
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have hpow : ∀ x, ((χ x : Ωˣ) : Ω) ^ l ^ s = 1 := by
    intro x
    have h1 : (χ ^ orderOf χ) x = 1 := by rw [pow_orderOf_eq_one]; rfl
    rw [MonoidHom.pow_apply, hord] at h1
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  let w : ℕ → V := fun b => ∑ x : Q, (((χ x)⁻¹ : Ωˣ) : Ω) ^ b • A x ω
  have hwS : ∀ b, w b ∈ S := fun b => Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _ (hS x ω hω))
  have hweig : ∀ b y, A y (w b) = ((χ y : Ωˣ) : Ω) ^ b • w b := by
    intro b y
    simp only [w, map_sum, map_smul, Finset.smul_sum, smul_smul, ← hAmul]
    refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun x => ?_)
    simp only [Equiv.coe_mulLeft]
    congr 1
    rw [← mul_pow]
    congr 1
    simp only [map_mul, mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  have hsumw : ∑ b ∈ (Finset.range (l ^ s)).filter (fun b => ¬ l ∣ b), w b = (Fintype.card Q : Ω) • ω := by
    rw [← hε]
    simp only [w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    have hz : (((χ x)⁻¹ : Ωˣ) : Ω) ^ l ^ s = 1 := by
      rw [Units.val_inv_eq_inv_val, inv_pow, hpow x, inv_one]
    rw [fixedVectorYieldsEigenvector_sum l s hl hs _ hz]
    have e1 : ((((χ x)⁻¹ : Ωˣ) : Ω) = 1) ↔ χ x = 1 := by
      rw [Units.val_inv_eq_inv_val, inv_eq_one, Units.val_eq_one]
    have e2 : ((((χ x)⁻¹ : Ωˣ) : Ω) ^ l = 1) ↔ χ x ^ l = 1 := by
      rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
    simp only [rm, e1, e2]
    split_ifs <;> push_cast <;> ring
  have hne : (Fintype.card Q : Ω) • ω ≠ 0 := smul_ne_zero hQ hω0
  rw [← hsumw] at hne
  obtain ⟨b, hb, hwb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨b, (Finset.mem_filter.mp hb).2, w b, hwS b, hwb, fun x => hweig b x⟩

end PadicSections.G.Mv
