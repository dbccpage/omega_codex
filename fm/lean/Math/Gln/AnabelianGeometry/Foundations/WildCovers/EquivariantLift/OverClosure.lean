import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.Stages
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.EigenspaceLemmas
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.EigenspaceCoordinates

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

theorem prod_zpow_ite_eq {M : Type*} [CommGroup M] {d : ℕ} (f : Fin d → M) (i : Fin d) (x : ℤ) :
    ∏ l, f l ^ (if l = i then x else 0) = f i ^ x := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem exists_pow_ne_pow_mul_inv_pow {M : Type*} [CommGroup M] {S : Type*} {d : ℕ} (f : Fin d → S → M)
    (q m : ℕ) (hq : q.Prime) (hm : 1 ≤ m)
    (hLW : ∀ n : Fin d → ℤ, (Finset.univ.filter fun i => n i ≠ 0).card ≤ 4 →
      (∃ i, ¬ (q : ℤ) ∣ n i) → ∃ σ : S, ∏ i, (f i σ) ^ n i ≠ 1)
    (i'' i i' : Fin d) (j : ZMod (q ^ m)) (hj : IsUnit j) (a : ℕ) :
    ∃ σ : S, f i'' σ ^ j.val ≠ f i σ ^ a * (f i' σ)⁻¹ ^ a := by
  classical
  set nn : Fin d → ℤ := fun l => ((if l = i'' then (j.val : ℤ) else 0) -
    (if l = i then (a : ℤ) else 0)) + (if l = i' then (a : ℤ) else 0) with hnn
  have hcard : (Finset.univ.filter fun l => nn l ≠ 0).card ≤ 4 := by
    calc (Finset.univ.filter fun l => nn l ≠ 0).card ≤ ({i'', i, i'} : Finset (Fin d)).card := by
          apply Finset.card_le_card
          intro l hl
          rw [Finset.mem_filter] at hl
          by_contra hn
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          obtain ⟨h1, h2, h3⟩ := hn
          exact hl.2 (by simp [hnn, h1, h2, h3])
      _ ≤ 3 := Finset.card_le_three
      _ ≤ 4 := by norm_num
  have hnd : ∃ l, ¬ (q : ℤ) ∣ nn l := by
    by_contra hall
    push Not at hall
    have hs : (q : ℤ) ∣ ∑ l, nn l := Finset.dvd_sum fun l _ => hall l
    have hsum : ∑ l, nn l = (j.val : ℤ) := by
      simp [hnn, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum] at hs
    have hqj : q ∣ j.val := Int.natCast_dvd_natCast.mp hs
    obtain ⟨u, rfl⟩ := hj
    have hcop := ZMod.val_coe_unit_coprime u
    have h2 : q ∣ q ^ m := dvd_pow_self q (by omega)
    have h3 : q ∣ Nat.gcd (u : ZMod (q ^ m)).val (q ^ m) := Nat.dvd_gcd hqj h2
    rw [Nat.Coprime.gcd_eq_one hcop] at h3
    exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
  obtain ⟨σ, hσ⟩ := hLW nn hcard hnd
  refine ⟨σ, fun h => hσ ?_⟩
  have e : ∀ l, f l σ ^ nn l = (f l σ ^ (if l = i'' then (j.val : ℤ) else 0) *
      (f l σ ^ (if l = i then (a : ℤ) else 0))⁻¹) * f l σ ^ (if l = i' then (a : ℤ) else 0) := by
    intro l
    simp only [hnn]
    rw [_root_.zpow_add, _root_.zpow_sub]
  rw [Finset.prod_congr rfl (fun l _ => e l), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, prod_zpow_ite_eq (fun l => f l σ), prod_zpow_ite_eq (fun l => f l σ),
    prod_zpow_ite_eq (fun l => f l σ)]
  simp only [zpow_natCast]
  rw [h, inv_pow, mul_right_comm (f i σ ^ a), mul_inv_cancel, one_mul, inv_mul_cancel]

theorem equivariant_matrix_map_primitive_part : EquivariantMatrixMapPrimitivePart := by
  intro p _ g k _ ρ χ q m m0 Dt ζ P d κ w hW Ψ hΨV hΨe X hX
  obtain ⟨hq, -, -, hm0, hm0m, -, hDt1, hDt2, hζ, -, hl2, hli, hli', hsp, hlow, hLW, -, -, -, -, -,
    -, -⟩ := hW
  have hm : 1 ≤ m := le_trans hm0 hm0m
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hn : ((q ^ m : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
  have hD : PadicAlgClMatrix Dt ^ (q ^ m) = 1 := by
    unfold PadicAlgClMatrix
    rw [← RingHom.mapMatrix_apply, ← map_pow, hDt1, map_one]
  have hGD : ∀ γ, PadicAlgClMatrix (ρ γ) * PadicAlgClMatrix Dt = PadicAlgClMatrix Dt * PadicAlgClMatrix (ρ γ) := by
    intro γ
    unfold PadicAlgClMatrix
    rw [← Matrix.map_mul, ← Matrix.map_mul, hDt2]
  have hl2u : ∀ j : ZMod (q ^ m), IsUnit j → ∀ (i : Fin d) (σ : P),
      PadicAlgClMatrix (ρ σ) *ᵥ w j i = ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • w j i :=
    fun j hj i σ => hl2 j i (W_high_of_unit hq hm hm0m hj) σ
  have hθ : ∀ (a : ℕ) (i i' : Fin d) (j : ZMod (q ^ m)), IsUnit j → ∀ i'' : Fin d,
      ∃ σ : P, ((κ i'' σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val ≠
        ((κ i σ ^ a * (κ i' σ)⁻¹ ^ a : (PadicAlgCl p)ˣ) : PadicAlgCl p) := by
    intro a i i' j hj i''
    obtain ⟨σ, hσ⟩ := exists_pow_ne_pow_mul_inv_pow (fun l σ => κ l σ) q m hq hm hLW i'' i i' j hj a
    exact ⟨σ, fun h => hσ (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h))⟩
  rw [eq_sum_rootOfUnityEigenProjection_conj (q ^ m) ζ (PadicAlgClMatrix Dt) X hζ hn hD hX, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : W_high q m m0 a
  · have hlia : LinearIndependent (PadicAlgCl p) (w a) :=
      hli.comp (fun i => ((⟨a, ha⟩ : {j : ZMod (q ^ m) // W_high q m m0 j}), i))
        (fun i j h => by simpa using h)
    rw [rootOfUnityEigenProjection_split (q ^ m) ζ (PadicAlgClMatrix Dt) a hζ.pow_eq_one hD (w a) hlia (hsp a ha) X,
      map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun i' _ => ?_
    refine wild_eigenmatrix_of_other_character ρ q m P d κ w hq.ne_zero hl2u hli' Ψ hΨV hΨe
      (fun σ => ((κ i σ ^ a.val * (κ i' σ)⁻¹ ^ a.val : (PadicAlgCl p)ˣ) : PadicAlgCl p)) _
      (fun σ => ?_) (hθ a.val i i')
    rw [mul_eigenlineProjection_block_mul_eq_smul (q ^ m) ζ (PadicAlgClMatrix Dt) a hζ.pow_eq_one hD (w a) hlia (hsp a ha)
      (PadicAlgClMatrix (ρ σ)) (PadicAlgClMatrix (ρ (σ : AbsGaloisGroup k)⁻¹)) X
      (fun j => ((κ j σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ a.val)
      (fun j => ((κ j σ⁻¹ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ a.val) (hGD _)
      (fun j => hl2 a j ha σ) (fun j => hl2 a j ha σ⁻¹) i i']
    congr 1
    simp [map_inv]
  · have hfix : ∀ σ : P, PadicAlgClMatrix (ρ σ) * RootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a =
        RootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a := by
      intro σ
      refine Matrix.ext_iff_mulVec.mpr fun v => ?_
      rw [← Matrix.mulVec_mulVec]
      refine hlow a ha _ ?_ σ
      rw [Matrix.mulVec_mulVec, mul_rootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a hζ.pow_eq_one hD,
        Matrix.smul_mulVec]
    refine wild_eigenmatrix_of_other_character ρ q m P d κ w hq.ne_zero hl2u hli' Ψ hΨV hΨe (fun _ => 1) _
      (fun σ => ?_) ?_
    · have h2 : RootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a * PadicAlgClMatrix (ρ (σ : AbsGaloisGroup k)⁻¹) =
          RootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a := by
        rw [← rootOfUnityEigenProjection_comm (q ^ m) ζ (PadicAlgClMatrix Dt) _ a (hGD _)]
        exact hfix σ⁻¹
      have e : PadicAlgClMatrix (ρ σ) * (RootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a * X *
          RootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a) * PadicAlgClMatrix (ρ (σ : AbsGaloisGroup k)⁻¹) =
          (PadicAlgClMatrix (ρ σ) * RootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a) * X *
            (RootOfUnityEigenProjection (q ^ m) ζ (PadicAlgClMatrix Dt) a * PadicAlgClMatrix (ρ (σ : AbsGaloisGroup k)⁻¹)) := by
        simp only [Matrix.mul_assoc]
      rw [e, hfix σ, h2, one_smul]
    · intro j hj i''
      obtain ⟨σ, hσ⟩ := hθ 0 i'' i'' j hj i''
      exact ⟨σ, by simpa using hσ⟩

end Y
end PadicSections
