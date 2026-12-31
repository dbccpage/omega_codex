import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.IsotypicPart
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
namespace ArtinGaloisProofs.a5_e1dlo
variable {n : ℕ}

section count
variable {O : Type} [CommRing O] {k : Type} [Field k] [Fintype k]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype k] in
theorem map_smul_r (r : O →+* k) (c : O) (M : Matrix (Fin n) (Fin n) O) : (c • M).map r = r c • M.map r := by
  ext i j; simp

theorem core (r : O →+* k) (hsurj : Function.Surjective r) (hloc : ∀ a : O, r a ≠ 0 → IsUnit a) {π : O}
    (hr : r π = 0) (R : GL (Fin n) O →* Module.End ℂ V) (ψ₀ : AddChar k ℂ) (hψ : ψ₀ ≠ 1)
    (β : Matrix (Fin n) (Fin n) k) (hβ : Irreducible β.charpoly) (e : ℕ) (he : 2 ≤ e) (a : V) (ha : a ≠ 0)
    (hA : ∀ (g : GL (Fin n) O) X, g.val = 1 + π ^ (e - 1) • X → R g a = ψ₀ (trace (β * X.map r)) • a) :
    (Fintype.card k) ^ ((n * n - n) * (e / 2 - 1)) ≤ Module.finrank ℂ V := by
  classical
  set j := e - e / 2 with hjdef
  set rr := e / 2 - 1 with hrr
  have hj1 : 1 ≤ j := by omega
  have hjj : e ≤ j + j := by omega
  have he1 : 1 ≤ e := by omega
  let H : Subgroup (GL (Fin n) O) := IntegralCongruenceSubgroup π j
  have hH1 : ∀ h ∈ H, h ∈ IntegralCongruenceSubgroup π 1 := fun h hh => Kl_mono hj1 hh
  have haI : a ∈ Iso r π R ψ₀ β e := hA
  have hIne : Iso r π R ψ₀ β e ≠ ⊥ := fun h => ha (by rw [h] at haI; exact (Submodule.mem_bot ℂ).1 haI)
  obtain ⟨w, hwI, hw0, hwe⟩ := common_eig (fun h : H => R h) (Iso r π R ψ₀ β e) hIne
    (fun h v hv => iso_stable r hr R ψ₀ β e (hH1 _ h.2) hv)
    (fun h h' v hv => iso_comm r hr R ψ₀ β e he1 hjj h.2 h'.2 hv)
  choose μ hμ using hwe
  have hsm : Function.Injective fun c : ℂ => c • w := smul_left_injective ℂ hw0
  let χ0 : H →* ℂ :=
    { toFun := μ
      map_one' := hsm (show μ 1 • w = (1 : ℂ) • w by
        rw [← hμ 1, one_smul, Subgroup.coe_one, map_one, Module.End.one_apply])
      map_mul' := fun x y => hsm (show μ (x * y) • w = (μ x * μ y) • w by
        rw [← hμ (x * y), Subgroup.coe_mul, map_mul, Module.End.mul_apply, hμ y, map_smul, hμ x, smul_smul,
          mul_comm (μ y)]) }
  have hχ0 : ∀ h : H, R h w = χ0 h • w := hμ
  have hne0 : ∀ h : H, χ0 h ≠ 0 := fun h h0 => by
    have := map_mul χ0 h h⁻¹
    rw [mul_inv_cancel, map_one, h0, zero_mul] at this
    exact one_ne_zero this
  let Lf : Matrix (Fin n) (Fin n) k → Matrix (Fin n) (Fin n) O := fun A => A.map (Function.surjInv hsurj)
  have hLf : ∀ A, (Lf A).map r = A := fun A => by ext i j; simp [Lf, Function.surjInv_eq hsurj]
  let Q := Matrix (Fin n) (Fin n) k ⧸ Cen β
  have : Finite Q := Finite.of_surjective _ (Submodule.mkQ_surjective (Cen β))
  have : Fintype Q := Fintype.ofFinite Q
  let rep : Q → Matrix (Fin n) (Fin n) k := Function.surjInv (Submodule.mkQ_surjective (Cen β))
  have hrep : ∀ q, Submodule.mkQ (Cen β) (rep q) = q := Function.surjInv_eq _
  let S : (Fin rr → Q) → Matrix (Fin n) (Fin n) O := fun u => ∑ l : Fin rr, π ^ (l : ℕ) • Lf (rep (u l))
  have hk : ∀ u, ∃ g : GL (Fin n) O, g.val = 1 + π ^ 1 • S u := fun u => exists_mk r hloc hr le_rfl (S u)
  choose kk hkk using hk
  have hkK : ∀ u, kk u ∈ IntegralCongruenceSubgroup π 1 := fun u => ⟨_, hkk u⟩
  have hconj : ∀ (g : GL (Fin n) O) (h : H), g⁻¹ * (h : GL (Fin n) O) * g ∈ H := fun g h => conj_mem g h.2
  let χ : (Fin rr → Q) → H →* ℂ := fun u =>
    { toFun := fun h => χ0 ⟨(kk u)⁻¹ * h * kk u, hconj _ h⟩
      map_one' := by
        have e1 : (⟨(kk u)⁻¹ * ((1 : H) : GL (Fin n) O) * kk u, hconj _ 1⟩ : H) = 1 :=
          Subtype.ext (by simp)
        simp only [e1, map_one]
      map_mul' := fun x y => by
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        simp only [Subgroup.coe_mul]
        group }
  let v : (Fin rr → Q) → V := fun u => R (kk u) w
  have hv0 : ∀ u, v u ≠ 0 := fun u h => hw0 (by
    have := congrArg (R (kk u)⁻¹) h
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this)
  have hve : ∀ u (h : H), R h (v u) = χ u h • v u := fun u h => by
    have e1 : (h : GL (Fin n) O) * kk u = kk u * ((kk u)⁻¹ * h * kk u) := by group
    show R h (R (kk u) w) = χ0 ⟨(kk u)⁻¹ * h * kk u, hconj _ h⟩ • R (kk u) w
    rw [← Module.End.mul_apply, ← map_mul, e1, map_mul, Module.End.mul_apply]
    have h2 := hχ0 ⟨(kk u)⁻¹ * h * kk u, hconj _ h⟩
    simp only at h2
    rw [h2, map_smul]
  have hinj : Function.Injective χ := by
    intro u u' huu
    by_contra hne
    obtain ⟨i0, hi0, hmin⟩ : ∃ i0 : Fin rr, u i0 ≠ u' i0 ∧ ∀ l : Fin rr, l < i0 → u l = u' l := by
      have hex : ∃ l, u l ≠ u' l := Function.ne_iff.1 hne
      let s := Finset.univ.filter (fun l => u l ≠ u' l)
      have hs : s.Nonempty := let ⟨l, hl⟩ := hex; ⟨l, by simp [s, hl]⟩
      refine ⟨s.min' hs, (Finset.mem_filter.1 (s.min'_mem hs)).2, fun l hl => ?_⟩
      by_contra hne'
      exact absurd (s.min'_le l (by simp [s, hne'])) (not_le.2 hl)
    let Dl : Fin rr → Matrix (Fin n) (Fin n) O := fun l => Lf (rep (u l)) - Lf (rep (u' l))
    let E : Matrix (Fin n) (Fin n) O := ∑ l : Fin rr, if (i0 : ℕ) ≤ l then π ^ ((l : ℕ) - i0) • Dl l else 0
    have hSE : S u - S u' = π ^ (i0 : ℕ) • E := by
      simp only [S, E, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : (i0 : ℕ) ≤ l
      · rw [if_pos hl, smul_smul, ← pow_add, Nat.add_sub_cancel' hl, smul_sub]
      · rw [if_neg hl, smul_zero, hmin l (by rw [Fin.lt_def]; omega), sub_self]
    have hEr : E.map r = rep (u i0) - rep (u' i0) := by
      rw [show E.map r = r.mapMatrix E from rfl, map_sum, Finset.sum_eq_single i0]
      · rw [if_pos le_rfl, Nat.sub_self, pow_zero, one_smul, map_sub, RingHom.mapMatrix_apply,
          RingHom.mapMatrix_apply, hLf, hLf]
      · intro l _ hl
        by_cases h' : (i0 : ℕ) ≤ l
        · have hl' : (l : ℕ) ≠ i0 := fun h => hl (Fin.ext h)
          rw [if_pos h', RingHom.mapMatrix_apply, map_smul_r, map_pow, hr, zero_pow (by omega), zero_smul]
        · rw [if_neg h', map_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hDn : rep (u i0) - rep (u' i0) ∉ Cen β := by
      intro h
      apply hi0
      rw [← hrep (u i0), ← hrep (u' i0), Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact h
    obtain ⟨Yb, hYb⟩ := tr_ne ψ₀ hψ β _ hDn
    set k' := kk u' with hk'
    set g := k'⁻¹ * kk u with hg
    have hgval : g.val = 1 + π ^ ((i0 : ℕ) + 1) • ((k'⁻¹).val * E) := by
      have h1 : (k'⁻¹).val * k'.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 : (kk u).val = k'.val + π ^ ((i0 : ℕ) + 1) • E := by
        rw [hkk u, hk', hkk u', pow_one, pow_succ, mul_comm (π ^ (i0 : ℕ)) π, ← smul_smul, ← hSE,
          smul_sub]
        abel
      rw [hg, Units.val_mul, h2, mul_add, h1, mul_smul_comm]
    have hgK : g ∈ IntegralCongruenceSubgroup π 1 := mul_mem (inv_mem (hkK u')) (hkK u)
    have hGr : ((k'⁻¹).val * E).map r = rep (u i0) - rep (u' i0) := by
      rw [res_left r hr le_rfl (inv_mem (hkK u')), hEr]
    have hyp421 : (i0 : ℕ) < rr := i0.2
    have hm1 : 1 ≤ e - 1 - ((i0 : ℕ) + 1) := by omega
    have hmj : j ≤ e - 1 - ((i0 : ℕ) + 1) := by omega
    have hmi : e - 1 - ((i0 : ℕ) + 1) + ((i0 : ℕ) + 1) = e - 1 := by omega
    obtain ⟨y, hy⟩ := exists_mk r hloc hr hm1 (Lf Yb)
    have hyH : y ∈ H := Kl_mono hmj ⟨_, hy⟩
    have hyK1 : y ∈ IntegralCongruenceSubgroup π 1 := Kl_mono hm1 ⟨_, hy⟩
    have hc := comm_val π ((i0 : ℕ) + 1) (e - 1 - ((i0 : ℕ) + 1)) g y _ _ hgval hy
    rw [hmi] at hc
    have cH : y⁻¹ * g⁻¹ * y * g ∈ H := Kl_mono (show j ≤ e - 1 by omega) ⟨_, hc⟩
    have hkyH : k' * y * k'⁻¹ ∈ H := by simpa using hconj k'⁻¹ ⟨y, hyH⟩
    have hkey := DFunLike.congr_fun huu ⟨k' * y * k'⁻¹, hkyH⟩
    have h3 : χ0 (⟨y, hyH⟩ * ⟨_, cH⟩) = χ0 ⟨y, hyH⟩ := by
      have e1 : (⟨y, hyH⟩ * ⟨_, cH⟩ : H) = ⟨(kk u)⁻¹ * (k' * y * k'⁻¹) * kk u, hconj _ ⟨_, hkyH⟩⟩ :=
        Subtype.ext (by simp only [Subgroup.coe_mul, hg]; group)
      have e2 : (⟨y, hyH⟩ : H) = ⟨(kk u')⁻¹ * (k' * y * k'⁻¹) * kk u', hconj _ ⟨_, hkyH⟩⟩ :=
        Subtype.ext (by simp only [hk']; group)
      rw [e1, e2]
      exact hkey
    rw [map_mul] at h3
    have hc1 : χ0 ⟨_, cH⟩ = 1 := mul_left_cancel₀ (hne0 _) (h3.trans (mul_one _).symm)
    have hcw := hwI _ _ hc
    have hcw2 := hχ0 ⟨_, cH⟩
    rw [hc1, one_smul] at hcw2
    have h4 : ψ₀ (trace (β * ((y⁻¹ * g⁻¹).val * (Lf Yb * ((k'⁻¹).val * E) - (k'⁻¹).val * E * Lf Yb)).map r)) = 1 :=
      hsm (show _ • w = (1 : ℂ) • w by rw [← hcw, one_smul]; exact hcw2)
    have h5 : (Lf Yb * ((k'⁻¹).val * E) - (k'⁻¹).val * E * Lf Yb).map r =
        Yb * (rep (u i0) - rep (u' i0)) - (rep (u i0) - rep (u' i0)) * Yb := by
      rw [Matrix.map_sub _ (map_sub r),
        show (Lf Yb * ((k'⁻¹).val * E)).map r = (Lf Yb).map r * ((k'⁻¹).val * E).map r from Matrix.map_mul,
        show ((k'⁻¹).val * E * Lf Yb).map r = ((k'⁻¹).val * E).map r * (Lf Yb).map r from Matrix.map_mul,
        hLf, hGr]
    rw [res_left r hr le_rfl (mul_mem (inv_mem hyK1) (inv_mem hgK)), h5] at h4
    exact hYb h4
  have hli := indep_eig (G := H) (fun h => R h) χ hinj v hv0 hve
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fun, Fintype.card_fin] at hcard
  have hQ : Fintype.card Q = Fintype.card k ^ Module.finrank k Q := Module.card_eq_pow_finrank
  have hfr : Module.finrank k Q + Module.finrank k (Cen β) = n * n := by
    rw [Submodule.finrank_quotient_add_finrank, Module.finrank_matrix]
    simp
  have hCen := finrank_Cen_le hβ
  have hk1 : 1 ≤ Fintype.card k := Fintype.card_pos
  calc Fintype.card k ^ ((n * n - n) * rr) = (Fintype.card k ^ (n * n - n)) ^ rr := pow_mul _ _ _
    _ ≤ (Fintype.card Q) ^ rr := Nat.pow_le_pow_left (by rw [hQ]; exact Nat.pow_le_pow_right hk1 (by omega)) _
    _ ≤ _ := hcard
end count
end ArtinGaloisProofs.a5_e1dlo
