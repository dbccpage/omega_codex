import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.HeisenbergFreeness.HeisenbergMaps

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.HeisenbergFreeness
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def frKer {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {la : F → ℤ_[p]}
    (hla : IsHom p V la) (n : ℕ) : Subgroup F where
  carrier := {y | y ∈ V ∧ PadicInt.toZModPow n (la y) = 0}
  mul_mem' := fun {a b} ha hb =>
    ⟨V.mul_mem ha.1 hb.1, by rw [hla.2 a ha.1 b hb.1, map_add, ha.2, hb.2, add_zero]⟩
  one_mem' := ⟨V.one_mem, by rw [isHom_map_one₂ p hla, map_zero]⟩
  inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, by rw [isHom_map_inv₃ p hla ha.1, map_neg, ha.2, neg_zero]⟩

theorem fr_isHom_mono {F : Type} [Group F] [TopologicalSpace F] {V V' : Subgroup F}
    {lam : F → ℤ_[p]} (h : IsHom p V lam) (hVV : V' ≤ V) : IsHom p V' lam :=
  ⟨h.1.mono fun _ hx => hVV hx, fun x hx y hy => h.2 x (hVV hx) y (hVV hy)⟩

theorem fr_main : FR_Cut p := by
  intro F _ _ V V' la l k x g hVo hAb hla hl hT hV' hx hlx hg hgV'
  classical
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hxV : x ∈ V := ((hV' x).1 hx).1
  have hKV : ∀ n, frKer p hla n ≤ V := fun n y hy => hy.1
  have hKo : ∀ n, IsOpen (frKer p hla n : Set F) := fun n =>
    hla.1.isOpen_inter_preimage hVo ((isLocallyConstant_toZModPow₄ p n).isOpen_fiber 0)
  have hKmono : ∀ {m n : ℕ}, m ≤ n → frKer p hla n ≤ frKer p hla m := by
    intro m n hmn y hy
    refine ⟨hy.1, ?_⟩
    rw [← PadicInt.cast_toZModPow m n hmn, hy.2, ZMod.cast_zero]
  have hAbK : ∀ n, HasAbelianisationCoordinates p (frKer p hla n) := fun n => hAb _ (hKo n) (hKV n)
  have hlag : la g ≠ 0 := by
    intro h0
    exact hgV' ((hV' g).2 ⟨hg, by rw [h0, map_zero]⟩)
  set j := (la g).valuation with hj
  set u := PadicInt.unitCoeff hlag with hu
  have hgu : la g = (u : ℤ_[p]) * (p : ℤ_[p]) ^ j := PadicInt.unitCoeff_spec hlag
  have hjk : j + 1 ≤ k := by
    by_contra hc
    push Not at hc
    apply hgV'
    refine (hV' g).2 ⟨hg, (fr_dvd_iff p).2 ?_⟩
    rw [hgu]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  have hgK : g ∈ frKer p hla j := ⟨hg, (fr_dvd_iff p).2 (by rw [hgu]; exact dvd_mul_left _ _)⟩
  have hV'W : V' ≤ frKer p hla (j + 1) := fun y hy => hKmono hjk ((hV' y).1 hy)
  have hWK : frKer p hla (j + 1) ≤ frKer p hla j := hKmono (Nat.le_succ j)
  have hxW : x ∈ frKer p hla (j + 1) := hV'W hx
  obtain ⟨T, hTl, hTa⟩ := hT (j + 1)
  have hT1 : T 1 = 0 := by
    have := hTa 1 V.one_mem 1 V.one_mem
    rw [isHom_map_one₂ p hla, zero_mul, map_zero, add_zero, one_mul] at this
    simpa using this
  let cj := ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j))
  have hcj : ∀ a : ℤ_[p], cj (PadicInt.toZModPow (j + 1) a) = PadicInt.toZModPow j a := fun a =>
    RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow j (j + 1) (Nat.le_succ j)) a
  let Tb : F → ZMod (p ^ j) := fun y => cj (T y)
  have hTbl : IsLocallyConstant (fun y : frKer p hla j => Tb y) :=
    (fr_lc_restr (hKV j) hTl).comp cj
  have hTba : ∀ y ∈ frKer p hla j, ∀ z ∈ frKer p hla j, Tb (y * z) = Tb y + Tb z := by
    intro y hy z hz
    simp only [Tb, hTa y hy.1 z hz.1, map_add, hcj, map_mul, hy.2, zero_mul, add_zero]
  obtain ⟨h1, π1, e1, hπ1, he1, hrep1⟩ := fr_fact p (hAbK j) Tb hTbl hTba
  let c : Fin h1 → ℤ_[p] := fun i => ((Tb (e1 i)).val : ℤ_[p])
  let H : F → ℤ_[p] := fun y => ∑ i, c i * π1 i y
  have hH : IsHom p (frKer p hla j) H := isHom_comb p π1 hπ1 c
  have hHT : ∀ y ∈ frKer p hla j, PadicInt.toZModPow j (H y) = Tb y := by
    intro y hy
    rw [hrep1 y hy]
    simp [H, c, map_sum, map_mul]
  let t : F → ZMod (p ^ (j + 1)) := fun y => T y - PadicInt.toZModPow (j + 1) (H y)
  have htl : IsLocallyConstant (fun y : frKer p hla (j + 1) => t y) :=
    (fr_lc_restr (hKV (j + 1)) hTl).comp₂ (fr_lc_hom p (fr_isHom_mono p hH hWK) (j + 1))
      (fun a b => a - b)
  have hta : ∀ y ∈ frKer p hla (j + 1), ∀ z ∈ frKer p hla (j + 1), t (y * z) = t y + t z := by
    intro y hy z hz
    simp only [t, hTa y hy.1 z hz.1, hH.2 y (hWK hy) z (hWK hz), map_add, map_mul, hy.2, zero_mul]
    ring
  have htj : ∀ y ∈ frKer p hla (j + 1), cj (t y) = 0 := by
    intro y hy
    simp only [t, map_sub, hcj]
    rw [hHT y (hWK hy), sub_self]
  obtain ⟨h2, π2, e2, hπ2, he2, hrep2⟩ := fr_fact p (hAbK (j + 1)) t htl hta
  have hd : ∀ i, ∃ d : ℤ_[p], ((t (e2 i)).val : ℤ_[p]) = (p : ℤ_[p]) ^ j * d := by
    intro i
    apply (fr_dvd_iff p).1
    rw [← hcj, map_natCast, ZMod.natCast_zmod_val]
    exact htj _ (he2 i)
  choose d hd using hd
  let mu : F → ℤ_[p] := fun y => ∑ i, d i * π2 i y
  have hmu : IsHom p (frKer p hla (j + 1)) mu := isHom_comb p π2 hπ2 d
  have hkey : ∀ y ∈ frKer p hla (j + 1),
      PadicInt.toZModPow (j + 1) ((p : ℤ_[p]) ^ j * mu y) = t y := by
    intro y hy
    rw [hrep2 y hy]
    simp only [mu, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← hd i, map_mul, map_natCast, ZMod.natCast_zmod_val]
  have hgi : g⁻¹ ∈ V := V.inv_mem hg
  have hc : g * x * g⁻¹ ∈ V' := by
    refine (hV' _).2 ⟨V.mul_mem (V.mul_mem hg hxV) hgi, ?_⟩
    rw [hla.2 _ (V.mul_mem hg hxV) _ hgi, hla.2 _ hg _ hxV, isHom_map_inv₃ p hla hg]
    have := ((hV' x).1 hx).2
    rw [show la g + la x + -la g = la x by ring, this]
  have hcW : g * x * g⁻¹ ∈ frKer p hla (j + 1) := hV'W hc
  have hdiff : t (g * x * g⁻¹) - t x = PadicInt.toZModPow (j + 1) (la g * l x) := by
    have hxK := hWK hxW
    have hgiK : g⁻¹ ∈ frKer p hla j := (frKer p hla j).inv_mem hgK
    have hHc : H (g * x * g⁻¹) = H x := by
      rw [hH.2 _ ((frKer p hla j).mul_mem hgK hxK) _ hgiK, hH.2 _ hgK _ hxK,
        isHom_map_inv₃ p hH hgK]
      ring
    have e1 := hTa g hg (x * g⁻¹) (V.mul_mem hxV hgi)
    have e2 := hTa x hxV g⁻¹ hgi
    have e3 := hTa g hg g⁻¹ hgi
    rw [mul_inv_cancel, hT1] at e3
    rw [hl.2 x hxV g⁻¹ hgi] at e1
    have hA : PadicInt.toZModPow (j + 1) (la x) = 0 := hxW.2
    simp only [map_mul, map_add] at e1 e2 e3
    simp only [t]
    rw [hHc, map_mul]
    rw [← mul_assoc g x] at e1
    linear_combination e1 + e2 - e3 + PadicInt.toZModPow (j + 1) (l g⁻¹) * hA
  refine ⟨mu, fr_isHom_mono p hmu hV'W, fun hD => ?_⟩
  have h3 : PadicInt.toZModPow (j + 1)
      ((p : ℤ_[p]) ^ j * (mu (g * x * g⁻¹) - mu x) - la g * l x) = 0 := by
    rw [map_sub, mul_sub, map_sub, hkey _ hcW, hkey _ hxW, hdiff, sub_self]
  rw [fr_dvd_iff, hgu, show (p : ℤ_[p]) ^ j * (mu (g * x * g⁻¹) - mu x) -
      (u : ℤ_[p]) * (p : ℤ_[p]) ^ j * l x =
      (p : ℤ_[p]) ^ j * ((mu (g * x * g⁻¹) - mu x) - (u : ℤ_[p]) * l x) by ring, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero j hp0)] at h3
  have h4 : (p : ℤ_[p]) ∣ (u : ℤ_[p]) * l x := by
    have := Dvd.dvd.sub hD h3
    rwa [sub_sub_cancel] at this
  have h5 : IsUnit (p : ℤ_[p]) := isUnit_of_dvd_unit h4 (u.isUnit.mul hlx)
  rw [PadicInt.isUnit_iff, PadicInt.norm_p] at h5
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have := inv_lt_one_of_one_lt₀ this
  linarith

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.HeisenbergFreeness
