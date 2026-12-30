import Gln.Functoriality.Statements.LocalFields.ArtinConductor.KernelDependence
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneDictionary.EpsilonArtinConductor.ConductorKernelDependence.ArtinConductorKernel
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.ConductorKernelDependence.CharacterConductorInduction

def PowEqOneOnUnits (x : Pt) (χ : x.Kˣ →* ℂˣ) (M : ℕ) : Prop := ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → χ u ^ M = 1

theorem weilCharacter_coe (x : Pt) (χ : x.Kˣ →* ℂˣ) (w : x.W) : chQ x χ (w : G) = χ (weilReciprocityMap x w) := subgroupExtendByZero_coe _ w

theorem conj_comm (a b : ℂˣ) : a⁻¹ * b * a = b := by rw [mul_comm, mul_inv_cancel_left]

theorem twist (x : Pt) (χ : x.Kˣ →* ℂˣ) (hc : Continuous χ) : ∃ (N₁ : Fld) (χ₀ : x.Kˣ →* ℂˣ),
    FiniteDimensional ℚ N₁ ∧ Continuous χ₀ ∧ (∀ g : x.W, (g : G) ∈ Gal N₁ → χ₀ (weilReciprocityMap x g) = 1) ∧
    ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → χ₀ u = χ u := by
  have W := LocalCoefficients.wlf.weil
  have R := LocalCoefficients.wlf.rc
  obtain ⟨ρ, hs, hρ⟩ := (R.ch1 x (chQ x χ)).2 ⟨χ, hc, rfl⟩
  have hirr : Irred ρ := ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩
  obtain ⟨N₁, f₁, z, hz⟩ := struct W hs hirr
  obtain ⟨χ₀, hc0, e0⟩ := (R.ch1 x _).1 ⟨twR (weilNormHom W x (-z)) ρ, hs.tw W (-z), rfl⟩
  have e1 : chQ x χ₀ = chQ x χ * nrm x.k x.P (-z) := by rw [← e0, character_twist_weilNormHom, ← hρ]
  refine ⟨N₁, χ₀, f₁, hc0, fun g hg => ?_, fun u hu => ?_⟩
  · have h2 : ch (twR (weilNormHom W x (-z)) ρ) g = 1 := by
      rw [ch, subgroupExtendByZero_coe, hz g hg]; simp
    rw [e0, weilCharacter_coe] at h2
    exact Units.ext h2
  · obtain ⟨w, rfl, hw⟩ := unit_rec hu
    have := congrFun e1 w
    rw [Pi.mul_apply, nrm_I W x _ hw, mul_one, weilCharacter_coe, weilCharacter_coe] at this
    exact Units.ext this

theorem exists_y (x : Pt) {N₂ : Fld} (f₂ : FiniteDimensional ℚ N₂) (n₂ : (Gal N₂).Normal) (k₂ : x.k ≤ N₂)
    (χ₀ : x.Kˣ →* ℂˣ) (t₀ : ∀ g : x.W, (g : G) ∈ Gal N₂ → χ₀ (weilReciprocityMap x g) = 1) :
    ∃ y : Pt, x.IsLocalExtension y ∧ y.k ≤ N₂ ∧ ∀ g : x.W, ((g : G) ∈ y.W ↔ χ₀ (weilReciprocityMap x g) = 1) := by
  have W := LocalCoefficients.wlf.weil
  let H : Subgroup G :=
    { carrier := {d | d ∈ x.D ∧ ∃ w : x.W, (w : G)⁻¹ * d ∈ Gal N₂ ∧ χ₀ (weilReciprocityMap x w) = 1}
      one_mem' := ⟨x.D.one_mem, 1, by simp, by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, wa, ha', ea⟩ ⟨hb, wb, hb', eb⟩
        refine ⟨x.D.mul_mem ha hb, wa * wb, ?_, by rw [map_mul, map_mul, ea, eb, one_mul]⟩
        have e : ((wa * wb : x.W) : G)⁻¹ * (a * b) =
            (wb : G)⁻¹ * ((wa : G)⁻¹ * a) * (wb : G)⁻¹⁻¹ * ((wb : G)⁻¹ * b) := by
          simp only [Subgroup.coe_mul]; group
        rw [e]
        exact (Gal N₂).mul_mem (n₂.conj_mem _ ha' _) hb'
      inv_mem' := by
        rintro a ⟨ha, w, hw, ew⟩
        refine ⟨x.D.inv_mem ha, w⁻¹, ?_, by rw [map_inv, map_inv, ew, inv_one]⟩
        have e : ((w⁻¹ : x.W) : G)⁻¹ * a⁻¹ = (w : G) * ((w : G)⁻¹ * a)⁻¹ * (w : G)⁻¹ := by
          simp only [Subgroup.coe_inv]; group
        rw [e]
        exact n₂.conj_mem _ ((Gal N₂).inv_mem hw) _ }
  obtain ⟨y, hxy, hyD, hyk⟩ := exists_point_decomposition_eq_field_le x f₂ n₂ (Gal_anti k₂) H (fun d hd => hd.1)
    (fun d hd => ⟨hd.1, 1, by simpa using hd.2, by simp⟩)
  refine ⟨y, hxy, hyk, fun g => ?_⟩
  rw [WeilDeligneTheory.E.memW hxy, hyD]
  constructor
  · rintro ⟨-, -, w, hw, ew⟩
    have hm : (w : G)⁻¹ * g ∈ x.W := x.W.mul_mem (x.W.inv_mem w.2) g.2
    have := t₀ ⟨_, hm⟩ hw
    have e : (⟨(w : G)⁻¹ * g, hm⟩ : x.W) = w⁻¹ * g := rfl
    rw [e, map_mul, map_mul, map_inv, map_inv, ew, inv_one, one_mul] at this
    exact this
  · intro h
    exact ⟨g.2, (W.le x).2 g.2, g, by simp, h⟩

theorem exists_ord {x : Pt} {N : Fld} {χ : x.Kˣ →* ℂˣ} (hL : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) (hF : WeilDeligneDictionary.EpsilonArtinConductor.Fac x N (chQ x χ)) :
    ∃ M, 0 < M ∧ PowEqOneOnUnits x χ M := by
  obtain ⟨N', f', n', g', -⟩ := exists_normal_gal_le_gal hL.1 hL.1
  have hi : (Gal N').index ≠ 0 := (gal_fi f').1
  have h2 : ((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).index ≠ 0 := fun e =>
    hi (Subgroup.index_eq_zero_of_relIndex_eq_zero e)
  refine ⟨((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).index, Nat.pos_of_ne_zero h2, fun u hu => ?_⟩
  obtain ⟨w, rfl, hw⟩ := unit_rec hu
  have hq : (((⟨w, hw⟩ : LocalInertiaGroup x.k x.P) : LocalInertiaGroup x.k x.P ⧸ (Gal N').subgroupOf (LocalInertiaGroup x.k x.P))) ^
      ((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).index = 1 := pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq
  have e := fac_iff.1 hF ((w : G) ^ ((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).index)
    ⟨(LocalInertiaGroup x.k x.P).pow_mem hw _, g' (by simpa using hq)⟩
  rw [← Subgroup.coe_pow, weilCharacter_coe] at e
  rw [← map_pow, ← map_pow]
  exact Units.val_eq_one.1 e

theorem artin_eq_conductor_induction_step (hE : WeilDeligneDictionary.EpsilonArtinConductor.EpsilonExponentProperties₂) (hR : WeilDeligneDictionary.EpsilonArtinConductor.RamificationGroupProperties₂) (hQ : WeilDeligneDictionary.EpsilonArtinConductor.Quot) (hA : WeilDeligneDictionary.EpsilonArtinConductor.ArtinConductorInduction₃) (M : ℕ) (hM : 0 < M)
    (ih : ∀ M' < M, 0 < M' → ∀ (x : Pt) (N : Fld) (χ : x.Kˣ →* ℂˣ), WeilDeligneDictionary.EpsilonArtinConductor.Lev x N → Continuous χ →
      WeilDeligneDictionary.EpsilonArtinConductor.Fac x N (chQ x χ) → PowEqOneOnUnits x χ M' → WeilDeligneDictionary.EpsilonArtinConductor.artin x N (chQ x χ) = WeilDeligneTheory.cond x χ)
    (x : Pt) (N : Fld) (χ : x.Kˣ →* ℂˣ) (hL : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) (hc : Continuous χ)
    (hF : WeilDeligneDictionary.EpsilonArtinConductor.Fac x N (chQ x χ)) (ho : PowEqOneOnUnits x χ M) : WeilDeligneDictionary.EpsilonArtinConductor.artin x N (chQ x χ) = WeilDeligneTheory.cond x χ := by
  have W := LocalCoefficients.wlf.weil
  have R := LocalCoefficients.wlf.rc
  obtain ⟨N₁, χ₀, f₁, hc0, t₁, a₀⟩ := twist x χ hc
  obtain ⟨N₂, f₂, n₂, g₂, g₂₁⟩ := exists_normal_gal_le_gal hL.1 f₁
  have lN : N ≤ N₂ := fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (g₂ hg) z hz
  have k₂ : x.k ≤ N₂ := hL.2.1.trans lN
  have hL₂ : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N₂ := ⟨f₂, k₂, fun g _ h hh => n₂.conj_mem h hh g⟩
  have hF₂ : WeilDeligneDictionary.EpsilonArtinConductor.Fac x N₂ (chQ x χ) := fac_iff.2 fun h hh => fac_iff.1 hF h ⟨hh.1, g₂ hh.2⟩
  rw [← hQ x N N₂ _ hL hL₂ lN hF]
  obtain ⟨y, hxy, hyk, memY⟩ := exists_y x f₂ n₂ k₂ χ₀ fun g hg => t₁ g (g₂₁ hg)
  obtain ⟨-, f, -, hq, -, hfi, -⟩ := W.sub x y hxy
  set m := y.W.relIndex x.W with hm
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → x.Kˣ →* ℂˣ, ψ = fun j => χ * χ₀ ^ j := ⟨_, rfl⟩
  have ψapp : ∀ j u, ψ j u = χ u * χ₀ u ^ j := fun j u => by
    rw [hψ]; simp only [MonoidHom.mul_apply, MonoidHom.pow_apply]
  have hψu : ∀ j (u : x.Kˣ), Valued.v (u : x.K) = 1 → ψ j u = χ u ^ (1 + j) := fun j u hu => by
    rw [ψapp, a₀ u hu, add_comm, pow_succ']
  have cψ : ∀ j, Continuous (ψ j) := fun j => by
    have : ⇑(ψ j) = fun u => χ u * χ₀ u ^ j := funext (ψapp j)
    rw [this]; exact hc.mul (hc0.pow j)
  have fψ : ∀ j, WeilDeligneDictionary.EpsilonArtinConductor.Fac x N₂ (chQ x (ψ j)) := fun j => fac_iff.2 fun h hh => by
    have hW' := (W.le x).1 hh.1
    have e := fac_iff.1 hF₂ h hh
    rw [weilCharacter_of_mem x χ hW'] at e
    rw [weilCharacter_of_mem x _ hW', hψu j _ (rec_unit ⟨h, hW'⟩ hh.1), Units.val_eq_one.1 e, one_pow, Units.val_one]
  have ov : Ov x y 1 := ⟨hxy.1, one_mem _, by simp [hxy.2]⟩
  have c0 : IsCh x.k x.P 1 (chQ x χ) := (R.ch1 x _).2 ⟨χ, hc, rfl⟩
  have cy : IsCh y.k y.P 1 (restrictConjCharacter y.W 1 (chQ x χ)) := (ov.res W (isWeilCharacter_iff.1 c0)).isWeilCharacter₂
  have ty : ∀ g ∈ LocalInertiaGroup y.k y.P, restrictConjCharacter y.W 1 (chQ x χ) g = 1 := fun g hg => by
    have gy : g ∈ y.W := (W.le y).1 hg
    have gx : g ∈ x.W := ((WeilDeligneTheory.E.memW hxy).1 gy).1
    have gI : g ∈ LocalInertiaGroup x.k x.P := ⟨hxy.2 ▸ hg.1, Gal_anti hxy.1 hg.2⟩
    rw [restrictConjCharacter_of_mem gy, inv_one, one_mul, mul_one, weilCharacter_of_mem x χ gx, ← a₀ _ (rec_unit ⟨g, gx⟩ gI),
      (memY ⟨g, gx⟩).1 gy, Units.val_one]
  obtain ⟨χy, hcy, ey⟩ := (R.ch1 y _).1 cy
  have cdy : WeilDeligneTheory.cond y χy = 0 := Nat.sInf_eq_zero.2 (Or.inl fun u hu _ => by
    obtain ⟨w, rfl, hw⟩ := unit_rec hu
    have := congrFun ey w
    rw [ty w hw, weilCharacter_coe] at this
    exact Units.ext this.symm)
  have ex_y : WeilDeligneDictionary.EpsilonArtinConductor.HasEpsilonExponent₅ y (restrictConjCharacter y.W 1 (chQ x χ)) (((0 : ℕ) : ℝ) + (nPsi y (psi y) : ℝ)) := by
    have := hE.one y χy hcy
    rwa [cdy, ← ey] at this
  have ex_ind := hE.ind x y 1 _ _ f hxy hq cy ex_y
  have hfin : Finite (x.W ⧸ y.W.subgroupOf x.W) := Subgroup.finite_quotient_of_finiteIndex
  have pm : ∀ g : x.W, χ₀ (weilReciprocityMap x g) ^ m = 1 := fun g => by
    let φ : x.W →* ℂˣ := χ₀.comp (weilReciprocityMap x)
    have hk : y.W.subgroupOf x.W = φ.ker := by
      ext g; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, memY]; rfl
    have em : m = Nat.card (x.W ⧸ φ.ker) := by rw [hm, ← hk]; rfl
    have h1 : ((g : x.W ⧸ φ.ker)) ^ Nat.card (x.W ⧸ φ.ker) = 1 := pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow] at h1
    rw [em]; exact h1
  have hind : induceCharacter x.W y.W (restrictConjCharacter y.W 1 (chQ x χ)) = ∑ j ∈ Finset.range m, chQ x (ψ j) := by
    funext g
    rw [Finset.sum_apply]
    by_cases hg : g ∈ x.W
    · set r := weilReciprocityMap x ⟨g, hg⟩
      have e1 : ∀ j ∈ Finset.range m, chQ x (ψ j) g = (χ r : ℂ) * (χ₀ r : ℂ) ^ j := fun j _ => by
        rw [weilCharacter_of_mem x _ hg, ψapp, Units.val_mul, Units.val_pow_eq_pow_val]
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, induceCharacter, subgroupExtendByZero_of_mem₂ _ hg]
      have e2 : ∀ c : x.W ⧸ y.W.subgroupOf x.W,
          restrictConjCharacter y.W 1 (chQ x χ) ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) =
            if χ₀ r = 1 then (χ r : ℂ) else 0 := fun c => by
        have hc' : χ₀ (weilReciprocityMap x (c.out⁻¹ * ⟨g, hg⟩ * c.out)) = χ₀ r := by
          simp only [map_mul, map_inv, conj_comm, r]
        have hχ : χ (weilReciprocityMap x (c.out⁻¹ * ⟨g, hg⟩ * c.out)) = χ r := by
          simp only [map_mul, map_inv, conj_comm, r]
        by_cases h0 : χ₀ r = 1
        · have hy : ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) ∈ y.W := (memY _).2 (hc'.trans h0)
          rw [if_pos h0, restrictConjCharacter_of_mem hy, inv_one, one_mul, mul_one, weilCharacter_coe, hχ]
        · have hy : ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) ∉ y.W := fun h => h0 (hc'.symm.trans ((memY _).1 h))
          rw [if_neg h0, restrictConjCharacter_of_not_mem hy]
      have := Fintype.ofFinite (x.W ⧸ y.W.subgroupOf x.W)
      rw [finsum_congr e2, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      change (m : ℂ) * _ = _
      by_cases h0 : χ₀ r = 1
      · rw [if_pos h0, h0, Units.val_one, Finset.sum_congr rfl fun j _ => one_pow j, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, mul_comm]
      · have hne : (χ₀ r : ℂ) ≠ 1 := fun h => h0 (Units.val_eq_one.1 h)
        have hp : (χ₀ r : ℂ) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, pm, Units.val_one]
        rw [if_neg h0, mul_zero, geom_sum_eq hne, hp, sub_self, zero_div, mul_zero]
    · rw [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
      exact (Finset.sum_eq_zero fun j _ => subgroupExtendByZero_of_not_mem _ hg).symm
  rw [hind] at ex_ind
  have ex_sum := (epsilonExponent_sum hE x (fun j => chQ x (ψ j))
    (fun j => ((WeilDeligneTheory.cond x (ψ j) : ℕ) : ℝ) + ((nPsi x (psi x) : ℤ) : ℝ))
    (fun j => ⟨(R.ch1 x _).2 ⟨ψ j, cψ j, rfl⟩, hE.one x (ψ j) (cψ j)⟩) m).2
  have eqR := hE.uniq x _ _ _ ex_ind ex_sum
  have eqZ : (f : ℤ) * nPsi y (psi y) = ∑ j ∈ Finset.range m, ((WeilDeligneTheory.cond x (ψ j) : ℤ) + nPsi x (psi x)) := by
    have : ((f : ℤ) * nPsi y (psi y) : ℝ) = ((∑ j ∈ Finset.range m, ((WeilDeligneTheory.cond x (ψ j) : ℤ) + nPsi x (psi x)) : ℤ) : ℝ) := by
      push_cast; rw [← eqR]; push_cast; ring
    exact_mod_cast this
  have fy : WeilDeligneDictionary.EpsilonArtinConductor.Fac y N₂ (restrictConjCharacter y.W 1 (chQ x χ)) := fun g hg h hh => by
    rw [ty g hg, ty (g * h) ((LocalInertiaGroup y.k y.P).mul_mem hg hh.1)]
  obtain ⟨-, hAi⟩ := hA x y N₂ 1 _ f hxy hyk hL₂ hq cy fy
  have art0 : WeilDeligneDictionary.EpsilonArtinConductor.artin y N₂ (restrictConjCharacter y.W 1 (chQ x χ)) = 0 :=
    artin_triv fun g hg => by rw [ty g hg, ty 1 (LocalInertiaGroup y.k y.P).one_mem]
  rw [art0, hind, artin_sum hL₂] at hAi
  have eqC : ∑ j ∈ Finset.range m, WeilDeligneDictionary.EpsilonArtinConductor.artin x N₂ (chQ x (ψ j)) =
      ∑ j ∈ Finset.range m, ((WeilDeligneTheory.cond x (ψ j) : ℕ) : ℂ) := by
    have h1 := congrArg (fun t : ℤ => (t : ℂ)) eqZ
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_add] at h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    push_cast at hAi
    linear_combination hAi + h1
  have hterm : ∀ j ∈ Finset.range m, WeilDeligneDictionary.EpsilonArtinConductor.artin x N₂ (chQ x (ψ j)) - ((WeilDeligneTheory.cond x (ψ j) : ℕ) : ℂ) =
      if Nat.Coprime (1 + j) M then WeilDeligneDictionary.EpsilonArtinConductor.artin x N₂ (chQ x χ) - ((WeilDeligneTheory.cond x χ : ℕ) : ℂ) else 0 := fun j _ => by
    split_ifs with hcop
    · have hk : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → (χ u = 1 ↔ ψ j u = 1) := fun u hu => by
        rw [hψu j u hu]
        constructor
        · intro h; rw [h, one_pow]
        · intro h
          have := pow_gcd_eq_one.2 ⟨h, ho u hu⟩
          rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at this
      rw [artin_congr hR hL₂ hF₂ (fψ j) (weilCharacter_ker_inertia_iff hk), cond_congr hk]
    · have dpos : 0 < Nat.gcd (1 + j) M := Nat.gcd_pos_of_pos_right _ hM
      have d1 : Nat.gcd (1 + j) M ≠ 1 := hcop
      obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (1 + j) M
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_right (1 + j) M
      have bpos : 0 < b := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hb; omega
      have blt : b < M := by
        have : 2 ≤ Nat.gcd (1 + j) M := by omega
        nlinarith
      have ord' : PowEqOneOnUnits x (ψ j) b := fun u hu => by
        rw [hψu j u hu, ← pow_mul, ha, show Nat.gcd (1 + j) M * a * b = Nat.gcd (1 + j) M * b * a by ring,
          ← hb, pow_mul, ho u hu, one_pow]
      rw [ih b blt bpos x N₂ (ψ j) hL₂ (cψ j) (fψ j) ord', sub_self]
  have hsum : ∑ j ∈ Finset.range m,
      (if Nat.Coprime (1 + j) M then WeilDeligneDictionary.EpsilonArtinConductor.artin x N₂ (chQ x χ) - ((WeilDeligneTheory.cond x χ : ℕ) : ℂ) else 0) = 0 := by
    rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, eqC, sub_self]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
  have m0 : 0 < m := Nat.pos_of_ne_zero hfi.1
  have hpos : ((Finset.range m).filter fun j => Nat.Coprime (1 + j) M).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 m0, by simp⟩⟩
  rcases mul_eq_zero.1 hsum with h | h
  · exact absurd (by exact_mod_cast h) hpos
  · exact sub_eq_zero.1 h

theorem artin_eq_conductor_of_powEqOneOnUnits (hE : WeilDeligneDictionary.EpsilonArtinConductor.EpsilonExponentProperties₂) (hR : WeilDeligneDictionary.EpsilonArtinConductor.RamificationGroupProperties₂) (hQ : WeilDeligneDictionary.EpsilonArtinConductor.Quot) (hA : WeilDeligneDictionary.EpsilonArtinConductor.ArtinConductorInduction₃) : ∀ M, 0 < M →
    ∀ (x : Pt) (N : Fld) (χ : x.Kˣ →* ℂˣ), WeilDeligneDictionary.EpsilonArtinConductor.Lev x N → Continuous χ → WeilDeligneDictionary.EpsilonArtinConductor.Fac x N (chQ x χ) →
      PowEqOneOnUnits x χ M → WeilDeligneDictionary.EpsilonArtinConductor.artin x N (chQ x χ) = WeilDeligneTheory.cond x χ := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih => exact fun hM x N χ hL hc hF ho => artin_eq_conductor_induction_step hE hR hQ hA M hM ih x N χ hL hc hF ho

end WeilDeligneDictionary.EpsilonArtinConductor.ConductorKernelDependence.CharacterConductorInduction
