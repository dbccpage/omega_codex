import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.ResidueKummerCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CocycleRoots

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Lc
open AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

theorem lc_end {K : Type} [Field K] {u D q : K} {M : ℕ+} {h : ℕ} (hu : u ≠ 0) (hD : D ≠ 0)
    (he : D = q ^ (M : ℕ) * u ^ (h : ZMod M).val) : ∃ z : K, z ≠ 0 ∧ D = u ^ h * z ^ (M : ℕ) := by
  have hq : q ≠ 0 := by
    rintro rfl
    rw [zero_pow M.ne_zero, zero_mul] at he
    exact hD he
  refine ⟨q / u ^ (h / M), div_ne_zero hq (pow_ne_zero _ hu), ?_⟩
  have h1 : u ^ h = u ^ (h % M) * (u ^ (h / M)) ^ (M : ℕ) := by
    rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
  rw [he, ZMod.val_natCast, h1, div_pow, mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hu)), mul_comm]

theorem lc_loc : Kum_Cut → Dec_Cut → EigenbasisWeightCount := by
  intro hK hD k _ _ E _ _ _ _ _ _ pr ε m x K _ _ y M h j i l d hε hm hy hL hij hlj hC
  obtain ⟨Ω, iF, iA, iB, iT, iC, ι, N, hNn, π, hι, hkill, hnrm, hc, hpr, hun, hcusp⟩ := hL
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc K)
  obtain ⟨la, hla, hlx⟩ := exists_character_dual_cusp hm j M
  have hN := hkill la hla
  choose O f x' ν hA hf hiff hI hν hπ hx' using hcusp
  choose r hr using fun c : Fin (m + 2) => IsAlgClosed.exists_pow_nat_eq
    (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) M.pos
  have hζ : IsPrimitiveRoot (ι (ε M)) (M : ℕ) := (hε.1 M).map_of_injective ι.injective
  have hχν : ∀ c : Fin (m + 2), lc_chi π la (ν c) = if c = j then (h : ZMod M) else 0 := by
    intro c
    have h1 : f c * x' c * (f c)⁻¹ ∈ pr.ker := lc_ker hι hpr (hI c).1 (hπ c)
    have h2 : x' c ∈ pr.ker := by
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem (hf c)) h1) (hf c)
    rw [lc_chi_eq hι hpr hla hN (hI c).1 (hπ c), characterModOn_conj_eq hla (hf c) h2, hx' c la hla, hlx c]
    simp
  have apply_eq_root_pow_mul := hK K Ω (m + 2) y M (ι (ε M)) (lc_chi π la) r ν O hy hζ (isCharacterModOn_lineCharacter hι hpr hc hla hN)
    (fun O' a hA' hne γ hγ => by
      rw [lc_chi_eq hι hpr hla hN hγ.1 (e := 1) (hun O' a hA' hne γ hγ), characterModOn_one hla])
    (fun c => ⟨hA c, hI c, hr c, hν c (r c) (hr c)⟩)
  have hprod : ∏ c : Fin (m + 2), r c ^ (lc_chi π la (ν c)).val = r j ^ (h : ZMod M).val := by
    rw [Finset.prod_eq_single j (fun c _ hc => by rw [hχν c, if_neg hc, ZMod.val_zero, pow_zero])
      (fun h => absurd (Finset.mem_univ j) h), hχν j, if_pos rfl]
  rw [hprod] at apply_eq_root_pow_mul
  obtain ⟨rr, hrr, hcoc⟩ := hC M
  obtain ⟨ρ, hρ, hρM, hrρ⟩ := lc_rho (hA i) hζ (hr j)
  obtain ⟨ρ', hρ', hρM', hrρ'⟩ := lc_rho (hA l) hζ (hr j)
  have hyi : y i - y j ≠ 0 := sub_ne_zero.2 (hy.ne hij)
  have hyl : y l - y j ≠ 0 := sub_ne_zero.2 (hy.ne hlj)
  have hρ0 : ρ ≠ 0 := fun h0 => by
    rw [h0, zero_pow M.ne_zero] at hρM
    exact hyi ((map_eq_zero _).1 hρM.symm)
  have hρ0' : ρ' ≠ 0 := fun h0 => by
    rw [h0, zero_pow M.ne_zero] at hρM'
    exact hyl ((map_eq_zero _).1 hρM'.symm)
  have hr0 : r j ≠ 0 := fun h0 => by
    rw [h0, zero_sub] at hrρ
    exact lc_alg_unit (hA i).2.1 hρ.neg (neg_ne_zero.2 hρ0) hrρ
  have hz0 : ι (ε M) ≠ 0 := hζ.ne_zero M.ne_zero
  have hS0 : (ρ / ρ') ^ (h : ZMod M).val ≠ 0 := pow_ne_zero _ (div_ne_zero hρ0 hρ0')
  have hSa : IsAlgebraic K ((ρ / ρ') ^ (h : ZMod M).val) := by
    rw [div_eq_mul_inv]
    exact (hρ.mul (IsAlgebraic.inv_iff.2 hρ')).pow _
  have hT0 := mul_ne_zero hS0 (pow_ne_zero (la (f i) - la (f l)).val hz0)
  obtain ⟨q, hq⟩ := lc_fix_mem (K := K)
    (ι rr / ((ρ / ρ') ^ (h : ZMod M).val * ι (ε M) ^ (la (f i) - la (f l)).val))
    (by
      rw [div_eq_mul_inv]
      exact (lc_alg hι rr).mul (IsAlgebraic.inv_iff.2 (hSa.mul ((lc_alg hι _).pow _))))
    (fun τ => by
      obtain ⟨δ, hδO, hδτ⟩ := hD K Ω (O i) (y i) τ (hA i)
      obtain ⟨δ', hδO', hδτ'⟩ := hD K Ω (O l) (y l) τ (hA l)
      obtain ⟨a, ha, hτ⟩ := lc_tau_grp hm hι hpr hla hN hnrm (hε.1 M).pow_eq_one
        ((hlx i).trans (if_neg hij)) ((hlx l).trans (if_neg hlj)) (hf i) (hf l) (hiff i) (hiff l)
        (hcoc la hla hlx) hδO hδτ hδO' hδτ'
      have hS := lc_tau_fld (hA i).2.1 (hA l).2.1 hr0 (hr j) hρ hρ' hrρ hrρ' hδO hδτ hδO' hδτ'
        (apply_eq_root_pow_mul _ (mul_inv_mem_geometricGroup hδτ hδτ'))
      have hp := rootOfUnity_pow_val_coboundary hζ.pow_eq_one a (la (f i) - la (f l)) (lc_chi π la (δ * δ'⁻¹))
      rw [map_div₀, map_mul, hS, hτ, map_pow τ (ι (ε M)), ha, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz0) hS0) (pow_ne_zero _ (pow_ne_zero _ hz0))) hT0]
      linear_combination (ι rr * (ρ / ρ') ^ (h : ZMod M).val) * hp)
  refine lc_end (q := q) (div_ne_zero hyi hyl) ((map_ne_zero _).2 (d.1 M).ne_zero) ?_
  apply (algebraMap K Ω).injective
  rw [eq_div_iff hT0] at hq
  rw [← hι, ← hrr, map_pow, ← hq, map_mul, map_pow, map_pow, map_div₀, ← hρM, ← hρM', mul_pow, mul_pow,
    ← div_pow, pow_right_comm (ι (ε M)), hζ.pow_eq_one, one_pow, mul_one, pow_right_comm (ρ / ρ')]

theorem lc_lev : Pui_Cut → LevelStatement := levelGenusAndPoints_of_inertia_generated

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Lc
