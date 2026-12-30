import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.OddMatrixIdentities
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.La
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer Wh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem toGL_levi_torus (w : Ov v) (ν : LocalCocharacter n v) (h0 : ν (cO w) = 0) :
    toGL w (mG (tA ν)) = tμ (2 * n + 1) w.1 (fun a => wtM ν w ((ixE n).symm a)) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  obtain ⟨i, rfl⟩ := (ixE n).surjective a
  obtain ⟨j, rfl⟩ := (ixE n).surjective b
  rw [toGL_val, flagMatrix_apply_index, mat_oddLevi]
  simp only [tμ, dg, Equiv.symm_apply_apply, diagonal_apply, (ixE n).injective.eq_iff]
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [cocharacterTorusElement_eq_diagonal, dg, wtM, wG, diagonal_apply, semilocalEval_star, h0, apply_ite (evO w), apply_ite (evO (cO w)), semilocalEval_cocharacterUnit,
      semilocalEval_cocharacterUnit_inv]
  split_ifs
  · show cL _ (((unif (cO w).1 ^ ν (cO w) i)⁻¹ : (Fv E (cO w).1)ˣ).val) = 1
    rw [h0, Pi.zero_apply, zpow_zero, inv_one, Units.val_one, map_one]
  · rfl
def sw : OddUnitaryIndex n → OddUnitaryIndex n := Sum.elim (Sum.elim (fun i => .inl (.inr i)) (fun i => .inl (.inl i))) fun u => .inr u
theorem indexEquiv_rev (x : OddUnitaryIndex n) : (ixE n x).rev = ixE n (sw x) := by
  rcases x with (i | i) | i <;> ext <;> simp [ixE, sw, Fin.val_rev] <;> omega
theorem cocharacterWeight_conjugatePlace {ν : LocalCocharacter n v} {w : Ov v} (h0 : ν (cO w) = 0) (x : OddUnitaryIndex n) : wtM ν (cO w) x = -wtM ν w (sw x) := by
  rcases x with (i | i) | i <;> simp [wtM, wG, sw, h0]
theorem mem_contractedUnipotentRadical_iff {ν : LocalCocharacter n v} {u : LocalOddUnitary n v} : u ∈ contractedUnipotentRadical ν ↔ ∀ w' : Ov v, Rad (wtM ν w') (gw w' u.1).val := by
  simp [contractedUnipotentRadical, Subgroup.mem_iInf, mem_unipotentRadicalGL]
theorem rad_to (w : Ov v) (ν : LocalCocharacter n v) {u : LocalOddUnitary n v} (hu : u ∈ contractedUnipotentRadical ν) :
    toGL w u ∈ unipotentRadicalGL (fun a => wtM ν w ((ixE n).symm a)) (Fv E w.1) := by
  rw [mem_unipotentRadicalGL]
  intro a b hab
  obtain ⟨i, rfl⟩ := (ixE n).surjective a
  obtain ⟨j, rfl⟩ := (ixE n).surjective b
  simp only [Equiv.symm_apply_apply] at hab
  have := (mem_contractedUnipotentRadical_iff.1 hu w) i j hab
  rw [placeComponent_val_apply] at this
  rw [toGL_val, flagMatrix_apply_index]
  refine this.trans ?_
  simp [one_apply, (ixE n).injective.eq_iff]
theorem rad_of (hs : Split v) (w : Ov v) (ν : LocalCocharacter n v) (h0 : ν (cO w) = 0) {h : GL (Fin (2 * n + 1)) (Fv E w.1)}
    (hh : h ∈ unipotentRadicalGL (fun a => wtM ν w ((ixE n).symm a)) (Fv E w.1)) : ∃ u ∈ contractedUnipotentRadical ν, toGL w u = h := by
  obtain ⟨u, rfl⟩ := lift hs w h
  refine ⟨u, mem_contractedUnipotentRadical_iff.2 fun w' => ?_, rfl⟩
  have r1 := mem_unipotentRadicalGL.1 hh
  have r2 := mem_unipotentRadicalGL.1 (inv_mem hh)
  intro i j hij
  rw [placeComponent_val_apply]
  rcases placeOver_eq_or_eq_conj w w' with rfl | rfl
  · have := r1 (ixE n i) (ixE n j) (by simpa using hij)
    rw [toGL_val, flagMatrix_apply_index] at this
    refine this.trans ?_
    simp [one_apply, (ixE n).injective.eq_iff]
  · have e := ev_c w u (ixE n i) (ixE n j)
    rw [flagMatrix_apply_index] at e
    refine e.trans ?_
    have k1 := cocharacterWeight_conjugatePlace h0 i
    have k2 := cocharacterWeight_conjugatePlace h0 j
    have := r2 (ixE n j).rev (ixE n i).rev (by
      rw [indexEquiv_rev, indexEquiv_rev]; simp only [Equiv.symm_apply_apply]; omega)
    rw [this]
    by_cases e : i = j
    · subst e; simp; exact RingHom.map_one (cw w)
    · simp [one_apply, e, Ne.symm e, (ixE n).injective.eq_iff]; exact RingHom.map_zero (cw w)
theorem jac_tr {G H : Type} [Group G] [Group H] (f : G →* H) {ρ : AutomorphicComparison.Rp H} {𝒲 : Submodule ℂ (G → ℂ)}
    (T : ρ.Y →ₗ[ℂ] (G → ℂ)) (hT : Function.Injective T) (rT : LinearMap.range T = 𝒲)
    (iT : ∀ g y, T (ρ.π (f g) y) = rt g (T y)) {U : Subgroup G} {U' : Subgroup H} (h1 : ∀ u ∈ U, f u ∈ U')
    (h2 : ∀ u' ∈ U', ∃ u ∈ U, f u = u') (t : G) (lam : ℂ) (h : JacEig 𝒲 U t lam) : IsJacquetModuleEigenvalue ρ U' (f t) lam := by
  have key : Submodule.span ℂ {x | ∃ u ∈ U, ∃ ξ ∈ 𝒲, x = rt u ξ - ξ} =
      (Submodule.span ℂ {x | ∃ u ∈ U', ∃ y, x = ρ.π u y - y}).map T := by
    rw [Submodule.map_span]; congr 1; ext x; constructor
    · rintro ⟨u, hu, ξ, hξ, rfl⟩
      rw [← rT] at hξ; obtain ⟨y, rfl⟩ := hξ
      exact ⟨ρ.π (f u) y - y, ⟨f u, h1 u hu, y, rfl⟩, by rw [map_sub, iT]⟩
    · rintro ⟨_, ⟨u', hu', y, rfl⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := h2 u' hu'
      exact ⟨u, hu, T y, rT ▸ ⟨y, rfl⟩, by rw [map_sub, iT]⟩
  obtain ⟨ξ, hξ, hn, hl⟩ := h
  rw [key] at hn hl
  rw [← rT] at hξ; obtain ⟨y, rfl⟩ := hξ
  refine ⟨y, fun hy => hn ⟨y, hy, rfl⟩, ?_⟩
  obtain ⟨x, hx, e⟩ := hl
  have : x = ρ.π (f t) y - lam • y := hT (by rw [e, map_sub, map_smul, iT])
  exact this ▸ hx
end UnitaryLift.La
end
end
section
open NumberField Filter Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.La
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer Wh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem fundamentalCoweight_conjugatePlace (hs : Split v) (w : Ov v) (i : ℕ) : omV w n i (cO w) = 0 := by
  simp [omV, Pi.single_apply, (split_iff' w).1 hs]
theorem mu_eq (hs : Split v) (w : Ov v) {i : ℕ} (hi : i ≤ n) :
    (fun a : Fin (2 * n + 1) => wtM (omV w n i) w ((ixE n).symm a)) = fun a : Fin (2 * n + 1) => if (a : ℕ) < i then (1 : ℤ) else 0 := by
  funext a
  obtain ⟨x, rfl⟩ := (ixE n).surjective a
  rw [Equiv.symm_apply_apply]
  rcases x with (j | j) | j
  · by_cases hj : (j : ℕ) < i <;> simp [wtM, wG, omV, om, ixE, hj]
  · have := j.2
    simp only [wtM, wG, Sum.elim_inl, Sum.elim_inr, fundamentalCoweight_conjugatePlace hs, Pi.neg_apply, Pi.zero_apply, neg_zero]
    rw [if_neg]; simp [ixE]; omega
  · simp only [wtM, wG, Sum.elim_inr, Pi.zero_apply]
    rw [if_neg]; simp [ixE]; omega
theorem prod_ite_lt_eq_prod_range (m i : ℕ) (hi : i ≤ m) (c : ℕ → ℝ) :
    ∏ a : Fin m, (if (a : ℕ) < i then c a else 1) = ∏ a ∈ Finset.range i, c a := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then c a else 1), ← Finset.prod_filter]
  congr 1; ext a; simp; omega
theorem sum_fin (m i : ℕ) (hi : i ≤ m) :
    ∑ a : Fin m, |(((if (a : ℕ) < i then 1 else 0 : ℤ)) : ℝ)| = i := by
  have e : ∀ a : Fin m, |(((if (a : ℕ) < i then 1 else 0 : ℤ)) : ℝ)| = if (a : ℕ) < i then 1 else 0 := fun a => by
    split_ifs <;> simp
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < i then (1 : ℝ) else 0), Finset.sum_boole]
  have : (Finset.range m).filter (· < i) = Finset.range i := by ext a; simp; omega
  simp [this]
theorem δ_eq (hs : Split v) (w : Ov v) {i : ℕ} (hi : i ≤ n) :
    δnh w.1 (fun a : Fin (2 * n + 1) => if (a : ℕ) < i then (1 : ℤ) else 0) = δG (omV w n i) := by
  have q0 := residueCard_pos₃ w.1
  rw [δG, prod_placesOver_of_split hs w]
  have h1 : ∏ j : Fin n, qv (cO w).1 ^ (-((n : ℤ) - j) * omV w n i (cO w) j) = 1 := by simp [fundamentalCoweight_conjugatePlace hs]
  rw [h1, mul_one, δnh]
  calc _ = ∏ a : Fin (2 * n + 1), (if (a : ℕ) < i then qv w.1 ^ (-((n : ℝ) - (a : ℕ))) else 1) :=
        Finset.prod_congr rfl fun a _ => by
          split_ifs
          · congr 1; push_cast; ring
          · simp
    _ = ∏ a ∈ Finset.range i, qv w.1 ^ (-((n : ℝ) - a)) := prod_ite_lt_eq_prod_range _ _ (by omega) (fun a => qv w.1 ^ (-((n : ℝ) - a)))
    _ = ∏ j : Fin n, (if (j : ℕ) < i then qv w.1 ^ (-((n : ℝ) - (j : ℕ))) else 1) :=
        (prod_ite_lt_eq_prod_range _ _ hi (fun a => qv w.1 ^ (-((n : ℝ) - a)))).symm
    _ = _ := Finset.prod_congr rfl fun j _ => by
          simp only [omV, Pi.single_eq_same, om]; split_ifs
          · rw [← Real.rpow_intCast]; congr 1; push_cast; ring
          · simp
end UnitaryLift.La
end
end
section
open NumberField Filter Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open La in
theorem oddUnitaryExponentBound_of_iso {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} (hs : Split v)
    (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ρ : ∀ w : Ov v, Rp (GLv (Fin (2 * n + 1)) w.1)) (θ : ℝ)
    (h : ∀ w, IsIsomorphicViaPlace w 𝒲 (ρ w) ∧ HasJacquetExponentsBoundedBy (ρ w) θ) : OddUnitaryExponentBound 𝒲 θ := by
  intro w i lam hi1 hi2 hj
  obtain ⟨⟨T, hT, rT, iT⟩, hE⟩ := h w
  have h0 := fundamentalCoweight_conjugatePlace hs w (n := n) i
  have J := jac_tr (toGL w) T hT rT iT (fun u hu => rad_to w _ hu) (fun u' hu' => rad_of hs w _ h0 hu') _ lam hj
  rw [toGL_levi_torus w _ h0, mu_eq hs w hi2] at J
  have b := hE _ lam (fun a b hab => by have := Fin.le_def.1 hab; split_ifs <;> omega) J
  rw [δ_eq hs w hi2, sum_fin _ _ (by omega)] at b
  rwa [mul_comm (i : ℝ)]
theorem split_exponent_bound : SplitPlaceExponentBound := fun _ _ _ _ _ _ _ _ _ hs 𝒲 ρ θ h => oddUnitaryExponentBound_of_iso hs 𝒲 ρ θ h
theorem La.famBd_mono {K : Type} [Field K] [NumberField K] {w : Pl K} {N : ℕ} {ρ : Rp (GLv (Fin N) w)} {θ θ' : ℝ}
    (h : FamBd ρ θ) (le : θ ≤ θ') : FamBd ρ θ' := by
  obtain ⟨𝔣, s, a, b, c, d⟩ := h
  exact ⟨𝔣, s, a, fun i => (b i).trans le, c, d⟩
theorem lift_exp (hF : UnitaryCuspFamilyBoundExists) (hE : ExponentBoundOfFamilyBound) : AllL fun _ _ _ n _ _ m σ0 ℒ =>
    ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v, ∃ θ < (1 / 2 : ℝ), OddUnitaryExponentBound (𝒲 v) θ := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL' σ 𝒲 z hT v
  obtain ⟨l1, -⟩ := hL' σ 𝒲 z hT
  have hb : ∀ w : Ov v, ∃ θ < (1 / 2 : ℝ), 0 ≤ θ ∧ FamBd ((τ σ).loc w.1) θ := fun w =>
    hF k _ (τ σ) w.1 (by omega) l1.unit
  by_cases hs : Split v
  · obtain ⟨θ1, h1, p1, b1⟩ := hb (chosenPlaceAbove₂ v)
    obtain ⟨θ2, h2, p2, b2⟩ := hb (cO (chosenPlaceAbove₂ v))
    refine ⟨max θ1 θ2, max_lt h1 h2, oddUnitaryExponentBound_of_iso hs (𝒲 v) (fun w => (τ σ).loc w.1) _ fun w => ⟨l1.split v hs w, ?_⟩⟩
    refine hE _ _ _ _ _ (by omega) ?_
    rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
    · exact La.famBd_mono b1 (le_max_left _ _)
    · exact La.famBd_mono b2 (le_max_right _ _)
  · obtain ⟨θ, h, p, b⟩ := hb (chosenPlaceAbove₂ v)
    exact ⟨θ, h, l1.exp v hs θ p (hE _ _ _ _ _ (by omega) b)⟩
end UnitaryLift
end
end
section
end
