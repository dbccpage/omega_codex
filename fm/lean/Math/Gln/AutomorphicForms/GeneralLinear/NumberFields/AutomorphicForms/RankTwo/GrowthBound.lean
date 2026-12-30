import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.CharacterPairs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.ContinuationSizes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldBoundFromSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EulerProductSize
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.SizeOnLeftLines

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory
open Automorphic (IsChar)
open scoped Classical ComplexConjugate
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.B (LFunctionData Analytic)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

variable {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {K : Type} [Field K] [NumberField K] {Λ : Labels N K}
  [Fintype (Z ⧸ Λ.group)] {X : Nat.Primes → Slices Z} {A : C(Z, ℂ) → LFunctionData}

open GeneralLinearForms.B.growthK
open GeneralLinearForms.Proofs₂.GammaFactorReduction (finiteOrder_fun_mul)
open GeneralLinearForms.Arcs (Bdd Growth)

theorem s_growth (an : Analytic (frob N) X A) : St_growth Λ X A := by
  intro terms factors cond n φ α hn hφ
  have size := B.s_size B.s_euler
  obtain ⟨e, he⟩ := Cmp.rat_places
  have hq v := (he v).1
  have f1 := eventually_cofinite.1 (e.injective.tendsto_cofinite.eventually (factors n φ α hφ))
  have f2 := eventually_cofinite.1 hφ.unit
  set S := f1.toFinset ∪ f2.toFinset.image (·.under (𝓞 ℚ))
  have hf (v) (hv : v ∉ S) := not_not.1 fun x => hv (Finset.mem_union_left _ (f1.mem_toFinset.2 x))
  have gd (w : Pl K) (hw : w.under (𝓞 ℚ) ∉ S) : (α w).card = n ∧ ∀ z ∈ α w, ‖z‖ = 1 :=
    by_contra fun x => hw (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (f2.mem_toFinset.2 x)))
  clear_value S
  let a (i : ℕ) (w : Pl K) : ℂ := if w.under (𝓞 ℚ) ∈ S then 0 else (α w).toList.getD i 1
  have nm (w : Pl K) (i) : ‖a i w‖ = if w.under (𝓞 ℚ) ∈ S then 0 else 1 := by
    simp only [a]
    split_ifs with h
    · simp
    · rw [List.getD_eq_getElem?_getD]
      rcases t : (α w).toList[i]? with _ | z
      · simp
      · simp [(gd _ h).2 z (Multiset.mem_toList.1 (List.mem_of_getElem? t))]
  have rs (w : Pl K) (h : w.under (𝓞 ℚ) ∉ S) : (Multiset.range n).map (a · w) = α w := by
    simpa only [a, ite_eq_right h, (gd w h).1] using B.list_range (α w)
  clear_value a
  have bd : Bdd a := fun i w => by rw [nm]; split_ifs <;> simp
  refine ⟨a, bd, ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).5 _ S.eventually_cofinite_notMem).mono fun w h i _ => (nm w i).trans (ite_eq_right h), fun ϑ hϑ => ?_⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, ϑ = 1 + 2 * δ := ⟨(ϑ - 1) / 2, by ring⟩
  have δ0 : 0 < δ := by linarith
  obtain ⟨c, c0, B⟩ := cond n φ δ hn hφ.isChar δ0
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop.const_mul_atTop δ0).eventually_ge_atTop 1] with k hk hδ
  have k1 := Nat.le_ceil ((1 + δ) * k)
  have k2 := Nat.ceil_lt_add_one (show 0 ≤ (1 + δ) * k by positivity)
  generalize ⌈(1 + δ) * k⌉₊ = k' at k1 k2
  have k3 : (k : ℝ) ≤ k' := by linarith
  choose c₁ p₁ upp using fun m => size k (Module.finrank ℚ K * (n * m)) hk
  choose c₂ p₂ low using fun m => size k' (Module.finrank ℚ K * m) (hk.trans (by exact_mod_cast k3))
  let C (m : ℕ) := c₁ m * (c ^ k / c ^ (n * (1 + δ) * k) * (c ^ k' * c₂ m) ^ n) * ∏ v ∈ S, (1 + q v ^ (-(1 / 2 - k : ℝ))) ^ (Module.finrank ℚ K * (n * m))
  obtain ⟨C', hC⟩ := ((Set.finite_Iic n).image C).bddAbove
  refine ⟨C', fun m ψ τ T mM hψ cu h0 => mono ?_ (hC ⟨m, mM, rfl⟩)⟩
  have β0 := lr_ne (γ := τ) ⟨T, {τ}, by simpa using cu, by simp⟩
  have hβ := (terms m ψ τ hψ).2 T cu
  replace hf v hv := hf v hv m ψ τ T hψ cu
  generalize lr τ = β at β0 hβ hf ⊢
  have hχ := up_isChar (φ := φ * ψ) (hφ.isChar.mul hψ.isChar)
  have o := an.ok _ _ (up_isChar hψ.isChar)
  have o' := an.ok _ _ hχ
  have vd {x y : Multiset ℂ} (hx : 0 ∉ x) (hy : ∀ z ∈ y, z ≠ 0 ∧ ‖z‖ ≤ 1) (h : ∀ j : ℕ+, ps j x = ps j y) : x = y :=
    vandermonde_moment_uniqueness.2 x y (fun z => (Multiset.mem_add.1 z).elim hx fun z => (hy 0 z).1 rfl) fun j hj => h ⟨j, hj⟩
  have eβ (v) : inductionToRat β v = (A (up Λ ψ)).β (e v) := vd (fun z => let ⟨w, f, f0, _, z⟩ := of_mem_ind z; β0 w (by rwa [zero_pow f0] at z)) (o.roots _).2 fun j => by
    rw [← (he v).2, LocalRootsTwistInduction.localSum_induced_eq, ← hβ, an.terms _ _ (up_isChar hψ.isChar)]
  have bβ := down (β := β) fun v => eβ v ▸ o.roots _
  set γ : Sys K := fun w => ten ((Multiset.range n).map (a · w)) (β w)
  have zero (v z) (hz : z ∈ inductionToRat γ v) : z = 0 ↔ v ∈ S := by
    obtain ⟨w, f, f0, rfl, h⟩ := of_mem_ind hz
    simp only [γ, ten, Multiset.mem_bind, Multiset.mem_map] at h
    obtain ⟨_, ⟨i, -, rfl⟩, y, hy, h⟩ := h
    rw [← pow_eq_zero_iff f0, ← h, mul_eq_zero, or_iff_left (fun h : y = 0 => β0 w (h ▸ hy)), ← norm_eq_zero, nm]; simp
  have fac (v) (hv : v ∉ S) : inductionToRat γ v = (A (up Λ (φ * ψ))).β (e v) := by
    refine vd (fun z => hv ((zero v 0 z).1 rfl)) (o'.roots _).2 fun j => ?_
    rw [← (he v).2, LocalRootsTwistInduction.localSum_induced_eq, ← an.terms _ _ hχ, hf v hv, sm, sm]
    refine finsum_mem_congr rfl fun w hw => ?_
    simp only [γ, tn, rs w (((above hq w v).1 hw).symm ▸ hv)]
  have T0 : (A (up Λ (φ * ψ))).T = 0 := by simpa [h0] using (h0.symm.trans (an.poles _ _ hχ)).symm
  have le (v) : ∀ z ∈ (A (up Λ (φ * ψ))).β (e v), ‖z‖ ≤ 1 := fun z hz => ((o'.roots _).2 z hz).2
  refine ⟨fun s => (A (up Λ (φ * ψ))).L s * ∏ v ∈ S, eulerFactorPolynomial ((A (up Λ (φ * ψ))).β (e v)) (qs v s), (A (up Λ ψ)).L, finiteOrder_fun_mul _ _ (finiteOrder_lFunction o' T0) (finiteOrder_multiset_prod S.val fun v => finiteOrder_eulerFactor v _),
    ⟨(std o).1, (std o).2, 1, fun s hs => ?_⟩, ⟨1, fun s hs => ?_⟩, fun s hs => ?_⟩
  · refine (places hq o hs).unique ?_
    simpa [ten, eβ] using tw (a := fun _ => 1) (n := 1) (fun _ _ => by simp) bβ hs
  · refine HasProd.unique ?_ (tw bd bβ hs)
    convert (places hq o' hs).mul (hasProd_prod_of_ne_finset_one (s := S) (f := fun v => if v ∈ S then eulerFactorPolynomial ((A (up Λ (φ * ψ))).β (e v)) (qs v s) else 1)
      fun v hv => by simp [hv]) using 2 with v
    · split_ifs with hv
      · rw [inv_mul_cancel₀ (Proofs₂.SelbergMembership_one.eul_ne v ((numberFieldPlaces_residueCard_holds ℚ).1 v) _ (le v) s (by linarith)), inv_eq_one]
        exact Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 fun z hz => by simp [(zero v z hz).2 hv])
      · rw [fac v hv, mul_one]
    · exact Finset.prod_congr rfl fun v hv => by simp [hv]
  · obtain ⟨y0, u, -⟩ := upp m _ s.im o'
    obtain ⟨x0, -, t, ht, l⟩ := low m _ s.im o
    obtain ⟨b1, b2⟩ := B m ψ s.im (hψ.pos cu) mM hψ.isChar
    rw [show (1 / 2 - k + s.im * I : ℂ) = s from Complex.ext (by simp [hs]) (by simp)] at u
    refine ⟨1 / 2 - k' + t * I, ⟨by simp; linarith, by simp; linarith, by simpa using ht⟩, ?_⟩
    have b := u.trans (mul_le_mul_of_nonneg_left (bound c0 x0 y0 b1 b2 k1 l) (p₁ m).le)
    rw [norm_mul, norm_prod, mul_right_comm, mul_assoc (c₁ m)]
    refine mul_le_mul b (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_) (by positivity) ((norm_nonneg _).trans b)
    simpa only [qs, norm_cpow_eq_rpow_re_of_pos (q_pos v), neg_re, hs] using eul_le (o'.roots _).1 (le v) (qs v s)

end GeneralLinearForms.RankTwo
