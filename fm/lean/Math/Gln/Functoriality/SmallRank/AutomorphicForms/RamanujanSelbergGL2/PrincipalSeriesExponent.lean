import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.AtkinOperatorPrincipalSeries
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Dichotomy
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Computation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.LocalVector
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Gln.Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.Main
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.DefinitionProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.EigenvectorExistence
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.LatticeCuspMeans
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.HeckeCosetProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.LocalEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.UnipotentFixedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Smoothing
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.HeckeCosets
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace TemperedRankTwoDichotomy
variable {K : Type} [Field K] [NumberField K]
theorem flath_j (π : Cusp K (Fin 2)) (v : Pl K) : ∃ (ρ : Rp (GLv (Fin 2) v)) (j : ρ.Y →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ)), ρ.Good ∧
    (∀ y, j y ∈ π.fin) ∧ (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ Function.Injective j := by
  obtain ⟨ρ, hg, -, hsp⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).fin v
  obtain ⟨ψ, hψ, hne⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).ne
  obtain ⟨j, hjf, hji, hj0⟩ : ∃ j : ρ.Y →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ), (∀ y, j y ∈ π.fin) ∧
      (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ j ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne (Submodule.span_induction (p := fun x _ => x = 0) ?_ rfl
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) (hsp hψ))
    rintro x ⟨j, h1, h2, y, rfl⟩
    rw [hc j h1 h2]; rfl
  refine ⟨ρ, j, hg, hjf, hji, LinearMap.ker_eq_bot.1 ?_⟩
  refine (hg.2.2 (LinearMap.ker j) fun h x hx => ?_).resolve_right fun h => hj0 (LinearMap.ker_eq_top.1 h)
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hji, hx]; funext g; rfl
theorem open_of (v : Pl K) (f : G K → ℂ) {W : Set (GL (Fin 2) (Fv K v))} (hW : W ∈ nhds 1)
    (h : ∀ k ∈ W, ∀ g, f (g * jFin v k) = f g) : IsOpen {k | ∀ g, f (g * jFin v k) = f g} := by
  let S : Subgroup (GL (Fin 2) (Fv K v)) :=
    { carrier := {k | ∀ g, f (g * jFin v k) = f g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * jFin v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  exact Subgroup.isOpen_of_mem_nhds S (g := 1) (Filter.mem_of_superset hW h)
theorem no_exp (hA : IsoA) (hB : IsoB) (hD : IsoD) (hS : SanDom) (hL : LocF) (hBd : Bdd) (hR : RamanujanAll K)
    (π : Cusp K (Fin 2)) (hu : π.Unitary) (v : Pl K) {χ₁ χ₂ : (Fv K v)ˣ →* ℂˣ} {t : ℝ} (ht : t < 0)
    (h₁ : ∀ u, ‖(χ₁ u : ℂ)‖ = ‖(u : Fv K v)‖ ^ t) (h₂ : ∀ u, ‖(χ₂ u : ℂ)‖ = ‖(u : Fv K v)‖ ^ (-t))
    (E : AutomorphicRepresentationsGL.Lc.Emb (PS χ₁ χ₂) (π.loc v)) : False := by
  obtain ⟨e, hE⟩ := hA K
  obtain ⟨-, hj, -⟩ := hB K e hE
  obtain ⟨hc, hun, hx, ⟨hf, hr⟩, -⟩ := hL K v
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hr' := hr
  obtain ⟨ρ, J, hg, hjf, hji, hinj⟩ := flath_j π v
  have hloc : π.IsLoc v ρ := by
    obtain ⟨y₀, hy₀⟩ := @exists_ne _ hg.2.1 0
    exact ⟨hg, J, fun h => hy₀ (hinj (by simp [h])), fun y => (hjf y).1, hji⟩
  obtain ⟨T, ti, tm, te⟩ := AutomorphicRepresentationsGL.Lc.emb_iso E (AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalHarmonicAnalysis.locAll.1 K 2 π v).2.2.1 ρ hloc))
  have hϖ : Unif (SymplecticTransfer.unif v) := ((hun _).1).2 (SymplecticTransfer.norm_unif v)
  have hv := ((hun _).2).1 hϖ
  set ϖ := SymplecticTransfer.unif v with hϖd
  have p0 : 0 < ‖(ϖ : Fv K v)‖ := norm_pos_iff.2 ϖ.ne_zero
  have big : 1 < ‖(ϖ : Fv K v)‖ ^ t := Real.one_lt_rpow_of_pos_of_lt_one_of_neg p0 hϖ.1 ht
  have small : ‖(ϖ : Fv K v)‖ ^ (-t) < 1 := Real.rpow_lt_one p0.le hϖ.1 (by linarith)
  have hne : χ₁ ϖ ≠ χ₂ ϖ := fun h => by
    have a := h₁ ϖ
    rw [h, h₂] at a
    linarith
  obtain ⟨y₀, hy₀⟩ := @exists_ne _ hg.2.1 0
  obtain ⟨y, hy0, hn, hU⟩ := eig_gen (PrincipalSeriesHeckeU.UM_completion_of_locF hL K v) hr' hϖ (PrincipalSeriesHeckeU.q_loc hL hr' hϖ) ti tm te hy₀ hne
  have hψ0 : J y ≠ 0 := fun h => hy0 (hinj (by simpa using h))
  have hcb : IsAdelicCuspFormGLTwo (J y) := hBd K π hu _ (hjf y) hψ0
  have hφ : IsCusp fun g => J y (e g) := hD hB hS K e _ hE hcb
  have key : ∀ (u : ρ.Y) k g, J u (e (g * jFin v k)) = J (ρ.π k u) (e g) := fun u k g => by
    rw [hji, map_mul, hj]; rfl
  have hq := hR _ v ϖ (√(Fintype.card (𝓞 K ⧸ v.asIdeal)) * χ₁ ϖ) hφ hv ?_ ?_ ?_
  · rw [hc _ _ hr', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h₁] at hq
    have s0 : 0 < √(Ideal.absNorm v.asIdeal : ℝ) := by
      refine Real.sqrt_pos.2 ?_
      rw [← hc _ _ hr']
      have := PrincipalSeriesHeckeU.nonempty_of_reps hr'
      exact_mod_cast Fintype.card_pos
    nlinarith
  · refine open_of v (fun g => J y (e g)) ((hg.1 y).mem_nhds (by simp)) fun k hk g => ?_
    show J y (e (g * jFin v k)) = J y (e g)
    rw [key, show ρ.π k y = y from hk]
  · intro x g
    rw [key, hn _ ((hx _).1.2 x.2)]
  · intro g
    have h := congrArg (fun f => J f (e g)) hU
    simp only [UOp, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [heckeU, finsum_eq_sum_of_fintype, key]
    exact h
end TemperedRankTwoDichotomy
theorem convF : ConvF := by
  intro hA hB hD hS hL hBd I k _ hR π hu v
  obtain ⟨M, s, -⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_inputs I k (AutomorphicTensorProduct.cf π two_pos) v hu
  refine ⟨M, s, ?_⟩
  have g := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v
  have d := AutomorphicTensorProduct.isDual_conj_of_unitary (x := WeilDeligneTheory.ptV k v) g (LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc hu (LocalHarmonicAnalysis.locAll.1 k _ π v).1)
  rcases TemperedRankTwoDichotomy.tempered_rank_two_dichotomy (x := WeilDeligneTheory.ptV k v) g d s with h | ⟨χ, t, -, ht, h₀, h₁, E⟩
  · exact h
  · exact (TemperedRankTwoDichotomy.no_exp hA hB hD hS hL hBd hR π hu v ht h₀ h₁ E).elim
end GT
end
end
section
open NumberField Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
namespace PrincipalSeriesExponentVanishing
open AutomorphicRepresentationsGL.CM (RotationGeneratorMatrix rot exp_cont)
variable {K : Type} [Field K] [NumberField K]
theorem par {k κ : ℤ} (h : (-1 : ℂ) ^ k = (-1) ^ κ) : Even (k - κ) := by
  by_contra o
  have := (Int.not_even_iff_odd.1 o).neg_one_zpow (α := ℂ)
  rw [zpow_sub₀ (by norm_num), h, div_self (zpow_ne_zero _ (by norm_num))] at this
  norm_num at this
theorem algRe {x τ : ℝ} (hx : |x| < 1 / 2) {L : ℂ} {m : ℤ} (hL : L = 1 / 4 - ((2 * (x : ℂ) + τ * I) / 2) ^ 2)
    (h : (∃ r : ℝ, 1 / 4 ≤ r ∧ L = r) ∨ ∃ k : ℤ, 2 ≤ k ∧ k ≤ |m| ∧ Even (m - k) ∧ L = k / 2 * (1 - k / 2)) : x = 0 := by
  have e : L = ((1 / 4 - x ^ 2 + τ ^ 2 / 4 : ℝ) : ℂ) + ((-(x * τ) : ℝ) : ℂ) * I := by
    rw [hL]; push_cast; linear_combination (-(τ : ℂ) ^ 2 / 4) * I_sq
  have key : ∀ s : ℝ, L = s → x = 0 ∨ (τ = 0 ∧ 1 / 4 - x ^ 2 = s) := fun s h => by
    rw [e] at h
    have re := congrArg Complex.re h
    have im := congrArg Complex.im h
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at re im
    rcases mul_eq_zero.1 (neg_eq_zero.1 im) with h0 | h0
    · exact Or.inl h0
    · subst h0; exact Or.inr ⟨rfl, by linarith⟩
  have hx2 := abs_lt.1 hx
  have q : x ^ 2 < 1 / 4 := by nlinarith
  rcases h with ⟨r, hr, h⟩ | ⟨k, hk, -, -, h⟩
  · rcases key r h with h0 | ⟨-, h0⟩
    · exact h0
    · have : x ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg x))
  · rcases key ((k : ℝ) / 2 * (1 - k / 2)) (by rw [h]; push_cast; ring) with h0 | ⟨-, h0⟩
    · exact h0
    · have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [sq_nonneg x]
theorem algCo {u₀ u₁ : ℂ} {κ k : ℤ} {t : ℝ} (hp : Even (k - κ)) (hx : |u₀.re| < 1 / 2) (hs : u₀.re + u₁.re = 0)
    (h : (1 / 4 - ((u₀ - u₁ + (κ : ℂ) / 2) / 2) ^ 2 : ℂ) = 1 / 4 - (((k : ℂ) / 2 + t * I) / 2) ^ 2) : u₀.re = 0 := by
  have e : ((u₀ - u₁ + (κ : ℂ) / 2) / 2) ^ 2 = (((k : ℂ) / 2 + t * I) / 2) ^ 2 := by linear_combination -h
  have c1 : (κ : ℂ) / 2 = (((κ : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have c2 : (k : ℂ) / 2 = (((k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2] at e
  obtain ⟨n, hn⟩ := hp
  have hn' : (k : ℝ) - κ = n + n := by exact_mod_cast hn
  have hz : ∃ z : ℤ, 2 * u₀.re = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
    · have a : u₀ - u₁ + (((κ : ℝ) / 2 : ℝ) : ℂ) = (((k : ℝ) / 2 : ℝ) : ℂ) + t * I := by linear_combination 2 * e
      have re := congrArg Complex.re a
      simp only [add_re, sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, add_zero, sub_self] at re
      exact ⟨n, by linarith⟩
    · have a : u₀ - u₁ + (((κ : ℝ) / 2 : ℝ) : ℂ) = -((((k : ℝ) / 2 : ℝ) : ℂ) + t * I) := by linear_combination 2 * e
      have re := congrArg Complex.re a
      simp only [add_re, sub_re, neg_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, add_zero, sub_self] at re
      exact ⟨-κ - n, by push_cast; linarith⟩
  obtain ⟨z, hz⟩ := hz
  have a := abs_lt.1 hx
  have z1 : (z : ℝ) < 1 := by linarith
  have z2 : (-1 : ℝ) < z := by linarith
  have : z = 0 := by
    have : z < 1 := by exact_mod_cast z1
    have : -1 < z := by exact_mod_cast z2
    omega
  subst this
  simpa using hz
theorem hol_T {j : G2 ℂ →* AdelicGLTwo₄ K} {V} {P : Submodule ℂ (G2 ℂ → ℂ)} {T} (gk : IsGK P) (hT : IsGKModuleMap j P V T)
    {f} (hf : f ∈ P) (X : M2 ℂ) :
    lieHol (.id _) X f ∈ P ∧ lieHol j X (T f) = T (lieHol (.id _) X f) := by
  have m1 := (gk f hf).2.2.2 X
  have m2 := (gk f hf).2.2.2 (I • X)
  rw [hol_lin]
  refine ⟨add_mem (P.smul_mem _ m1) (P.smul_mem _ m2), funext fun g => ?_⟩
  have e1 := congrFun (lie_T hT hf X) g
  have e2 := congrFun (lie_T hT hf (I • X)) g
  simp only [lieHol, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2]
  ring
theorem tpR (hB : IsoB) (hD : IsoD) (hS : SanDom) (hBd : Bdd) (hSm : SmT) {e : G K ≃ₜ* AdelicGLTwo₄ K} (he : IsE e)
    (hSel : SelbergReal K) (π : Cusp K (Fin 2)) (hU : π.Unitary) (w : RP K) (φ) (hφ : HasRealParameter (jR w) π.1 φ) :
    ∀ a ∈ φ, a.2 = 0 := by
  obtain ⟨β, a, ε, T, hc, hp, gk, hT, hfin, f, hf, h0⟩ := exR π w
  obtain rfl : φ = Finset.univ.val.map a := ((LocalHarmonicAnalysis.parR_iff π w φ).1 hφ).trans ((LocalHarmonicAnalysis.parR_iff π w _).1 hp).symm
  have ms := (RankinSelbergTheory.Main.ms K 2 π two_pos hU).1 w _ hp
  have cb := hBd K π hU _ (hfin f hf) h0
  have je := (hB K e he).2.2.1 w
  suffices h : ∀ i, (a (β.blk i)).2 = 0 by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨b, rfl⟩ := β.surj i
    exact h b
  by_cases eb : β.blk 0 = β.blk 1
  · have : Fintype.card (β.B (β.blk 0)) = 2 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (by simp [Fin.forall_fin_two, eb])]; simp
    rw [hc] at this
    rcases ha : a (β.blk 0) with ⟨c | c, y⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
    · have le := AutomorphicRepresentationsGL.CM.std_le β a ε hf
      rw [RealLieAlgebraWeight.standard_characters_of_discreteBlock eb ha] at le
      have ce := cen_re hT hf (lie_one (cR le)) cb.bdd h0
      simp at ce
      have y0 : y = 0 := by linarith
      refine Fin.forall_fin_two.2 ⟨by rw [ha, y0], by rw [← eb, ha, y0]⟩
  have inj : Function.Injective β.blk := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [eb, Ne.symm eb]
  have : ∀ i, ∃ c y, a (β.blk i) = (.inl c, y) := fun i => by
    have : Fintype.card (β.B (β.blk i)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext (inj j.2)⟩
    rw [hc] at this
    rcases ha : a (β.blk i) with ⟨c | c, y⟩
    · exact ⟨c, y, rfl⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
  choose c y hy using this
  have ch : realInducingCharacter β a ε = fun i => chR (c i).1.toNat (y i + (c i).2 * I) := funext fun i => by
    simp only [realInducingCharacter, hy]
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨m, f', hf', h0', hwt⟩ := weightAtPlace gk hT hf g₀
    (cb.cont.comp (continuous_const.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp (exp_cont RotationGeneratorMatrix)))) hg
  have cb' := hBd K π hU _ (hfin f' hf') h0'
  have le : f' ∈ principalSeriesKFinite fun i => chR (c i).1.toNat (y i + (c i).2 * I) := ch ▸ AutomorphicRepresentationsGL.CM.std_le β a ε hf'
  have ce := cen_re hT hf' (lie_one (cR le)) cb'.bdd h0'
  simp at ce
  have b0 : |y 0| < 1 / 2 := by
    have := ms _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val (β.blk 0)))
    rwa [hy] at this
  have cas : casimir (lie (jR w)) (T f') =
      (1 / 4 - (((y 0 + (c 0).2 * I) - (y 1 + (c 1).2 * I)) / 2) ^ 2 : ℂ) • T f' := by
    rw [casimir_T LR (lie (jR w)) T _ (fun f hf X => ⟨(gk f hf).2.2.2 X, lie_T hT hf X⟩) hf', RealLieAlgebraWeight.casimir_eq_smul_of_mem_prin le, map_smul]
  have hl := lie_e (⇑e) (map_mul e) (jInf w.1 (ringEquivRealOfIsReal w.2)) (jR w) je (𝕜 := ℝ)
  have sel := hSel (T f' ∘ e) w.1 w.2 m (1 / 4 - (((y 0 + (c 0).2 * I) - (y 1 + (c 1).2 * I)) / 2) ^ 2) (hD hB hS K e _ he cb') (fun g => by
    obtain ⟨Φ, a1, a2⟩ := hSm K π ℝ (jR w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) gk hT f' hf' (e g)
    exact ⟨Φ, a1, fun h => by
      show T f' (e (g * _)) = _
      rw [map_mul, je]; exact a2 h⟩) (fun θ g => by
    show T f' (e (g * _)) = _ * T f' (e g)
    rw [map_mul, je]; exact hwt θ (e g)) (fun g => by
    rw [casimir_comp_of_intertwines (⇑e) _ _ hl, cas]; rfl)
  have y1 : y 1 = -y 0 := by linarith
  have y00 : y 0 = 0 := algRe (τ := (c 0).2 - (c 1).2) b0 (by rw [y1]; push_cast; ring_nf) sel
  refine Fin.forall_fin_two.2 ⟨by rw [hy, y00], by rw [hy, y1, y00, neg_zero]⟩
theorem tpC (hB : IsoB) (hD : IsoD) (hS : SanDom) (hBd : Bdd) (hSm : SmT) (hAC : AlgC) (hAK : AlgK)
    {e : G K ≃ₜ* AdelicGLTwo₄ K} (he : IsE e) (hSel : SelbergComplex K) (π : Cusp K (Fin 2)) (hU : π.Unitary) (w : CP K) (φ)
    (hφ : HasComplexParameter (jC w) π.1 φ) : ∀ a ∈ φ, a.2.re = 0 := by
  obtain ⟨a, T, hp, gk, hT, hfin, f, hf, h0⟩ := exC π w
  obtain rfl : φ = Finset.univ.val.map a := ((LocalHarmonicAnalysis.parC_jC_iff_eq π w φ).1 hφ).trans ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).1 hp).symm
  have ms := (RankinSelbergTheory.Main.ms K 2 π two_pos hU).2 w _ hp
  have cb := hBd K π hU _ (hfin f hf) h0
  have je := (hB K e he).2.2.2.1 w
  have le := RealLieAlgebraWeight.mem_principalSeries_of_mem_standard a hf
  have ce := cen_re hT hf (lie_one (cC le)) cb.bdd h0
  have cs : (a 0).2.re + (a 1).2.re = 0 := by
    simp at ce
    linarith
  have cas : casimir (lieHol (jC w)) (T f) = (1 / 4 - (((a 0).2 - (a 1).2 + ((a 0).1 - (a 1).1 : ℤ) / 2) / 2) ^ 2 : ℂ) • T f := by
    rw [casimir_T (lieHol (.id _)) (lieHol (jC w)) T _ (fun f hf X => hol_T gk hT hf X) hf, (hAC GT.calc a f hf).1, map_smul]
  have hl := hol_e (⇑e) (map_mul e) (jInf w.1 (ringEquivComplexOfIsComplex w.2)) (jC w) je
  obtain ⟨k, t, h1, h2, -⟩ := hSel (T f ∘ e) w.1 w.2 (1 / 4 - (((a 0).2 - (a 1).2 + ((a 0).1 - (a 1).1 : ℤ) / 2) / 2) ^ 2) (hD hB hS K e _ he cb) (fun g => by
    obtain ⟨Φ, a1, a2⟩ := hSm K π ℂ (jC w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) gk hT f hf (e g)
    exact ⟨Φ, a1, fun h => by
      show T f (e (g * _)) = _
      rw [map_mul, je]; exact a2 h⟩) (fun g => by
    rw [casimir_comp_of_intertwines (⇑e) _ _ hl, cas]; rfl)
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  have pk : Even (k - ((a 0).1 - (a 1).1)) := by
    refine par ?_
    have m1 : (-1 : G2 ℂ) ∈ UnitaryMaximalCompact ℂ (Fin 2) := Subgroup.subset_closure (by
      show (-1 : G2 ℂ).valᴴ * (-1 : G2 ℂ).val = 1
      rw [show (-1 : G2 ℂ).val = -1 from rfl]; simp)
    have a1 := congrFun ((hT f hf).2.1 _ m1) g₀
    rw [(hAK a).1 f hf, map_smul] at a1
    have a2 := h2 (e.symm g₀)
    have a3 : T f (e (e.symm g₀ * jInf w.1 (ringEquivComplexOfIsComplex w.2) (-1 : G2 ℂ))) =
        (-1) ^ k * T f (e (e.symm g₀)) := a2
    rw [map_mul, je, e.apply_symm_apply] at a3
    have a4 : ((-1 : ℂ) ^ ((a 0).1 - (a 1).1)) * T f g₀ = T f (g₀ * jC w (-1 : G2 ℂ)) := a1
    exact mul_right_cancel₀ hg (a3.symm.trans a4.symm)
  have b0 : |(a 0).2.re| < 1 / 2 := ms _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val 0))
  have z := algCo pk b0 cs h1
  have : ∀ i, (a i).2.re = 0 := Fin.forall_fin_two.2 ⟨z, by linarith⟩
  intro x hx
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  exact this i
end PrincipalSeriesExponentVanishing
theorem convI : ConvI := fun hA hB hD hS hBd hSm hAC hAK K _ _ hR hC π hU => by
  obtain ⟨e, he⟩ := hA K
  exact ⟨fun w φ h => PrincipalSeriesExponentVanishing.tpR hB hD hS hBd hSm he hR π hU w φ h,
    fun w φ h => PrincipalSeriesExponentVanishing.tpC hB hD hS hBd hSm hAC hAK he hC π hU w φ h⟩
end GT
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open Tr
theorem allRankTwoTempered_of_rank_two_tempered (smf : TotallyRealFunctoriality.SmallExponentRigidity) (sch : SupercuspidalCorrespondenceExists) (k : CharactersWithLocalConditions.Fld) [NumberField k] (c3 : ∀ π : UC k, π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π) :
    AllRankTwoTempered k := by
  intro π hu
  have hL := locF
  have auxiliary_property := auxiliary_property
  have scu := supercuspidalHeckeUSmooth_holds
  have nof := noF
  have str := strict
  have uni := uniL
  have T := c3 ⟨⟨2, π⟩, two_pos, hu⟩ rfl
  refine ⟨⟨fun w φ h a ha => ?_, fun w φ h a ha => ?_⟩, fun v ρ hρ => ?_⟩
  · rw [(LocalHarmonicAnalysis.parR_iff π w φ).1 h] at ha; exact T.2.1 w a ha
  · rw [(LocalHarmonicAnalysis.parC_jC_iff_eq π w φ).1 h] at ha; exact T.2.2 w a ha
  have lf := LocalHarmonicAnalysis.locAll.1 k 2 π v
  refine locB_of_RIso (lf.2.2.1 ρ hρ) fun ι _ b ϖ a hb hϖ u => ?_
  have tp : TensorProductLocalParameters.TpF (AutomorphicTensorProduct.cf π two_pos) v := (((smf sch).2 k (AutomorphicTensorProduct.cf π two_pos) v hu).2.1).2 (T.1 v)
  have hq1 : (1 : ℝ) ≤ Fintype.card ι := by
    obtain ⟨i, -⟩ := (hb.2 0 (by simp))
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hs : 1 ≤ √(Fintype.card ι : ℝ) := Real.one_le_sqrt.2 hq1
  have hst := str hL k v (π.loc v) ι b ϖ a (uni k π v _ hu lf.1) (nof k π v _ lf.1) hb hϖ u
  have hn : ‖(ϖ : Fv k v)‖ = (Fintype.card ι : ℝ)⁻¹ := by
    rw [((hL k v).2.1 ϖ).1.1 hϖ, SymplecticTransfer.qv, (hL k v).1 ι b hb]
  have one : ∀ (χ : (Fv k v)ˣ →* ℂˣ) (t : ℝ), (t = 0 ∨ t = 1 / 2 ∨ t = -1 / 2) → (∀ u, ‖(χ u : ℂ)‖ = ‖(u : Fv k v)‖ ^ t) →
      a = √(Fintype.card ι) * χ ϖ → ‖a‖ ≤ √(Fintype.card ι) := fun χ t ht hχ e =>
    bd hq1 ht (by rw [e, norm_mul, hχ, hn]; simp) hst
  rcases dic k π v tp with s | ⟨χ, t, S, ht⟩
  · rw [scu hL k v _ ι b ϖ a lf.1.1.1 s hb hϖ u]; simp
  · rcases auxiliary_property hL k v _ _ _ ι b ϖ a lf.1.1.1 S hb hϖ u with e | e | e
    · rw [e]; simp
    · exact one _ _ (ht 0).1 (ht 0).2 e
    · exact one _ _ (ht 1).1 (ht 1).2 e
theorem equiv0 (smf : TotallyRealFunctoriality.SmallExponentRigidity) (sch : SupercuspidalCorrespondenceExists) (bd : Bdd) (sm : SmT) : Equiv := fun I k _ => by
  refine ⟨fun h π e => ?_, fun h => (ramanujan_and_selberg_of_tempered (allRankTwoTempered_of_rank_two_tempered smf sch k h)).2⟩
  obtain ⟨⟨n, π⟩, hn, hu⟩ := π
  obtain rfl : n = 2 := e
  have a := convI isoA isoB isoD sanDom bd sm algC algK k h.2.1 h.2.2 π hu
  exact ⟨fun v => (((smf sch).2 k (AutomorphicTensorProduct.cf π two_pos) v hu).2.1).1 (convF isoA isoB isoD sanDom locF bd I k h.1 π hu v),
    fun w => a.1 w _ ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl), fun w => a.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl)⟩
end GT
end
end
section
namespace GT
theorem blind_ramanujan_and_ramanujanUnramified_and_selberg : RamanujanSelbergGL2.Ramanujan ∧ RamanujanSelbergGL2.RamanujanUnramified ∧ RamanujanSelbergGL2.Selberg :=
  have h := AutomorphicTensorProduct.hasCoh AutomorphicTensorProduct.etCoh
  have e := bEnd isoA isoB isoC locF bCusp sanDom GT.calc bH2 bH3
  have t := fun (K : Type) [Field K] [NumberField K] t => allRankTwoTempered_of_supercuspidalCorrespondence (K := K) (smfCoh h) (schCoh h) (H.c3twoCoh h) t
  ⟨fun K _ _ a => ((e K).1 (ramA (t K a))).1, fun K _ _ a => ((e K).1 (ramA (t K a))).2,
    fun K _ _ a => ⟨(e K).2.1 (selbergRealAdelic_of_tempered (t K a)), (e K).2.2 (selbergComplexAdelic_of_tempered (t K a))⟩⟩
end GT
end
section
open Matrix Complex
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
namespace CasimirTransformationLaw

theorem smooth_of {𝕜 : Type} [RCLike 𝕜] {f : G2 𝕜 → ℂ} (h : SmoothAt (.id _) f) : SmoothG f := by
  obtain ⟨Φ, c, e⟩ := h 1
  exact ⟨Φ, c, fun g => by simpa using e g⟩

section real
open AutomorphicRepresentationsGL.CM (LieDerivativeGL HalfCartanMatrixElement UpperNilpotentMatrix LowerNilpotentMatrix LeftEq)
variable {s₁ s₂ : ℂ} {f : GL (Fin 2) ℝ → ℂ}
def HypR (s₁ s₂ : ℂ) (f : GL (Fin 2) ℝ → ℂ) : Prop := ∀ (x : ℝ) (a d : ℝˣ) g, 0 < a.val → 0 < d.val →
  f (n x * diag a d * g) = (a.val : ℂ) ^ (s₁ + 1 / 2) * (d.val : ℂ) ^ (s₂ - 1 / 2) * f g

theorem left_unipotent_equivariant (h : HypR s₁ s₂ f) : LeftEq f UpperNilpotentMatrix 0 := fun t g => by
  have e : matrixExpGL UpperNilpotentMatrix t = n t * diag 1 1 := Units.ext (by
    rw [CM.exp_N]; ext i j; fin_cases i <;> fin_cases j <;> simp [n, diag])
  rw [e, h _ _ _ _ (by simp) (by simp)]
  simp

theorem leftD (h : HypR s₁ s₂ f) (p q : ℝ) :
    LeftEq f !![p, 0; 0, q] (p * (s₁ + 1 / 2) + q * (s₂ - 1 / 2)) := fun t g => by
  have e : matrixExpGL !![p, 0; 0, q] t = n 0 * diag (Units.mk0 _ (Real.exp_ne_zero (t * p)))
      (Units.mk0 _ (Real.exp_ne_zero (t * q))) := Units.ext (by
    rw [CM.exp_D]; ext i j; fin_cases i <;> fin_cases j <;> simp [n, diag])
  rw [e, h _ _ _ _ (Real.exp_pos _) (Real.exp_pos _)]
  simp only [Units.val_mk0, ComplexLieAlgebraAction.pw, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem lie_H (u : GL (Fin 2) ℝ → ℂ) (g) : lie (.id _) !![(1 : ℝ), 0; 0, -1] u g = 2 * LieDerivativeGL HalfCartanMatrixElement u g := by
  have e : ∀ t : ℝ, ex !![(1 : ℝ), 0; 0, -1] t = matrixExpGL HalfCartanMatrixElement (2 * t) := fun t => Units.ext (by
    show NormedSpace.exp (((t : ℝ) : ℝ) • _) = NormedSpace.exp (((2 * t : ℝ) : ℝ) • HalfCartanMatrixElement)
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement] <;> ring)
  show deriv (fun t : ℝ => u (g * ex _ t)) 0 = 2 * deriv (fun t : ℝ => u (g * matrixExpGL HalfCartanMatrixElement t)) 0
  simp only [e]
  simpa using deriv_comp_mul_left 2 (fun t : ℝ => u (g * matrixExpGL HalfCartanMatrixElement t)) 0

theorem lieDerivative_two_mul (u : GL (Fin 2) ℝ → ℂ) (g) : LieDerivativeGL HalfCartanMatrixElement (fun g => 2 * u g) g = 2 * LieDerivativeGL HalfCartanMatrixElement u g :=
  deriv_const_mul_field (𝕜 := ℝ) (2 : ℂ)

end real

section cplx
variable {p₁ q₁ p₂ q₂ : ℂ} {f : GL (Fin 2) ℂ → ℂ}
def HypC (p₁ q₁ p₂ q₂ : ℂ) (f : GL (Fin 2) ℂ → ℂ) : Prop := ∀ (x ζ ξ : ℂ) g,
  f (n x * diag (Units.mk0 _ (exp_ne_zero ζ)) (Units.mk0 _ (exp_ne_zero ξ)) * g) =
    exp ((p₁ + 1 / 2) * ζ + (q₁ + 1 / 2) * star ζ + (p₂ - 1 / 2) * ξ + (q₂ - 1 / 2) * star ξ) * f g

theorem lf (hs : SmoothG f) (h : HypC p₁ q₁ p₂ q₂ f) :
    ComplexLieAlgebraAction.IsPrincipalSeriesTypeVector ((p₁ - p₂ + 1) + (q₁ - q₂ + 1)) (I * ((p₁ - p₂ + 1) - (q₁ - q₂ + 1))) f := by
  refine ⟨hs, fun z t g => ?_, fun z t g => ?_⟩
  · have e : matrixExpGL (single 0 1 z) t = n ((t : ℂ) * z) * diag (Units.mk0 _ (exp_ne_zero 0))
        (Units.mk0 _ (exp_ne_zero 0)) := Units.ext (by
      rw [LocalHarmonicAnalysis.Lr.C.exp_n (by simp)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [n, diag])
    rw [e, h]
    simp
  · have e : matrixExpGL (diagonal ![z, -z]) t = n 0 * diag (Units.mk0 _ (exp_ne_zero ((t : ℂ) * z)))
        (Units.mk0 _ (exp_ne_zero (-((t : ℂ) * z)))) := Units.ext (by
      rw [LocalHarmonicAnalysis.Lr.C.expG_diagonal_val]
      ext i j; fin_cases i <;> fin_cases j <;> simp [n, diag, Complex.exp_eq_exp_ℂ])
    rw [e, h]
    congr 2
    have c : star ((t : ℂ) * z) = t * (z.re - z.im * I) := by
      apply Complex.ext <;> simp
    have hz := (re_add_im z).symm
    rw [star_neg, c]
    linear_combination (t * (p₁ - p₂ + 1)) * hz

end cplx
end CasimirTransformationLaw

open CasimirTransformationLaw AutomorphicRepresentationsGL.CM in
theorem sanCasR : CasimirPrincipalSeriesReal := fun s₁ s₂ f hs h g => by
  have h : HypR s₁ s₂ f := h
  have hA : LeftEq f HalfCartanMatrixElement ((1 / 2 : ℝ) * (s₁ + 1 / 2) + (-1 / 2 : ℝ) * (s₂ - 1 / 2)) := leftD h (1 / 2) (-1 / 2)
  have hZ : LeftEq f 1 ((1 : ℝ) * (s₁ + 1 / 2) + (1 : ℝ) * (s₂ - 1 / 2)) := one_fin_two (α := ℝ) ▸ leftD h 1 1
  have k := congrFun (AutomorphicRepresentationsGL.CM.casimir (smooth_of hs) (left_unipotent_equivariant h) hA hZ) g
  simp only [CasimirGL2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k
  push_cast at k
  have e : casimir (lie (.id _)) f g = -(lie (.id _) !![(1 : ℝ), 0; 0, -1] (lie (.id _) !![(1 : ℝ), 0; 0, -1] f) g / 4 +
      (LieDerivativeGL UpperNilpotentMatrix (LieDerivativeGL LowerNilpotentMatrix f) g + LieDerivativeGL LowerNilpotentMatrix (LieDerivativeGL UpperNilpotentMatrix f) g) / 2) := rfl
  have e2 : lie (.id _) !![(1 : ℝ), 0; 0, -1] f = fun g => 2 * LieDerivativeGL HalfCartanMatrixElement f g := funext (lie_H f)
  rw [e, e2, lie_H, lieDerivative_two_mul]
  linear_combination -k

open CasimirTransformationLaw in
theorem sanCasC : CasimirPrincipalSeriesComplex := fun p₁ q₁ p₂ q₂ f hs h g => by
  have l := lf (smooth_of hs) (show HypC p₁ q₁ p₂ q₂ f from h)
  rw [ComplexLieAlgebraAction.hol_eq, ComplexLieAlgebraAction.r2l GT.calc ComplexLieAlgebraAction.adInv l.1, ComplexLieAlgebraAction.left_casimir_eigenvalue GT.calc l (by simp)]
  have e : ((p₁ - p₂ + 1) + (q₁ - q₂ + 1) + -I * (I * ((p₁ - p₂ + 1) - (q₁ - q₂ + 1)))) / 2 = p₁ - p₂ + 1 := by
    linear_combination (-((p₁ - p₂ + 1) - (q₁ - q₂ + 1)) / 2) * I_sq
  rw [e]
  ring

end GT
end
end
section
namespace GT
theorem san : LocalEmbeddingComponents ∧ SanDom ∧ SanConst ∧ SanHecke ∧ CasimirPrincipalSeriesReal ∧ CasimirPrincipalSeriesComplex ∧ ExpEqRotation ∧ CuspFormsExist :=
  ⟨sanEmb, sanDom, sanConst, sanHecke, sanCasR, sanCasC, sanRot, sanEx isoA isoB isoD sanDom locF bdd smT algC⟩
theorem equiv (k : CharactersWithLocalConditions.Fld) [NumberField k] :
    (RamanujanAll k ∧ SelbergReal k ∧ SelbergComplex k) ↔ ∀ π : AutomorphicRepresentationsGL.UC k, π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π :=
  have h := AutomorphicTensorProduct.hasCoh AutomorphicTensorProduct.etCoh
  equiv0 (smfCoh h) (schCoh h) bdd smT (AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of h) k
end GT
end
section
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace GT
theorem archFiniteFactorInclusions_holds : ArchFiniteFactorInclusions := fun F _ _ a b => by
  refine ⟨fun h => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · show ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).1 + (h.val a b - (1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)) a b) = _
    rw [San.one_fst]; ring
  · show ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).2 + 0 = _
    rw [San.one_snd, add_zero]
  · show ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).2 + (k.val a b - (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) a b) = _
    rw [San.one_snd]; ring
  · show ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).1 + 0 = _
    rw [San.one_fst, add_zero]
namespace HeckeEigenvalueConsistency
section
variable {F : Type} [Field F] [NumberField F] {φ : G F → ℂ}
theorem le_one (h : IsCusp φ) {z : (Ad F)ˣ} {c : ℂ} (hc : ∀ g, φ (diag z z * g) = c * φ g) : ‖c‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra! c0
    exact h.ne (funext c0)
  have pw : ∀ (k : ℕ) g, φ (diag z z ^ k * g) = c ^ k * φ g := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro g; rw [pow_succ, mul_assoc, ih, hc, pow_succ]; ring
  by_contra! c1
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖φ g‖) c1
  have p : 0 < ‖φ g‖ := norm_pos_iff.2 hg
  have := hC (diag z z ^ k * g)
  rw [pw, norm_mul, norm_pow] at this
  rw [div_lt_iff₀ p] at hk
  linarith
theorem mod_of (h : IsCusp φ) (hl : IsOpen {k | ∀ g, φ (g * jAf k) = φ g}) : IsCuspMod φ where
  cont := h.cont
  inv := h.inv
  cen z := by
    obtain ⟨c, hc⟩ := h.cen z
    obtain ⟨c', hc'⟩ := h.cen z⁻¹
    obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
      by_contra! c0
      exact h.ne (funext c0)
    have e : diag z⁻¹ z⁻¹ * diag z z = 1 := Units.ext (by simp [diag, one_fin_two])
    have m : c' * c = 1 := by
      have := hc' (diag z z * g)
      rw [← mul_assoc, e, one_mul, hc, ← mul_assoc] at this
      exact mul_right_cancel₀ hg (by rw [one_mul]; exact this.symm)
    have m' : ‖c'‖ * ‖c‖ = 1 := by rw [← norm_mul, m, norm_one]
    have l := le_one h hc
    have l' := le_one h hc'
    refine ⟨c, ?_, hc⟩
    nlinarith [norm_nonneg c, norm_nonneg c']
  lev := hl
  mod g := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, 0, fun x => by simpa using hC _⟩
  cusp := h.cusp
  ne := h.ne
end
section
open AutomorphicComparison (Rp)
variable {k : Type} [NormedField k] {ρ : Rp (G2 k)} {ι : Type} [Fintype ι]
theorem u_eig {b : ι → k} {ϖ : kˣ} {a ω : ℂ} {y : ρ.Y} (hN : NoFix ρ) (hb : Reps b) (hϖ : Unif ϖ)
    (y0 : y ≠ 0) (hy : NFix ρ y) (hω : ρ.π (diag ϖ ϖ) = ω • 1)
    (he : UOp ρ ϖ b y + ρ.π (diag 1 ϖ) y = a • y) : ∃ (z : ρ.Y) (β : ℂ), z ≠ 0 ∧ β ≠ 0 ∧ NFix ρ z ∧ UOp ρ ϖ b z = β • z ∧
      z = β • y - ρ.π (diag 1 ϖ) y := by
  have q0 := Loc.card_ne hb
  have ω0 : ω ≠ 0 := by
    rintro rfl
    have : ρ.π (diag ϖ ϖ)⁻¹ (ρ.π (diag ϖ ϖ) y) = y := by rw [← Module.End.mul_apply, ← map_mul]; simp
    rw [hω] at this
    simp at this
    exact y0 this.symm
  set q : ℂ := ((Fintype.card ι : ℕ) : ℂ) with hq
  set D := diag (1 : kˣ) ϖ with hD
  set y' := ρ.π D y with hy'
  have f' : NFix ρ y' := fun x hx => by
    have e : n x * D = D * n (x * ϖ) := by
      rw [hD, Loc.diag_n', mul_div_cancel_right₀ _ ϖ.ne_zero]
    rw [hy', ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hy]
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hϖ.1.le
  have hUy' : UOp ρ ϖ b y' = (q * ω) • y := by
    unfold UOp
    have : ∀ i, ρ.π (n (b i) * diag ϖ 1) y' = ω • y := fun i => by
      have e : n (b i) * diag ϖ 1 * D = n (b i) * diag ϖ ϖ := by
        rw [mul_assoc]; congr 1
        refine Loc.g2_ext ?_ ?_ ?_ ?_ <;> simp [hD, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hy', ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hω]
      rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, hy _ (hb.1 i)]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, hq, mul_smul, Nat.cast_smul_eq_nsmul]
  have hlin : ∀ β : ℂ, UOp ρ ϖ b (β • y - y') = β • UOp ρ ϖ b y - UOp ρ ϖ b y' := fun β => by
    simp [UOp, Finset.sum_sub_distrib, Finset.smul_sum]
  have hUy : UOp ρ ϖ b y = a • y - y' := eq_sub_of_add_eq he
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * (q * ω)) (n := 2) two_pos
  obtain ⟨β, β', h1, h2⟩ : ∃ β β' : ℂ, β + β' = a ∧ β * β' = q * ω :=
    ⟨(a + s) / 2, (a - s) / 2, by ring, by linear_combination -hs / 4⟩
  have hβ : β ≠ 0 := by
    rintro rfl
    exact mul_ne_zero q0 ω0 (by rw [← h2, zero_mul])
  refine ⟨β • y - y', β, fun h => ?_, hβ, fun x hx => ?_, ?_, rfl⟩
  · exact y0 (hN y (Loc.fix_of_eig hϖ.1 (Loc.diag_n' ϖ) hβ hy (sub_eq_zero.1 h).symm))
  · rw [map_sub, map_smul, hy x hx, f' x hx]
  · rw [hlin, hUy, hUy', ← h1, ← h2]; module
end
end HeckeEigenvalueConsistency
end GT
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace HeckeEigenvalueConsistency
variable {K : Type} [Field K] [NumberField K]
theorem fin_lev {π : Cusp K (Fin 2)} {ψ : AdelicGLTwo₄ K → ℂ} (h : ψ ∈ π.fin) :
    ∃ U : Subgroup (RankinSelbergTheory.GF K 2), IsOpen (U : Set (RankinSelbergTheory.GF K 2)) ∧ RankinSelbergTheory.Fix U ψ := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  exact Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, h.1⟩) h
theorem lev_open {e : G K ≃ₜ* AdelicGLTwo₄ K} (hE : IsE e) {π : Cusp K (Fin 2)} {ψ : AdelicGLTwo₄ K → ℂ} (h : ψ ∈ π.fin) :
    IsOpen {k | ∀ g, (fun g => ψ (e g)) (g * jAf k) = (fun g => ψ (e g)) g} := by
  obtain ⟨U, hU, hf⟩ := fin_lev h
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := ModerateCuspFormSmoothing.lv fun g => ψ (e g)) (fun u hu g => by
    show ψ (e (g * jAf u)) = ψ (e g)
    rw [map_mul, ModerateCuspFormSmoothing.e_jAf hE]
    exact hf u hu _) hU
theorem fin_exU (π : Cusp K (Fin 2)) : ∀ᶠ v : Pl K in Filter.cofinite, ∀ (ϖ : (Fv K v)ˣ) (ι : Type) [Fintype ι] (b : ι → Fv K v),
    Reps b → Unif ϖ → ∃ (ψ : AdelicGLTwo₄ K → ℂ) (a : ℂ), ψ ∈ π.fin ∧ ψ ≠ 0 ∧ a ≠ 0 ∧
      (∀ x : Fv K v, ‖x‖ ≤ 1 → rt (finitePlaceEmbeddingGL v (n x)) ψ = ψ) ∧ ∑ i, rt (finitePlaceEmbeddingGL v (n (b i) * diag ϖ 1)) ψ = a • ψ := by
  have F := LocalHarmonicAnalysis.flathAll K 2 π
  filter_upwards [F.unr] with v hv ϖ ι _ b hb hϖ
  obtain ⟨ψ0, h0, n0⟩ := F.ne
  obtain ⟨ρ, g, ad, sp⟩ := F.fin v
  obtain ⟨j, j1, j2, j0⟩ : ∃ j : ρ.Y →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ), (∀ y, j y ∈ π.fin) ∧
      (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ j ≠ 0 := by
    by_contra hc
    refine n0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ (sp h0)))
    rintro _ ⟨j, a, b, y, rfl⟩
    exact by_contra fun z => hc ⟨j, a, b, fun e => z (by rw [e]; rfl)⟩
  have hl : π.IsLoc v ρ := ⟨g, j, j0, fun y => (j1 y).1, j2⟩
  have inj : Function.Injective j := by
    rcases g.2.2 (LinearMap.ker j) (fun h ξ hξ => by
      rw [LinearMap.mem_ker, j2, LinearMap.mem_ker.1 hξ]; rfl) with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exact absurd (LinearMap.ker_eq_top.1 e) j0
  obtain ⟨y, a, y0, fy, ty⟩ := HeckeCosetMatrices.eig ρ hb hϖ ad (hv ρ hl)
  have : SecondCountableTopology (GLv (Fin 2) v) := SymplecticTransfer.glSecondCountable
  obtain ⟨ω, hω⟩ := WhittakerFunctionals.schur_gen ρ.π g.1 g.2 (ρ.π (diag ϖ ϖ)) fun h => by
    rw [← map_mul, ← map_mul]
    congr 1
    refine Loc.g2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have he : UOp ρ ϖ b y + ρ.π (diag 1 ϖ) y = a • y := by
    simpa [HeckeCosetMatrices.TT, Fintype.sum_option, LinearMap.sum_apply, HeckeCosetMatrices.al, UOp, add_comm] using ty
  obtain ⟨z, β, z0, β0, fz, uz, -⟩ := u_eig (noF K π v ρ hl) hb hϖ y0 (fun x hx => fy _ (Loc.n_mem_K hx)) hω he
  refine ⟨j z, β, j1 z, fun e => z0 (inj (e.trans (map_zero j).symm)), β0, fun x hx => ?_, ?_⟩
  · rw [← j2, fz x hx]
  · have := congrArg j uz
    simpa only [UOp, map_sum, map_smul, j2] using this
end HeckeEigenvalueConsistency
theorem sanMod : BoundedCuspFormsModerateGrowth := fun F _ _ => by
  refine ⟨fun φ h hl => HeckeEigenvalueConsistency.mod_of h hl, ?_⟩
  obtain ⟨e, hE⟩ := isoA F
  obtain ⟨π, hU⟩ := HeckeCosetMatrices.exists_pi F
  obtain ⟨ψ, h0, n0⟩ := (LocalHarmonicAnalysis.flathAll F 2 π).ne
  have hc : IsCusp fun g => ψ (e g) := isoD isoB sanDom F e ψ hE (bdd F π hU ψ h0 n0)
  exact ⟨_, hc, HeckeEigenvalueConsistency.mod_of hc (HeckeEigenvalueConsistency.lev_open hE h0)⟩
theorem sanExU : HeckeUNonzeroEigenvalues := fun F _ _ => by
  obtain ⟨e, hE⟩ := isoA F
  obtain ⟨-, hj, -, -, -⟩ := isoB F e hE
  obtain ⟨π, hU⟩ := HeckeCosetMatrices.exists_pi F
  filter_upwards [HeckeEigenvalueConsistency.fin_exU π] with v hv ϖ hϖ
  obtain ⟨-, hu, hx, ⟨hf, hr⟩, -⟩ := locF F v
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hr' := hr
  obtain ⟨ψ, a, m, n0, a0, fx, ev⟩ := hv ϖ _ _ hr' ((hu ϖ).2.2 hϖ)
  refine ⟨fun g => ψ (e g), a, isoD isoB sanDom F e ψ hE (bdd F π hU ψ m n0), ?_, fun x g => ?_, fun g => ?_, a0⟩
  · obtain ⟨U, hUo, hUf⟩ := HeckeEigenvalueConsistency.fin_lev m
    have e1 : {k | ∀ g, ψ (e (g * jFin v k)) = ψ (e g)} = {k | ∀ g, ψ (g * finitePlaceEmbeddingGL v k) = ψ g} :=
      Set.ext fun k => ⟨fun h g => by
        have := h (e.symm g)
        rwa [map_mul, hj, e.apply_symm_apply] at this, fun h g => by
        rw [map_mul, hj]; exact h _⟩
    show IsOpen {k | ∀ g, ψ (e (g * jFin v k)) = ψ (e g)}
    rw [e1]
    exact ModerateCuspFormSmoothing.st_open v hUo hUf
  · show ψ (e (g * jFin v _)) = ψ (e g)
    rw [map_mul, hj]
    exact congrFun (fx _ (((hx x.val).1).2 x.2)) (e g)
  · have := congrFun ev (e g)
    simp only [heckeU, finsum_eq_sum_of_fintype, map_mul, hj]
    simpa [rt, Finset.sum_apply, map_mul] using this
end GT
end
end
section
namespace GT
theorem inclusions_and_growth_and_cosets_and_eigenvalues : ArchFiniteFactorInclusions ∧ BoundedCuspFormsModerateGrowth ∧ HeckeCosetRepresentatives ∧ HeckeUNonzeroEigenvalues := ⟨archFiniteFactorInclusions_holds, sanMod, sanCoset, sanExU⟩
end GT
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory UpperHalfPlane
open NumberField.InfinitePlace.Completion
open scoped MatrixGroups Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace ClassicalMaassDictionary
open AdelicSymplecticBasics (Pl Fv toV)
def w0 : InfinitePlace ℚ := Rat.infinitePlace
theorem hw0 : w0.IsReal := IsTotallyReal.isReal _
theorem hQ : MaassForm.IsRat ℚ := fun x => ⟨x, rfl⟩
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {lam : ℂ} {f : ℍ → ℂ}
def ph (N : ℕ) (f : ℍ → ℂ) (g : G ℚ) : ℂ := MaassForm.AD ∅ w0 {1} N f (E g)
theorem hi (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) :
    MaassForm.Inv (SymplecticTransfer.ΓL ℚ ∅ (Fin 2)) (MaassForm.PositiveLevelSubgroup ∅ w0 {1} N) (MaassForm.rR w0) f :=
  MaassForm.inv_of MaassForm.stArith hQ (MaassForm.lev_one h0) hf.toIsMaass
theorem ad_cont (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) : Continuous (MaassForm.AD ∅ w0 {1} N f) :=
  MaassForm.ad_cont (hi h0 hf) (MaassForm.isOpen_positiveLevelSubgroup h0) (MaassForm.continuous_rR w0) (MaassForm.IsSmoothOnUpperHalfPlane.cont hf.smooth)
theorem continuous_adelicLift₂ (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) : Continuous (ph N f) :=
  (ad_cont h0 hf).comp E.continuous
theorem adelicLift_rational_mul (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (γ : GL (Fin 2) ℚ) (g : G ℚ) :
    ph N f (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ * g) = ph N f g := by
  rw [ph, map_mul, E_rat]
  exact MaassForm.ad_left (hi h0 hf) (SymplecticTransfer.mem_ΓL.2 ⟨γ, rfl⟩) _
theorem adelicLift_bounded (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) : ∃ C, ∀ g, ‖ph N f g‖ ≤ C := by
  obtain ⟨C, hC⟩ := MaassForm.ad_bdd (Γ := SymplecticTransfer.ΓL ℚ ∅ (Fin 2)) (U := MaassForm.PositiveLevelSubgroup ∅ w0 {1} N) (r := MaassForm.rR w0) hf.bdd
  exact ⟨C, fun g => hC _⟩
theorem int_zero (μ : Measure (Ad ℚ)) [μ.IsAddHaarMeasure] (D : Set (Ad ℚ))
    (hD : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 ℚ) ℚ) D μ) {Φ : Ad ℚ → ℂ}
    (hc : Continuous Φ) (hb : ∃ C, ∀ x, ‖Φ x‖ ≤ C)
    (hq : ∀ (a : ℚ) x, Φ (algebraMap ℚ (Ad ℚ) a + x) = Φ x) {io : ℝ → Ad ℚ} (hio : Continuous io)
    {M : ℝ} (hM : 0 < M) (h0 : ∀ x, ∫ t in (0 : ℝ)..M, Φ (x + io t) = 0) : ∫ x in D, Φ x ∂μ = 0 := by
  obtain ⟨C, hC⟩ := hb
  have hfin : IsFiniteMeasure (μ.restrict D) := ⟨by
    simpa using ((sanDom ℚ).2 μ μ D D hD hD).2.1⟩
  have tr : ∀ t, ∫ x in D, Φ (x + io t) ∂μ = ∫ x in D, Φ x ∂μ := fun t => by
    have h1 := hD.setIntegral_eq (hD.vadd_of_comm (io t)) (f := Φ) (by
      rintro ⟨y, a, rfl⟩ x
      exact hq a x)
    have h2 := (measurePreserving_add_left μ (io t)).setIntegral_preimage_emb
      (measurableEmbedding_addLeft (io t)) Φ (io t +ᵥ D)
    rw [h1, ← h2]
    have e : (fun x => io t + x) ⁻¹' (io t +ᵥ D) = D := by
      ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
    rw [e]
    simp only [add_comm]
  have i : Integrable (Function.uncurry fun (t : ℝ) (x : Ad ℚ) => Φ (x + io t))
      ((volume.restrict (Set.Ioc 0 M)).prod (μ.restrict D)) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) C
      (.of_forall fun _ => hC _)
  have s := integral_integral_swap i
  simp only [tr, ← intervalIntegral.integral_of_le hM.le, h0] at s
  simpa [hM.ne'] using s
theorem n_add' (x y : Ad ℚ) : (n (x + y) : G ℚ) = n x * n y := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n, add_comm, Matrix.mul_apply, Fin.sum_univ_two])
theorem integral_adelicLift_unipotent_eq_zero (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (μ : Measure (Ad ℚ)) [μ.IsAddHaarMeasure]
    (D : Set (Ad ℚ)) (hD : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 ℚ) ℚ) D μ) (g : G ℚ) :
    ∫ x in D, ph N f (n x * g) ∂μ = 0 := by
  obtain ⟨M, hM0, hM⟩ := MaassForm.exists_period (w := w0) (T := {1}) h0 (E g)
  refine int_zero μ D hD ((continuous_adelicLift₂ h0 hf).comp (AdeleQuotientUnipotent.n_cont.mul continuous_const)) ?_ (fun a x => ?_)
    (continuous_realPlaceInclusion₃ w0 hw0) (Nat.cast_pos.2 hM0) fun x => ?_
  · obtain ⟨C, hC⟩ := adelicLift_bounded hf
    exact ⟨C, fun _ => hC _⟩
  · rw [AdeleQuotientUnipotent.n_alg, mul_assoc]; exact adelicLift_rational_mul h0 hf _ _
  · have := MaassForm.line_zero MaassForm.stArith MaassForm.stCuspQ hQ (MaassForm.lev_one h0) hf.toIsMaass hM0 hM (E_n_rad x)
    refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) this
    show ph N f (n (x + io w0 hw0 t) * g) = _
    rw [ph, n_add', ← jInf_n, map_mul, map_mul, E_inf]
    rfl
end ClassicalMaassDictionary
end GT
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory UpperHalfPlane
open NumberField.InfinitePlace.Completion
open scoped MatrixGroups ContDiff Laplacian
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace ClassicalMaassDictionary
open AdelicSymplecticBasics (Pl Fv toV)
open AdeleQuotientUnipotent (M4 RealMatrixDet MoebiusImageOfI NegFirstRow DetPowerLift)
section sm
theorem ent (a b : Fin 2) : ContDiff ℝ ∞ fun x : M4 => x a b := contDiff_apply_apply ℝ ℝ a b
theorem contDiff_detFunction : ContDiff ℝ ∞ RealMatrixDet := ((ent 0 0).mul (ent 1 1)).sub ((ent 0 1).mul (ent 1 0))
theorem contDiff_auxRealFunction : ContDiff ℝ ∞ NegFirstRow := contDiff_pi.2 fun i => contDiff_pi.2 fun k => contDiff_const.mul (ent i k)
theorem contDiff_bottomRow_sq_sum : ContDiff ℝ ∞ fun x : M4 => x 1 0 ^ 2 + x 1 1 ^ 2 := ((ent 1 0).pow 2).add ((ent 1 1).pow 2)
theorem contDiffOn_of_det_pos : ContDiffOn ℝ ∞ MoebiusImageOfI {x | 0 < RealMatrixDet x} := by
  have hq : ∀ x ∈ {x : M4 | 0 < RealMatrixDet x}, x 1 0 ^ 2 + x 1 1 ^ 2 ≠ 0 := fun x hx => (AdeleQuotientUnipotent.sq_add_sq_pos_of_det_pos hx).ne'
  have h1 : ContDiffOn ℝ ∞ (fun x : M4 => (x 0 0 * x 1 0 + x 0 1 * x 1 1) / (x 1 0 ^ 2 + x 1 1 ^ 2)) {x | 0 < RealMatrixDet x} :=
    (((ent 0 0).mul (ent 1 0)).add ((ent 0 1).mul (ent 1 1))).contDiffOn.div contDiff_bottomRow_sq_sum.contDiffOn hq
  have h2 : ContDiffOn ℝ ∞ (fun x : M4 => RealMatrixDet x / (x 1 0 ^ 2 + x 1 1 ^ 2)) {x | 0 < RealMatrixDet x} :=
    contDiff_detFunction.contDiffOn.div contDiff_bottomRow_sq_sum.contDiffOn hq
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn h2).mul contDiffOn_const)
theorem contDiffOn_comp_Pz {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {z | 0 < z.im}) :
    ContDiffOn ℝ ∞ (fun x => f (MoebiusImageOfI x)) {x | 0 < RealMatrixDet x} :=
  hf.comp contDiffOn_of_det_pos fun x hx => by
    have : 0 < RealMatrixDet x / (x 1 0 ^ 2 + x 1 1 ^ 2) := div_pos hx (AdeleQuotientUnipotent.sq_add_sq_pos_of_det_pos hx)
    show 0 < (MoebiusImageOfI x).im
    rw [MoebiusImageOfI, AdeleQuotientUnipotent.im_mk]; exact this
variable {H : Type} [Group H] (j : G2 ℝ →* H) (φ : H → ℂ)
theorem apply_eq_upperHalfPlane_point_of_det_pos (hK : ∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g)
    (hc : ∀ z : ℝˣ, 0 < z.val → ∀ g, φ (g * j (diag z z)) = φ g) (g : H) (h : G2 ℝ) (hD : 0 < RealMatrixDet h.val) :
    φ (g * j h) = φ (g * j (RamanujanSelbergGL2.point (MoebiusImageOfI h.val).re (MoebiusImageOfI h.val).im)) := by
  have := AdeleQuotientUnipotent.phi_pos j φ hK 0 (fun z hz g => by simpa using hc z hz g) g h hD
  simpa [DetPowerLift] using this
theorem smoothAt_of_contDiffOn_upperHalfPlane (hK : ∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g)
    (hc : ∀ z : ℝˣ, 0 < z.val → ∀ g, φ (g * j (diag z z)) = φ g)
    (hE : ∀ g, ContDiffOn ℝ ∞ (fun z : ℂ => φ (g * j (RamanujanSelbergGL2.point z.re z.im))) {z | 0 < z.im}) : SmoothAt j φ := by
  intro g
  set rr : G2 ℝ := diag (-1) 1 with hrr
  have hr2 : rr * rr = 1 := Units.ext (by ext i l; fin_cases i <;> fin_cases l <;> simp [hrr, diag])
  have hrv : ∀ h : G2 ℝ, (rr * h).val = NegFirstRow h.val := fun h => by
    ext i l; fin_cases i <;> fin_cases l <;> simp [hrr, diag, NegFirstRow, Matrix.mul_apply, Fin.sum_univ_two]
  have c1 := contDiffOn_comp_Pz (hE g)
  have c2 := contDiffOn_comp_Pz (hE (g * j rr))
  refine ⟨fun x => if 0 < RealMatrixDet x then φ (g * j (RamanujanSelbergGL2.point (MoebiusImageOfI x).re (MoebiusImageOfI x).im))
    else φ (g * j rr * j (RamanujanSelbergGL2.point (MoebiusImageOfI (NegFirstRow x)).re (MoebiusImageOfI (NegFirstRow x)).im)), ?_, fun h => ?_⟩
  · intro x hx
    have hx' : RealMatrixDet x ≠ 0 := by simpa [Matrix.det_fin_two, RealMatrixDet] using hx
    rcases lt_or_gt_of_ne hx' with h | h
    · have a1 : ContDiffAt ℝ ∞ (fun x => φ (g * j rr * j (RamanujanSelbergGL2.point (MoebiusImageOfI (NegFirstRow x)).re (MoebiusImageOfI (NegFirstRow x)).im))) x :=
        ContDiffAt.comp (g := fun x => φ (g * j rr * j (RamanujanSelbergGL2.point (MoebiusImageOfI x).re (MoebiusImageOfI x).im))) x
          (c2.contDiffAt (AdeleQuotientUnipotent.open_pos.mem_nhds (by simpa [AdeleQuotientUnipotent.Dt_Rf_eq_neg] using h))) contDiff_auxRealFunction.contDiffAt
      refine (a1.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [AdeleQuotientUnipotent.open_neg.mem_nhds h] with y hy
      rw [if_neg (not_lt.2 (le_of_lt hy))]
    · refine ((c1.contDiffAt (AdeleQuotientUnipotent.open_pos.mem_nhds h)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [AdeleQuotientUnipotent.open_pos.mem_nhds h] with y hy
      rw [if_pos hy]
  · have hdet : RealMatrixDet h.val = h.val.det := by simp [RealMatrixDet, Matrix.det_fin_two]
    by_cases hp : 0 < RealMatrixDet h.val
    · simp only [if_pos hp]
      exact apply_eq_upperHalfPlane_point_of_det_pos j φ hK hc g h hp
    · simp only [if_neg hp]
      have hne : RealMatrixDet h.val ≠ 0 := by rw [hdet]; exact (Matrix.GeneralLinearGroup.det h).ne_zero
      have e : RealMatrixDet (rr * h).val = -RealMatrixDet h.val := (congrArg RealMatrixDet (hrv h)).trans (AdeleQuotientUnipotent.Dt_Rf_eq_neg _)
      have hn : 0 < RealMatrixDet (rr * h).val := by
        rw [e]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hp) hne)
      have e2 := apply_eq_upperHalfPlane_point_of_det_pos j φ hK hc (g * j rr) (rr * h) hn
      have e3 : g * j rr * j (rr * h) = g * j h := by rw [mul_assoc, ← map_mul, ← mul_assoc rr, hr2, one_mul]
      rw [e3, hrv] at e2
      exact e2
end sm
theorem so_I {k : GL (Fin 2) ℝ} (hk : k.val ∈ specialOrthogonalGroup (Fin 2) ℝ) : k • I = I := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hk
  obtain ⟨h1, h2⟩ := hk
  have a0 := congrFun (congrFun h1 0) 0
  have a1 := congrFun (congrFun h1 0) 1
  have hd : 0 < k.det.val := by rw [GeneralLinearGroup.val_det_apply, h2]; exact one_pos
  rw [Matrix.det_fin_two] at h2
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a0 a1
  have e1 : k.val 1 1 = k.val 0 0 := by
    linear_combination (-k.val 1 1) * a0 + (k.val 0 0) * h2 + (k.val 0 1) * a1
  have e2 : k.val 0 1 = -k.val 1 0 := by
    linear_combination (k.val 0 0) * a1 - (k.val 0 1) * h2 - (k.val 1 0) * a0
  ext1
  rw [coe_smul_of_det_pos hd, div_eq_iff (denom_ne_zero k I)]
  simp only [num, denom, coe_I, e1, e2]
  push_cast
  linear_combination (-(k.val 1 0 : ℂ)) * Complex.I_sq
theorem diag_I {z : ℝˣ} (hz : 0 < z.val) : (diag z z : GL (Fin 2) ℝ) • I = I := by
  have hd : 0 < (diag z z : GL (Fin 2) ℝ).det.val := by
    rw [GeneralLinearGroup.val_det_apply]; simp [diag, Matrix.det_fin_two]
  ext1
  rw [coe_smul_of_det_pos hd, div_eq_iff (denom_ne_zero _ I)]
  simp [num, denom, diag, mul_comm]
theorem point_det {z : ℂ} (hz : 0 < z.im) : 0 < (RamanujanSelbergGL2.point z.re z.im : GL (Fin 2) ℝ).val.det := by
  have : 0 < √z.im := Real.sqrt_pos.2 hz
  rw [RamanujanSelbergGL2.point_val _ hz, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  positivity
theorem point_I {z : ℂ} (hz : 0 < z.im) : (RamanujanSelbergGL2.point z.re z.im : GL (Fin 2) ℝ) • I = ofComplex z := by
  have hs : 0 < √z.im := Real.sqrt_pos.2 hz
  have hs' : (√z.im : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 : (√z.im : ℂ) ^ 2 = z.im := by exact_mod_cast Real.sq_sqrt hz.le
  ext1
  rw [coe_smul_of_det_pos (by rw [GeneralLinearGroup.val_det_apply]; exact point_det hz),
    div_eq_iff (denom_ne_zero _ I), ofComplex_apply_of_im_pos hz]
  simp only [num, denom, GeneralLinearGroup.val_det_apply, coe_I]
  rw [show (RamanujanSelbergGL2.point z.re z.im : GL (Fin 2) ℝ).val = _ from RamanujanSelbergGL2.point_val _ hz]
  simp
  have e : z = (z.re : ℂ) + (√z.im : ℂ) ^ 2 * Complex.I := by rw [h2]; exact (Complex.re_add_im z).symm
  have e2 : z * (√z.im : ℂ)⁻¹ = ((z.re : ℂ) + (√z.im : ℂ) ^ 2 * Complex.I) * (√z.im : ℂ)⁻¹ := by rw [← e]
  rw [e2]
  field_simp
  ring
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {lam : ℂ} {f : ℍ → ℂ}
theorem jR_mem_UU_of_det_pos {h : GL (Fin 2) ℝ} (hd : 0 < h.val.det) : MaassForm.jR ∅ h ∈ MaassForm.PositiveLevelSubgroup ∅ w0 {1} N := by
  simpa using MaassForm.conj_realEmbedding_mem_positiveLevelSubgroup (S0 := ∅) (w := w0) (T := {1}) (N := N) hd 1
abbrev jj : GL (Fin 2) ℝ →* G ℚ := jInf w0 (ringEquivRealOfIsReal hw0)
theorem adelic_transport_real_embedding (h : GL (Fin 2) ℝ) : E (jj h) = MaassForm.jR ∅ h := E_inf _ _ h
theorem ph_mul_jj_eq_of_smul_I_eq (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) {h : GL (Fin 2) ℝ} (hd : 0 < h.val.det) (hI : h • I = I)
    (g : G ℚ) : ph N f (g * jj h) = ph N f g := by
  rw [ph, map_mul, adelic_transport_real_embedding]
  exact MaassForm.ad_right (hi h0 hf) (jR_mem_UU_of_det_pos hd) (by rw [MaassForm.rR_jR_eq_self]; exact hI) _
theorem fib (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (g : RationalAdelicGLTwo) : ∃ F : ℍ → ℂ,
    ContDiffOn ℝ ∞ (F ∘ ofComplex) {z | 0 < z.im} ∧ (∀ z, MaassForm.hyperbolicLaplacian F z = lam * F z) ∧
    ∀ h : GL (Fin 2) ℝ, 0 < h.val.det → MaassForm.AD ∅ w0 {1} N f (g * MaassForm.jR ∅ h) = F (h • I) := by
  have hi' := hi h0 hf
  by_cases h : ∃ γ ∈ SymplecticTransfer.ΓL ℚ ∅ (Fin 2), γ * g ∈ MaassForm.PositiveLevelSubgroup ∅ w0 {1} N
  · obtain ⟨γ, hγ, hu⟩ := h
    obtain ⟨s, l⟩ := MaassForm.stLapInv f _ hu.1 hf.smooth
    refine ⟨_, s, fun z => (l z).trans (hf.eig _), fun h hd => ?_⟩
    rw [MaassForm.AD, MaassForm.ad_eq hi' hγ (by rw [← mul_assoc]; exact mul_mem hu (jR_mem_UU_of_det_pos hd)), ← mul_assoc, map_mul,
      mul_smul, MaassForm.rR_jR_eq_self]
  · refine ⟨fun _ => 0, contDiffOn_const, fun z => ?_, fun k hd => ?_⟩
    · have this (u : ℂ) : MaassForm.dd u (fun _ => 0) = fun _ => 0 := funext fun _ => by simp [MaassForm.dd]
      simp [MaassForm.hyperbolicLaplacian, this]
    · exact MaassForm.ad_zero (mt (MaassForm.supp_mul (jR_mem_UU_of_det_pos hd)).1 h)
theorem fg_props (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (g : G ℚ) :
    ContDiffOn ℝ ∞ (fun z : ℂ => ph N f (g * jj (RamanujanSelbergGL2.point z.re z.im))) {z | 0 < z.im} ∧
    ∀ z : ℂ, 0 < z.im → -(z.im : ℂ) ^ 2 * (Δ (fun z : ℂ => ph N f (g * jj (RamanujanSelbergGL2.point z.re z.im)))) z =
      lam * ph N f (g * jj (RamanujanSelbergGL2.point z.re z.im)) := by
  obtain ⟨F, s, l, e⟩ := fib h0 hf (E g)
  have eq : ∀ z : ℂ, 0 < z.im → ph N f (g * jj (RamanujanSelbergGL2.point z.re z.im)) = (F ∘ ofComplex) z := fun z hz => by
    rw [ph, map_mul, adelic_transport_real_embedding, e _ (point_det hz), point_I hz]; rfl
  refine ⟨s.congr eq, fun z hz => ?_⟩
  have ev : (fun z : ℂ => ph N f (g * jj (RamanujanSelbergGL2.point z.re z.im))) =ᶠ[nhds z] F ∘ ofComplex := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with y hy
    exact eq y hy
  have h1 := MaassForm.sanLap F s ⟨z, hz⟩
  rw [(InnerProductSpace.laplacian_congr_nhds ev).eq_of_nhds, eq z hz]
  rw [l] at h1
  have h2 : ofComplex z = ⟨z, hz⟩ := ofComplex_apply_of_im_pos hz
  simpa [h2] using h1.symm
end ClassicalMaassDictionary
end GT
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory UpperHalfPlane
open NumberField.InfinitePlace.Completion
open scoped MatrixGroups ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace ClassicalMaassDictionary
open AdelicSymplecticBasics (Pl Fv toV)
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {lam : ℂ} {f : ℍ → ℂ}
section inf
variable (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f)
include h0 hf
theorem adelicLift_mul_specialOrthogonal (k : G2 ℝ) (hk : k.val ∈ specialOrthogonalGroup (Fin 2) ℝ) (g : G ℚ) :
    ph N f (g * jj k) = ph N f g := by
  have hd : k.val.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.1 hk).2
  exact ph_mul_jj_eq_of_smul_I_eq h0 hf (by rw [hd]; exact one_pos) (so_I hk) g
theorem auxFunction_translation_invariant (z : ℝˣ) (hz : 0 < z.val) (g : G ℚ) : ph N f (g * jj (diag z z)) = ph N f g :=
  ph_mul_jj_eq_of_smul_I_eq h0 hf (by simp [diag, Matrix.det_fin_two, mul_self_pos, z.ne_zero]) (diag_I hz) g
theorem smoothAt_jj_ph : SmoothAt jj (ph N f) :=
  smoothAt_of_contDiffOn_upperHalfPlane jj _ (adelicLift_mul_specialOrthogonal h0 hf) (auxFunction_translation_invariant h0 hf) fun g => (fg_props h0 hf g).1
theorem casimir_ph_eq_mul (g : G ℚ) : casimir (lie jj) (ph N f) g = lam * ph N f g :=
  AdeleQuotientUnipotent.casimir_eq_of_laplace_eigen jj _ lam (adelicLift_mul_specialOrthogonal h0 hf) (fun g => ⟨(fg_props h0 hf g).1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)), (fg_props h0 hf g).2⟩) g
theorem ph_mul_rotation_eq (θ : ℝ) (g : G ℚ) : ph N f (g * jj (ex !![0, 1; -1, 0] θ)) = ph N f g := by
  refine adelicLift_mul_specialOrthogonal h0 hf _ ?_ g
  have e : (ex !![(0 : ℝ), 1; -1, 0] θ).val =
      (AdeleQuotientUnipotent.rot (Real.cos θ) (-Real.sin θ) (by simp)).val := (sanRot θ).trans (by simp [AdeleQuotientUnipotent.rot])
  rw [e]
  exact AdeleQuotientUnipotent.rot_mem _ _ _
theorem adelicLift_apply_specialLinear (h : SL(2, ℝ)) : ph N f (jj (SpecialLinearGroup.mapGL ℝ h)) = f (h • I) := by
  rw [ph, adelic_transport_real_embedding, MaassForm.AD, MaassForm.ad_eq (hi h0 hf) (one_mem _) (by rw [one_mul]; exact MaassForm.jR_mapGL_mem_UU h), one_mul, MaassForm.rR_jR_eq_self]
  rfl
theorem adelicLift_ne_zero₂ : ph N f ≠ 0 := fun h => hf.ne (funext fun z => by
  have := congrFun h (jj (SpecialLinearGroup.mapGL ℝ z.toSL2R))
  rw [adelicLift_apply_specialLinear h0 hf, toSL2R_smul_I] at this
  exact this)
end inf
section hecke
variable {p : ℕ} (hp : p.Prime) {v : Pl ℚ}
include hp in
theorem place (hn : Ideal.absNorm v.asIdeal = p) : ‖(p : Fv ℚ v)‖ = (p : ℝ)⁻¹ ∧
    (∀ u : Pl ℚ, u ≠ v → ‖(p : Fv ℚ u)‖ = 1) ∧ ∀ M : ℕ, ¬ p ∣ M → ‖(M : Fv ℚ v)‖ = 1 := by
  obtain ⟨v1, -, -, h1, h2, h3⟩ := (MaassForm.stArith.2 ℚ hQ).2.2 p hp
  have hm : (p : 𝓞 ℚ) ∈ v.asIdeal := hn ▸ Ideal.absNorm_mem v.asIdeal
  obtain rfl : v = v1 := by
    by_contra e
    have := h2 v e
    exact absurd ((MaassForm.norm_nat_lt v p).2 hm) (by rw [this]; exact lt_irrefl _)
  exact ⟨h1, h2, h3⟩
theorem ph_mul_jFin_eq_of_mem_integralGL (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (hN : ‖(N : Fv ℚ v)‖ = 1)
    {k : GL (Fin 2) (Fv ℚ v)} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (g : G ℚ) :
    ph N f (g * jFin v k) = ph N f g := by
  rw [ph, map_mul, E_fin]
  refine MaassForm.ad_right (hi h0 hf) (MaassForm.one_prod_mem_positiveLevelSubgroup (MaassForm.mem_adelicLevelSubgroup.2 fun u => ?_)) (by
    show MaassForm.rR w0 ((1, SymplecticTransfer.localToFiniteAdelicGL₂ (⟨v, Finset.notMem_empty v⟩ : SymplecticTransfer.Pf ℚ ∅) k) : RationalAdelicGLTwo) • I = I
    rw [MaassForm.rR_one_prod_eq_one, one_smul]) _
  have sp := SymplecticTransfer.finitePlaceEmbeddingGL_spec (F := ℚ) (S0 := ∅) (ι := Fin 2) ⟨v, Finset.notMem_empty v⟩ k
  by_cases e : u = ⟨v, Finset.notMem_empty v⟩
  · subst e
    rw [sp.1]
    exact MaassForm.Kl_unr hN hk
  · rw [sp.2 u e]
    exact one_mem _
theorem coset_property (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (hN : ‖(N : Fv ℚ v)‖ = 1)
    {m m' : GL (Fin 2) (Fv ℚ v)} (hk : m'⁻¹ * m ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (g : G ℚ) :
    ph N f (g * jFin v m) = ph N f (g * jFin v m') := by
  have e : m = m' * (m'⁻¹ * m) := by group
  rw [e, map_mul, ← mul_assoc, ph_mul_jFin_eq_of_mem_integralGL h0 hf hN hk]
end hecke
end ClassicalMaassDictionary
end GT
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory UpperHalfPlane
open NumberField.InfinitePlace.Completion
open scoped MatrixGroups ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace ClassicalMaassDictionary
open AdelicSymplecticBasics (Pl Fv toV)
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {lam : ℂ} {f : ℍ → ℂ}
variable {p : ℕ} (hp : p.Prime) {v : Pl ℚ}
theorem norm_w (hn : Ideal.absNorm v.asIdeal = p) {ϖ : (Fv ℚ v)ˣ} (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) :
    ‖ϖ.val‖ = (p : ℝ)⁻¹ := by
  rw [SymplecticTransfer.norm_of_val v h, SymplecticTransfer.qv, hn, _root_.zpow_neg_one]
theorem some_val {A : Type} [Field A] (P I x w : A) (hP : P ≠ 0) :
    !![P⁻¹, I / P; 0, 1] * (!![1, x; 0, 1] * !![w, 0; 0, 1]) = !![P⁻¹ * w, P⁻¹ * (x + I); 0, 1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
include hp in
theorem k_none (hv : ‖(p : Fv ℚ v)‖ = (p : ℝ)⁻¹) {ϖ : (Fv ℚ v)ˣ} (hw : ‖ϖ.val‖ = (p : ℝ)⁻¹) :
    (MaassForm.al (Fv ℚ v) p hp none)⁻¹ * diag 1 ϖ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  have p0 : (p : Fv ℚ v) ≠ 0 := by simpa using hp.ne_zero
  have q0 : (p : ℝ)⁻¹ ≠ 0 := by simpa using hp.ne_zero
  have e : ((MaassForm.al (Fv ℚ v) p hp none)⁻¹ * diag 1 ϖ).val = !![1, 0; 0, (p : Fv ℚ v)⁻¹ * ϖ.val] := by
    rw [Units.val_mul, MaassForm.al_none_inv_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag]
  have hn : ‖(p : Fv ℚ v)⁻¹ * ϖ.val‖ = 1 := by
    rw [norm_mul, norm_inv, hv, hw, inv_inv]; simpa using mul_inv_cancel₀ (by simpa using hp.ne_zero : (p : ℝ) ≠ 0)
  rw [SymplecticTransfer.mem_integralGL_iff_norm_det, e]
  exact ⟨MaassForm.integralMatrix_two_by_two MaassForm.n1 MaassForm.n0 MaassForm.n0 hn.le, by simpa [Matrix.det_fin_two_of] using hn⟩
include hp in
theorem k_some (hv : ‖(p : Fv ℚ v)‖ = (p : ℝ)⁻¹) {ϖ : (Fv ℚ v)ˣ} (hw : ‖ϖ.val‖ = (p : ℝ)⁻¹) (i : Fin p)
    (x : Fv ℚ v) (hx : ‖x + ((i : ℕ) : Fv ℚ v)‖ ≤ (p : ℝ)⁻¹) :
    (MaassForm.al (Fv ℚ v) p hp (some i))⁻¹ * (n x * diag ϖ 1) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  have p0 : (p : Fv ℚ v) ≠ 0 := by simpa using hp.ne_zero
  have pr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : ((MaassForm.al (Fv ℚ v) p hp (some i))⁻¹ * (n x * diag ϖ 1)).val =
      !![(p : Fv ℚ v)⁻¹ * ϖ.val, (p : Fv ℚ v)⁻¹ * (x + ((i : ℕ) : Fv ℚ v)); 0, 1] := by
    rw [Units.val_mul, MaassForm.al_some_inv_val, Units.val_mul]
    exact some_val _ _ _ _ p0
  have hn : ‖(p : Fv ℚ v)⁻¹ * ϖ.val‖ = 1 := by
    rw [norm_mul, norm_inv, hv, hw, inv_inv]; exact mul_inv_cancel₀ pr.ne'
  have hy : ‖(p : Fv ℚ v)⁻¹ * (x + ((i : ℕ) : Fv ℚ v))‖ ≤ 1 := by
    rw [norm_mul, norm_inv, hv, inv_inv]
    calc _ ≤ (p : ℝ) * (p : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ pr.ne'
  rw [SymplecticTransfer.mem_integralGL_iff_norm_det, e]
  exact ⟨MaassForm.integralMatrix_two_by_two hn.le hy MaassForm.n0 MaassForm.n1, by simpa [Matrix.det_fin_two_of] using hn⟩
def psi' (v : Pl ℚ) (p : ℕ) (i : Fin p) : 𝓞 ℚ ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (-((i : ℕ) : 𝓞 ℚ))
include hp in
theorem psi_inj (hn : Ideal.absNorm v.asIdeal = p) : Function.Injective (psi' v p) := by
  obtain ⟨-, -, h3⟩ := place hp hn
  have key : ∀ a b : Fin p, (a : ℕ) ≤ b → (((b : ℕ) : 𝓞 ℚ) - ((a : ℕ) : 𝓞 ℚ)) ∈ v.asIdeal → a = b := fun a b hab h => by
    rw [← Nat.cast_sub hab] at h
    by_contra e
    have hd : ¬ p ∣ ((b : ℕ) - a) := fun hd => by
      have := Nat.le_of_dvd (by have : (a : ℕ) ≠ b := fun h => e (Fin.ext h); omega) hd
      have := b.2
      have := a.2
      omega
    exact absurd ((MaassForm.norm_nat_lt v _).2 h) (by rw [h3 _ hd]; exact lt_irrefl _)
  intro a b h
  have h1 := Ideal.Quotient.eq.1 h
  rcases le_total (a : ℕ) b with hab | hab
  · exact key a b hab (by simpa [sub_eq_add_neg, add_comm] using h1)
  · refine (key b a hab ?_).symm
    have := v.asIdeal.neg_mem h1
    simpa [sub_eq_add_neg, add_comm] using this
include hp in
theorem psi_bij (hn : Ideal.absNorm v.asIdeal = p) : Function.Bijective (psi' v p) ∧ Finite (𝓞 ℚ ⧸ v.asIdeal) := by
  have c : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p := by
    have := SymplecticTransfer.residueCard_eq_card_quotient₂ v
    rw [SymplecticTransfer.qv, hn] at this
    exact_mod_cast this.symm
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by rw [c]; exact hp.ne_zero)
  exact ⟨(psi_inj hp hn).bijective_of_nat_card_le (by simp [c]), this⟩
section
variable {F : Type} [Field F] [NumberField F]
def aO (v : Pl F) : 𝓞 F →+* Fv F v := algebraMap (𝓞 F) (v.adicCompletion F)
theorem aO_eq_toV_algebraMap (v : Pl F) (y : 𝓞 F) : aO v y = toV v (algebraMap (𝓞 F) F y) :=
  IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F) y
end
theorem psi_near (hn : Ideal.absNorm v.asIdeal = p) (i : Fin p) :
    ‖aO v (psi' v p i).out + ((i : ℕ) : Fv ℚ v)‖ ≤ (p : ℝ)⁻¹ := by
  set b := psi' v p i with hbd
  have hm : (b.out + ((i : ℕ) : 𝓞 ℚ)) ∈ v.asIdeal := by
    have h1 : Ideal.Quotient.mk v.asIdeal b.out = Ideal.Quotient.mk v.asIdeal (-((i : ℕ) : 𝓞 ℚ)) :=
      Ideal.Quotient.mk_out b
    simpa [sub_neg_eq_add] using Ideal.Quotient.eq.1 h1
  have h1 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) _).2 hm
  have e : aO v (b.out + ((i : ℕ) : 𝓞 ℚ)) = aO v b.out + ((i : ℕ) : Fv ℚ v) := by
    rw [map_add, map_natCast]
  replace h1 : ‖aO v (b.out + ((i : ℕ) : 𝓞 ℚ))‖ < 1 := by rw [aO_eq_toV_algebraMap]; exact h1
  rw [e] at h1
  have h2 := (SymplecticTransfer.norm_lt_zpow_iff (v := v) _ (-1)).1 (by simpa using h1)
  simpa [SymplecticTransfer.qv, hn] using h2
theorem sum_psi (hn : Ideal.absNorm v.asIdeal = p) (hp : p.Prime) (F : 𝓞 ℚ ⧸ v.asIdeal → ℂ) :
    ∑ᶠ b, F b = ∑ i, F (psi' v p i) := by
  obtain ⟨hb, hfin⟩ := psi_bij hp hn
  rw [← finsum_comp_equiv (Equiv.ofBijective _ hb), finsum_eq_sum_of_fintype]
  rfl
theorem hecke_sum (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (hpN : ¬ p ∣ N) (hn : Ideal.absNorm v.asIdeal = p)
    {ϖ : (Fv ℚ v)ˣ} (hϖ : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) (g : G ℚ) :
    heckeT v ϖ (ph N f) g = ∑ i : Option (Fin p), ph N f (g * jFin v (MaassForm.al (Fv ℚ v) p hp i)) := by
  obtain ⟨hv, ho, h3⟩ := place hp hn
  have hN := h3 N hpN
  have hw := norm_w hn hϖ
  rw [heckeT, heckeU, sum_psi hn hp, Fintype.sum_option]
  rw [add_comm, coset_property h0 hf hN (k_none hp hv hw) g]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact coset_property h0 hf hN (k_some hp hv hw i (aO v (psi' v p i).out) (psi_near hn i)) g
theorem heckeT_ph_eq_sqrt_mul (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (hpN : ¬ p ∣ N) (hn : Ideal.absNorm v.asIdeal = p)
    {ϖ : (Fv ℚ v)ˣ} (hϖ : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) {a : ℂ}
    (ha : ∀ z, MaassForm.hecke χ p hp.pos f z = a * f z) (g : G ℚ) :
    heckeT v ϖ (ph N f) g = (Real.sqrt p * a) * ph N f g := by
  rw [hecke_sum hp h0 hf hpN hn hϖ]
  obtain ⟨hv, ho, h3⟩ := place hp hn
  obtain ⟨δ, c, d⟩ := MaassForm.exists_delta hp hpN
  have := MaassForm.ad_hecke (S0 := ∅) (w := w0) hp (v := ⟨v, Finset.notMem_empty v⟩) hv ho (h3 N hpN) c d hQ h0 hf ha (E g)
  simp only [ph, map_mul, E_fin]
  exact this
end ClassicalMaassDictionary
end GT
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane
open scoped MatrixGroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace ClassicalMaassDictionary
open AdelicSymplecticBasics (Pl Fv toV)
theorem exists_pi (v : Pl ℚ) : ∃ x : ℚ, x ≠ 0 ∧ ‖toV v x‖ = (SymplecticTransfer.qv v)⁻¹ ∧ ∀ u : Pl ℚ, u ≠ v → ‖toV u x‖ = 1 := by
  have hpr : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective (hQ.e).toRingHom (hQ.e).surjective
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hπ' : v.asIdeal = Ideal.span {π} := hπ
  have h0 : π ≠ 0 := fun h => v.ne_bot (by rw [hπ', h]; simp)
  have hne : (π : ℚ) ≠ 0 := fun h => h0 (RingOfIntegers.ext h)
  refine ⟨π, hne, ?_, fun u hu => ?_⟩
  · have h1 := HeightOneSpectrum.intValuation_singleton v h0 hπ'
    have h2 : Valued.v (toV v (algebraMap (𝓞 ℚ) ℚ π)) = WithZero.exp (-1 : ℤ) := by
      rw [← h1, ← HeightOneSpectrum.valuation_of_algebraMap (K := ℚ),
        ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      rfl
    have := SymplecticTransfer.norm_of_val v h2
    rw [_root_.zpow_neg_one] at this
    exact this
  · refine (SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) π).antisymm (not_lt.1 fun hl => hu ?_)
    rw [SymplecticTransfer.norm_toCompletion_lt_one_iff₂] at hl
    have : v.asIdeal ≤ u.asIdeal := by rw [hπ']; exact (Ideal.span_singleton_le_iff_mem _).2 hl
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top this).symm
theorem unit_fin (y : (SymplecticTransfer.Af ℚ ∅)ˣ) : {v : SymplecticTransfer.Pf ℚ ∅ | ‖SymplecticTransfer.finiteAdeleEval v y.val‖ ≠ 1}.Finite := by
  have h1 : ∀ᶠ v in Filter.cofinite, ‖SymplecticTransfer.finiteAdeleEval v y.val‖ ≤ 1 ∧ ‖SymplecticTransfer.finiteAdeleEval v y⁻¹.val‖ ≤ 1 :=
    (y.val.2.and y⁻¹.val.2).mono fun v h => ⟨(SymplecticTransfer.mem_int_iff _).1 h.1, (SymplecticTransfer.mem_int_iff _).1 h.2⟩
  refine (Filter.eventually_cofinite.1 h1).subset fun v hv h => hv ?_
  have e : ‖SymplecticTransfer.finiteAdeleEval v y.val‖ * ‖SymplecticTransfer.finiteAdeleEval v y⁻¹.val‖ = 1 := by
    rw [← norm_mul, ← map_mul, y.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (SymplecticTransfer.finiteAdeleEval v y.val), norm_nonneg (SymplecticTransfer.finiteAdeleEval v y⁻¹.val), h.1, h.2]
theorem exists_q (y : (SymplecticTransfer.Af ℚ ∅)ˣ) : ∃ q : ℚ, q ≠ 0 ∧ ∀ v : SymplecticTransfer.Pf ℚ ∅, ‖toV v.1 q‖ = ‖SymplecticTransfer.finiteAdeleEval v y.val‖ := by
  classical
  choose π h0 h1 h2 using exists_pi
  have hy : ∀ v : SymplecticTransfer.Pf ℚ ∅, SymplecticTransfer.finiteAdeleEval v y.val ≠ 0 := fun v h => by
    have := congrArg (SymplecticTransfer.finiteAdeleEval v) y.mul_inv
    rw [map_mul, h, zero_mul, map_one] at this
    exact zero_ne_one this
  choose k hk using fun v : SymplecticTransfer.Pf ℚ ∅ => SymplecticTransfer.exists_norm_zpow (hy v)
  set S := (unit_fin y).toFinset
  refine ⟨∏ v ∈ S, π v.1 ^ (-k v), Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (h0 v.1), fun u => ?_⟩
  rw [map_prod, norm_prod]
  simp only [map_zpow₀, norm_zpow]
  by_cases hu : u ∈ S
  · rw [Finset.prod_eq_single u, h1, hk, _root_.inv_zpow, zpow_neg, inv_inv]
    · intro b _ hb
      rw [h2 b.1 u.1 fun e => hb (Subtype.ext e.symm), one_zpow]
    · exact fun h => absurd hu h
  · rw [Finset.prod_eq_one]
    · have : ¬ ‖SymplecticTransfer.finiteAdeleEval u y.val‖ ≠ 1 := fun h => hu ((unit_fin y).mem_toFinset.2 h)
      exact (not_not.1 this).symm
    · intro b hb
      have : b ≠ u := fun e => hu (e ▸ hb)
      rw [h2 b.1 u.1 fun e => this (Subtype.ext e.symm), one_zpow]
theorem exists_d {N : ℕ} (hN : N ≠ 0) (y : SymplecticTransfer.Af ℚ ∅) (hy : ∀ v, ‖SymplecticTransfer.finiteAdeleEval v y‖ ≤ 1) :
    ∃ d : ℤ, ∀ v : SymplecticTransfer.Pf ℚ ∅, ‖SymplecticTransfer.finiteAdeleEval v y - (d : Fv ℚ v.1)‖ ≤ ‖(N : Fv ℚ v.1)‖ := by
  have ho : IsOpen {x : SymplecticTransfer.Af ℚ ∅ | SymplecticTransfer.toFiniteAdelesAway ℚ ∅ (N : ℚ)⁻¹ * (y - x) ∈ SymplecticTransfer.IntegralFiniteAdeles₃ ℚ ∅} :=
    SymplecticTransfer.isOpen_integralFiniteAdeles₃.preimage (continuous_const.mul (continuous_const.sub continuous_id))
  obtain ⟨r, hx⟩ := (SymplecticTransfer.dense_toFiniteAdelesAway (F := ℚ) (S0 := ∅)).exists_mem_open ho ⟨y, by simp [zero_mem]⟩
  have hb : ∀ v : SymplecticTransfer.Pf ℚ ∅, ‖SymplecticTransfer.finiteAdeleEval v y - toV v.1 r‖ ≤ ‖(N : Fv ℚ v.1)‖ := fun v => by
    have h3 := hx v
    have hp : 0 < ‖(N : Fv ℚ v.1)‖ := by simpa using hN
    rw [map_mul, SymplecticTransfer.finiteAdeleEval_toFiniteAdelesAway, map_inv₀, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ hp, map_sub,
      SymplecticTransfer.finiteAdeleEval_toFiniteAdelesAway] at h3
    exact h3
  obtain ⟨d, rfl⟩ := (MaassForm.stArith.2 ℚ hQ).1 r fun v => by
    have h := hb ⟨v, Finset.notMem_empty v⟩
    have : toV v r = SymplecticTransfer.finiteAdeleEval ⟨v, Finset.notMem_empty v⟩ y - (SymplecticTransfer.finiteAdeleEval ⟨v, Finset.notMem_empty v⟩ y - toV v r) := by
      rw [sub_sub_cancel]
    rw [this]
    exact SymplecticTransfer.norm_sub_le_of_le_local (hy _) (h.trans (MaassForm.norm_nat_le v N))
  exact ⟨d, fun v => by simpa using hb v⟩
theorem coprime_d {N : ℕ} (hN : N ≠ 0) (y : SymplecticTransfer.Af ℚ ∅) (hy : ∀ v, ‖SymplecticTransfer.finiteAdeleEval v y‖ = 1) {d : ℤ}
    (hd : ∀ v : SymplecticTransfer.Pf ℚ ∅, ‖SymplecticTransfer.finiteAdeleEval v y - (d : Fv ℚ v.1)‖ ≤ ‖(N : Fv ℚ v.1)‖) : IsCoprime d (N : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨l, hl, hg⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨v, -, -, h1, -, -⟩ := (MaassForm.stArith.2 ℚ hQ).2.2 l hl
  have hlt : ‖(l : Fv ℚ v)‖ < 1 := by
    rw [h1]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.one_lt)
  have dv : ∀ m : ℤ, (l : ℤ) ∣ m → ‖(m : Fv ℚ v)‖ < 1 := fun m ⟨c, hc⟩ => by
    rw [hc]; push_cast
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (MaassForm.norm_int_le v c)) hlt
  have a1 := dv d ((Int.natCast_dvd_natCast.2 hg).trans (Int.gcd_dvd_left _ _))
  have a2 := dv N ((Int.natCast_dvd_natCast.2 hg).trans (Int.gcd_dvd_right _ _))
  have a3 := hd ⟨v, Finset.notMem_empty v⟩
  have e := SymplecticTransfer.norm_add_lt_of_lt_local (lt_of_le_of_lt a3 (by simpa using a2)) a1
  rw [sub_add_cancel, hy] at e
  exact lt_irrefl _ e
end ClassicalMaassDictionary
end GT
end
end
section
open NumberField IsDedekindDomain Matrix UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace ClassicalMaassDictionary
open AdelicSymplecticBasics (Pl Fv toV re)
theorem ad_cen {H : Type} [Group H] {Γ U : Subgroup H} {r : H →* GL (Fin 2) ℝ} {f : ℍ → ℂ} (hi : MaassForm.Inv Γ U r f)
    {Z γ : H} (hZ : ∀ g, Z * g = g * Z) (hγ : γ ∈ Γ) (hW : γ * Z ∈ U) {c : ℂ}
    (hc : ∀ x, f (r (γ * Z) • x) = c * f x) (g : H) : MaassForm.ad Γ U r f (Z * g) = c * MaassForm.ad Γ U r f g := by
  by_cases h : ∃ δ ∈ Γ, δ * g ∈ U
  · obtain ⟨δ, hδ, hu⟩ := h
    have e : γ * δ * (Z * g) = γ * Z * (δ * g) := by
      rw [mul_assoc γ δ, ← mul_assoc δ, ← hZ δ]; group
    have m : γ * δ * (Z * g) ∈ U := e ▸ mul_mem hW hu
    rw [MaassForm.ad_eq hi (mul_mem hγ hδ) m, e, map_mul, mul_smul, hc, MaassForm.ad_eq hi hδ hu]
  · rw [MaassForm.ad_zero h, mul_zero]
    refine MaassForm.ad_zero fun ⟨δ, hδ, hu⟩ => h ⟨γ⁻¹ * δ, mul_mem (inv_mem hγ) hδ, ?_⟩
    have e : γ⁻¹ * δ * g = (γ * Z)⁻¹ * (δ * (Z * g)) := by
      calc γ⁻¹ * δ * g = Z⁻¹ * (Z * (γ⁻¹ * δ)) * g := by group
        _ = Z⁻¹ * (γ⁻¹ * δ * Z) * g := by rw [hZ]
        _ = _ := by group
    rw [e]
    exact mul_mem (inv_mem hW) hu
theorem row_id {A : Type} [Field A] (u d a b n : A) (hab : a * d + b * n = 1) (hn : n ≠ 0) :
    u * a = 1 + n⁻¹ * ((u - d) * a - b * n) * n := by
  field_simp
  linear_combination hab
theorem local_row {v : Pl ℚ} {N : ℕ} (hN : N ≠ 0) {u : Fv ℚ v} (hu : ‖u‖ = 1) {d a b : ℤ}
    (hd : ‖u - (d : Fv ℚ v)‖ ≤ ‖(N : Fv ℚ v)‖) (hab : a * d + b * N = 1) {ε : SL(2, ℤ)} (c : ε 1 0 = N)
    (dd : ε 1 1 = a) {g : GL (Fin 2) (Fv ℚ v)} (hg : ∀ i j, g.val i j = u * ((ε i j : ℤ) : Fv ℚ v)) :
    g ∈ MaassForm.RowCongruenceSubgroup {1} N v := by
  have n0 : (N : Fv ℚ v) ≠ 0 := by simpa using hN
  have hp : 0 < ‖(N : Fv ℚ v)‖ := by simpa using hN
  have hdet : g.val.det = u ^ 2 := by
    have e := congrArg (Int.cast : ℤ → Fv ℚ v) ε.det_coe
    rw [det_fin_two] at e ⊢
    push_cast at e
    rw [hg, hg, hg, hg]
    linear_combination u ^ 2 * e
  have hc : (a : Fv ℚ v) * d + b * N = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Fv ℚ v) hab
  refine MaassForm.mem_rowCongruenceSubgroup_of_bottom_row (x := u) (y := (N : Fv ℚ v)⁻¹ * ((u - d) * a - b * N)) (SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩) hu.le ?_ ?_ ?_
  · rw [hg, norm_mul, hu, one_mul]; exact MaassForm.nrm_int _
  · rw [hdet, norm_pow, hu, one_pow]
  · rw [norm_mul, norm_inv, inv_mul_le_one₀ hp]
    refine SymplecticTransfer.norm_sub_le_of_le_local ?_ ?_
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (MaassForm.nrm_int a)).trans hd
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (MaassForm.nrm_int b)
  · rw [hg, c]; simp [mul_comm]
  · rw [hg, dd]
    exact row_id u d a b N hc n0
theorem diag_comm {A : Type} [CommRing A] (z : Aˣ) (g : GL (Fin 2) A) : diag z z * g = g * diag z z :=
  Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
theorem map_diag2 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : Aˣ) :
    GeneralLinearGroup.map f (diag a a) = diag (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom a) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diag])
theorem mul_scalar_diag_apply {A : Type} [CommRing A] (M : Matrix (Fin 2) (Fin 2) A) (Y : Aˣ) (i j) :
    (M * (diag Y Y).val) i j = M i j * Y := by
  fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two]
theorem val_diag_mul_intMatrix (qu : ℚˣ) (ε : SL(2, ℤ)) (i j) : (diag qu qu * MaassForm.integralMatrixToGL ℚ ε).val i j = qu * ((ε i j : ℤ) : ℚ) := by
  rw [diag_comm, Units.val_mul, mul_scalar_diag_apply, mul_comm]
  rfl
theorem val_map_diag_mul_intMatrix_mul_diag {A : Type} [CommRing A] (f : ℚ →+* A) (qu : ℚˣ) (ε : SL(2, ℤ)) (Y : Aˣ) (i j) :
    (GeneralLinearGroup.map f (diag qu qu * MaassForm.integralMatrixToGL ℚ ε) * diag Y Y).val i j = f qu * Y * ((ε i j : ℤ) : A) := by
  rw [Units.val_mul, mul_scalar_diag_apply]
  show f ((diag qu qu * MaassForm.integralMatrixToGL ℚ ε).val i j) * _ = _
  rw [val_diag_mul_intMatrix, map_mul, map_intCast]
  ring
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {lam : ℂ} {f : ℍ → ℂ}
theorem re_pos (t : ℝˣ) {q0 : ℚ} (h0 : q0 ≠ 0) : ∃ q : ℚ, q ≠ 0 ∧ 0 < t.val * (q : ℝ) ∧ (q = q0 ∨ q = -q0) := by
  have h1 : t.val * (q0 : ℝ) ≠ 0 := mul_ne_zero t.ne_zero (by exact_mod_cast h0)
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨-q0, neg_ne_zero.2 h0, by push_cast; linarith, Or.inr rfl⟩
  · exact ⟨q0, h0, h, Or.inl rfl⟩
theorem cen_core (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (T : (SymplecticTransfer.RR ℚ ∅)ˣ) (Y : (SymplecticTransfer.Af ℚ ∅)ˣ) :
    ∃ γ ∈ SymplecticTransfer.ΓL ℚ ∅ (Fin 2), ∃ c : ℂ, γ * ((diag T T, diag Y Y) : RationalAdelicGLTwo) ∈ MaassForm.PositiveLevelSubgroup ∅ w0 {1} N ∧
      ∀ x, f (MaassForm.rR w0 (γ * ((diag T T, diag Y Y) : RationalAdelicGLTwo)) • x) = c * f x := by
  obtain ⟨t, ht⟩ : ∃ t : ℝˣ, t.val = SymplecticTransfer.evR w0 T.val := ⟨Units.map (SymplecticTransfer.evR w0).toMonoidHom T, rfl⟩
  obtain ⟨q0, hq0, hqn⟩ := exists_q Y
  obtain ⟨q, hq, hpos, hqq⟩ := re_pos t hq0
  have hqn' : ∀ v : SymplecticTransfer.Pf ℚ ∅, ‖toV v.1 q‖ = ‖SymplecticTransfer.finiteAdeleEval v Y.val‖ := fun v => by
    rcases hqq with rfl | rfl
    · exact hqn v
    · rw [map_neg, norm_neg]; exact hqn v
  obtain ⟨qu, hqu⟩ : ∃ qu : ℚˣ, qu.val = q⁻¹ := ⟨Units.mk0 q⁻¹ (inv_ne_zero hq), rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : SymplecticTransfer.Af ℚ ∅, y = SymplecticTransfer.toFiniteAdelesAway ℚ ∅ qu * Y := ⟨_, rfl⟩
  have hYne : ∀ v : SymplecticTransfer.Pf ℚ ∅, ‖SymplecticTransfer.finiteAdeleEval v Y.val‖ ≠ 0 := fun v h => by
    have h1 := hqn' v
    rw [h] at h1
    exact hq (by simpa using h1)
  have hy1 : ∀ v, ‖SymplecticTransfer.finiteAdeleEval v y‖ = 1 := fun v => by
    rw [hy, map_mul, SymplecticTransfer.finiteAdeleEval_toFiniteAdelesAway, norm_mul, hqu, map_inv₀, norm_inv, hqn' v]
    exact inv_mul_cancel₀ (hYne v)
  obtain ⟨d, hd⟩ := exists_d h0 y fun v => (hy1 v).le
  obtain ⟨a, b, hab⟩ := coprime_d h0 y hy1 hd
  obtain ⟨ε, c1, c2⟩ : ∃ ε : SL(2, ℤ), ε 1 0 = N ∧ ε 1 1 = a :=
    ⟨⟨!![d, -b; N, a], by rw [det_fin_two_of]; linear_combination hab⟩, rfl, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : RationalAdelicGLTwo, W = SymplecticTransfer.rationalToAdelicGL₃ (diag qu qu * MaassForm.integralMatrixToGL ℚ ε) * ((diag T T, diag Y Y) : RationalAdelicGLTwo) := ⟨_, rfl⟩
  have w2 : ∀ (v : SymplecticTransfer.Pf ℚ ∅) i j, (GeneralLinearGroup.map (SymplecticTransfer.finiteAdeleEval v) W.2).val i j =
      SymplecticTransfer.finiteAdeleEval v y * ((ε i j : ℤ) : Fv ℚ v.1) := fun v i j => by
    have e : W.2.val i j = _ := (congrArg (fun w : RationalAdelicGLTwo => w.2.val i j) hW).trans (val_map_diag_mul_intMatrix_mul_diag (SymplecticTransfer.toFiniteAdelesAway ℚ ∅) qu ε Y i j)
    show SymplecticTransfer.finiteAdeleEval v (W.2.val i j) = _
    rw [e, map_mul, map_intCast, hy]
  obtain ⟨s, hs⟩ : ∃ s : ℝˣ, s.val = (q : ℝ)⁻¹ * t.val :=
    ⟨Units.mk0 ((q : ℝ)⁻¹ * t.val) (mul_ne_zero (by exact_mod_cast inv_ne_zero hq) t.ne_zero), rfl⟩
  have spos : 0 < s.val := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have e : s.val = (t.val * q) * ((q : ℝ)⁻¹) ^ 2 := by
      rw [hs]; field_simp
    rw [e]
    exact mul_pos hpos (by positivity)
  have w1 : MaassForm.rR w0 W = diag s s * SpecialLinearGroup.mapGL ℝ ε := Units.ext (Matrix.ext fun i j => by
    have e : W.1.val i j = _ := (congrArg (fun w : RationalAdelicGLTwo => w.1.val i j) hW).trans (val_map_diag_mul_intMatrix_mul_diag (SymplecticTransfer.toSemilocalRing ℚ ∅) qu ε T i j)
    show SymplecticTransfer.evR w0 (W.1.val i j) = _
    rw [e, map_mul, map_mul, map_intCast, diag_comm, Units.val_mul, mul_scalar_diag_apply]
    have e1 : SymplecticTransfer.evR w0 (SymplecticTransfer.toSemilocalRing ℚ ∅ qu) = (q : ℝ)⁻¹ := by
      show re w0 qu.val = _
      rw [hqu, map_inv₀, eq_ratCast (re w0) q]
    have e3 : (SpecialLinearGroup.mapGL ℝ ε).val i j = ((ε i j : ℤ) : ℝ) := by simp
    rw [e1, ← ht, e3, hs]
    ring)
  refine ⟨SymplecticTransfer.rationalToAdelicGL₃ (diag qu qu * MaassForm.integralMatrixToGL ℚ ε), SymplecticTransfer.mem_ΓL.2 ⟨_, rfl⟩, χ ((ε 1 1 : ℤ)), ?_, fun x => ?_⟩
  · rw [← hW]
    refine MaassForm.mem_positiveLevelSubgroup_iff_components.2 ⟨?_, fun v => (Finset.notMem_empty _ v.2).elim,
      MaassForm.mem_adelicLevelSubgroup.2 fun v => local_row h0 (hy1 v) (hd v) hab c1 c2 (w2 v)⟩
    have e4 : (SpecialLinearGroup.mapGL ℝ ε).val.det = 1 := MaassForm.mapGL_det ε
    rw [w1, Units.val_mul, det_mul, e4, mul_one]
    simp [diag, det_fin_two]
  · rw [← hW]
    have e : (diag s s : GL (Fin 2) ℝ) = GeneralLinearGroup.scalar (Fin 2) s := Units.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diag])
    rw [w1, mul_smul, e, glScalar_smul]
    exact hf.neb ε (Gamma0_mem.2 (by simp [c1])) x
theorem exists_adelicLift_central_mul (h0 : N ≠ 0) (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) (z : (Ad ℚ)ˣ) :
    ∃ c : ℂ, ∀ g, ph N f (diag z z * g) = c * ph N f g := by
  obtain ⟨T, Y, eZ⟩ : ∃ (T : (SymplecticTransfer.RR ℚ ∅)ˣ) (Y : (SymplecticTransfer.Af ℚ ∅)ˣ), E (diag z z) = ((diag T T, diag Y Y) : RationalAdelicGLTwo) :=
    ⟨Units.map p1.toMonoidHom z, Units.map p2.toMonoidHom z, by rw [E_eq, map_diag2, map_diag2]⟩
  obtain ⟨γ, hγ, c, hU, hc⟩ := cen_core h0 hf T Y
  refine ⟨c, fun g => ?_⟩
  have e1 : ph N f (diag z z * g) = MaassForm.AD ∅ w0 {1} N f (((diag T T, diag Y Y) : RationalAdelicGLTwo) * E g) := by rw [ph, map_mul, eZ]
  rw [e1]
  have e2 : ∀ g : RationalAdelicGLTwo, ((diag T T, diag Y Y) : RationalAdelicGLTwo) * g = g * ((diag T T, diag Y Y) : RationalAdelicGLTwo) := fun g =>
    Prod.ext (diag_comm _ _) (diag_comm _ _)
  exact ad_cen (hi h0 hf) e2 hγ hU hc (E g)
end ClassicalMaassDictionary
end GT
end
end
section
open NumberField IsDedekindDomain Matrix UpperHalfPlane
noncomputable section
namespace GT
namespace ClassicalMaassDictionary
theorem sub_K {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (k : GL (Fin 2) (v.adicCompletionIntegers F)) :
    GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) :=
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (SymplecticTransfer.mem_int_iff _).1 (k.val i j).2, fun i j => by
    rw [← map_inv]
    exact (SymplecticTransfer.mem_int_iff _).1 ((k⁻¹).val i j).2⟩
end ClassicalMaassDictionary
open ClassicalMaassDictionary
theorem sanMaass : MaassFormAdelization := by
  intro N χ lam f h0 hf
  refine ⟨ph N f, ⟨continuous_adelicLift₂ h0 hf, adelicLift_rational_mul h0 hf, exists_adelicLift_central_mul h0 hf, adelicLift_bounded hf, fun μ _ D hD g => integral_adelicLift_unipotent_eq_zero h0 hf μ D hD g,
    adelicLift_ne_zero₂ h0 hf⟩, fun w hw => ?_, fun p hp v ϖ a hpN hn hϖ ha => ⟨fun k g => ?_, 1, by simp, fun g => ?_⟩⟩
  · obtain rfl : w = w0 := Subsingleton.elim _ _
    exact ⟨smoothAt_jj_ph h0 hf, ph_mul_rotation_eq h0 hf, casimir_ph_eq_mul h0 hf, adelicLift_apply_specialLinear h0 hf⟩
  · exact ph_mul_jFin_eq_of_mem_integralGL h0 hf ((place hp hn).2.2 N hpN) (sub_K v k) g
  · rw [heckeT_ph_eq_sqrt_mul hp h0 hf hpN hn hϖ ha g]
    simp
end GT
end
end
section
end
