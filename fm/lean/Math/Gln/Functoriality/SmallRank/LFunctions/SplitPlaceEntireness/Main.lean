import Gln.Functoriality.SmallRank.LFunctions.SplitPlaceEntireness.BlockProduct
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LevelChoice
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SplitPlaceEntireness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer hiding mH nH
open UnitaryLift
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG lR)
open UnramifiedZetaComputation₂ (UnitaryZetaIntegrand Fz_inv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem mem_congr {X : Type} {U : Submodule ℂ (X → ℂ)} {f g : X → ℂ} (h : f ∈ U) (e : ∀ x, g x = f x) : g ∈ U :=
  (funext e : g = f) ▸ h
theorem Fz_m {P} {f : LocalEvenUnitary n v → FnL n v} (hf : UnitaryLift.IsSec P 0 f) (W : LocalOddUnitary n v → ℂ) (a : LocalSiegelLevi n v) (k : LocalEvenUnitary n v) :
    UnitaryZetaIntegrand W f (mH a * k) = (abA a : ℂ) ^ ((0 : ℂ) + n / 2) * (W (emb (mH a * k)) * f k a) := by
  have e := hf.2.1 a 0 k
  rw [UnramifiedZetaComputation₂.skewUnipotent_zero, mul_one] at e
  rw [UnitaryZetaIntegrand, e]
  simp only [Pi.smul_apply, smul_eq_mul, rt, one_mul]
  ring
theorem zetaIntegrand_smooth {P} {f : LocalEvenUnitary n v → FnL n v} (hf : UnitaryLift.IsSec P 0 f) {W : LocalOddUnitary n v → ℂ} (sW : FSmooth W) :
    ∃ J : Subgroup (LocalEvenUnitary n v), IsOpen (J : Set (LocalEvenUnitary n v)) ∧ ∀ j ∈ J, rt j (UnitaryZetaIntegrand W f) = UnitaryZetaIntegrand W f :=
  ⟨(stab W).comap emb ⊓ stab f, (IsOpen.preimage emb_cont sW).inter hf.2.2, fun j hj => LocalZetaIntegralConvergence.rightTranslate_zetaIntegrand hj.1 hj.2⟩
theorem entire_of_mem_entireIntegralFunctions (h : IsUnramifiedAdditiveDatum ψ) (hs : Split v) (hI : IwasawaProperties n v) {𝔉 : FamilyOverPlaces n v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
    (hG : StMatG ψ 𝒲) (h1 : UnitaryLift.IsUnitaryWhittakerModel ψ 𝒲) {θ} (h2 : UnitaryLift.OddUnitaryExponentBound 𝒲 θ) (hA : ∀ Λ, IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → FlatFamilyAndSectionProperties ψ 𝔉 Λ)
    {ρ : ∀ w : Ov v, AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))} (iso : ∀ w, IsIsomorphicViaPlace w 𝒲 (ρ w)) {ℓ : LTv n v} {y : ZZ 𝔉}
    (H : ∀ w, ∀ A ∈ AutomorphicRepresentationsGL.Wh (AutomorphicRepresentationsGL.Red.th (ρ w)) (ψ w)⁻¹, ∀ B ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w),
      (fun g => A (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (by omega) g) * B (dSign n _ * starGL g)) ∈ EntireIntegralFunctions ((((2 * n + 1 : ℕ) : ℂ) + n) / 2 - n)
        fun s => ∏ j, AutomorphicRepresentationsGL.evq w.1 (lf 𝔉 ℓ ⟨w, j⟩).Pd (s - y ⟨w, j⟩)) : IsEntireDualZetaQuotient ψ 𝔉 𝒲 ℓ y := by
  intro Λ hΛ W hW f hf
  obtain ⟨A1, A2⟩ := hA Λ hΛ true
  have sec := A2.mem f hf
  have sW : FSmooth W := h1.1.2.2.1 W hW
  obtain ⟨J, hJ, hJ'⟩ := zetaIntegrand_smooth (sec y) sW
  obtain ⟨m, k, r, hk⟩ := LC.int_fin (normalizedHaar (EvenUnitaryIntegralPoints n v) Set.univ) (J.subgroupOf (EvenUnitaryIntegralPoints n v))
    (hJ.preimage continuous_subtype_val)
  let I : LocalSiegelLevi n v → ℂ := fun a => ∑ i, r i * (W (emb (mH a * (k i).1)) * f y (k i) a)
  have eI : ∀ a, ∫ x : EvenUnitaryIntegralPoints n v, UnitaryZetaIntegrand W (f y) (mH a * x.1) ∂normalizedHaar _ Set.univ = (abA a : ℂ) ^ ((0 : ℂ) + n / 2) * I a :=
    fun a => by
      rw [(hk (fun x => UnitaryZetaIntegrand W (f y) (mH a * x.1)) fun x j hj => by
        have := congrFun (hJ' j.1 hj) (mH a * x.1)
        simpa [rt, mul_assoc] using this).1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Fz_m (sec y)]; ring
  have hK : ∀ a, ∀ κ ∈ SemilocalIntegralGL (Fin n) v, I (a * κ) = I a := fun a κ hκ => by
    have e := integral_mul_left_eq_self (μ := normalizedHaar (EvenUnitaryIntegralPoints n v) Set.univ) (fun x => UnitaryZetaIntegrand W (f y) (mH a * x.1))
      ⟨mH κ, evenLevi_mem_evenIntegralSubgroup_iff.2 hκ⟩
    simp only [Subgroup.coe_mul, ← mul_assoc, ← map_mul] at e
    rw [eI, eI, absDet_mul₂, absDet_eq_one_of_mem_integralGL hκ, mul_one] at e
    exact mul_left_cancel₀ (fun z => (by exact_mod_cast (absDet_pos₃ a).ne' : (abA a : ℂ) ≠ 0)
      ((Complex.cpow_eq_zero_iff _ _).1 z).1) e
  have R := fun w => row hs w hK fun a => mem_congr
    (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (r i)
      (key h hs w h1 (iso w) (H w) (h1.1.1 (emb (mH a * (k i).1)) W hW) ((A1.good y).rinv a _ ((sec y).1 (k i)))))
    fun g => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, I, mG, map_mul, mul_assoc]
  let w := chosenPlaceAbove₂ v
  have fr : (fun ν ν' => InverseBorelModulus v ν * InverseBorelModulus v ν' * I (tA (mk w ν ν'))) ∈ FiniteRankFunctions :=
    FiniteRankFunctions.mul (FiniteRankFunctions.pure _ _) (FiniteRankFunctions.sum fun i => FiniteRankFunctions.smul_mem (r i)
      (FiniteRankFunctions.mul (fr_W hs w hG h1 h2 hW (k i)) (fr_F hs w ((sec y).1 (k i)))))
  obtain ⟨e, d, he⟩ := main fr
    (fun ν' => mem_congr (Submodule.smul_mem _ (InverseBorelModulus v ν') (R w ν'))
      fun ν => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun ν => mem_congr (Submodule.smul_mem _ (InverseBorelModulus v ν) (R (cO w) ν))
      fun ν' => by simp only [Pi.smul_apply, smul_eq_mul, mk_swap hs]; ring)
  obtain ⟨X, he⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.1 he
  refine ⟨fun s => e (1 / 2 - s), X, d.comp (by fun_prop), fun s hs' => ?_⟩
  obtain ⟨z, hz, ez⟩ := he (1 / 2 - s) (by simp; linarith)
  obtain ⟨J', hJ1, hJ2⟩ := zetaIntegrand_smooth (sec fun j => y j + s) sW
  have e2 := (hI.2.2.2.2 (UnitaryZetaIntegrand W (f fun j => y j + s)) (smooth_iff_exists_open_subgroup.2 ⟨J', hJ1, hJ2⟩ : FSmooth _).isLocallyConstant
    fun x hx g => Fz_inv (h1.2.1 W hW) (sec _) (fun g => (A1.good _).wh _ ((sec _).1 g)) x hx g).2.1
  refine ez.symm.trans ?_
  congr 1
  · refine hz.tsum_eq.symm.trans (.trans ?_ e2.symm)
    rw [← (mkE hs w).tsum_eq]
    refine tsum_congr fun p => ?_
    have e3 : ∀ x : EvenUnitaryIntegralPoints n v, UnitaryZetaIntegrand W (f fun j => y j + s) (mH (tA (mk w p.1 p.2)) * x.1) =
        (abA (tA (mk w p.1 p.2)) : ℂ) ^ (-1 * s) * UnitaryZetaIntegrand W (f y) (mH (tA (mk w p.1 p.2)) * x.1) := fun x => by
      have := (A2.line f hf y s).2 (tA (mk w p.1 p.2)) 0 x.1 x.2 1
      rw [UnramifiedZetaComputation₂.skewUnipotent_zero, mul_one, one_mul] at this
      rw [UnitaryZetaIntegrand, this, UnitaryZetaIntegrand, mul_left_comm]; rfl
    show _ = (δHi (mk w p.1 p.2) : ℂ) * ∫ x : EvenUnitaryIntegralPoints n v, UnitaryZetaIntegrand W _ (mH (tA (mk w p.1 p.2)) * x.1) ∂_
    simp only [e3]
    rw [integral_const_mul, eI]
    linear_combination -I (tA (mk w p.1 p.2)) * wt hs w p.1 p.2 s rfl
  · rw [UnitaryLift.iLd, Fintype.prod_sigma, prod_placesOver_of_split hs w]
    simp only [Pi.mul_apply, AutomorphicRepresentationsGL.evq, sub_sub, add_comm s]
end UnitaryWhittaker.SplitPlaceEntireness
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
theorem tEnt (hS : RankinSelbergTheory.Sha) (hF : UnitaryLift.UnitaryCuspFamilyBoundExists) : TEnt := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL σ 𝒲 z hT v hs 𝔉 _ y hy
  obtain ⟨θ, -, hθ⟩ := lift_exp hF exponentBoundOfFamilyBound_holds k n κ ψ m σ0 a st τ ℒ hn hU hψ hL σ 𝒲 z hT v
  obtain ⟨l1, l2⟩ := hL σ 𝒲 z hT
  have ok := tOK k ψ hU v
  refine SplitPlaceEntireness.entire_of_mem_entireIntegralFunctions ok hs (iwasawaPropertiesAll_holds k n v _ hn ok) (tMatG k n v _ hn ok 𝔉 _) (hT.2.2.1.1 v) hθ
    (fun Λ h du => ⟨(tFlat k n v _ hn ok 𝔉 ⊥).2 Λ h du, UnitaryLift.sec k n v _ hn ok 𝔉 ⊥ Λ ((tFlat k n v _ hn ok 𝔉 ⊥).2 Λ h) du⟩)
    (l1.split v hs) fun w A hA B hB => ?_
  obtain ⟨θ', -, -, b⟩ := hF k _ (τ σ) w.1 (by omega) l1.unit
  exact SplitPlaceEntireness.jp (x := WeilDeligneTheory.ptV k w.1) ⟨ok.cont w, ok.ne w⟩ (by omega) hn (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ _)
    (by have := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS (τ σ) w.1 (by omega); rwa [← hψ] at this) b (𝔉 w) (zc y w) (fun j => hy _) _
    (fun j => l2 w.1 _ j _) hA hB
end UnitaryWhittaker
