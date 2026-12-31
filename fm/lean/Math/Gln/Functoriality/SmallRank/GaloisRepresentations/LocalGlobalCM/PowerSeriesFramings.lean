import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.MinimalModels
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.PowerSeriesFramings
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def powerSeriesRingMap {R A : CompleteNoetherianLocalAlgebra E} (b : R.R →ₐ[OE E] A.R) (h : ℕ) : (psC R h).R →ₐ[OE E] (psC A h).R :=
  { MvPowerSeries.map (b : R.R →+* A.R) with
    commutes' := fun o => by
      ext n
      simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C] }

theorem powerSeriesRingMap_const {R A : CompleteNoetherianLocalAlgebra E} (b : R.R →ₐ[OE E] A.R) (h : ℕ) (x : R.R) :
    powerSeriesRingMap b h (constPowerSeriesAlgHom R h x) = constPowerSeriesAlgHom A h (b x) := by
  rw [jC_eq_C, jC_eq_C]
  exact MvPowerSeries.map_C _ _

theorem ker_powerSeriesRingMap_le {R A : CompleteNoetherianLocalAlgebra E} (b : R.R →ₐ[OE E] A.R) (h : ℕ) :
    RingHom.ker (powerSeriesRingMap b h) ≤ (RingHom.ker b).map (constPowerSeriesAlgHom R h) := by
  intro x hx
  have hc : ∀ n, MvPowerSeries.coeff n x ∈ RingHom.ker b := fun n => by
    have := congrArg (MvPowerSeries.coeff n) (RingHom.mem_ker.1 hx)
    simpa [powerSeriesRingMap] using this
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (RingHom.ker b))
  have hm : ∀ m, ∃ c : Fin n → R.R, ∑ i, c i * g i = MvPowerSeries.coeff m x := fun m =>
    Ideal.mem_span_range_iff_exists_fun.1 (by rw [show Ideal.span _ = _ from hg]; exact hc m)
  choose c hc' using hm
  let y : Fin n → MvPowerSeries (Fin h) R.R := fun i m => c m i
  have e : x = ∑ i, y i * constPowerSeriesAlgHom R h (g i) := by
    ext m
    rw [map_sum, ← hc']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [jC_eq_C, MvPowerSeries.coeff_mul_C]
    rfl
  rw [e]
  refine sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
  have : g i ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨i, rfl⟩
  rwa [show Ideal.span _ = _ from hg] at this

theorem smul_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : Aˣ) (x : GL (Fin 2) A) :
    Matrix.GeneralLinearGroup.map f (u • x) = Units.map (f : A →* B) u • Matrix.GeneralLinearGroup.map f x := by
  ext i j
  simp [Units.smul_def]

theorem unr_map {F : Fld} {P : Ideal Zb} {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) {χ : G → A.Rˣ} {t : A.R}
    (h : IsUnramifiedCharacterWithFrobenius F P A χ t) : IsUnramifiedCharacterWithFrobenius F P B (fun g => Units.map (f : A.R →+* B.R).toMonoidHom (χ g)) (f t) where
  hom := fun g hg g' hg' => by simp [h.hom g hg g' hg']
  ine := fun g hg => by simp [h.ine g hg]
  frob := fun φ hφ => by simp [← h.frob φ hφ]
  cont := fun n => by
    obtain ⟨N, hN, H⟩ := h.cont n
    refine ⟨N, hN, fun g hg hg' => ?_⟩
    have h1 := Ideal.mem_map_of_mem (f : A.R →+* B.R) (H g hg hg')
    have h2 : (maximalIdeal A.R ^ n).map (f : A.R →+* B.R) ≤ maximalIdeal B.R ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun _ => map_max f) n
    simpa using h2 h1

theorem cls_map {F : Fld} {P : Ideal Zb} {R A Rv : CompleteNoetherianLocalAlgebra E} {h : ℕ} (b : R.R →ₐ[OE E] A.R) {ρ : Rep 2 A.R}
    {r : Rep 2 R.R} {β : GL (Fin 2) A.R} (hb : ∀ g ∈ Gal F, push (b : R.R →+* A.R) r g = cj β ρ g)
    {ρv : Rep 2 Rv.R} {γ : GL (Fin 2) (psC R h).R} {t} {f : Rv.R →ₐ[OE E] (psC R h).R}
    (hc : ClassifiesUnramifiedTwist F P ρv (psC R h) (push (constPowerSeriesAlgHom R h : R.R →+* _) r) γ t f) :
    ClassifiesUnramifiedTwist F P ρv (psC A h) (push (constPowerSeriesAlgHom A h : A.R →+* _) ρ)
      (Matrix.GeneralLinearGroup.map (powerSeriesRingMap b h).toRingHom γ * Matrix.GeneralLinearGroup.map (constPowerSeriesAlgHom A h).toRingHom β)
      (powerSeriesRingMap b h t) ((powerSeriesRingMap b h).comp f) := by
  obtain ⟨χ, hχ, e⟩ := hc
  refine ⟨_, unr_map (powerSeriesRingMap b h) hχ, fun g hg => ?_⟩
  have h1 := congrArg (Matrix.GeneralLinearGroup.map (powerSeriesRingMap b h).toRingHom) (e g hg)
  have h2 : Matrix.GeneralLinearGroup.map (powerSeriesRingMap b h).toRingHom (push (constPowerSeriesAlgHom R h : R.R →+* _) r g) =
      Matrix.GeneralLinearGroup.map (constPowerSeriesAlgHom A h).toRingHom (push (b : R.R →+* A.R) r g) := by
    exact Units.ext (Matrix.ext fun i j => powerSeriesRingMap_const b h _)
  rw [smul_map] at h1
  simp only [cj, map_mul, map_inv, h2, hb g hg.2] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · ext i j; rfl
  · simp only [cj, push, mul_inv_rev, mul_assoc]
    rfl

theorem one_det {A : CompleteNoetherianLocalAlgebra E} {γ : GL (Fin 2) A.R} (h : One A γ) : γ.val.det - 1 ∈ maximalIdeal A.R := by
  have a := h 0 0
  have b := h 0 1
  have c := h 1 0
  have d := h 1 1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at a d
  simp at b c
  rw [Matrix.det_fin_two]
  have e : γ.val 0 0 * γ.val 1 1 - γ.val 0 1 * γ.val 1 0 - 1 =
      (γ.val 0 0 - 1) * γ.val 1 1 + (γ.val 1 1 - 1) - γ.val 0 1 * γ.val 1 0 := by ring
  rw [e]
  exact sub_mem (add_mem (Ideal.mul_mem_right _ _ a) d) (Ideal.mul_mem_right _ _ b)

theorem lift_mono {H H' : Subgroup G} (hH : H' ≤ H) {ρb : Rep 2 (kl l)} {A : Type} [CommRing A]
    [Algebra (OE E) A] {𝔞 : Ideal A} {ρ : Rep 2 A} (h : IsLift E H ρb 𝔞 ρ) : IsLift E H' ρb 𝔞 ρ :=
  ⟨h.hom.mono hH, fun N => (h.cont N).imp fun U hU => ⟨hU.1, fun g hg hg' => hU.2 g hg (hH hg')⟩,
    fun g hg => h.red g (hH hg)⟩

theorem ext_mv {q N : ℕ} {Z : Type} {B : Type} [CommRing B] [Algebra (OE E) B]
    {α β : MvPolynomial Z (DiamondGroupRing E q N) →ₐ[OE E] B} (hX : ∀ w, α (MvPolynomial.X w) = β (MvPolynomial.X w))
    (hg : ∀ i, α (MvPolynomial.C (gn E q N i)) = β (MvPolynomial.C (gn E q N i))) : α = β := by
  have e : α.comp (IsScalarTower.toAlgHom (OE E) (DiamondGroupRing E q N) _) = β.comp (IsScalarTower.toAlgHom (OE E) (DiamondGroupRing E q N) _) :=
    gr_ext hg
  refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun s => AlgHom.congr_fun e s) hX)

theorem trace_conj_generalLinear_two₂ {A : Type} [CommRing A] (β x : GL (Fin 2) A) : (β * x * β⁻¹).val.trace = x.val.trace := by
  rw [Units.val_mul, Matrix.trace_mul_comm, Units.val_mul, ← mul_assoc]
  simp

theorem b_tr {A B : CompleteNoetherianLocalAlgebra E} {b : A.R →ₐ[OE E] B.R} {r : Rep 2 A.R} {ρ : Rep 2 B.R} {β : GL (Fin 2) B.R} {g : G}
    (h : push (b : A.R →+* B.R) r g = cj β ρ g) : b (r g).val.trace = (ρ g).val.trace := by
  have e := congrArg (fun x : GL (Fin 2) B.R => x.val.trace) h
  simp only [cj, trace_conj_generalLinear_two₂] at e
  rw [← e]
  simp [push, Matrix.trace_fin_two]

theorem single_pow {q N : ℕ} {i : Fin q} {n : ZMod (l ^ N)} :
    (AddMonoidAlgebra.single (Pi.single i n) 1 : DiamondGroupRing E q N) ^ l ^ N = 1 := by
  rw [AddMonoidAlgebra.single_pow, one_pow]
  have : l ^ N • (Pi.single i n : Fin q → ZMod (l ^ N)) = 0 := by
    ext j
    simp
  rw [this]
  rfl

end DerivedPatching.PowerSeriesFramings
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.PowerSeriesFramings
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)}
  {D : Finset (TameTaylorWilesSystems.Pl F)} {T : Finset (Ideal Zb)} {R : Rep 2 (Ol l)} {τ : Ideal Zb → G} {ζ : (OE E)ˣ}
  {cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {a₀ : HeckePolynomialComparisonPlaces l F B U → OE E} {q N : ℕ}
  {Q : TaylorWilesData F E q}

theorem isTaylorWilesLift_of_isLiftOfLevelType (hDi : G.DiamondCharactersExist) (hS : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) (hQ : Q.In T (red R) N)
    {c' : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E} {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 A.R} {dm : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → A.R}
    (hT : IsLiftOfLevelType F U (red R) Q c' A ρ dm) (hd : ∀ i y, dm i y ^ l ^ N = 1) : IsTaylorWilesLift F T (red R) Q.P N A ρ := by
  have key : ∀ i φ, IsFrob F (Q.P i) φ → _ := fun i φ hφ =>
    hDi l E F (Q.P i) φ (red R) (Q.α i) (Q.β i) A ρ inferInstance hS.residualCondition.fd (hQ.1.ov i).1
      (hS.residualCondition.ell _ (hQ.1.ov i).1 (hQ.2 i).1) hφ (hQ.1.reg i) (hS.residualCondition.unr _ (hQ.1.ov i).1 (hQ.2 i).1)
      (lift_mono inf_le_right hT.lift)
  refine ⟨hT.lift, hT.det, fun P hP hO hs => ?_, fun i g hg h hh => ?_, fun i g hg => ?_⟩
  · obtain ⟨h1, h2⟩ := (hS.cov P hP).1 hO
    exact hT.unr P hP h1 h2 hs
  · have := (hQ.1.ov i).1
    obtain ⟨φ, hφ⟩ := exists_frob F (Q.P i)
    exact (key i φ hφ).1.2 ⟨_, _, hT.tw i φ hφ⟩ g hg h hh
  · have := (hQ.1.ov i).1
    obtain ⟨φ, hφ⟩ := exists_frob F (Q.P i)
    exact (((key i φ hφ).2 _ _ (hT.tw i φ hφ)).1 g hg (l ^ N)).2 ⟨hd _ _, hd _ _⟩

theorem comp_eq (hDi : G.DiamondCharactersExist) (hS : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) (hQ : Q.In T (red R) N)
    {c : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → DiamondGroupRing E q N} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {Ri : CompleteNoetherianLocalAlgebra E}
    {f : ∀ P, (Rv P).R →ₐ[OE E] (Ri).R} {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R}
    (L : LG F (red R) (HeckePolynomialComparisonPlaces l F B U) Q N c ρv Ri f R₀ r₀) (hg : Dgn Q N c) {c' : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E}
    {A : CompleteNoetherianLocalAlgebra E} {ev : MvPolynomial (Q.off (HeckePolynomialComparisonPlaces l F B U)) (DiamondGroupRing E q N) →ₐ[OE E] A.R} {ρ : Rep 2 A.R}
    (hT : IsLiftOfLevelType F U (red R) Q c' A ρ fun i y => ev (MvPolynomial.C (c (Q.w i) y)))
    (hX : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (MvPolynomial.X w) = (ρ φ⁻¹).val.trace)
    {b : L.RN.R →ₐ[OE E] A.R} {β : GL (Fin 2) A.R} (hβ : One A β)
    (hb : ∀ g ∈ Gal F, push (b : L.RN.R →+* A.R) L.r g = cj β ρ g) : b.comp L.κ = ev := by
  refine ext_mv (fun w => ?_) fun i => ?_
  · obtain ⟨P, hP⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := hP.1
    obtain ⟨φ, hφ⟩ := exists_frob F P
    rw [AlgHom.comp_apply, L.κX w P φ hP hφ, hX w P φ hP hφ, b_tr (hb φ⁻¹ (inv_mem hφ.1))]
  · obtain ⟨t, hτ, hc⟩ := (hg i).2
    have := (hQ.1.ov i).1
    obtain ⟨φ, hφ⟩ := exists_frob F (Q.P i)
    obtain ⟨d₁, d₂, hW, hκ⟩ := L.dia i φ hφ
    have k := hDi l E F (Q.P i) φ (red R) (Q.α i) (Q.β i) L.RN L.r inferInstance hS.residualCondition.fd (hQ.1.ov i).1
      (hS.residualCondition.ell _ (hQ.1.ov i).1 (hQ.2 i).1) hφ (hQ.1.reg i) (hS.residualCondition.unr _ (hQ.1.ov i).1 (hQ.2 i).1)
      (lift_mono inf_le_right L.un.1.lift)
    have n := (k.2 d₁ d₂ hW).2.2.2 A b β ρ _ _ hβ (fun g hg => hb g hg.2) (hT.tw i φ hφ) t hτ.1
    rw [← hc, AlgHom.comp_apply, hκ t hτ.1]
    exact n.1

theorem lca (hC : G.DiscreteLogarithmsExist) (hS : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) (k : Bool) {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 A.R}
    {dm : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → A.R} (hT : IsLiftOfLevelType F U (red R) Q (if k then 1 else cU) A ρ dm) {P : Ideal Zb}
    (hP : P ∈ T) : LcA F (red R) P (τ P) (if k then 1 else ζ) A ρ := by
  have hm := hS.residualCondition.reps.1 P hP
  by_cases hl : (l : Zb) ∈ P
  · rw [LcA, if_pos hl]
    exact hT.fl P hm hl
  · rw [LcA, if_neg hl]
    have hU : P ∈ U := by
      by_contra h
      exact TameTaylorWilesSystems.S1.not_out hP ((hS.cov P hm).2 ⟨h, hl⟩)
    obtain ⟨w, hw⟩ : ∃ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hm⟩
    have ht := (hS.tame.1 w ((hS.und w).2 ⟨P, hU, hw⟩))
    have hτ := hS.gen P hP hl
    have v1 := (hC l F w P 2 hw hl (hS.lv.q P hU)).2.2.1 _ hτ.1
    have e := hT.ih P hU w hw (τ P) hτ.1
    cases k
    · have h1 := hS.val P hP hl w hw
      have h2 : ((ζ⁻¹ : (OE E)ˣ) : OE E) = cU w (TameTaylorWilesSystems.rc w P (τ P))⁻¹ := by
        refine Units.inv_eq_of_mul_eq_one_right ?_
        have x0 : TameTaylorWilesSystems.rc w P (τ P) ≠ 0 := fun h => by simp [h] at v1
        have v2 : Valued.v (TameTaylorWilesSystems.rc w P (τ P))⁻¹ = 1 := by rw [map_inv₀, v1, inv_one]
        rw [← h1, ← ht.2.1 _ _ v1 v2, mul_inv_cancel₀ x0, ht.1]
      simpa [h1, h2] using e
    · simpa using e

theorem lg2 (hDi : G.DiamondCharactersExist) (hC : G.DiscreteLogarithmsExist) : A.TypedLiftGivesQuotient := by
  intro l _ E F _ B U D T R τ ζ cU ϖ a₀ q N Q c Rv ρv Ri f R₀ r₀ J L k A ev ρ hS hQ hDg hc hLo hCut hT hX
  have g := isTaylorWilesLift_of_isLiftOfLevelType hDi hS hQ hT fun i y => by
    obtain ⟨n, e⟩ := hc i y
    rw [e, ← map_pow, ← map_pow, single_pow, map_one, map_one]
  obtain ⟨b, ⟨β, hβ, hb⟩, -⟩ := L.un.2 A ρ g
  refine ⟨b, comp_eq hDi hS hQ L hDg hT hX hβ hb, ?_⟩
  obtain ⟨ε, hF⟩ := L.framed₂
  rw [loI, Ideal.map_le_iff_le_comap]
  refine iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun x hx => ?_
  obtain ⟨γ, hγ, hcl⟩ := hF P
  have hone : One (psC L.RN (4 * T.card)) γ := fun i j => by
    rw [hγ, add_sub_cancel_left]
    exact X_max _
  have := hCut P k A (psC A _) ρ (constPowerSeriesAlgHom A _) _ _ _ (lift_mono inf_le_right hT.lift) (lca hC hS k hT P.2)
    (CongruentToOne.mul (CongruentToOne.map hone (powerSeriesRingMap b _)) (CongruentToOne.map hβ (constPowerSeriesAlgHom A _))) (by
      have := map_max (powerSeriesRingMap b (4 * T.card)) (one_det hone)
      simpa using this) (cls_map b hb hcl) hx
  exact Ideal.mem_comap.2 (ker_powerSeriesRingMap_le b _ this)

end DerivedPatching.PowerSeriesFramings
end
end
section

open scoped Classical
open ArithmeticGroupCohomology MvPolynomial

noncomputable section
namespace DerivedPatching.PrimaryPartComplex
variable {F : Type} [Field F] [NumberField F] {S S' : Type} [CommRing S] [CommRing S']
  {D : Finset (AdelicSymplecticBasics.Pl F)} {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S} {c' : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S'}
  {I I' : Set (AdelicSymplecticBasics.Pl F)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
  {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S' N']

theorem psi_R (q : N →+ N') {w : AdelicSymplecticBasics.Pl F} {e : TameTaylorWilesSystems.Fv w → S} {e' : TameTaylorWilesSystems.Fv w → S'}
    (hc : ∀ y, Valued.v y = 1 → ∀ x, q (e y • x) = e' y • q x) {g : TameTaylorWilesSystems.Gv w 2} (hg : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) (x : N) :
    q (psi w e g • x) = psi w e' g • q x := by
  rw [show TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 = _ from TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _] at hg
  have h0 := TameTaylorWilesSystems.ParahoricHeckeTheory.valued_blockDet_eq_one hg 0
  have h1 := TameTaylorWilesSystems.ParahoricHeckeTheory.valued_blockDet_eq_one hg 1
  have h2 : Valued.v (TameTaylorWilesSystems.blockDet w (fun i : Fin 2 => i.val) 1 g)⁻¹ = 1 := by rw [map_inv₀, h1, inv_one]
  simp only [psi, TameTaylorWilesSystems.chB, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, mul_smul]
  rw [hc _ h0, hc _ h2]

theorem prod_R {A : Type} (q : N →+ N') (s : Finset A) (u : A → S) (u' : A → S')
    (h : ∀ i ∈ s, ∀ x, q (u i • x) = u' i • q x) (x : N) : q ((∏ i ∈ s, u i) • x) = (∏ i ∈ s, u' i) • q x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_smul, mul_smul, h i (Finset.mem_insert_self _ _),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem chi_R (Y : PGL2IwahoriSystem S D c I ϖ) (Y' : PGL2IwahoriSystem S' D c' I' ϖ) (q : N →+ N')
    (hc : ∀ w ∈ D, ∀ y, Valued.v y = 1 → ∀ x, q (c w y • x) = c' w y • q x)
    (k : Y.L.K) (k' : Y'.L.K) (e : k.1 = k'.1) (x : N) : q ((Y.L.χ k).val • x) = (Y'.L.χ k').val • q x := by
  obtain ⟨k, hk⟩ := k
  obtain ⟨k', hk'⟩ := k'
  obtain rfl : k = k' := e
  have h1 := hk
  rw [Y.hK] at h1
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 h1
  have e1 := Y.hχ g hg hk
  have e2 := Y'.hχ g hg hk'
  rw [e1, e2]
  refine prod_R q _ _ _ (fun w hw x => psi_R q (hc w hw) ?_ x) x
  have := Subgroup.mem_iInf.1 hg w
  rwa [Subgroup.mem_comap, IwahoriLevelOn, if_pos hw] at this

theorem translation_hecke_element_map_coefficients (q : N →+ N') {w : AdelicSymplecticBasics.Pl F} {J : Subgroup (TameTaylorWilesSystems.Gv w 2)} (ψ : TameTaylorWilesSystems.Gv w 2 → S) (ψ' : TameTaylorWilesSystems.Gv w 2 → S')
    (δ : TameTaylorWilesSystems.Gv w 2) [Finite (J ⧸ TameTaylorWilesSystems.cap J J δ)]
    (hψ : ∀ (y : J) x, q (ψ (y⁻¹ : J).val • x) = ψ' (y⁻¹ : J).val • q x) (f : PGa F → N) (g : PGa F) :
    q (transl N (hkE w J ψ δ) f g) = transl N' (hkE w J ψ' δ) (fun y => q (f y)) g := by
  let := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  simp only [hkE, finsum_eq_sum_of_fintype, map_sum, LinearMap.sum_apply, Finset.sum_apply, transl_single, hψ]

theorem fin_J (D : Finset (AdelicSymplecticBasics.Pl F)) (w : AdelicSymplecticBasics.Pl F) (δ : TameTaylorWilesSystems.Gv w 2) :
    Finite (IwahoriLevelOn D w ⧸ TameTaylorWilesSystems.cap (IwahoriLevelOn D w) (IwahoriLevelOn D w) δ) := by
  have h : IwahoriLevelOn D w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 ∨ IwahoriLevelOn D w = TameTaylorWilesSystems.Kx w 2 := by unfold IwahoriLevelOn; split_ifs <;> simp
  rcases h with h | h <;> rw [h] <;> exact TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ δ

def qF (Y : PGL2IwahoriSystem S D c I ϖ) (Y' : PGL2IwahoriSystem S' D c' I' ϖ) (q : N →+ N')
    (hc : ∀ w ∈ D, ∀ y, Valued.v y = 1 → ∀ x, q (c w y • x) = c' w y • q x) : Fn Y.a N →+ Fn Y'.a N' where
  toFun f := ⟨fun g => q (f.val g), fun k g => by
    have hk : k.1 ∈ Y.L.K := by rw [Y.hK, ← Y'.hK]; exact k.2
    show q (f.val _) = _
    rw [show f.val (g * k.1) = (Y.L.χ ⟨k.1, hk⟩).val • f.val g from f.2 ⟨k.1, hk⟩ g, chi_R Y Y' q hc _ k rfl]⟩
  map_zero' := Fn.ext fun _ => map_zero q
  map_add' f f' := Fn.ext fun _ => map_add q _ _

theorem qF_X_smul (Y : PGL2IwahoriSystem S D c I ϖ) (Y' : PGL2IwahoriSystem S' D c' I' ϖ) (q : N →+ N')
    (hc : ∀ w ∈ D, ∀ y, Valued.v y = 1 → ∀ x, q (c w y • x) = c' w y • q x) (w : I) (w' : I') (hw : w'.1 = w.1)
    (f : Fn Y.a N) : qF Y Y' q hc ((X w : MvPolynomial I S) • f) = (X w' : MvPolynomial I' S') • qF Y Y' q hc f := by
  obtain ⟨w, h0⟩ := w
  obtain ⟨w', h1⟩ := w'
  obtain rfl : w' = w := hw
  refine Fn.ext fun g => ?_
  show q (transl N (Y.a.op (X ⟨w', h0⟩)) f.val g) = transl N' (Y'.a.op (X ⟨w', h1⟩)) (qF Y Y' q hc f).val g
  rw [Level.Act.congr N (Y.hop ⟨w', h0⟩) (f := f.val) f.2,
    Level.Act.congr N' (Y'.hop ⟨w', h1⟩) (f := (qF Y Y' q hc f).val) (qF Y Y' q hc f).2]
  have := fin_J D w' (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w') (TameTaylorWilesSystems.firstS 2 1))
  refine translation_hecke_element_map_coefficients q _ _ _ (fun y x => ?_) f.val g
  by_cases hD : w' ∈ D
  · simp only [if_pos hD]
    refine psi_R q (hc w' hD) ?_ x
    exact (show IwahoriLevelOn D w' = TameTaylorWilesSystems.IwahoriSubgroup₃ w' 2 from if_pos hD).le (y⁻¹ : IwahoriLevelOn D w').2
  · simp [if_neg hD]

theorem compatible_of_pgl2_systems (Y : PGL2IwahoriSystem S D c I ϖ) (Y' : PGL2IwahoriSystem S' D c' I' ϖ) (φ : S →+* S')
    (θ : MvPolynomial I S →+* MvPolynomial I' S') (ι₀ : I → I') (hι : ∀ w, (ι₀ w).1 = w.1)
    (hC : ∀ s, θ (C s) = C (φ s)) (hX : ∀ w, θ (X w) = X (ι₀ w)) (q : N →+ N')
    (hq : ∀ s x, q (s • x) = φ s • q x)
    (hc : ∀ w ∈ D, ∀ y, Valued.v y = 1 → ∀ x, q (c w y • x) = c' w y • q x) : Cmp Y.a Y'.a θ q := by
  have key : ∀ t (f : Fn Y.a N), qF Y Y' q hc (t • f) = θ t • qF Y Y' q hc f := by
    intro t
    induction t using MvPolynomial.induction_on with
    | C s =>
      intro f
      rw [hC]
      have e1 : (C s : MvPolynomial I S) • f = s • f := algebraMap_smul (MvPolynomial I S) s f
      have e2 : ∀ f' : Fn Y'.a N', (C (φ s) : MvPolynomial I' S') • f' = φ s • f' := fun f' =>
        algebraMap_smul (MvPolynomial I' S') (φ s) f'
      rw [e1, e2]
      exact Fn.ext fun g => hq s _
    | add p r hp hr => intro f; rw [add_smul, map_add, hp, hr, map_add, add_smul]
    | mul_X p w hp =>
      intro f
      rw [mul_smul, hp, map_mul, hX, mul_smul, qF_X_smul Y Y' q hc w (ι₀ w) (hι w)]
  exact ⟨Y.hK.trans Y'.hK.symm, chi_R Y Y' q hc, fun t f hf g => congrArg (fun h => Fn.val h g) (key t ⟨f, hf⟩)⟩
end DerivedPatching.PrimaryPartComplex
end
end
section

open ArithmeticGroupCohomology MvPolynomial

noncomputable section
namespace DerivedPatching.PrimaryPartComplex
variable {T : Type} [CommRing T]

theorem Prm_e {𝔪 : Ideal T} {A B : Type} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
    (e : A ≃ₗ[T] B) (x : A) : e x ∈ PrimaryPart 𝔪 B ↔ x ∈ PrimaryPart 𝔪 A := by
  simp only [mem_Prm, ← map_smul, EmbeddingLike.map_eq_zero_iff]

theorem mk_smul_zero (K : Cx T) (𝔟 : Ideal T) (j : ℕ) (z : K.Z 𝔟 j) (t : T) :
    t • (Submodule.Quotient.mk z : K.H 𝔟 j) = 0 ↔ t • z.1 ∈ K.B j ⊔ 𝔟 • ⊤ := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; rfl

theorem hEq {S 𝒢 Γ : Type} [CommRing S] [Group 𝒢] [Group Γ] [Algebra S T] {L : Level S 𝒢} (a : L.Act T)
    (N : Type) [AddCommGroup N] [Module S N] (ι : Γ →* 𝒢) (j : ℕ) :
    Nonempty (coh a N ι j ≃ₗ[T] (complexOfCochainComplex (cochains a N ι)).H ⊥ j) := homEquiv _ j
end DerivedPatching.PrimaryPartComplex

open DerivedPatching.PrimaryPartComplex

theorem DerivedPatching.B.primary_part_localization : DerivedPatching.B.PrimaryPartLocalisation := by
  intro T _ K 𝔪 𝔟 _ j M _ _ hM ⟨e⟩
  have : Finite (K.H 𝔟 j) := Finite.of_equiv M e.symm.toEquiv
  have hb := Prm_bij (𝔪 := 𝔪) (M := K.H 𝔟 j)
  refine ⟨Finite.of_surjective _ hb.2, (Nat.card_eq_of_bijective _ hb).symm.trans
    (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => (Prm_e e x).symm)), ?_⟩
  ext f
  constructor
  · intro hf x hx
    have hx' : e.symm x ∈ PrimaryPart 𝔪 (K.H 𝔟 j) := (Prm_e e.symm x).2 hx
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e.symm x)
    obtain ⟨s, hs, hv⟩ := hf z.1 z.2
    have h0 : (s * f) • e.symm x = 0 := by rw [← hz]; exact (mk_smul_zero K 𝔟 j z _).2 hv
    obtain ⟨r, hr⟩ := Prm_inv (Submodule.smul_mem _ f hx') hs
    have h1 : f • e.symm x = 0 := by rw [← hr, mul_smul, smul_smul s f, h0, smul_zero]
    simpa using congrArg e h1
  · intro hf v hv
    obtain ⟨s, hs, hP⟩ := Prm_ex (𝔪 := 𝔪) (M := K.H 𝔟 j)
    refine ⟨s, hs, (mk_smul_zero K 𝔟 j ⟨v, hv⟩ _).1 ?_⟩
    have h1 := hf _ ((Prm_e e _).2 (hP (Submodule.Quotient.mk ⟨v, hv⟩)))
    rw [← map_smul, EmbeddingLike.map_eq_zero_iff, smul_smul, mul_comm] at h1
    exact h1

theorem DerivedPatching.B.cohomology_base_change : DerivedPatching.B.BCh := by
  intro F _ _ S S' _ _ φ D c c' I I' h ϖ Y Y' N N' _ _ _ _ u j _ _ hc hu
  let θ : MvPolynomial I S →+* MvPolynomial I' S' := (rename (Set.inclusion h)).toRingHom.comp (map φ)
  have H : Cmp Y.a Y'.a θ u.toAddMonoidHom := compatible_of_pgl2_systems Y Y' φ θ (Set.inclusion h) (fun _ => rfl)
    (fun s => by simp [θ]) (fun w => by simp [θ]) _ hu (fun w hw y hy x => by
      show u _ = _ • u _
      rw [hu, hc w hw y hy])
  obtain ⟨e, he⟩ := hLem (θ := θ) (𝔟 := ⊥) (p := H.pX (ArithmeticGroupCohomology.rationalToAdelicPGL F)) (H.pX_map_smul _) (H.compatible_cochain_map_d _)
    (H.pX_surjective _ u.surjective) (fun j v => by
      rw [Submodule.bot_smul, Submodule.mem_bot]
      refine ⟨fun hv => funext fun c =>
        Fn.ext (a := Y.a) (N := N) (f := v c) (f' := 0) fun g => u.injective ?_, fun hv => by rw [hv, map_zero]⟩
      exact (congrArg (fun f : Fn Y'.a N' => f.val g) (congrFun hv c)).trans (map_zero u).symm) j
  obtain ⟨e1⟩ := hEq Y.a N (ArithmeticGroupCohomology.rationalToAdelicPGL F) j
  obtain ⟨e2⟩ := hEq Y'.a N' (ArithmeticGroupCohomology.rationalToAdelicPGL F) j
  exact ⟨e1.toAddEquiv.trans (e.trans e2.symm.toAddEquiv), fun f x => by
    show e2.symm (e (e1 (f • x))) = _ • e2.symm (e (e1 x))
    rw [map_smul, he, map_smul]; rfl⟩

theorem DerivedPatching.B.complexProFree_holds : DerivedPatching.B.ComplexProFree := by
  intro F _ _ S _ _ D c I ϖ Y
  have hq : ∀ (𝔟 : Ideal S) (s x : S), (Ideal.Quotient.mk 𝔟 : S →+* S ⧸ 𝔟).toAddMonoidHom (s • x) =
      s • (Ideal.Quotient.mk 𝔟 : S →+* S ⧸ 𝔟).toAddMonoidHom x := fun _ _ _ => rfl
  refine ⟨fun j => ⟨_, evX (ArithmeticGroupCohomology.rationalToAdelicPGL F) Y.a S j, cochain_eval_smul (ArithmeticGroupCohomology.rationalToAdelicPGL F) j⟩, fun 𝔟 j => ?_, ?_⟩
  · have H : Cmp Y.a Y.a (RingHom.id _) (Ideal.Quotient.mk 𝔟 : S →+* S ⧸ 𝔟).toAddMonoidHom :=
      compatible_of_pgl2_systems Y Y (RingHom.id S) (RingHom.id _) id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (hq 𝔟)
        (fun w _ y _ x => hq 𝔟 _ x)
    obtain ⟨e, he⟩ := hLem (θ := RingHom.id _) (𝔟 := 𝔟.map (C : S →+* MvPolynomial I S))
      (p := H.pX (ArithmeticGroupCohomology.rationalToAdelicPGL F)) (H.pX_map_smul _) (H.compatible_cochain_map_d _) (H.pX_surjective _ Ideal.Quotient.mk_surjective)
      (H.ker_pX_reduction_modulo_ideal _ (IsNoetherian.noetherian 𝔟)) j
    obtain ⟨e2⟩ := hEq Y.a (S ⧸ 𝔟) (ArithmeticGroupCohomology.rationalToAdelicPGL F) j
    exact ⟨(e.toLinearEquiv he).trans e2.symm⟩
  · intro c' Y' 𝔟 _ _ hc
    have hb : 𝔟.FG := IsNoetherian.noetherian 𝔟
    have H : Cmp Y.a Y'.a (RingHom.id _) (Ideal.Quotient.mk 𝔟 : S →+* S ⧸ 𝔟).toAddMonoidHom :=
      compatible_of_pgl2_systems Y Y' (RingHom.id S) (RingHom.id _) id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (hq 𝔟)
        (fun w hw y hy x => by
          show Ideal.Quotient.mk 𝔟 (c w y * x) = Ideal.Quotient.mk 𝔟 (c' w y * x)
          exact Ideal.Quotient.eq.2 (by rw [← sub_mul]; exact 𝔟.mul_mem_right _ (hc w hw y hy)))
    have H' : Cmp Y'.a Y'.a (RingHom.id _) (Ideal.Quotient.mk 𝔟 : S →+* S ⧸ 𝔟).toAddMonoidHom :=
      compatible_of_pgl2_systems Y' Y' (RingHom.id S) (RingHom.id _) id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (hq 𝔟)
        (fun w _ y _ x => hq 𝔟 _ x)
    exact eqvOf (E := complexOfCochainComplex (cochains Y'.a (S ⧸ 𝔟) (ArithmeticGroupCohomology.rationalToAdelicPGL F)))
      (fun j => { toFun := H.pX _ j, map_add' := map_add _, map_smul' := H.pX_map_smul _ j })
      (fun j => { toFun := H'.pX _ j, map_add' := map_add _, map_smul' := H'.pX_map_smul _ j })
      (H.pX_surjective _ Ideal.Quotient.mk_surjective) (H'.pX_surjective _ Ideal.Quotient.mk_surjective)
      (H.ker_pX_reduction_modulo_ideal _ hb) (H'.ker_pX_reduction_modulo_ideal _ hb) (H.compatible_cochain_map_d _) (H'.compatible_cochain_map_d _)

end
end
section

open ArithmeticGroupCohomology DerivedPatching.PrimaryPartComplex MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.UniversalCoefficients
variable {R K I 𝒢 Γ : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K] [Group 𝒢] [Group Γ]
  {ι : Γ →* 𝒢} {K0 : Subgroup 𝒢}

abbrev LT (S : Type) [CommRing S] (K0 : Subgroup 𝒢) : Level S 𝒢 := ⟨K0, 1⟩

theorem hEq' {S T : Type} [CommRing S] [CommRing T] [Algebra S T] {L : Level S 𝒢} (a : L.Act T)
    (N : Type) [AddCommGroup N] [Module S N] (ι : Γ →* 𝒢) (j : ℕ) :
    Nonempty (coh a N ι j ≃ₗ[T] (complexOfCochainComplex (cochains a N ι)).H ⊥ j) := homEquiv _ j

theorem coreJ {a : (LT R K0).Act (MvPolynomial I R)} {a' : (LT K K0).Act (MvPolynomial I K)}
    (hφ : Function.Injective (algebraMap R K))
    (H : Cmp a a' (map (algebraMap R K)) (algebraMap R K).toAddMonoidHom) (j : ℕ) {C1 C0 : Type} [AddCommGroup C1]
    [Module R C1] [AddCommGroup C0] [Module R C0] (d1 : (Ch R ι K0).X j →ₗ[R] C1) (d0 : C1 →ₗ[R] C0)
    (h21 : ∀ x, d1 (dC R ι K0 j x) = 0) (h10 : ∀ x, d0 (d1 x) = 0) [Module.Projective R C1] [Module.Projective R C0]
    [Module.Finite R (LinearMap.ker d1 ⧸ (LinearMap.range (dC R ι K0 j)).submoduleOf (LinearMap.ker d1))]
    [Module.Finite R (LinearMap.ker d0 ⧸ (LinearMap.range d1).submoduleOf (LinearMap.ker d0))]
    (hk : ∀ f : HomCocycles (dC R ι K0 j) R R, piH (L := LT R K0) rfl a j f = 0 ↔ ∃ g : C1 →ₗ[R] R, ∀ x, f.1 x = g (d1 x))
    (hk' : ∀ f : HomCocycles (dC R ι K0 j) K K, piH (L := LT K K0) rfl a' j f = 0 ↔ ∃ g : C1 →ₗ[R] K, ∀ x, f.1 x = g (d1 x)) :
    Module.Finite R (RestrictScalars R (MvPolynomial I R) (coh a R ι j)) ∧ ∀ u : I → K,
      (∃ x : coh a' K ι j, x ≠ 0 ∧ ∀ w : I, (X w : MvPolynomial I K) • x = (C (u w) : MvPolynomial I K) • x) ↔
      ∀ f : MvPolynomial I R, (∀ x : coh a R ι j, f • x = 0) → eval₂ (algebraMap R K) u f = 0 := by
  let Cc := complexOfCochainComplex (cochains a R ι)
  let Cc' := complexOfCochainComplex (cochains a' K ι)
  have hk0 : ∀ j v, v ∈ ((⊥ : Ideal (MvPolynomial I R)) • ⊤ : Submodule _ (Cc.X j)) → H.pX ι j v = 0 := fun j v hv => by
    rw [Submodule.bot_smul] at hv
    rw [(Submodule.mem_bot _).1 hv, map_zero]
  let pz := pZ (C := Cc) (C' := Cc') (𝔟 := ⊥) (map (algebraMap R K)) (H.pX ι) (H.pX_map_smul ι) (H.compatible_cochain_map_d ι) hk0 j
  have hW : (Cc.B j ⊔ (⊥ : Ideal (MvPolynomial I R)) • ⊤).submoduleOf (Cc.Z ⊥ j) ≤ LinearMap.ker pz := by
    rintro ⟨z, hz⟩ hw
    obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.1 (show z ∈ Cc.B j ⊔ (⊥ : Ideal (MvPolynomial I R)) • ⊤ from hw)
    refine LinearMap.mem_ker.2 ((mk_eq_zero_bot Cc' j _).2 ?_)
    show H.pX ι j (b + t) ∈ _
    rw [map_add, hk0 _ _ ht, add_zero]
    exact p_B (H.compatible_cochain_map_d ι) hb
  let pH := Submodule.liftQ _ pz hW
  letI mR : Module R (Cc.H ⊥ j) := Module.compHom _ (algebraMap R (MvPolynomial I R))
  letI mK : Module K (Cc'.H ⊥ j) := Module.compHom _ (C : K →+* MvPolynomial I K)
  let π : HomCocycles (dC R ι K0 j) R R →ₗ[R] Cc.H ⊥ j :=
    { toFun := piH (L := LT R K0) rfl a j, map_add' := map_add _, map_smul' := fun s f => homCocycleClass_smul rfl a j s f }
  let π' : HomCocycles (dC R ι K0 j) K K →ₗ[K] Cc'.H ⊥ j :=
    { toFun := piH (L := LT K K0) rfl a' j, map_add' := map_add _, map_smul' := fun s f => homCocycleClass_smul rfl a' j s f }
  have hp : ∀ f f', (∀ x, f'.1 x = algebraMap R K (f.1 x)) → pH (π f) = π' f' := fun f f' hf => by
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    refine Subtype.ext ((cochainChainPairing₂ ι R a' K j).injective ?_)
    show cochainChainPairing₂ ι R a' K j (H.pX ι j _) = cochainChainPairing₂ ι R a' K j ((cochainChainPairing₂ ι R a' K j).symm f'.1)
    rw [AddEquiv.apply_symm_apply]
    refine ext2 fun c x => ?_
    rw [cochainChainPairing_single, hf]
    show algebraMap R K (Fn.val (a := a) (N := R) ((cochainChainPairing₂ ι R a R j).symm f.1 c) (Quotient.out x)) = _
    refine congrArg _ ?_
    conv_rhs => rw [show f.1 = cochainChainPairing₂ ι R a R j ((cochainChainPairing₂ ι R a R j).symm f.1) from
      ((cochainChainPairing₂ ι R a R j).apply_symm_apply _).symm]
    exact (cochainChainPairing_single a j _ c x).symm
  obtain ⟨r, E, a0, ha0, hfin, hA, hB, hker⟩ := main hφ (dC R ι K0 j) d1 d0 h21 h10 π (homCocycleClass_surjective rfl a j) hk π'
    (homCocycleClass_surjective rfl a' j) hk' pH.toAddMonoidHom hp
  obtain ⟨e1⟩ := hEq' a R ι j
  obtain ⟨e2⟩ := hEq' a' K ι j
  refine ⟨?_, fun u => ?_⟩
  · let e : RestrictScalars R (MvPolynomial I R) (coh a R ι j) ≃ₗ[R] Cc.H ⊥ j :=
      { e1.toAddEquiv with map_smul' := fun r x => e1.map_smul (algebraMap R _ r) x }
    exact Module.Finite.equiv e.symm
  · have key := eigensystem_iff_hecke_algebra_point pH.toAddMonoidHom (fun t x => map_smulₛₗ pH t x) E.toAddEquiv (fun k w => E.map_smul k w) hB hφ hA
      ha0 hker u
    refine Iff.trans ?_ (key.trans (forall_congr' fun f => imp_congr_left ?_))
    · refine ⟨fun ⟨x, h0, hx⟩ => ⟨e2 x, by simpa using h0, fun w => ?_⟩,
        fun ⟨x, h0, hx⟩ => ⟨e2.symm x, by simpa using h0, fun w => ?_⟩⟩
      · rw [← map_smul, hx, map_smul]
      · rw [← map_smul, hx, map_smul]
    · exact ⟨fun h x => e1.injective (by rw [map_smul, h, map_zero]),
        fun h x => e1.symm.injective (by rw [map_smul, h, map_zero])⟩
end DerivedPatching.UniversalCoefficients
end
end
section

open ArithmeticGroupCohomology DerivedPatching.PrimaryPartComplex DerivedPatching.UniversalCoefficients CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.CohomologyCoefficientDuality

theorem homEqv {R : Type} [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) {C : Type}
    [AddCommGroup C] [Module R C] (d : K.X j →ₗ[R] C) (hd : ∀ x, d x = 0 ↔ (K.d j (j - 1)).hom x = 0) :
    Nonempty (K.homology j ≃ₗ[R]
      (LinearMap.ker d ⧸ (LinearMap.range (K.d (j + 1) j).hom).submoduleOf (LinearMap.ker d))) := by
  have hi : (ComplexShape.down ℕ).prev j = j + 1 := (ComplexShape.down ℕ).prev_eq' (by simp)
  have hk : (ComplexShape.down ℕ).next j = j - 1 := by
    cases j with
    | zero => exact ChainComplex.next_nat_zero
    | succ j => exact (ComplexShape.down ℕ).next_eq' (by simp)
  let e0 := ((K.homologyIsoSc' (j + 1) j (j - 1) hi hk) ≪≫ (K.sc' (j + 1) j (j - 1)).moduleCatHomologyIso).toLinearEquiv
  exact ⟨e0.trans (Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq (LinearMap.ker (K.sc' (j + 1) j (j - 1)).g.hom) (LinearMap.ker d) (by
      ext v; exact (hd v).symm)) (by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, h⟩
      exact ⟨y, congrArg Subtype.val h⟩
    · rintro ⟨y, h⟩
      exact ⟨⟨_, _⟩, ⟨y, rfl⟩, Subtype.ext h⟩))⟩

section abs
variable {F C3 C2 C1 H : Type} [Field F] [AddCommGroup C3] [Module F C3] [AddCommGroup C2] [Module F C2]
  [AddCommGroup C1] [Module F C1] [AddCommGroup H]

def res (d2 : C3 →ₗ[F] C2) (d1 : C2 →ₗ[F] C1) (f : HomCocycles d2 F F) :
    (LinearMap.ker d1 ⧸ (LinearMap.range d2).submoduleOf (LinearMap.ker d1)) →ₗ[F] F :=
  Submodule.liftQ _ (f.1.comp (LinearMap.ker d1).subtype) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have : d2 y = x := hy
    exact this ▸ f.2 y)

theorem inj_dual (d2 : C3 →ₗ[F] C2) (d1 : C2 →ₗ[F] C1) (p : HomCocycles d2 F F →+ H) (hs : Function.Surjective p)
    (hk : ∀ f, (∃ g : C1 →ₗ[F] F, ∀ x, f.1 x = g (d1 x)) → p f = 0) :
    ∃ u : H → Module.Dual F (LinearMap.ker d1 ⧸ (LinearMap.range d2).submoduleOf (LinearMap.ker d1)),
      Function.Injective u := by
  choose s hs' using hs
  refine ⟨fun h => res d2 d1 (s h), fun a b hab => ?_⟩
  have : Module.Injective F F := inj_K (K := F) (R := F) Function.injective_id
  obtain ⟨g, hg⟩ := fac d1 (s a - s b).1 fun x hx => by
    have := LinearMap.congr_fun hab (Submodule.Quotient.mk ⟨x, hx⟩)
    simpa [res, sub_eq_zero] using this
  have := hk _ ⟨g, fun x => (hg x).symm⟩
  have h3 : p (s a) = p (s a - s b) + p (s b) :=
    (congrArg p (sub_add_cancel (s a) (s b)).symm).trans (p.map_add _ _)
  rwa [this, hs', hs', zero_add] at h3
end abs

section coh
variable {Γ 𝒢 Λ : Type} [Group Γ] [Group 𝒢] [Field Λ] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)

theorem dual_emb (j : ℕ) {C1 : Type} [AddCommGroup C1] [Module Λ C1] (d1 : (Ch Λ ι K).X j →ₗ[Λ] C1)
    (hd : ∀ x, d1 x = 0 ↔ ((Ch Λ ι K).d j (j - 1)).hom x = 0)
    (hk : ∀ f : HomCocycles (dC Λ ι K j) Λ Λ, (∃ g : C1 →ₗ[Λ] Λ, ∀ x, f.1 x = g (d1 x)) →
      piH (L := Level.triv Λ K) (R := Λ) rfl (Level.triv Λ K).scalarHeckeAction j f = 0) :
    ∃ u : coh (Level.triv Λ K).scalarHeckeAction Λ ι j → Module.Dual Λ (groupHomology (permRep Λ ι K) j), Function.Injective u := by
  obtain ⟨e⟩ := hEq' (Level.triv Λ K).scalarHeckeAction Λ ι j
  obtain ⟨e'⟩ := homEqv (Ch Λ ι K) j d1 hd
  obtain ⟨u, hu⟩ := inj_dual (dC Λ ι K j) d1 (piH (L := Level.triv Λ K) (R := Λ) rfl (Level.triv Λ K).scalarHeckeAction j)
    (homCocycleClass_surjective _ _ _) hk
  exact ⟨fun h => e'.dualMap (u (e h)), e'.dualMap.injective.comp (hu.comp e.injective)⟩

theorem coh_dual (j : ℕ) :
    ∃ u : coh (Level.triv Λ K).scalarHeckeAction Λ ι j → Module.Dual Λ (groupHomology (permRep Λ ι K) j), Function.Injective u := by
  cases j with
  | zero =>
    refine dual_emb ι K 0 (0 : (Ch Λ ι K).X 0 →ₗ[Λ] PUnit.{1}) (fun x => ?_) fun f h => (homCocycleClass_zero_eq_zero_iff (L := Level.triv Λ K) (R := Λ) (N := Λ) (S := Λ) (T := Λ) (ι := ι) rfl (Level.triv Λ K).scalarHeckeAction f).2 h
    rw [show (Ch Λ ι K).d 0 (0 - 1) = 0 from (Ch Λ ι K).shape _ _ (by simp)]
    simp
  | succ i =>
    exact dual_emb ι K (i + 1) (dC Λ ι K i) (fun _ => Iff.rfl) fun f h => (homCocycleClass_succ_eq_zero_iff (L := Level.triv Λ K) (R := Λ) (N := Λ) (S := Λ) (T := Λ) (ι := ι) rfl (Level.triv Λ K).scalarHeckeAction i f).2 h
end coh
end DerivedPatching.CohomologyCoefficientDuality
end
end
section

open ArithmeticGroupCohomology DerivedPatching.PrimaryPartComplex MvPolynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation.ca1 PolarisedDeformation.ca2
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.UniversalCoefficients
variable {R K I 𝒢 Γ : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K] [Group 𝒢] [Group Γ]
  {ι : Γ →* 𝒢}

theorem dd {A : Type} [CommRing A] (C : ChainComplex (ModuleCat.{0} A) ℕ) (i j k : ℕ) (x : C.X i) :
    (C.d j k).hom ((C.d i j).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]; rfl

instance free_chains₂ (K0 : Subgroup 𝒢) (i : ℕ) : Module.Free R ((Ch R ι K0).X i) :=
  have : Module.Free R (MonoidAlgebra R (𝒢 ⧸ K0)) := Module.Free.of_equiv (MonoidAlgebra.coeffLinearEquiv R).symm
  inferInstanceAs (Module.Free R ((Fin i → Γ) →₀ MonoidAlgebra R (𝒢 ⧸ K0)))

theorem core {L : Level R 𝒢} {L' : Level K 𝒢} (a : L.Act (MvPolynomial I R)) (a' : L'.Act (MvPolynomial I K))
    (h1 : L.χ = 1) (h2 : L'.χ = 1) (hK : L.K = L'.K) (hφ : Function.Injective (algebraMap R K))
    (H : Cmp a a' (map (algebraMap R K)) (algebraMap R K).toAddMonoidHom)
    (hfin : ∀ i, Module.Finite R (groupHomology (permRep R ι L.K) i)) (j : ℕ) :
    Module.Finite R (RestrictScalars R (MvPolynomial I R) (coh a R ι j)) ∧ ∀ u : I → K,
      (∃ x : coh a' K ι j, x ≠ 0 ∧ ∀ w : I, (X w : MvPolynomial I K) • x = (C (u w) : MvPolynomial I K) • x) ↔
      ∀ f : MvPolynomial I R, (∀ x : coh a R ι j, f • x = 0) → eval₂ (algebraMap R K) u f = 0 := by
  cases L with | mk K1 χ1 =>
  cases L' with | mk K2 χ2 =>
  obtain rfl : K1 = K2 := hK
  obtain rfl : χ1 = 1 := h1
  obtain rfl : χ2 = 1 := h2
  have hf : ∀ i, Module.Finite R ((Ch R ι K1).homology i) := hfin
  cases j with
  | zero =>
    have := fin_hom (Ch R ι K1) 0 (0 : (Ch R ι K1).X 0 →ₗ[R] PUnit.{1}) fun x => by
      rw [show (Ch R ι K1).d 0 (0 - 1) = 0 from (Ch R ι K1).shape _ _ (by simp)]
      simp
    exact coreJ hφ H 0 (0 : (Ch R ι K1).X 0 →ₗ[R] PUnit.{1}) (0 : PUnit.{1} →ₗ[R] PUnit.{1}) (fun _ => rfl) (fun _ => rfl)
      (homCocycleClass_zero_eq_zero_iff rfl a) (homCocycleClass_zero_eq_zero_iff rfl a')
  | succ i =>
    have := fin_hom (Ch R ι K1) (i + 1) (dC R ι K1 i) fun _ => Iff.rfl
    have := fin_hom (Ch R ι K1) i ((Ch R ι K1).d i (i - 1)).hom fun _ => Iff.rfl
    exact coreJ hφ H (i + 1) (dC R ι K1 i) ((Ch R ι K1).d i (i - 1)).hom (dd _ _ _ _) (dd _ _ _ _)
      (homCocycleClass_succ_eq_zero_iff rfl a i) (homCocycleClass_succ_eq_zero_iff rfl a' i)

theorem level_character_eq_one {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)} {I : Set (AdelicSymplecticBasics.Pl F)}
    {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} (Y : PGL2IwahoriSystem S D 1 I ϖ) : Y.L.χ = 1 := by
  ext ⟨k, hk⟩
  have h1 := hk
  rw [Y.hK] at h1
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 h1
  rw [Y.hχ g hg hk]
  simp [psi, TameTaylorWilesSystems.chB]
end DerivedPatching.UniversalCoefficients

open DerivedPatching.UniversalCoefficients in
theorem DerivedPatching.cohomologicalCondition_implication (h : DerivedPatching.A1h) : DerivedPatching.A1b := by
  intro l _ E F _ D I ϖ Y Y' φ j hfd hBs hLrg hinj
  have := noethO hfd
  have := valuationRing_integers₂ (E := E)
  have : IsPrincipalIdealRing (OE E) := inferInstance
  letI : Algebra (OE E) ℂ := φ.toAlgebra
  have H : Cmp Y.a Y'.a (map φ) φ.toAddMonoidHom := compatible_of_pgl2_systems Y Y' φ (map φ) id (fun _ => rfl) (fun s => map_C _ _)
    (fun w => map_X _ _) φ.toAddMonoidHom (fun s x => map_mul φ s x) (fun w _ y _ x => by simp)
  exact core (ι := ArithmeticGroupCohomology.rationalToAdelicPGL F) Y.a Y'.a (level_character_eq_one Y) (level_character_eq_one Y') (Y.hK.trans Y'.hK.symm) hinj H
    (fun i => by rw [Y.hK]; exact h l E F D i hfd hBs hLrg) j

end
end
