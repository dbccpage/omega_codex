import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.GlobalRingFibre
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ObstructionBound
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.UnramifiedTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureLargePrimes
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoAlgebraicClosure
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.HilbertFormStatement
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureUnrestricted
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoClosureUnrestricted
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureTame
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoClosureTame
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Finiteness
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ExtensionClassTransfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.SubgroupsGL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CoefficientExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TwistingCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TraceZeroMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalKummerTheory
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CocycleLift
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Module
open PolarisedDeformation (One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad integralCyclotomicChar)
open TotallyRealModularity.Kw (cst_ex tr_eq span_lift map_mul_eq_mul_map_of_mem_span map_cst scal isLift_conj_of_residually_one)
open TotallyRealModularity.Q
noncomputable section
namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → (Ol l)ˣ}

theorem eQ_alg {g : G} (h : ((w g : Ol l) : Ql l) ∈ E) : eQ w g = algebraMap (OE E) (Ql l) (eO w E g) := by
  show _ = ((integralCyclotomicChar E g * wE w E g : OE E) : Ql l)
  show _ = ((integralCyclotomicChar E g : OE E) : Ql l) * ((wE w E g : OE E) : Ql l)
  rw [coe_coeffCharacter h]; rfl
theorem fib {C A : CompleteNoetherianLocalAlgebra E} [IsDomain A.R] {r : Rep 2 C.R} {γ : T → GL (Fin 2) C.R}
    (hFr : IsFr w F T ρb C r γ) (hI : Irr (Gal F) ρb) (fd : FiniteDimensional ℚ_[l] E)
    (hA : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A.R o = 0)
    {N₀ N₁ : Matrix (Fin 2) (Fin 2) C.R}
    (hN₀ : N₀ ∈ Submodule.span (OE E) {X | ∃ g ∈ Gal F, X = (r g).val})
    (hN₁ : N₁ ∈ Submodule.span (OE E) {X | ∃ g ∈ Gal F, X = (r g).val})
    (h₀ : ∀ i j, (N₀ - (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) C.R)) i j ∈ maximalIdeal C.R)
    (h₁ : ∀ i j, (N₁ - (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) C.R)) i j ∈ maximalIdeal C.R)
    (ψ : C.R →ₐ[OE E] A.R) (hint : ∀ g ∈ Gal F, IsIntegral (OE E) (ψ (r g).val.trace))
    (e0 : ψ (N₀ 0 1) = 0) (e1 : ψ (N₀ 1 0) = 0) (e2 : ψ (N₁ 0 1) = 1)
    (eγ : ∀ P i j, ψ (((γ P).val - 1) i j) = 0) : ∀ m ∈ maximalIdeal C.R, ψ m = 0 := by
  obtain ⟨κ, hκ⟩ := cst_ex C A hA
  have gκ := globalLift_push_fixedDet (A := A) hFr.1 κ
  obtain ⟨β, hβ, hc⟩ := (PolarisedDeformation.D.schur l 2 E (Gal F) ρb A (push (κ : C.R →+* A.R) r) fd two_pos hI gκ.lift).2.2
    _ (globalLift_push_fixedDet (A := A) hFr.1 ψ).lift fun g hg => by
      rw [PolarisedDeformation.df4.tr_push, PolarisedDeformation.df4.tr_push]
      exact tr_eq hA ψ κ hκ _ (hint g hg)
  have c0 := map_mul_eq_mul_map_of_mem_span ψ κ β hc hN₀
  have c1 := map_mul_eq_mul_map_of_mem_span ψ κ β hc hN₁
  rw [map_cst κ hκ h₀] at c0
  rw [map_cst κ hκ h₁] at c1
  have m0 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) C.R).map κ = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have m1 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) C.R).map κ = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [m0] at c0
  rw [m1] at c1
  have ne : ∀ i, β.val i i ≠ 0 := fun i h => by
    have := hβ i i
    rw [Matrix.sub_apply, h, Matrix.one_apply_eq, zero_sub, neg_mem_iff] at this
    exact this isUnit_one
  obtain ⟨b01, b10, bd⟩ := scal (ne 0) (ne 1) (X := N₀.map ψ) (Y := N₁.map ψ) e0 e1 e2 c0 c1
  have hcm : ∀ s : GL (Fin 2) A.R, cj β (fun _ => s) 1 = s := fun s => by
    have hb : β.val = Matrix.scalar _ (β.val 0 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [b01, b10, bd]
    have : β * s = s * β := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hb]
      exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _))
    simp [cj, this]
  have hr : ∀ g ∈ Gal F, push (ψ : C.R →+* A.R) r g = push (κ : C.R →+* A.R) r g := fun g hg => by
    rw [hc g hg]; exact hcm _
  have hγ : ∀ P, Matrix.GeneralLinearGroup.map (ψ : C.R →+* A.R) (γ P) =
      Matrix.GeneralLinearGroup.map (κ : C.R →+* A.R) (γ P) := fun P => by
    ext i j
    have h1 := eγ P i j
    have h2 := hκ _ (hFr.2.1 P i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h1 h2
    change ψ _ = κ _
    rw [h1, h2]
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  have := (hFr.2.2 A _ _ gκ (fun P => PolarisedDeformation.df4.one_map κ (hFr.2.1 P))).unique
    (y₁ := ψ) (y₂ := κ) ⟨hr, hγ⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩
  intro m hm
  rw [this]; exact hκ m hm


theorem pt_out {C : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R} {γ : T → GL (Fin 2) C.R} {Rv : T → CompleteNoetherianLocalAlgebra E}
    {ρv : ∀ P, Rep 2 (Rv P).R} {f : ∀ P, (Rv P).R →ₐ[OE E] C.R} {Z : ∀ P, Set (Pt (Rv P))}
    (fd : FiniteDimensional ℚ_[l] E) (hE : InE w E (Gal F)) (hG : IsFixedDetGlobalLift w F T ρb C r) (hC : Cls F ρv r γ f) (yC : Pt C)
    (hv : ∀ P, ∀ z ∈ van _ (Z P), yC (f P z) = 0) :
    ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eQ w g * (gen σ g).val.det = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P σ) ∧ ∀ P : T,
        ∃ (γ : GL (Fin 2) (Ol l)) (y : Pt (Rv P)), y ∈ V _ (van _ (Z P)) ∧
          IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ) := by
  obtain ⟨-, -, h3⟩ := ptInt l E C yC fd
  obtain ⟨⟨σ, hσ⟩, h4⟩ := h3 2 (Gal F) ρb r hG.lift
  have hσ2 := h4 σ hσ
  let yO : C.R →+* Ol l := (yC : C.R →+* Ql l).codRestrict (Ol l) fun c => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le C yC c)
  refine ⟨σ, hσ2, fun g hg => ?_, fun P hP hO g hg => ?_, fun P =>
    ⟨PolarisedDeformation.df4.gm yO (γ P), yC.comp (f P), fun z hz => ?_, fun g hg => ?_⟩⟩
  · have h1 := congrArg yC (hG.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at h1
    rw [← hσ g hg, show (push (yC : C.R →+* Ql l) r g).val.det = yC (r g).val.det from
      (RingHom.map_det (yC : C.R →+* Ql l) _).symm]
    rw [eQ_alg (E := E) (hE g hg)]
    exact h1
  · have h1 := hσ g hg.2
    rw [push, hG.unr P hP hO g hg, map_one] at h1
    ext i j
    have h2 := congrArg (fun u : GL (Fin 2) (Ql l) => u.val i j) h1
    have h3 : (((σ g).val i j : Ol l) : Ql l) = (1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j := by
      simpa [gen] using h2.symm
    rw [h3]
    by_cases e : i = j <;> simp [e, Matrix.one_apply]
  · rw [RingHom.mem_ker, AlgHom.comp_apply]; exact hv P z hz
  · change PolarisedDeformation.df4.gm (yC : C.R →+* Ql l) (push (f P : (Rv P).R →+* C.R) (ρv P) g) = _
    rw [hC P g hg]
    simp only [cj, gen, map_mul, map_inv]
    rw [show (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) (σ g) =
      push (yC : C.R →+* Ql l) r g from (hσ g hg.2).symm]
    rfl

theorem main : TotallyRealModularity.Q.KhareWintenbergerFixedDetReduction := by
  intro hGl hAd hPr hCn hOb l _ w E F T ρb hR Rv ρv Z e hL hZ hsum hint
  obtain ⟨C, r, γ, hFr⟩ := hGl l w E F T ρb hR
  obtain ⟨D, a, a', B, hIA, hSet, hrk, hH0, hfr⟩ := hAd l w E F T ρb hR
  have hGL := hFr.1
  have hirr : Irr (Gal F) ρb := fun V hV => hR.irr V fun h hh v hv => hV h hh.1 v hv
  have hlift : ∀ P : T, IsLift E (loc F P.1) ρb (maximalIdeal C.R) (cj (γ P) r) := fun P =>
    isLift_conj_of_residually_one (PolarisedDeformation.df4.lift_mono hGL.lift inf_le_right) (hFr.2.1 P)
  choose f hf _ using fun P : T => (hL P).2 C (cj (γ P) r) (hlift P)
  have hCls : Cls F ρv r γ f := fun P g hg => hf P g hg
  obtain ⟨g, R, f', x, π, hcop, hπ, hπf, hk2, hmx⟩ := hPr l E T Rv C f hR.fd
  have hcn := hCn l w E F T ρb hR D a Rv ρv C r γ f g (fun i => π (x i)) hIA hL hFr hCls hmx
  obtain ⟨n, b, hker, hn⟩ := hOb l w E F T ρb hR D a a' B Rv ρv C r γ f g R f' x π hIA hSet hrk hH0
    hfr hL hFr hCls hcop hπ hπf hk2
  set Zs : Set (Pt R) := {z | ∀ P, z.comp (f' P) ∈ Z P}
  have hkd := (PolarisedDeformation.C.copIrr l E T Rv g R f' x Z hR.fd hcop fun P => (hZ P).1).2 e fun P => (hZ P).2.1
  have hsp := (PolarisedDeformation.D.schur l 2 E (Gal F) ρb C r hR.fd two_pos hirr hGL.lift).2.1
  obtain ⟨N₀, hN₀, h₀⟩ := span_lift (E := E) r hsp !![1, 0; 0, 0]
  obtain ⟨N₁, hN₁, h₁⟩ := span_lift (E := E) r hsp !![0, 1; 0, 0]
  let c : Fin 3 ⊕ (T × Fin 2 × Fin 2) → C.R :=
    Sum.elim ![N₀ 0 1, N₀ 1 0, N₁ 0 1 - 1] fun p => ((γ p.1).val - 1) p.2.1 p.2.2
  have hcm : ∀ i, c i ∈ maximalIdeal C.R := fun i => by
    rcases i with i | p
    · fin_cases i
      · simpa [c] using h₀ 0 1
      · simpa [c] using h₀ 1 0
      · simpa [c] using h₁ 0 1
    · exact hFr.2.1 p.1 p.2.1 p.2.2
  let eq := Fintype.equivFin (Fin 3 ⊕ (T × Fin 2 × Fin 2))
  have hm : Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) = 3 + 4 * T.card := by
    simp [Fintype.card_sum, Fintype.card_prod]; ring
  choose X' hX' using fun i => hπ (c i)
  let a₂ : Fin (n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2))) → R.R := Fin.append b (X' ∘ eq.symm)
  have hbk : ∀ i, b i ∈ RingHom.ker π := fun i => hker ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  have ha₂ : ∀ i, a₂ i ∈ maximalIdeal R.R := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [a₂, Fin.append_left]
      exact PolarisedDeformation.df4.mem_of_map π (by rw [(RingHom.mem_ker).1 (hbk i)]; exact zero_mem _)
    · simp only [a₂, Fin.append_right, Function.comp]
      exact PolarisedDeformation.df4.mem_of_map π (by rw [hX']; exact hcm _)
  have mv : ∀ {A : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt A)} {r}, r ∈ van A Z ↔ ∀ x ∈ Z, x r = 0 := by
    intro A Z r; simp [van]
  have hD : ∀ P : T, ∀ z ∈ van _ (Z P), f' P z ∈ van R Zs := fun P z hz =>
    mv.2 fun y hy => mv.1 hz _ (hy P)
  set I := van R Zs ⊔ Ideal.span (Set.range a₂)
  have hkI : RingHom.ker π ≤ I := by
    rw [hker]
    refine sup_le (iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun z hz =>
      Ideal.mem_sup_left (hD P z ((hZ P).2.2 hz))) ((Ideal.span_le).2 ?_)
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩)
  have hXI : ∀ i, X' i ∈ I := fun i => Ideal.mem_sup_right (Ideal.subset_span
    ⟨Fin.natAdd _ (eq i), by simp [a₂, Fin.append_right]⟩)
  have hfin : Module.Finite (OE E) (R.R ⧸ I) := PolarisedDeformation.ca1.fin_quot hR.fd fun q hq hIq => by
    have hqm : q ≤ maximalIdeal R.R := le_maximalIdeal hq.ne_top
    let Bq := quotientCompleteLocal R q hqm
    have : IsDomain Bq.R := Ideal.Quotient.isDomain q
    let mq : R.R →ₐ[OE E] Bq.R := Ideal.Quotient.mkₐ (OE E) q
    have hmq : ∀ y, mq y = 0 ↔ y ∈ q := fun y => Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨ψ, hψ⟩ := PolarisedDeformation.df4.fac_ex π hπ mq fun j hj => (hmq j).2 (le_sup_left.trans hIq (hkI hj))
    have hB : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ Bq.R o = 0 := fun o h => by
      rw [← mq.commutes]; exact (hmq _).2 (le_sup_right.trans hIq (Ideal.subset_span ⟨o, h, rfl⟩))
    have hq0 : ∀ y, ψ (π y) = 0 → y ∈ q := fun y h => (hmq y).1 ((hψ y).symm.trans h)
    have hl : (l : Bq.R) = 0 := by
      have := hB (l : OE E) (by simpa using norm_l)
      simpa using this
    have hc0 : ∀ i, ψ (c i) = 0 := fun i => by
      rw [← hX', hψ]; exact (hmq _).2 (hIq (Ideal.mem_sup_left (hXI i)))
    have hint' := hint Bq _ _ _ inferInstance hl (globalLift_push_fixedDet hGL ψ)
      (fun P => PolarisedDeformation.df4.one_map ψ (hFr.2.1 P)) (PolarisedDeformation.df4.push_cls hCls ψ) fun P z hz => by
        rw [RingHom.mem_ker, AlgHom.comp_apply, ← hπf P, AlgHom.comp_apply, hψ]
        exact (hmq _).2 (hIq (Ideal.mem_sup_left (Ideal.mem_sup_left (hD P z hz))))
    have hmC := fib hFr hirr hR.fd hB hN₀ hN₁ h₀ h₁ ψ
      (fun g hg => by simpa [PolarisedDeformation.df4.tr_push] using hint' g hg) (hc0 (Sum.inl 0)) (hc0 (Sum.inl 1))
      (by have := hc0 (Sum.inl 2); simpa [c, sub_eq_zero] using this)
      fun P i j => hc0 (Sum.inr (P, i, j))
    exact fun m hm => hq0 m (hmC _ (map_max π hm))
  have hkd' : ((n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R Zs) := by
    refine le_trans ?_ hkd
    have : n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) + 1 ≤ g + ∑ v, e v + 1 := by
      rw [hm]
      generalize finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) = M at hcn hn
      omega
    exact_mod_cast this
  obtain ⟨y, hy⟩ := PolarisedDeformation.C.ptEx l E R (van R Zs) _ a₂ hR.fd ha₂ hkd' hfin
  obtain ⟨yC, hyC⟩ := PolarisedDeformation.df4.fac_ex π hπ y fun j hj => hy (hkI hj)
  refine pt_out hR.fd hR.inE hGL hCls yC fun P z hz => ?_
  have := hπf P
  rw [← hπf P, AlgHom.comp_apply, hyC]
  exact (RingHom.mem_ker).1 (hy (Ideal.mem_sup_left (hD P z hz)))
end TotallyRealModularity.H.o
end
end
section
namespace TotallyRealModularity.Q
theorem glob : Glob := fun _ _ _ _ _ _ _ h => by
  obtain ⟨R, ρ, hU⟩ := H.o.univ h
  exact H.o.frame h.fd hU
theorem ad0 : TraceZeroAdjointSetup := H.o.traceZeroAdjoint_holds
theorem cnt : Cnt := fun _ _ _ _ _ _ _ h D _ _ _ _ _ _ _ _ _ hA hL hF hC hm =>
  have := PolarisedDeformation.df4.fin_k (D := D) h.fd
  H.o.cnt_aux h hA hL hF hC hm
theorem obsOf : DeformationRelationBoundReduction := H.o.obs
theorem khareWintenbergerFixedDetReduction_holds : KhareWintenbergerFixedDetReduction := H.o.main
theorem kw (hOB : PolarisedDeformation.GreenbergWilesCohomology.LiftingObstructions) : KhareWintenbergerFixedDet := khareWintenbergerFixedDetReduction_holds glob ad0 TotallyRealModularity.pres cnt (obsOf hOB)
end TotallyRealModularity.Q
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
open TotallyRealModularity.OrdinaryLocalFamily
open TotallyRealModularity.NebentypusUnramifiedTwist (pu coe_sqrtInvUnit pu_sub_one_mem_ideal pu_mul_pu_mul_eq_one isHom_pu)
open TotallyRealModularity.Q (eO eQ wE IsPrimeToLOrderCharacter InE dI)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.u
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem coe_coeffCharacter_of_mem {w : G → (Ol l)ˣ} {g : G} (h : ((w g : Ol l) : Ql l) ∈ E) :
    ((wE w E g : OE E) : Ql l) = ((w g : Ol l) : Ql l) := by
  simp [wE, h]

theorem coeffCharacter_eq_one_of_eq_one {w : G → (Ol l)ˣ} {g : G} (h : w g = 1) : wE w E g = 1 := by
  unfold wE
  split_ifs with c
  · exact Subtype.ext (by simp [h])
  · rfl

theorem wE_map_mul_of_isHom {H : Subgroup G} {w : G → (Ol l)ˣ} (hw : IsHom H w) (hE : InE w E H) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    wE w E (a * b) = wE w E a * wE w E b := Subtype.ext (by
  show ((wE w E (a * b) : OE E) : Ql l) = ((wE w E a : OE E) : Ql l) * ((wE w E b : OE E) : Ql l)
  rw [coe_coeffCharacter_of_mem (hE _ (mul_mem ha hb)), coe_coeffCharacter_of_mem (hE a ha), coe_coeffCharacter_of_mem (hE b hb), hw a ha b hb]
  simp)

theorem w_one {H : Subgroup G} {w : G → (Ol l)ˣ} (hw : IsHom H w) : w 1 = 1 := by
  have := hw 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem isUnit_coeffCharacter_of_mem {H : Subgroup G} {w : G → (Ol l)ˣ} (hw : IsHom H w) (hE : InE w E H) {g : G} (hg : g ∈ H) :
    IsUnit (wE w E g) := by
  refine IsUnit.of_mul_eq_one (wE w E g⁻¹) ?_
  rw [← wE_map_mul_of_isHom hw hE hg (inv_mem hg), mul_inv_cancel, coeffCharacter_eq_one_of_eq_one (w_one hw)]

def wU (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : (OE E)ˣ := if h : IsUnit (wE w E g) then h.unit else 1

theorem coe_wU_eq_wE {H : Subgroup G} {w : G → (Ol l)ˣ} (hw : IsHom H w) (hE : InE w E H) {g : G} (hg : g ∈ H) :
    (wU w E g : OE E) = wE w E g := by
  simp [wU, isUnit_coeffCharacter_of_mem hw hE hg]

def eW (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : (OE E)ˣ := eU E g * wU w E g

theorem coe_twistedCyclotomicUnit {H : Subgroup G} {w : G → (Ol l)ˣ} (hw : IsHom H w) (hE : InE w E H) {g : G} (hg : g ∈ H) :
    (eW w E g : OE E) = eO w E g := by
  rw [eW, Units.val_mul, coe_wU_eq_wE hw hE hg]; rfl

theorem isHom_twistedCyclotomicUnit {H : Subgroup G} {w : G → (Ol l)ˣ} (hw : IsHom H w) (hE : InE w E H) : IsHom H (eW w E) := fun a ha b hb =>
  Units.ext (by
    have e : eU E (a * b) = eU E a * eU E b := eU_map_mul a b
    rw [Units.val_mul, coe_twistedCyclotomicUnit hw hE (mul_mem ha hb), coe_twistedCyclotomicUnit hw hE ha, coe_twistedCyclotomicUnit hw hE hb]
    show ((eU E (a * b) : (OE E)ˣ) : OE E) * wE w E (a * b) = (eU E a * wE w E a) * (eU E b * wE w E b)
    rw [e, wE_map_mul_of_isHom hw hE ha hb, Units.val_mul]
    exact mul_mul_mul_comm _ _ _ _)

theorem twistedCyclotomic_eq_of_eq_one {w : G → (Ol l)ˣ} {g : G} (h : w g = 1) : eO w E g = integralCyclotomicChar E g := by
  rw [eO, coeffCharacter_eq_one_of_eq_one h, mul_one]

theorem coe_eO_eq_eQ {w : G → (Ol l)ˣ} {g : G} (h : ((w g : Ol l) : Ql l) ∈ E) : ((eO w E g : OE E) : Ql l) = eQ w g := by
  show ((integralCyclotomicChar E g : OE E) : Ql l) * ((wE w E g : OE E) : Ql l) = _
  rw [coe_coeffCharacter_of_mem h]; rfl

def dW (w : G → (Ol l)ˣ) {R : CompleteNoetherianLocalAlgebra E} (ρ : Rep 2 R.R) (g : G) : R.Rˣ :=
  Units.map (algebraMap (OE E) R.R : OE E →* R.R) (eW w E g) * Matrix.GeneralLinearGroup.det (ρ g)

theorem coe_twistedDet {H : Subgroup G} {w : G → (Ol l)ˣ} (hw : IsHom H w) (hE : InE w E H) {R : CompleteNoetherianLocalAlgebra E} (ρ : Rep 2 R.R) {g : G}
    (hg : g ∈ H) : (dW w ρ g : R.R) = algebraMap _ R.R (eO w E g) * (ρ g).val.det := by
  rw [← coe_twistedCyclotomicUnit hw hE hg]; rfl

theorem isHom_twistedDet {w : G → (Ol l)ˣ} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {H : Subgroup G} (hw : IsHom H w) (hE : InE w E H)
    (hρ : IsHom H ρ) : IsHom H (dW w ρ) := fun a ha b hb => by
  simp only [dW, isHom_twistedCyclotomicUnit hw hE a ha b hb, hρ a ha b hb, map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem twistedDet_sub_one_mem_maximalIdeal {w : G → (Ol l)ˣ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep 2 (kl l)} {ρ : Rep 2 R.R} (hw : IsHom H w)
    (hE : InE w E H) (hρ : IsLift E H ρb (maximalIdeal R.R) ρ) (hres : ∀ g ∈ H, rs E (eO w E g) * (ρb g).val.det = 1) :
    ∀ g ∈ H, (dW w ρ g : R.R) - 1 ∈ maximalIdeal R.R := fun g hg => by
  have h1 : (rr R).mapMatrix (ρ g).val = (ρb g).val := by
    ext i j
    obtain ⟨o, a, b⟩ := hρ.red g hg i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← b]
    exact (residueMap_eq_iff_sub_mem_maximalIdeal R).2 a
  rw [← ker_residueMap, RingHom.mem_ker, map_sub, coe_twistedDet hw hE ρ hg, map_mul, residueMap_algebraMap₃, RingHom.map_det, h1, hres g hg, map_one, sub_self]

theorem twistedDet_sub_one_mem_maximalIdeal_pow (fd : FiniteDimensional ℚ_[l] E) {w : G → (Ol l)ˣ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep 2 R.R}
    (hw : IsOpenKernelHom H w) (hE : InE w E H) (hc : Cont H (maximalIdeal R.R) ρ) (N : ℕ) : ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H →
      (dW w ρ g : R.R) - 1 ∈ maximalIdeal R.R ^ N := by
  obtain ⟨U, hU, h1⟩ := hc N
  obtain ⟨U', hU', h2⟩ := eps_cong R fd N
  obtain ⟨K, fK, hK⟩ := hw.2
  have hGK : ((Gal K : Subgroup G) : Set G) ∈ nhds (1 : G) :=
    (IntermediateField.fixingSubgroup_isOpen K).mem_nhds (one_mem _)
  refine ⟨U ∩ U' ∩ (Gal K : Subgroup G), Filter.inter_mem (Filter.inter_mem hU hU') hGK, fun g hg hH => ?_⟩
  have e := h1 g hg.1.1 hH
  have hdet : (ρ g).val.det - 1 ∈ maximalIdeal R.R ^ N := det_one_mem e
  have : (dW w ρ g : R.R) - 1 = (algebraMap _ R.R (integralCyclotomicChar E g) - 1) * (ρ g).val.det + ((ρ g).val.det - 1) := by
    rw [coe_twistedDet hw.1 hE ρ hH, twistedCyclotomic_eq_of_eq_one (hK g ⟨hH, hg.2⟩)]; ring
  rw [this]
  exact add_mem (Ideal.mul_mem_right _ _ (h2 g hg.1.2)) hdet

theorem twistedDet_sub_one_mem_detIdeal {w : G → (Ol l)ˣ} {H : Subgroup G} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {g : G} (hw : IsHom H w) (hE : InE w E H)
    (hg : g ∈ H) : (dW w ρ g : R.R) - 1 ∈ dI w H R ρ :=
  Ideal.subset_span ⟨g, hg, by rw [coe_twistedDet hw hE ρ hg]⟩

theorem retraction_fixedDet_holds : TotallyRealModularity.Q.Retr := by
  intro l _ w E F P ρb R ρ Z e h2 hT hE fdF hP fd hU hres hZ hk hI
  have hF : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := fdF }
  have hL := hU.1
  have hw := hT.fz.1
  have hdm := twistedDet_sub_one_mem_maximalIdeal hw hE hL hres
  have hdc := twistedDet_sub_one_mem_maximalIdeal_pow fd hT.fz hE hL.cont
  have hpm : ∀ g, (pu (dW w ρ) g : R.R) - 1 ∈ maximalIdeal R.R := fun g => principalSqrt_sub_one_mem R _
  have hph : IsHom (loc F P) (pu (dW w ρ)) := isHom_pu h2 (isHom_twistedDet hw hE hL.hom) hdm
  have hp1 : pu (dW w ρ) 1 = 1 := by
    have := hph 1 (loc F P).one_mem 1 (loc F P).one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have hpc : ∀ N : ℕ, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ loc F P → (pu (dW w ρ) g : R.R) - 1 ∈ maximalIdeal R.R ^ N := fun N => by
    obtain ⟨U, hU, h⟩ := hdc N
    exact ⟨U, hU, fun g hg hgH => pu_sub_one_mem_ideal h2 (hdm g hgH) (h g hg hgH)⟩
  obtain ⟨τ, hτ, -⟩ := hU.2 R (TensorProductLifting.tw ρ (pu (dW w ρ))) (tw_lift hL hph hpc hpm)
  have hτm : ∀ g ∈ loc F P, ∀ i j, τ ((ρ g).val i j) = (pu (dW w ρ) g : R.R) * (ρ g).val i j := fun g hg i j => by
    have h1 := congrArg (fun u : GL (Fin 2) R.R => u.val i j) (hτ g hg)
    simp only [push_val, tw_val, Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hφH : φ ∈ loc F P := LocalLiftingRing.B.frob_loc fdF hP hφ
  have hJ : van R Z ⊔ Ideal.span (Set.range fun _ : Unit => (pu (dW w ρ) φ : R.R) - 1) ≤ maximalIdeal R.R :=
    sup_le (van_le_max hZ.1) (Ideal.span_le.2 (by rintro _ ⟨_, rfl⟩; exact hpm φ))
  set J := van R Z ⊔ Ideal.span (Set.range fun _ : Unit => (pu (dW w ρ) φ : R.R) - 1) with hJd
  have hIH : ∀ σ ∈ Ine P ⊓ Gal F, σ ∈ loc F P := fun σ hσ => ⟨Ideal.inertia_le_stabilizer P hσ.1, hσ.2⟩
  have hw' : IsHom (Ine P ⊓ Gal F) w := fun a ha b hb => hw a (hIH a ha) b (hIH b hb)
  have hE' : InE w E (Ine P ⊓ Gal F) := fun g hg => hE g (hIH g hg)
  have hine : ∀ σ ∈ Ine P ⊓ Gal F, (pu (dW w ρ) σ : R.R) - 1 ∈ van R Z := fun σ hσ =>
    pu_sub_one_mem_ideal h2 (hdm σ (hIH σ hσ)) (hI (twistedDet_sub_one_mem_detIdeal hw' hE' hσ))
  have hpJ : ∀ g ∈ loc F P, (pu (dW w ρ) g : R.R) - 1 ∈ J := fun g hg => mem_of_all hJ fun N => by
    obtain ⟨U, hU, h⟩ := hpc N
    obtain ⟨K, fK, hK⟩ := nhds_Gal hU
    obtain ⟨a, σ, u, hσ, hu, huK, rfl⟩ := (LocalLiftingRing.unr F P φ fdF hP hφ).1 K fK g hg
    have hσH := hIH σ hσ
    have h1 : (pu (dW w ρ) σ : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N := Ideal.mem_sup_left (Ideal.mem_sup_left (hine σ hσ))
    have h3 : (pu (dW w ρ) φ : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N :=
      Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨(), rfl⟩))
    have h4 : (pu (dW w ρ) u : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N := Ideal.mem_sup_right (h u (hK huK) hu)
    rw [hph _ ((loc F P).mul_mem hσH ((loc F P).pow_mem hφH a)) _ hu, hph _ hσH _ ((loc F P).pow_mem hφH a),
      hom_pow hph hp1 hφH a, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    exact one_mul_mem (one_mul_mem h1 (one_pow_mem h3 a)) h4
  let π : R.R →ₐ[OE E] (quotientCompleteLocal R J hJ).R := Ideal.Quotient.mkₐ (OE E) J
  have hπ : ∀ g ∈ loc F P, π (pu (dW w ρ) g : R.R) = 1 := fun g hg => by
    have : π ((pu (dW w ρ) g : R.R) - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hpJ g hg)
    rwa [map_sub, map_one, sub_eq_zero] at this
  have hu := (hU.2 (quotientCompleteLocal R J hJ) (push (π : R.R →+* _) ρ) (lift_push (𝔠 := maximalIdeal (quotientCompleteLocal R J hJ).R) hU.1 π fun r hr => map_max π hr)).unique
    (y₁ := π.comp τ) (y₂ := π) (fun g hg => Units.ext (by
      ext i j
      simp only [push_val]
      show π (τ _) = _
      rw [hτm g hg, map_mul, hπ g hg, one_mul]; rfl)) (fun _ _ => rfl)
  have hker : ∀ x, τ x - x ∈ J := fun x => Ideal.Quotient.eq.1 (DFunLike.congr_fun hu x)
  have hvan : van R ((fun y : Pt R => y.comp τ) '' Z) ≤ J := fun x hx => by
    have h1 : τ x ∈ van R Z := mem_van.2 fun y hy => mem_van.1 hx _ ⟨y, hy, rfl⟩
    have h5 : τ x - (τ x - x) = x := by ring
    rw [← h5]
    exact sub_mem (Ideal.mem_sup_left h1 : τ x ∈ J) (hker x)
  refine ⟨_, gIrr_image hZ τ, ?_, ?_, ?_⟩
  · have h3 := PolarisedDeformation.ca1.kd_le_kd_sup_span_add_card (I := van R Z) (fun _ : Unit => (pu (dW w ρ) φ : R.R) - 1) (fun _ => hpm φ)
    obtain ⟨n, hn⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top (A := R) (I := J) (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hJ)
    rw [← hJd, hn] at h3
    refine le_trans ?_ (PolarisedDeformation.ca1.quotientKrullDim_antitone hvan)
    rw [hn]
    have h4 : ((e + 2 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
      simpa using hk.trans h3
    have h5 : e + 2 ≤ n + 1 := by exact_mod_cast h4
    exact_mod_cast (by omega : e + 1 ≤ n)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_van.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : (ρ g).val.map τ = (pu (dW w ρ) g : R.R) • (ρ g).val := by
      ext i j; exact hτm g hg i j
    have h3 : τ (ρ g).val.det = ((ρ g).val.map τ).det := (τ : R.R →+* R.R).map_det _
    have h4 : τ (algebraMap _ R.R (eO w E g) * (ρ g).val.det - 1) = 0 := by
      rw [map_sub, map_mul, AlgHom.commutes, map_one, h3, h1, Matrix.det_smul, Fintype.card_fin, pow_two, sub_eq_zero]
      have := pu_mul_pu_mul_eq_one h2 (hdm g hg)
      rw [coe_twistedDet hw hE ρ hg] at this
      linear_combination this
    show y (τ _) = 0
    rw [h4, map_zero]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨ψ, hψ, hv⟩ := pt_char fd y hph hpc hpm
    refine ⟨y, hy, ψ, hψ, fun g hg => Units.ext (Subtype.ext ?_), fun g hg => ?_⟩
    · have h1 := mem_van.1 (hine g hg) y hy
      rw [map_sub, map_one, sub_eq_zero] at h1
      rw [hv g (hIH g hg), h1]; rfl
    · ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      show y (τ _) = _
      rw [hτm g hg, map_mul, hv g hg]

end TotallyRealModularity.H.u
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (Pt V van IsGeometricallyIrreducibleSet quotientKrullDim Comp eta)
open PolarisedDeformation.th2 (conn_of_geometricallyIrreducible eta_reg)
open TotallyRealModularity.OrdinaryLocalFamily
open TotallyRealModularity.H.t (comp_of_conn comp_irr conn_S eq_one_on_irreducible_of_pow_eq_one twist_sim)
open TotallyRealModularity.H.v (two_det unip)
open TotallyRealModularity.Q (eO eQ dI)
noncomputable section
namespace TotallyRealModularity.H.u
variable {l : ℕ} [Fact l.Prime]

lemma hom_v {H : Subgroup G} {w : G → (Ol l)ˣ} {σ : Rep 2 (Ol l)} (hw : IsHom H w) (hσ : IsHom H σ) :
    IsHom H fun g => eQ w g * (gen σ g).val.det := fun a ha b hb => by
  simp only [eQ, gen, LocalLiftingRing.B.eps_mul, hw a ha b hb, hσ a ha b hb, map_mul, Units.val_mul, Matrix.det_mul]
  push_cast
  ring

theorem teichmullerFamilyAtL_basePoint (hS : PolarisedDeformation.K.Sim) (BL : CrystallineQuotientRingExists PadicHodge.D) (DP : H.PotCrystallineLiftingRingDimension) (CD : H.CrystallineDeterminant) : TotallyRealModularity.Q.TeichmullerFamilyAtL := by
  intro l _ w E F P ρb R ρ σ D hl lar
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have t : At l F P := ⟨D.fF, D.max, hl⟩
  have fE := D.fE
  have u := D.univ
  have g := Q.good (l := l) D.fF D.max
  have sit : PerfectRingCohomology.UniversalLiftingRingData F P E ρb R ρ := ⟨t, fE, lar, u⟩
  obtain ⟨⟨k', le, fk, cσ⟩, dσ⟩ := D.pnt.ell hl
  have tk : At l k' P := ⟨fk, t.2⟩
  obtain ⟨I, qI, -, -⟩ := BL 2 l F P E ρb R ρ (eta l 2) D.fF D.max hl fE lar u k' le fk
  have hσ := D.pnt.lift
  obtain ⟨y₀, py₀, -⟩ := (regIff Q.a l 2 E (loc F P) ρb R ρ fE g u).1 σ hσ
  have pt : ∀ x : Pt R, ∃ τ, IsPt (loc F P) ρ (x : R.R →+* Ql l) τ := fun x =>
    ((Q.a.ptInt l E R x fE).2.2 2 _ ρb ρ u.1).1
  have hy₀ : y₀ ∈ V R I := (qI.pts y₀ σ py₀).2 ⟨dσ, cσ⟩
  have tr : ∀ σ₁ σ₂ σ₃, Conn (loc F P) (PadicHodge.D.S F k' P (eta l 2)) σ₁ σ₂ → Conn (loc F P) (PadicHodge.D.S F k' P (eta l 2)) σ₂ σ₃ →
      Conn (loc F P) (PadicHodge.D.S F k' P (eta l 2)) σ₁ σ₃ :=
    fun _ _ _ c c' => ((connEq Q.a Q.gl Q.lg Q.K) 2 l F k' P (eta l 2) _ _ t le fk c).1 _ c'
  have G₁ : IsGeometricallyIrreducibleSet R (Comp R I y₀) := comp_irr fE g u qI tr hy₀
  have cl := TotallyRealModularity.H.l.comp_closed fE (TotallyRealModularity.H.l.pt_rat Q.a fE g u hσ py₀ fun g hg i j => D.rat g hg i j) G₁
  have sub : Comp R I y₀ ⊆ V R I := fun z ⟨Z, zI, _, _, hz⟩ => zI hz
  have y₀Z : y₀ ∈ Comp R I y₀ := by
    obtain ⟨_, Z, zI, gz, hy, -⟩ := G₁.1
    exact ⟨Z, zI, gz, hy, hy⟩
  have dm : ((PerfectRingCohomology.dm 2 F P (eta l 2) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R (Comp R I y₀)) := by
    have := RingHom.ker_isPrime y₀
    obtain ⟨𝔮, h𝔮, hle⟩ := Ideal.exists_minimalPrimes_le (show I ≤ RingHom.ker y₀ from hy₀)
    obtain ⟨W, hW, gW, yW, vW⟩ := PolarisedDeformation.ca1.gd fE h𝔮.1.1 (show y₀ ∈ V R 𝔮 from hle)
    have sb : W ⊆ Comp R I y₀ := fun x hx =>
      ⟨W, fun z hz => show I ≤ RingHom.ker z from h𝔮.1.2.trans (hW hz), gW, yW, hx⟩
    exact (DP 2 l F k' P E ρb R ρ (eta l 2) I sit le fk qI 𝔮 h𝔮).trans
      (PolarisedDeformation.ca1.quotientKrullDim_antitone (le_trans (fun r hr => mem_van.2 fun x hx => mem_van.1 hr x (sb hx)) vW))
  have de : PerfectRingCohomology.dm 2 F P (eta l 2) = 4 + PerfectRingCohomology.deg l F P := by
    obtain ⟨J, qJ, -⟩ := PerfectRingCohomology.boxCrystallineQuotientExists_holds 2 l F P E ρb R ρ 1 sit
    obtain ⟨I₀, q₀, -, -⟩ := BL 2 l F P E ρb R ρ (PerfectRingCohomology.eta l 2) D.fF D.max hl fE lar u F le_rfl D.fF
    have := (PerfectRingCohomology.boxEta 2 l F P E ρb R ρ J I₀ sit qJ q₀).1
    exact this.trans (by norm_num)
  have dm' : ((3 + PerfectRingCohomology.deg l F P + 2 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R (Comp R I y₀)) := by
    rw [de] at dm
    convert dm using 2
    omega
  have hI : dI w (Ine P ⊓ Gal F) R ρ ≤ van R (Comp R I y₀) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    have hgl : g ∈ loc F P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    have ev : ∀ (y : Pt R) τ, IsPt (loc F P) ρ (y : R.R →+* Ql l) τ →
        y (algebraMap _ R.R (eO w E g) * (ρ g).val.det) = eQ w g * (gen τ g).val.det := fun y τ p => by
      have e2 : y (ρ g).val.det = (gen τ g).val.det := by
        have := (y : R.R →+* Ql l).map_det (ρ g).val
        rw [← p g hgl]
        exact this
      rw [map_mul, e2, ← coe_eO_eq_eQ (D.inE g hgl)]
      exact congrArg (· * _) (y.commutes _)
    obtain ⟨k, hk⟩ := PolarisedDeformation.mk1.exists_pow_Gal fk g
    obtain ⟨q, hq, wq⟩ := D.tch.ord
    have l1 : 0 < q := Nat.pos_of_ne_zero fun z => hq (z ▸ dvd_zero l)
    obtain ⟨m, hm⟩ : ∃ m, (k + 1) * q = m + 1 :=
      ⟨(k + 1) * q - 1, (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) l1)).symm⟩
    have hp : g ^ (m + 1) ∈ Ine P ⊓ Gal k' := ⟨pow_mem hg.1 _, by rw [← hm, pow_mul]; exact pow_mem hk _⟩
    have w1 : w (g ^ (m + 1)) = 1 := by
      rw [PolarisedDeformation.mk1.pow_hom D.tch.fz.1 hgl m, ← hm, mul_comm, pow_mul, wq g hgl, one_pow]
    have pw : ∀ y ∈ Comp R I y₀, (y (algebraMap _ R.R (eO w E g) * (ρ g).val.det)) ^ (m + 1) = 1 := fun y hy => by
      obtain ⟨τ, pτ⟩ := pt y
      have sτ := (qI.pts y τ pτ).1 (sub hy)
      have lτ := Q.a.pt_lift fE u.1 pτ
      have rk := lτ.1.mono (loc_mono le)
      have e := PolarisedDeformation.mk1.pow_hom (hom_v D.tch.fz.1 lτ.1.1) hgl m
      rw [ev y τ pτ, ← e]
      have := CD l k' P τ fk D.max hl rk sτ.2 ((Q.L.res 2 l F k' P τ τ t tk (loc_mono le) lτ.1 rk (.refl _ _)).2 _ sτ.1) _ hp
      simpa [eQ, w1] using this
    have cst := eq_one_on_irreducible_of_pow_eq_one G₁ _ (Nat.succ_pos m) pw y₀Z (by rw [ev y₀ σ py₀]; exact D.pnt.det g hg)
    exact mem_van.2 fun y hy => by rw [map_sub, cst y hy, map_one, sub_self]
  obtain ⟨Z₀, G₀, d₀, i₀, hZ₀⟩ := retraction_fixedDet_holds l w E F P ρb R ρ (Comp R I y₀) (3 + PerfectRingCohomology.deg l F P) D.two D.tch D.inE D.fF D.max fE u D.det G₁ dm' hI
  have hZ : Z₀ ⊆ Comp R I y₀ := fun y' hy' => by
    obtain ⟨y, hy, ψ, iψ, h1, eψ⟩ := hZ₀ y' hy'
    obtain ⟨τ, pτ⟩ := pt y
    obtain ⟨τ', pτ'⟩ := pt y'
    have lτ := Q.a.pt_lift fE u.1 pτ
    have lτ' := Q.a.pt_lift fE u.1 pτ'
    have sτ := (qI.pts y τ pτ).1 (sub hy)
    have s := twist_sim hS t lτ.1 lτ'.1 (Q.of_conn t le fk (Conn.refl lτ.1 sτ)) iψ h1
      (fun g hg => (lτ'.2 g hg).trans (lτ.2 g hg).symm) fun g hg => by
        have a := congrArg Units.val (pτ' g hg)
        have b := congrArg Units.val (pτ g hg)
        rw [← a, ← b]
        exact eψ g hg
    have c := conn_S t le fk (eta_reg P fun _ _ => rfl) (fun g hg => (lτ.2 g hg).trans (lτ'.2 g hg).symm) sτ.2 sτ.1 s
    obtain ⟨Z, zI, gz, h0, hyZ⟩ := hy
    exact comp_of_conn fE g u qI hσ py₀ pτ' (tr _ _ _ (conn_of_geometricallyIrreducible Q.a fE g u qI zI gz hyZ h0 pτ py₀) c.symm)
  refine ⟨Z₀, G₀, d₀, i₀, fun y hy τ pτ => ?_⟩
  obtain ⟨Z, zI, gz, h0, hyZ⟩ := cl fun r hr => hy (mem_van.2 fun x hx => mem_van.1 hr x (hZ hx))
  exact Q.of_conn t le fk (conn_of_geometricallyIrreducible Q.a fE g u qI zI gz h0 hyZ py₀ pτ)

theorem teichmullerFamilyAwayFromL_of_finiteInertiaFamily (hKW : TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily) : TotallyRealModularity.Q.TeichmullerFamilyAwayFromL := by
  intro l _ w E F P ρb R ρ σ h hP
  have fd := h.fE
  have hA : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  obtain ⟨e, e0, he⟩ := h.pnt.off hP
  have hIH : ∀ g ∈ Ine P ⊓ Gal F, g ∈ loc F P := fun g hg => ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  obtain ⟨σE, p, hh, hc⟩ := alg.lift_self fd h.pnt.lift.1 fun g hg i j => h.rat g hg i j
  have hs : IsLift E (loc F P) ρb (maximalIdeal (alg.self E fd).R) σE := lift_of h.pnt.lift p hh hc
  obtain ⟨f, hf, -⟩ := h.univ.2 (alg.self E fd) σE hs
  let j : (alg.self E fd).R →ₐ[OE E] Ql l := Algebra.ofId (OE E) (Ql l)
  let y : Pt R := j.comp f
  have hy : ∀ g ∈ loc F P, Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g) = gen σ g := fun g hg => by
    have e1 : Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g) =
      Matrix.GeneralLinearGroup.map (j : (alg.self E fd).R →+* Ql l) (σE g) := by rw [← hf g hg]; rfl
    rw [e1]
    ext a b
    exact congrArg (fun u : GL (Fin 2) (Ol l) => ((u.val a b : Ol l) : Ql l)) (p g hg)
  have hyv : ∀ g ∈ loc F P, (ρ g).val.map y = (gen σ g).val := fun g hg => congrArg Units.val (hy g hg)
  have hp : ∀ g ∈ Ine P ⊓ Gal F, (ρ g ^ e).val.map y = 1 := fun g hg => by
    have h1 : Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g ^ e) = 1 := by
      rw [map_pow, hy g (hIH g hg)]
      have : gen σ g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (σ g) := rfl
      rw [this, ← map_pow, he g hg, map_one]
    exact congrArg Units.val h1
  have htr : ∀ g ∈ Ine P ⊓ Gal F, ∃ o : OE E, y (ρ g).val.trace = (o : Ql l) := fun g hg =>
    ⟨(σE g).val.trace, by
      have h1 : Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g) =
        Matrix.GeneralLinearGroup.map (j : (alg.self E fd).R →+* Ql l) (σE g) := by rw [← hf g (hIH g hg)]; rfl
      have h2 : y (ρ g).val.trace = ((ρ g).val.map y).trace := tr_map (y : R.R →+* Ql l) _
      rw [h2]
      refine (congrArg Matrix.trace (congrArg Units.val h1)).trans ?_
      exact (tr_map (j : (alg.self E fd).R →+* Ql l) _).symm⟩
  obtain ⟨Z, -, hZ, hk, hZp⟩ := hKW l 2 e E F P ρb R ρ y hA fd e0 h.univ hp htr
  have hV : ∀ x ∈ Z, x ∈ V R (van R Z) := fun x hx r hr => mem_van.1 hr x hx
  have hdt : ∀ x ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, x (ρ g).val.det = y (ρ g).val.det := fun x hx g hg => by
    have hm : (ρ (g * g)).val = (ρ g).val * (ρ g).val := by
      rw [h.univ.1.hom g (hIH g hg) g (hIH g hg)]; rfl
    have a := two_det (ρ g).val
    rw [← hm] at a
    have ax := congrArg x a
    have ay := congrArg y a
    simp only [map_mul, map_sub, map_pow, map_ofNat] at ax ay
    rw [(hZp x (hV x hx) g hg).2, (hZp x (hV x hx) _ (mul_mem hg hg)).2, ← ay] at ax
    exact mul_left_cancel₀ two_ne_zero ax
  have hyd : ∀ g ∈ loc F P, y (ρ g).val.det = (gen σ g).val.det := fun g hg => by
    rw [← hyv g hg]; exact (y : R.R →+* Ql l).map_det _
  have hI : dI w (Ine P ⊓ Gal F) R ρ ≤ van R Z := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_van.2 fun x hx => ?_
    rw [map_sub, map_mul, map_one, hdt x hx g hg, hyd g (hIH g hg), AlgHom.commutes]
    refine sub_eq_zero.2 (Eq.trans ?_ (h.pnt.det g hg))
    exact congrArg (· * _) (coe_eO_eq_eQ (h.inE g (hIH g hg)))
  obtain ⟨Z₀, h1, h2, h3, h4⟩ := retraction_fixedDet_holds l w E F P ρb R ρ Z 3 h.two h.tch h.inE h.fF h.max fd h.univ h.det hZ
    (by simpa using hk) hI
  refine ⟨Z₀, h1, by simpa using h2, h3, fun g hg hsg a b => mem_van.2 fun y₀ hy₀ => ?_⟩
  obtain ⟨y₁, hy₁, ψ, -, hψ1, hψ2⟩ := h4 y₀ hy₀
  have hg1 : (gen σ g).val = 1 := by
    have : gen σ g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (σ g) := rfl
    rw [this, hsg, map_one]; rfl
  have e1 : (ρ g).val.map y₁ = 1 := by
    refine unip e0 ?_ ?_ ?_
    · have := (hZp y₁ (hV _ hy₁) g hg).1
      rw [Units.val_pow_eq_pow_val] at this
      exact (map_pow ((y₁ : R.R →+* Ql l).mapMatrix) (ρ g).val e).symm.trans this
    · have t1 : ((ρ g).val.map y₁).trace = y₁ (ρ g).val.trace := (tr_map (y₁ : R.R →+* Ql l) _).symm
      have t2 : y (ρ g).val.trace = ((ρ g).val.map y).trace := tr_map (y : R.R →+* Ql l) _
      rw [t1, (hZp y₁ (hV _ hy₁) g hg).2, t2, hyv g (hIH g hg), hg1]
      simp
    · have t1 : ((ρ g).val.map y₁).det = y₁ (ρ g).val.det := ((y₁ : R.R →+* Ql l).map_det _).symm
      rw [t1, hdt y₁ hy₁ g hg, hyd g (hIH g hg), hg1, Matrix.det_one]
  have e2 := hψ2 g (hIH g hg)
  rw [hψ1 g hg, e1] at e2
  have e3 := congrFun (congrFun e2 a) b
  simp only [Matrix.map_apply] at e3
  simp only [Matrix.sub_apply, map_sub, e3]
  simp [Matrix.one_apply, apply_ite y₀]

end TotallyRealModularity.H.u
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace TotallyRealModularity.Q
theorem retr : TotallyRealModularity.Q.Retr := TotallyRealModularity.H.u.retraction_fixedDet_holds
theorem teichmullerFamilyAtL_of_dimension (hS : PolarisedDeformation.K.Sim) (hB : CrystallineQuotientRingExists PadicHodge.D) (d : H.PotCrystallineLiftingRingDimension) (c : H.CrystallineDeterminant) : TotallyRealModularity.Q.TeichmullerFamilyAtL := TotallyRealModularity.H.u.teichmullerFamilyAtL_basePoint hS hB d c
theorem teichmullerFamilyAwayFromL_holds (k : TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily) : TotallyRealModularity.Q.TeichmullerFamilyAwayFromL := TotallyRealModularity.H.u.teichmullerFamilyAwayFromL_of_finiteInertiaFamily k
end TotallyRealModularity.Q
end
section
open NumberField IsDedekindDomain Filter
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Q
open OpenLevelForms H

section algebra
variable {A H : Type} [Field A] [Group H]

theorem corner (M : H →* GL (Fin 2) A) (h : ∀ σ, (M σ).val 1 0 = 0) :
    ∃ χ : H →* Aˣ, ∀ σ, (M σ).val 1 1 = χ σ := by
  let f : H →* A :=
    { toFun := fun σ => (M σ).val 1 1
      map_one' := by simp
      map_mul' := fun a b => by simp [Matrix.mul_apply, Fin.sum_univ_two, h a] }
  exact ⟨f.toHomUnits, fun σ => (MonoidHom.coe_toHomUnits f σ).symm⟩

theorem split_of (M D : H → Matrix (Fin 2) (Fin 2) A) (Y : Matrix (Fin 2) (Fin 2) A) (hY : Y.det ≠ 0)
    (h : ∀ σ, (M σ) 1 0 = 0) (hd : ∀ σ, (D σ) 0 1 = 0 ∧ (D σ) 1 0 = 0) (e : ∀ σ, M σ * Y = Y * D σ) :
    ∃ b, ∀ σ, (M σ) 0 1 = b * ((M σ) 0 0 - (M σ) 1 1) := by
  have E (σ) (i j) := congrFun (congrFun (e σ) i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at E
  by_cases y : Y 1 1 = 0
  · have y0 : Y 1 0 ≠ 0 := fun y0 => hY (by simp [Matrix.det_fin_two, y, y0])
    refine ⟨-(Y 0 0 / Y 1 0), fun σ => ?_⟩
    have a := E σ 0 0
    have b := E σ 1 0
    simp only [h, (hd σ).2, zero_mul, zero_add, mul_zero, add_zero] at a b
    have d : (D σ) 0 0 = (M σ) 1 1 := (mul_left_cancel₀ y0 (by rw [← b, mul_comm]))
    rw [d] at a
    field_simp
    linear_combination a
  · refine ⟨-(Y 0 1 / Y 1 1), fun σ => ?_⟩
    have a := E σ 0 1
    have b := E σ 1 1
    simp only [h, (hd σ).1, zero_mul, zero_add, mul_zero] at a b
    have d : (D σ) 1 1 = (M σ) 1 1 := (mul_left_cancel₀ y (by rw [← b, mul_comm]))
    rw [d] at a
    field_simp
    linear_combination a
end algebra

section galois
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ} [Fact p.Prime]

theorem odd_bar (g : AlgebraicClosure F ≃ₐ[F] L) {r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField₂ p)} (h : SerreModularityOrdinary.OddBar r) :
    TotOdd (pb g r) := fun φ c hc => by
  refine h (φ.comp (g.symm : L →+* AlgebraicClosure F)) (cg g c) (RingHom.ext fun x => ?_)
  have := DFunLike.congr_fun hc (g.symm x)
  simpa [cg_apply] using this

theorem pow_all (g : AlgebraicClosure F ≃ₐ[F] L) (σ : Gal(L/F)) {ζ : L} {a : ℕ} (hz : IsPrimitiveRoot ζ p)
    (ha : σ ζ = ζ ^ a) (x : AlgebraicClosure F) (hx : x ^ p = 1) : cg g.symm σ x = x ^ a := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := g x) (by rw [← map_pow, hx, map_one])
  have e : σ (g x) = g x ^ a := by rw [← hi, map_pow, ha, ← pow_mul, ← pow_mul, mul_comm]
  rw [cg_apply]
  show g.symm (σ (g x)) = _
  rw [e, map_pow, AlgEquiv.symm_apply_apply]

theorem notSt_of (g : AlgebraicClosure F ≃ₐ[F] L) {r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField₂ p)}
    (h : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], (p : 𝓞 L) ∈ P → ¬ SerreModularityOrdinary.TwistNonsplitAt r P)
    (P : Ideal (𝓞 (AlgebraicClosure F))) (hm : P.IsMaximal) (hp : (p : 𝓞 (AlgebraicClosure F)) ∈ P) :
    NotSt (pb g r) P := by
  intro X hX
  have := hm.isPrime
  have : (tI g P).IsPrime := Ideal.comap_isPrime _ _
  by_contra nb
  refine h (tI g P) (by rw [Ideal.mem_comap, map_natCast]; exact hp) ?_
  have hs (σ : MulAction.stabilizer Gal(L/F) (tI g P)) : cg g.symm σ.1 • P = P := by
    apply tI_injective g
    rw [← cg_smul_tI, cg_symm']
    exact σ.2
  have hr (σ : MulAction.stabilizer Gal(L/F) (tI g P)) : pb g r (cg g.symm σ.1) = r σ := by
    show r (cg g (cg g.symm σ.1)) = _
    rw [cg_symm']
  let M : MulAction.stabilizer Gal(L/F) (tI g P) →* GL (Fin 2) (PadicAlgClResidueField₂ p) :=
    (MulAut.conj X).toMonoidHom.comp (r.comp (Subgroup.subtype _))
  have hM (σ) : M σ = X * r σ * X⁻¹ := rfl
  obtain ⟨χ, hχ⟩ := corner M fun σ => by
    have := (hX _ (hs σ)).1
    rwa [hr] at this
  refine ⟨⟨χ, X, fun σ => ⟨?_, hχ σ, fun ζ a hz ha => ?_⟩⟩, ?_⟩
  · have := (hX _ (hs σ)).1
    rwa [hr] at this
  · have := (hX _ (hs σ)).2 a (pow_all g σ.1 hz ha)
    rw [hr] at this
    rw [this, ← hM, hχ, mul_comm]
  · rintro ⟨k, hk⟩
    refine nb ?_
    obtain ⟨b, hb⟩ := split_of (fun σ => (M σ).val) (fun σ => (k * r σ * k⁻¹).val) (X * k⁻¹).val
      (fun d => (Matrix.isUnit_iff_isUnit_det _).1 (X * k⁻¹).isUnit |>.ne_zero d)
      (fun σ => by
        have := (hX _ (hs σ)).1
        rwa [hr] at this) hk (fun σ => by
        rw [← Units.val_mul, ← Units.val_mul, hM]
        congr 1
        group)
    refine ⟨b, fun τ hτ => ?_⟩
    exact hb (stT g hτ)
end galois

theorem serreBar_transfer (hG : GT.Main) (h : TotallyRealModularity.SerreBar) : SerreModularityOrdinary.SerreBar := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  intro F L _ _ _ _ _ _ p _ hC hz r cont ⟨Y, hY⟩ odd ns ι
  let g : AlgebraicClosure F ≃ₐ[F] L := IsAlgClosure.equiv F (AlgebraicClosure F) L
  obtain ⟨φ, ⟨c, w, o⟩, ev⟩ := h F p (pb g r) ι hC (cyclo_big (L := L) hz)
    ⟨isOpen_ker_pb g cont, Y, fun s hs he => mem_range_pb_of_mem_range g r (hY s hs he)⟩ (odd_bar g odd)
    (fun P hm hp => notSt_of g ns P hm hp)
  have hu : ∀ᶠ v in cofinite, TotallyRealEllipticStatement.UnramifiedAt φ v := ev.mono fun v ⟨c, h, _⟩ => h.1
  refine ⟨φ, ⟨c, fun z hz g => cen_of (fun u hu' => (w u hu').2) z hz g, level_open c.cont o hu,
    fun u hu' => hol' hG c u hu' (w u hu').1⟩, ev.mono fun v ⟨a, he, hc⟩ => ⟨ι a, he.1, he.2, fun Φ => ?_⟩⟩
  have h1 := hc (frT g.symm Φ)
  have e1 : pb g r (frT g.symm Φ).σ = r Φ.σ := by
    show r (cg g (cg g.symm Φ.σ)) = _
    rw [cg_symm']
  rw [e1] at h1
  rw [RingEquiv.symm_apply_apply]
  exact ⟨a.2, h1⟩
end TotallyRealModularity.Q
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Q
open OpenLevelForms H

theorem serreBarAll_transfer (hG : GT.Main) (h : TotallyRealModularity.SerreBarAll) : SerreModularityOrdinary.SerreBarAll := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  intro F L _ _ _ _ _ _ p _ hC hz r cont ⟨Y, hY⟩ odd ι
  let g : AlgebraicClosure F ≃ₐ[F] L := IsAlgClosure.equiv F (AlgebraicClosure F) L
  obtain ⟨φ, ⟨c, w, o⟩, ev⟩ := h F p (pb g r) ι hC (cyclo_big (L := L) hz)
    ⟨isOpen_ker_pb g cont, Y, fun s hs he => mem_range_pb_of_mem_range g r (hY s hs he)⟩ (odd_bar g odd)
  have hu : ∀ᶠ v in cofinite, TotallyRealEllipticStatement.UnramifiedAt φ v := ev.mono fun v ⟨c, h, _⟩ => h.1
  refine ⟨φ, ⟨c, fun z hz g => cen_of (fun u hu' => (w u hu').2) z hz g, level_open c.cont o hu,
    fun u hu' => hol' hG c u hu' (w u hu').1⟩, ev.mono fun v ⟨a, he, hc⟩ => ⟨ι a, he.1, he.2, fun Φ => ?_⟩⟩
  have h1 := hc (frT g.symm Φ)
  have e1 : pb g r (frT g.symm Φ).σ = r Φ.σ := by
    show r (cg g (cg g.symm Φ.σ)) = _
    rw [cg_symm']
  rw [e1] at h1
  rw [RingEquiv.symm_apply_apply]
  exact ⟨a.2, h1⟩
end TotallyRealModularity.Q
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Q
open OpenLevelForms H

section galois
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ} [Fact p.Prime]

theorem range_fin [IsAlgClosure F L] {r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField₂ p)} (h : SerreModularityOrdinary.ContinuousBar r) : Finite r.range := by
  have : IsAlgClosure F L := inferInstance
  have : Algebra.IsIntegral F L := IsAlgClosure.isAlgebraic.isIntegral
  have : Finite (Gal(L/F) ⧸ r.ker) :=
    Subgroup.quotient_finite_of_isOpen r.ker h
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange r).toEquiv

theorem tame_bar (g : AlgebraicClosure F ≃ₐ[F] L) {r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField₂ p)} (fr : Finite r.range)
    {v : HeightOneSpectrum (𝓞 F)}
    (h : (∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver v.asIdeal],
        Nat.Coprime (Nat.card ((P.inertia Gal(L/F)).map r)) p) ∨
      (Ideal.absNorm v.asIdeal : ZMod p) = 1 ∨ (Ideal.absNorm v.asIdeal : ZMod p) = -1) :
    IsTameInertiaOrNormPlusMinusOne (pb g r) v := by
  rcases h with h | h
  · refine .inl ⟨ordCompl[p] (Nat.card r.range),
      Nat.not_dvd_ordCompl Fact.out Nat.card_pos.ne', fun P hP hl σ hσ => ?_⟩
    have : (tI g P).IsPrime := Ideal.comap_isPrime _ _
    have := tI_liesOver g hl
    have hc := h (tI g P)
    have m : r (cg g σ) ∈ ((tI g P).inertia Gal(L/F)).map r :=
      ⟨cg g σ, fun y => cg_smul_sub_mem_tI g hσ y, rfl⟩
    have d2 : Nat.card (((tI g P).inertia Gal(L/F)).map r) ∣ ordCompl[p] (Nat.card r.range) := by
      have := Subgroup.card_dvd_of_le (show ((tI g P).inertia Gal(L/F)).map r ≤ r.range by
        rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
      rw [← Nat.ordProj_mul_ordCompl_eq_self (Nat.card r.range) p] at this
      exact (Nat.Coprime.pow_right _ hc).dvd_of_dvd_mul_left this
    exact orderOf_dvd_iff_pow_eq_one.1 ((Subgroup.orderOf_dvd_natCard _ m).trans d2)
  · refine .inr ?_
    show (Ideal.absNorm v.asIdeal : ZMod p) ^ 2 = 1
    rcases h with h | h <;> simp [h]
end galois

theorem serreBarAny_transfer (hG : GT.Main) (h : TotallyRealModularity.SerreBarAny) : SerreModularityOrdinary.SerreBarAny := by
  intro F L _ _ _ _ _ _ p _ h24 r cont ⟨Y, hY⟩ odd tame ι
  let g : AlgebraicClosure F ≃ₐ[F] L := IsAlgClosure.equiv F (AlgebraicClosure F) L
  obtain ⟨φ, ⟨c, w, o⟩, ev⟩ := h F p (pb g r) ι h24
    ⟨isOpen_ker_pb g cont, Y, fun s hs he => mem_range_pb_of_mem_range g r (hY s hs he)⟩ (odd_bar g odd)
    (fun v hv => tame_bar g (range_fin cont) (tame v hv))
  have hu : ∀ᶠ v in cofinite, TotallyRealEllipticStatement.UnramifiedAt φ v := ev.mono fun v ⟨c, h, _⟩ => h.1
  refine ⟨φ, ⟨c, fun z hz g => cen_of (fun u hu' => (w u hu').2) z hz g, level_open c.cont o hu,
    fun u hu' => hol' hG c u hu' (w u hu').1⟩, ev.mono fun v ⟨a, he, hc⟩ => ⟨ι a, he.1, he.2, fun Φ => ?_⟩⟩
  have h1 := hc (frT g.symm Φ)
  have e1 : pb g r (frT g.symm Φ).σ = r Φ.σ := by
    show r (cg g (cg g.symm Φ.σ)) = _
    rw [cg_symm']
  rw [e1] at h1
  rw [RingEquiv.symm_apply_apply]
  exact ⟨a.2, h1⟩
end TotallyRealModularity.Q
end
end
section
namespace TotallyRealModularity.Q
theorem khareWintenbergerFixedDet_holds : KhareWintenbergerFixedDet := TotallyRealModularity.Q.kw PolarisedDeformation.GreenbergWilesCohomology.obstruction_bound_odd
theorem famSMain : TeichmullerFamilyAtL := TotallyRealModularity.Q.teichmullerFamilyAtL_of_dimension PolarisedDeformation.K.sim BreuilKisin.kisin_potentially_crystalline_lifting_rings H.dimP H.crDet
theorem famWMain : TeichmullerFamilyAwayFromL := TotallyRealModularity.Q.teichmullerFamilyAwayFromL_holds TameTaylorWilesSystems.L.kWloc
theorem ptLMain : PtL := TotallyRealModularity.Q.ptL H.kummerUnitExtensionsCrystalline_holds H.crystallineCharacterUnramQuadratic_holds₂ H.crDet
theorem locVMain : FiniteInertiaPointOrSteinbergFamily := TotallyRealModularity.Q.finiteInertiaPointOrSteinbergFamily_holds TotallyRealModularity.minEx
theorem finCMain : H.FinitenessOverCMField := H.finitenessOverCMField_of_lifting (UnitaryTraceFormula.spec_of TwistedTraceFormula.spec) H.hsb
theorem fontaineMazurAnyRamification_holds : G.FontaineMazurAnyRamification G.cT := G.fontaineMazurAnyRamification_of_potential_automorphy 24 G.cT (by norm_num) TotallyRealModularity.D.residualPotentialAutomorphy_finiteField_cyclotomicIndex
theorem liftMain : Lift := liftOf khareWintenbergerFixedDet_holds famSMain famWMain ptLMain locVMain finCMain G.lgK TotallyRealModularity.D.residualPotentialAutomorphy_finiteField
end TotallyRealModularity.Q
namespace TotallyRealModularity
theorem serreBar : SerreBar := Q.serreOf Q.liftMain Q.fontaineMazurAnyRamification_holds D.largeImageCriterion_holds G.lgK H.twU SerreNebentypus.nebentypusFormOfModel_holds weightTwoIffInfinitesimalCharacter_holds mdlEx
theorem serreBarB : SerreModularityOrdinary.SerreBar := Q.serreBar_transfer GT.main serreBar
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem serreBarAll : SerreBarAll :=
  Q.serreAllOf (Q.lift2Of Q.khareWintenbergerFixedDet_holds Q.famSMain Q.famWMain Q.ptLMain (Q.ptTOf2 Q.blochKatoExponential_holds Q.kummerLocalCohomologyValuation_holds) Q.locVMain Q.finCMain
    G.lgK D.residualPotentialAutomorphy_finiteField) Q.fontaineMazurAnyRamification_holds D.largeImageCriterion_holds H.twU SerreNebentypus.nebentypusFormOfModel_holds weightTwoIffInfinitesimalCharacter_holds mdlEx
theorem serreBarAllB : SerreModularityOrdinary.SerreBarAll := Q.serreBarAll_transfer GT.main serreBarAll
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem serreBarAny : SerreBarAny :=
  Q.serreAnyOf (Q.liftTOf Q.khareWintenbergerFixedDet_holds Q.famSMain Q.famWMain Q.ptLMain (Q.ptTOf2 Q.blochKatoExponential_holds Q.kummerLocalCohomologyValuation_holds) (Q.localPointsFiniteInertiaImplication_holds TotallyRealModularity.minEx)
    Q.finCMain G.lgK D.residualPotentialAutomorphy_finiteField) D.fontaineMazur_oddWeight_finiteField D.largeImageCriterion_holds G.lgK H.twU SerreNebentypus.nebentypusFormOfModel_holds weightTwoIffInfinitesimalCharacter_holds mdlEx
theorem serreBarAnyB : SerreModularityOrdinary.SerreBarAny := Q.serreBarAny_transfer GT.main serreBarAny
end TotallyRealModularity
end
