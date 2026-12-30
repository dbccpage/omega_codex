import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter ArtinSoluble
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.ClassicalPointsDense
open ArtinGalois.Fam

theorem exists_dvd {S T : Type} [CommRing S] [IsDomain S] [CommRing T] [IsDomain T] (ι : S →+* T) (hι : ι.IsIntegral) (a : T)
    (ha : a ≠ 0) : ∃ s : S, s ≠ 0 ∧ a ∣ ι s := by
  let _ : Algebra S T := ι.toAlgebra
  exact (IsIntegral.isAlgebraic (hι a)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)

theorem exists_lift {S T K : Type} [CommRing S] [CommRing T] [Field K] [IsAlgClosed K] (ι : S →+* T)
    (hinj : Function.Injective ι) (hι : ι.IsIntegral) (f : S →+* K) :
    ∃ x : T →+* K, x.comp ι = f := by
  let _ : Algebra S T := ι.toAlgebra
  have : Algebra.IsIntegral S T := ⟨hι⟩
  let P := RingHom.ker f
  have hP : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := T) P ⊥
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot (algebraMap S T)).1 hinj]; exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  have : IsDomain (T ⧸ Q) := Ideal.Quotient.isDomain Q
  have : IsDomain (S ⧸ P) := Ideal.Quotient.isDomain P
  let _ : Algebra (S ⧸ P) K := (RingHom.kerLift f).toAlgebra
  have : FaithfulSMul (S ⧸ P) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  have : FaithfulSMul (S ⧸ P) (T ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab => by
    induction a using Quotient.inductionOn' with
    | h a =>
      induction b using Quotient.inductionOn' with
      | h b =>
        refine Ideal.Quotient.eq.2 ?_
        have hab' : Ideal.Quotient.mk Q (algebraMap S T a) = Ideal.Quotient.mk Q (algebraMap S T b) := hab
        rw [Ideal.Quotient.eq, ← map_sub] at hab'
        rw [show P = Q.comap (algebraMap S T) from hQP.symm]
        exact hab'
  have : Algebra.IsIntegral (S ⧸ P) (T ⧸ Q) := Algebra.IsIntegral.tower_top S
  have : Algebra.IsAlgebraic (S ⧸ P) (T ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (S ⧸ P) (T ⧸ Q) := FaithfulSMul.to_isTorsionFree (R := S ⧸ P) (A := T ⧸ Q)
  have : Module.IsTorsionFree (S ⧸ P) K := FaithfulSMul.to_isTorsionFree (R := S ⧸ P) (A := K)
  let ψ : T ⧸ Q →ₐ[S ⧸ P] K := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun s => ψ.commutes (Ideal.Quotient.mk P s)⟩

variable {B : Base} {D : Datum B} {c : Coef B}

theorem inW_of (w : WeightGroup D) : inW D c (ArtinSoluble.Iwasawa.of c.O w) = ArtinSoluble.Iwasawa.of c.O (w, (1 : Dg D)) := by
  show Iwasawa.push c.O _ (Iwasawa.mapCoeff _ (RingHom.id c.O) (Iwasawa.of c.O w)) = _
  rw [Iwasawa.mapCoeff_of, Iwasawa.push_of]
  rfl

theorem inW_algebraMap_eq (o : c.O) : inW D c (algebraMap c.O _ o) = algebraMap c.O _ o := by
  show Iwasawa.push c.O _ (Iwasawa.mapCoeff _ (RingHom.id c.O) (algebraMap c.O _ o)) = _
  rw [Iwasawa.mapCoeff_algebraMap]
  exact AlgHom.commutes _ _

theorem isTo_alg {b : FiniteOrderDiamondBase D c} {f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c'} (hf : b.IsTo f) (o : c.O) :
    f (algebraMap c.O _ o) = algebraMap b.c'.O _ (Coef.inc b.le o) := by
  rw [← inW_algebraMap_eq o, ← RingHom.comp_apply, hf.1, Iwasawa.mapCoeff_algebraMap]

theorem isTo_of {b : FiniteOrderDiamondBase D c} {f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c'} (hf : b.IsTo f) (g : WeightGroup D × Dg D) :
    f (ArtinSoluble.Iwasawa.of c.O g) = ArtinSoluble.Iwasawa.of b.c'.O g.1 * algebraMap b.c'.O _ (b.δ g.2 : b.c'.O) := by
  have : g = (g.1, 1) * (1, g.2) := by simp
  conv_lhs => rw [this, map_mul, map_mul, hf.2, ← inW_of, ← RingHom.comp_apply, hf.1, Iwasawa.mapCoeff_of]

end ArtinGaloisProofs.ClassicalPointsDense

open ArtinGalois.Fam ArtinGaloisProofs.ClassicalPointsDense in
theorem ArtinGalois.Fam.F11_one.pDense_holds : ArtinGalois.Fam.F11_one.PDense := by
  unfold ArtinGalois.Fam.F11_one.PDense
  intro _ hH
  obtain ⟨hUp, hO, hS, hD, hF, -, -⟩ := hH
  unfold ArtinGalois.Fam.AllF
  intro B D c 𝔊 φ0 𝓕 b Z hZ h hh
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, -, hJ, -⟩, -, happ, -⟩ := hP
  obtain ⟨⟨_, _, -⟩, -⟩ := hO B b.c'
  obtain ⟨⟨_, _, -, -, huO, -, ⟨_, _, hcW, hmW, -, -⟩⟩, -⟩ := hO B c
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW := hcW
  have : PComplete B.p c.WW := by
    refine PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) ?_
    rw [← hmW, show (B.p : c.WW) = oW c (B.p : c.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu => (ArtinGaloisProofs.F8_zero.norm_p_lt c).ne ((huO _).1 hu))
  have : PComplete B.p c.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO c
  have : PComplete B.p b.c'.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO b.c'
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c).1
  obtain ⟨eP⟩ : Nonempty ((WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin (m + D.r) → ℤ_[B.p])) :=
    ArtinGaloisProofs.F8_zero.exists_torusEquiv eW
  have : IsFiniteZpModule B.p (WeightGroup D) := ArtinGaloisProofs.F8_zero.zpFinite eW
  have : IsFiniteZpModule B.p (WeightGroup D × Dg D) := ArtinGaloisProofs.F8_zero.zpFinite eP
  have : IsDomain (WeightIwasawaAlgebra D b.c') := (Iwasawa.coords b.c'.O eW).toRingEquiv.toMulEquiv.isDomain _
  obtain ⟨f, hf, -⟩ := (hS B D c).2.2.2.2.2.1 b
  obtain ⟨a, haJ, ha⟩ := (hJ (FractionRing Z.Z) ((algebraMap Z.Z _).comp Z.ρ)).1 hZ.2
  have hbinj : Function.Injective (algebraMap Z.Z Z.bar) :=
    FaithfulSMul.algebraMap_injective Z.Z (integralClosure Z.Z (FractionRing Z.Z))
  have ha' : Z.bT a ≠ 0 := fun h0' => ha (by
    show algebraMap Z.Z _ (Z.ρ a) = 0
    rw [hbinj (h0'.trans (map_zero _).symm), map_zero])
  have hint : Z.bB.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.Finite.to_isIntegral (RingHom.finite_algebraMap.2 Z.fin))
      (Algebra.IsIntegral.isIntegral (R := Z.Z) (A := Z.bar))
  obtain ⟨k, hk, hdvd⟩ := exists_dvd Z.bB hint (h * Z.bT a) (mul_ne_zero hh ha')
  let P := Iwasawa.pushEquiv (A := b.c'.O) eW
  obtain ⟨ev, hevA, hevG, hevk⟩ := (hD B b.c' m).1 (P k) ((map_ne_zero_iff _ P.injective).2 hk)
  let F : WeightIwasawaAlgebra D b.c' →+* Ql B.p := ev.comp P.toRingEquiv.toRingHom
  have hFA : ∀ o : b.c'.O, F (algebraMap b.c'.O _ o) = o := fun o => (congrArg ev (P.commutes o)).trans (hevA o)
  have hFG : ∀ g, IsOfFinOrder (F (Iwasawa.of b.c'.O g)) := fun g => by
    have : P (Iwasawa.of b.c'.O g) = Iwasawa.of b.c'.O (eW g) := Iwasawa.push_of _ g
    show IsOfFinOrder (ev (P _))
    rw [this]; exact hevG _
  obtain ⟨μ, hμ, hμF⟩ := ArtinGaloisProofs.F8_zero.exists_fin_char (RingHom.id (Ql B.p)) eW F hFG
  let δ : Dg D →* (Ql B.p)ˣ := (Units.map (Oof B b.c'.Ep).subtype.toMonoidHom).comp b.δ
  let θ : WeightGroup D × Dg D →* (Ql B.p)ˣ := μ.comp (MonoidHom.fst _ _) * δ.comp (MonoidHom.snd _ _)
  obtain ⟨M₁, hM₁, hμ1⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  obtain ⟨M₂, hM₂, hδ1⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  have hθM : θ ^ (M₁ * M₂) = 1 := MonoidHom.ext fun g => by
    have x1 : μ g.1 ^ M₁ = 1 := DFunLike.congr_fun hμ1 g.1
    have x2 : δ g.2 ^ M₂ = 1 := by
      show Units.map _ (b.δ g.2) ^ M₂ = 1
      rw [← map_pow, show b.δ g.2 ^ M₂ = 1 from DFunLike.congr_fun hδ1 g.2, map_one]
    show (μ g.1 * δ g.2) ^ (M₁ * M₂) = 1
    rw [mul_pow, pow_mul, x1, one_pow, mul_comm M₁ M₂, pow_mul, x2, one_pow, mul_one]
  have hθ : IsOfFinOrder θ := isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.mul_pos hM₁ hM₂, hθM⟩
  obtain ⟨χ, hχ, fS, hfS, hfSG⟩ := ArtinGaloisProofs.F8_zero.exists_char_point (c := c) hS θ hθ
  have hFf : F.comp f = fS := by
    have hG : ∀ g, F (f (Iwasawa.of c.O g)) = θ g := fun g => by
      rw [isTo_of hf, map_mul, hFA]
      show F (Iwasawa.of b.c'.O g.1) * _ = (μ g.1 : Ql B.p) * δ g.2
      rw [show F (Iwasawa.of b.c'.O g.1) = (μ g.1 : Ql B.p) from (hμF g.1).symm]
      rfl
    refine ArtinGaloisProofs.F8_zero.ringHom_ext_open
      (ArtinGaloisProofs.F8_zero.kerOpenSubgroup θ (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow eP (Nat.mul_pos hM₁ hM₂) θ hθM)) (fun g hg => ?_)
      (fun o => ?_) fun g => (hG g).trans (hfSG g).symm
    · show F (f _) = 1
      rw [hG g, show θ g = 1 from hg, Units.val_one]
    · show F (f _) = _
      rw [isTo_alg hf, hFA]
      exact (hfS.1 o).symm
  obtain ⟨y, hy⟩ := exists_lift Z.bB (hbinj.comp Z.inj) hint F
  have hne : y (h * Z.bT a) ≠ 0 := fun h0' => by
    obtain ⟨q, hq⟩ := hdvd
    refine hevk ((RingHom.congr_fun hy k).symm.trans ?_)
    rw [RingHom.comp_apply, hq, map_mul, h0', zero_mul]
  rw [map_mul] at hne
  have hgood : C.Good ((y.comp Z.bT).comp 𝓕.π) := (hJ (Ql B.p) (y.comp Z.bT)).2 ⟨a, haJ, right_ne_zero_of_mul hne⟩
  have hev : EvSr χ (y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A))) := by
    have : y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)) = fS := RingHom.ext fun s => by
      rw [← hFf, ← hy]
      exact congrArg (fun z => y (algebraMap Z.Z Z.bar z)) (hZ.1 f hf s)
    rw [this]; exact hfS
  obtain ⟨Fs, hlim, hinv⟩ := (happ χ (y.comp Z.bT) ⟨hgood, hχ, hev⟩).1
  exact ⟨χ, y, Fs, ⟨fun o => (RingHom.congr_fun hy _).trans (hFA o), hgood, hχ, hev, hlim,
    hinv.mono fun _ hn => hn.2⟩, left_ne_zero_of_mul hne⟩
