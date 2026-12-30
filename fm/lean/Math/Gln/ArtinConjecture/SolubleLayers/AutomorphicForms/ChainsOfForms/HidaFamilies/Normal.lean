import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaFactors
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FlatnessAndConductor
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.HeightOne
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ResidualReducedness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Reducedness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.HypersurfaceReducedness
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.TensorProducts
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.NormalisationFinite
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebras.NoetherianNormal
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
noncomputable section
namespace ArtinSoluble.X.ZV.Hida
open NumberField Filter ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.ZW (Reached)
open scoped TensorProduct
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}

open ArtinGalois.FA in
theorem TensorNormality.normal2 : NormalDomainTensorNormal :=
  have f := powerSeriesExtensionFlat_holds
  have r := faithfulReducedOfFlat_holds f
  normalityOfFaithfulReduced_holds f r (conductorOfFlat_holds f) (valuativeOfFlatHeightOneReduced_holds f (heightOneReducedOfCoprimeCase_holds r (charPReducedOfFlat_holds f) (coprimeKernelReducedOfFaithful_holds r)))

open Polynomial in
theorem TensorNormality.closed {R S : Type} [CommRing R] [IsIntegrallyClosed R] [CommRing S] [IsDomain S] (f : R →+* S) (surj : Function.Surjective f)
    {e : R} (one : f e = 1) (ker : ∀ x, f x = 0 → e * x = 0) : IsIntegrallyClosed S := by
  have le (x : nonZeroDivisors R) : f x ∈ nonZeroDivisors S := mem_nonZeroDivisors_of_ne_zero fun z => by simp [x.2.2 e (ker x z)] at one
  have ex (R : Type) [CommRing R] : ∃ (K : Type) (_ : CommRing K) (_ : Algebra R K), IsFractionRing R K := ⟨FractionRing R, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨⟨K, _, _, _⟩, L, _, _, _⟩ := And.intro (ex R) (ex S)
  obtain ⟨F, mk, alg⟩ : ∃ F : K →+* L,
      (∀ x (s : nonZeroDivisors R), F (IsLocalization.mk' K x s) = IsLocalization.mk' L (f x) (⟨f s, le s⟩ : nonZeroDivisors S)) ∧
      F.comp (algebraMap R K) = (algebraMap S L).comp f :=
    have le : nonZeroDivisors R ≤ (nonZeroDivisors S).comap f := fun x m => le ⟨x, m⟩
    ⟨IsLocalization.map L f le, IsLocalization.map_mk' le, IsLocalization.map_comp le⟩
  rw [isIntegrallyClosed_iff L]
  rintro x ⟨P, mP, z⟩
  obtain ⟨Q, rfl, -, mon⟩ := lifts_and_degree_eq_and_monic ((mem_lifts P).2 (map_surjective f surj P)) mP
  obtain ⟨u, s, rfl⟩ : ∃ (u : R) (s : nonZeroDivisors R), F (IsLocalization.mk' K (u * e) s) = x := by
    obtain ⟨u, ⟨s, m⟩, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors S) x
    obtain ⟨⟨u, rfl⟩, s, rfl⟩ := And.intro (surj u) (surj s)
    refine ⟨u, ⟨s * e + (1 - e), mem_nonZeroDivisors_iff_right.2 fun y k => ?_⟩, by simp [mk, one]⟩
    linear_combination k + (1 - s) * ker y (m.2 _ (by simpa [one] using congrArg f k))
  rw [eval₂_map, ← alg, ← hom_eval₂] at z
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := R) (x := IsLocalization.mk' K (u * e) s) ⟨(Polynomial.X : Polynomial R) * Q, by exact monic_X.mul mon, by
    rw [eval₂_mul, eval₂_X]
    generalize Q.eval₂ (algebraMap R K) _ = y at z ⊢
    obtain ⟨v, t, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) y
    rw [mk, IsLocalization.mk'_eq_iff_eq_mul, zero_mul, IsFractionRing.to_map_eq_zero_iff] at z
    rw [← IsLocalization.mk'_mul, mul_assoc, ker v z, mul_zero, IsLocalization.mk'_zero]⟩
  exact ⟨f y, (RingHom.congr_fun alg y).symm.trans (congrArg F hy)⟩

theorem TensorNormality.fac (R : Type) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [IsReduced R] [IsIntegrallyClosed R] : Nonempty (ArtinGalois.HidaFactorExtension.HidaFac R) := by
  have := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  obtain ⟨_ | n, ⟨P⟩⟩ := Finite.exists_equiv_fin (minimalPrimes R)
  · exact (P (Ideal.nonempty_minimalPrimes bot_ne_top).some).elim0
  replace P := P.symm
  have pr (i) : (P i).1.IsPrime := (P i).2.1.1
  let f (i) := Ideal.Quotient.mk (P i).1
  have inj {x y} (h : ∀ i, f i x = f i y) : x = y := sub_eq_zero.1 <| IsNilpotent.eq_zero <| (Ideal.sInf_minimalPrimes (I := ⊥)).le <|
    Ideal.mem_sInf.2 fun Q m => by simpa using Ideal.Quotient.eq.1 (h (P.symm ⟨Q, m⟩))
  have ex (i) : ∃ a, f i a ≠ 0 ∧ ∀ j ≠ i, f j a = 0 := by
    obtain ⟨a, m, k⟩ := SetLike.not_le_iff_exists.1 fun h : (Finset.univ.erase i).inf (P · |>.1) ≤ (P i).1 =>
      let ⟨j, m, le⟩ := (pr i).inf_le'.1 h
      Finset.ne_of_mem_erase m (P.injective (Subtype.ext (le.antisymm ((P i).2.2 (P j).2.1 le))))
    exact ⟨a, by simpa [f, Ideal.Quotient.eq_zero_iff_mem] using And.intro k m⟩
  have surj (i) : Function.Surjective (f i) := Ideal.Quotient.mk_surjective
  clear_value f
  choose a ne z using ex
  obtain ⟨s, hs⟩ : ∃ s, ∀ i, f i s = f i (a i) := ⟨∑ i, a i, fun i => (map_sum ..).trans (Fintype.sum_eq_single i fun j n => z j i n.symm)⟩
  have m : s ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_right.2 fun x e => inj fun i => by simpa [hs, ne] using congrArg (f i) e
  have ex (i) : ∃ e, ∀ j, f j e = if j = i then 1 else 0 := by
    obtain ⟨e, h⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := R) (x := IsLocalization.mk' (FractionRing R) (a i) ⟨s, m⟩)
      ⟨.X ^ 2 - .X, by monicity!, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, sub_eq_zero, sq, ← IsLocalization.mk'_mul]
        refine IsLocalization.mk'_eq_of_eq (inj fun j => ?_)
        obtain n | rfl := ne_or_eq j i; exacts [by simp [z i j n], by simp [hs, mul_assoc]]⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at h
    refine ⟨e, fun j => mul_right_cancel₀ (ne j) ?_⟩
    rw [← hs, ← map_mul, IsFractionRing.injective R _ h]
    obtain n | rfl := ne_or_eq j i; exacts [by simp [z i j n, n], by simp [hs]]
  choose e he using ex
  have (i : Fin (n + 1)) := closed (f i) (surj i) (e := e i) (by simp [he]) fun x z => inj fun j => by
    obtain n | rfl := ne_or_eq j i; exacts [by simp [he, n], by simp [z]]
  refine ⟨{ n, Λ i := R ⧸ (P i).1, q := .ofBijective (RingHom.pi f) ⟨fun _ _ h => inj (congrFun h), fun y => ?_⟩ }⟩
  choose x hx using fun i => surj i (y i)
  exact ⟨∑ i, e i * x i, funext fun j => by simp [he, hx]⟩

open IsLocalRing in
theorem TensorNormality.tensor {O W : Type} (R S T : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W] (f : O →+* W)
    (h : (maximalIdeal O).map f = maximalIdeal W) [CommRing R] [CommRing S] [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra R S] [Algebra R T]
    [Module.Finite R T] (inj : Function.Injective (algebraMap R T)) {d} (u : R ≃+* MvPowerSeries (Fin d) O) (v : S ≃+* MvPowerSeries (Fin d) W)
    (e : ∀ r, v (algebraMap R S r) = MvPowerSeries.map f (u r)) : Nonempty (ArtinGalois.HidaFactorExtension.HidaFac (T ⊗[R] S)) := by
  have := isNoetherianRing_of_ringEquiv _ v.symm
  have := IsNoetherianRing.of_finite S (S ⊗[R] T)
  have := isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm R S T).toRingEquiv
  have : IsDomain S := v.toMulEquiv.isDomain_iff.2 (NoZeroDivisors.to_isDomain _)
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R T S inj fun x y k =>
    u.injective (ArtinGaloisProofs.TensorPowerSeriesReduced.map_inj f (ArtinGaloisProofs.TensorPowerSeriesReduced.f_inj O W f h) d (by rw [← e, k, e]))
  let _ := ((algebraMap R T).comp u.symm.toRingHom).toAlgebra
  have k (r) : algebraMap _ T (u r) = algebraMap R T r := congrArg (algebraMap R T) (u.symm_apply_apply r)
  have := Module.Finite.of_equiv_equiv u (.refl T) (RingHom.ext k)
  have := (faithfulSMul_iff_algebraMap_injective (MvPowerSeries (Fin d) O) T).2 (inj.comp u.symm.injective)
  let _ := (MvPowerSeries.map (σ := Fin d) f).toAlgebra
  obtain ⟨_, _⟩ := normal2 O W f h d T
  obtain ⟨E, -⟩ := ArtinGaloisProofs.F8_zero.exists_tensorEquiv u v k fun r => (e r).symm
  have := IsIntegrallyClosed.of_equiv E.symm
  have := isReduced_of_injective E E.injective
  exact fac _

open IsLocalRing in
theorem TensorNormality.iwasawa {O W G : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W] (f : O →+* W)
    (h : (maximalIdeal O).map f = maximalIdeal W) [CommGroup G] [TopologicalSpace G] {p m : ℕ} [Fact p.Prime] [IsFiniteZpModule p G] [PComplete p O]
    (e : G ≃ₜ* Multiplicative (Fin m → ℤ_[p])) (nor : IsNoetherianRing (Iwasawa O G) ∧ IsIntegrallyClosed (Iwasawa O G)) (Z : Type) [CommRing Z] [IsDomain Z]
    [Algebra (Iwasawa O G) Z] (fin : Module.Finite (Iwasawa O G) Z) (inj : Function.Injective (algebraMap (Iwasawa O G) Z))
    (g : Iwasawa O G →+* integralClosure Z (FractionRing Z)) (eq : g = (algebraMap Z _).comp (algebraMap _ Z)) :
    Nonempty (ArtinGalois.HidaFactorExtension.HidaFac (Via g ⊗[Iwasawa O G] Via (Iwasawa.mapCoeff G f))) := by
  obtain ⟨_, _⟩ := nor
  have : PComplete p W := .of_mem (maximalIdeal W) (by rw [← h, ← map_natCast f]; exact Ideal.mem_map_of_mem f (PComplete.mem_maximalIdeal p O))
  have : IsDomain (Iwasawa O G) := by exact (Iwasawa.coords O e).toMulEquiv.isDomain _
  have : CharZero (Iwasawa O G) := by exact RingHom.charZero (Iwasawa.aug O G : Iwasawa O G →+* O)
  have := (faithfulSMul_iff_algebraMap_injective (Iwasawa O G) Z).2 inj
  have : Module.Finite (Iwasawa O G) (Via g) := by subst eq; exact ArtinGaloisProofs.NormalisationBaseChange.bar_finite (B := Iwasawa O G) (Z := Z)
  have : IsDomain (Via g) := inferInstanceAs (IsDomain (integralClosure Z (FractionRing Z)))
  have : IsIntegrallyClosed (Via g) := by exact integralClosure.isIntegrallyClosedOfFiniteExtension (R := Z) (FractionRing Z) (L := FractionRing Z)
  have i : Function.Injective g := by rw [eq]; exact (FaithfulSMul.algebraMap_injective Z (integralClosure Z (FractionRing Z))).comp inj
  have k := Iwasawa.coords_mapCoeff e f
  generalize Iwasawa.coords O e = u, Iwasawa.coords W e = v, Iwasawa.mapCoeff G f = F at k ⊢
  exact tensor (Iwasawa O G) (Via F) (Via g) f h i u.toRingEquiv v.toRingEquiv k

theorem normal {T : Type} [CommRing T] (Z : ArtinGalois.Fam.Over b T) : Nonempty (ArtinGalois.HidaFactorExtension.HidaFac (Z.ext (integersToCompletedUnramified b.c'))) := by
  obtain ⟨⟨_, _, _, _, -, ⟨_, _, _, h, -⟩, -⟩, -⟩ := coefficientRingProperties_holds J b.c'
  obtain ⟨-, -, _⟩ := ArtinGaloisProofs.IwasawaAlgebraNormality.o_facts J b.c'
  obtain ⟨_, m, ⟨e⟩⟩ := ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D
  exact TensorNormality.iwasawa (integersToCompletedUnramified b.c') h e (ArtinGaloisProofs.IwasawaAlgebraNormality.normFin J D b.c') Z.Z Z.fin Z.inj Z.bB rfl

end ArtinSoluble.X.ZV.Hida
