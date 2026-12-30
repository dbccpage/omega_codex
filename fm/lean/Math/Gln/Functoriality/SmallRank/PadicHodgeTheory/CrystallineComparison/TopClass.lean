import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.EtaleCharts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.KummerClass
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement
import Gln.Functoriality.SmallRank.Schemes.TopForms.LogarithmicDerivations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.AlternatingForms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.Main
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.KoszulComplexes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.WittQuotients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.ExtDimensionShifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.IntegralBase
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.FreeSheaves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.InverseLimits
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChangeOfCategory
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.FreePerfectAlgebras
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.CohomologyOfSums
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.AcyclicModels
section

open CategoryTheory CategoryTheory.Abelian Function PadicHodge Ideal AlgebraicGeometry UnitarySimilitudeShimura
open scoped TensorProduct
namespace PerfectRingCohomology.K
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d n : ℕ}
section
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
theorem Lt_Frm (φ : R →ₐ[R₀] R') (τ : (⋀[R']^d Ω[R'⁄R₀]) →ₗ[R₀] R₀)
    (h : ∀ w (v : Fin d → R), τ (form R₀ (φ w) fun i => φ (v i)) = 0) (c : ℕ) (m : Fr ι d R) :
    TraceFormOnFormalSums ι τ ((p : IntegralBaseChange ι R') ^ c • Frm ι φ m) = 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => simp only [map_add, smul_add, h, h', add_zero]
  | single v x =>
    rw [Frm_single, Finsupp.smul_single, Lt_single, smul_eq_mul, Lb_p]
    refine mul_eq_zero_of_right _ ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b h h' => simp only [map_add, h, h', add_zero]
    | tmul o w =>
      have : IntegralBaseChange.map ι φ (o ⊗ₜ w) = o ⊗ₜ φ w := by
        change (o ⊗ₜ[R₀] (1 : R')) * ((1 : Oι ι) ⊗ₜ[R₀] φ w) = _
        simp
      rw [this, Lb_tmul]
      exact (congrArg (· • o) (h w v)).trans (zero_smul _ _)
variable {X : SmallScheme₃} (f : X ⟶ Sp R₀)
variable (n) in
def VanishingClasses (v : Sp R ⟶ X) (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) (τ : (⋀[R]^d Ω[R⁄R₀]) →ₗ[R₀] R₀) (c : ℕ) :
    AddSubgroup (FunctorExtGroup (FreeAbelianFunctor.obj (fib ι f v)) (CategoryOfElements.π (pt ι f) ⋙ TestRingModPowFunctor p n) d) where
  carrier := {z | ∃ t m, Θ (ηv ι f v hv) n d t = z ∧ Ψ ι n m = (p : IntegralBaseChange ι R) ^ c • ΘR ι R n d t ∧
    ∀ c' : ℕ, TraceFormOnFormalSums ι τ ((p : IntegralBaseChange ι R) ^ c' • m) = 0}
  zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨t, m, rfl, a, b⟩ ⟨t', m', rfl, a', b'⟩
    exact ⟨t + t', m + m', map_add _ _ _, by simp only [map_add, smul_add, a, a'],
      fun c => by simp only [map_add, smul_add, b, b', add_zero]⟩
  neg_mem' := by
    rintro _ ⟨t, m, rfl, a, b⟩
    exact ⟨-t, -m, map_neg _ _, by simp only [map_neg, smul_neg, a],
      fun c => by simp only [map_neg, smul_neg, b, neg_zero]⟩
theorem pb_fibMap_mem_Fa (v : Sp R ⟶ X) (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) (v' : Sp R' ⟶ X) (hv')
    (φ : R →ₐ[R₀] R') (e : spectrumMap₂ φ.toRingHom ≫ v = v')
    (τ : (⋀[R']^d Ω[R'⁄R₀]) →ₗ[R₀] R₀) (h : ∀ w (v : Fin d → R), τ (form R₀ (φ w) fun i => φ (v i)) = 0)
    {c : ℕ}
    (hS : ∀ {R₀ : Type} [CommRing R₀]
      (ι : R₀ →+* PadicComplexIntegers₃ p) {R : Type} [CommRing R] [Algebra R₀ R], LCh R₀ R d →
      ∀ n (z : AffineModPowCohomology ι R n d), ∃ m, Ψ ι n m = (p : IntegralBaseChange ι R) ^ c • z) (hl : LCh R₀ R d) (y) :
    FunctorExtGroup.pb (FreeAbelianFunctor.map (ChartCoverNerve.fibMap ι φ.toRingHom e)) y ∈ VanishingClasses ι n f v' hv' τ c := by
  obtain ⟨t, rfl⟩ := (Θ_bij (ηv_tot ι f v hv) n d).2 y
  obtain ⟨m, hm⟩ := hS ι hl n (ΘR ι R n d t)
  refine ⟨FunctorExtGroup.pb (FreeAbelianFunctor.map (ptM ι φ)) t, Frm ι φ m, theta_pullback (ηv ι f v hv) (ηv ι f v' hv') (ptM ι φ)
    (ChartCoverNerve.fibMap ι φ.toRingHom e) (by
      refine NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun y => ?_)
      first
        | exact Subtype.ext (RingHom.ext fun _ => rfl)
        | exact Subtype.ext (RingHom.ext fun a => Eq.trans (b := y.1 (φ a)) rfl rfl)
        | (apply Subtype.ext; apply RingHom.ext; intro a; change y.1 (φ a) = y.1 (φ a); rfl)
        | with_unfolding_all rfl) d t, ?_, fun c => Lt_Frm ι φ τ h c m⟩
  rw [← ρ_Ψ, hm, map_smulₛₗ, mp, thetaAffine_pullback]
theorem Fa_conclusion_of_dvd_Lt_of_DCl (v : Sp R ⟶ X) (hv) (τ : (⋀[R]^d Ω[R⁄R₀]) →ₗ[R₀] R₀) {c c' k : ℕ} (w : R) (T : Fin d → R)
    (hI : ∀ {R₀ : Type} [CommRing R₀]
      (ι : R₀ →+* PadicComplexIntegers₃ p) {R : Type} [CommRing R] [Algebra R₀ R], LCh R₀ R d →
      ∀ (τ : (⋀[R]^d Ω[R⁄R₀]) →ₗ[R₀] R₀) n (m : Fr ι d R), Ψ ι n m = 0 →
        (p : Oι ι) ^ n ∣ TraceFormOnFormalSums ι τ ((p : IntegralBaseChange ι R) ^ c' • m)) (hl : LCh R₀ R d) {z}
    (hz : IsBoundaryWedgeClass (ElementsCoefficients (pt ι f) n) (h := fib ι f v) (fun _ y => y.1 w) (fun _ y i => y.1 (T i)) z)
    (h : (p : PadicComplexIntegers₃ p) ^ k • z ∈ VanishingClasses ι n f v hv τ c) :
    (p : PadicComplexIntegers₃ p) ^ n ∣ (p : PadicComplexIntegers₃ p) ^ (c' + (c + k)) * ι (τ (form R₀ w T)) := by
  obtain ⟨t₀, h1, h2⟩ := ex_T (n := n) ι w T
  obtain rfl : Θ (ηv ι f v hv) n d t₀ = z :=
    IsBoundaryWedgeClass.uniq (K := ElementsCoefficients (pt ι f) n) (h := fib ι f v) (fun _ _ _ _ => rfl) (Θ_cl h1 (ηv ι f v hv)) hz
  obtain ⟨t, m, e, hm, h0⟩ := h
  obtain rfl : t = (p : PadicComplexIntegers₃ p) ^ k • t₀ := (Θ_bij (ηv_tot ι f v hv) n d).1 (e.trans (map_smul _ _ _).symm)
  have := hI ι hl τ n (Finsupp.single T ((p : IntegralBaseChange ι R) ^ (c + k) * IntegralBaseChange.r ι w) - m) (by
    rw [map_sub, hm, Ψ_single, map_smulₛₗ, h2, smul_smul, smul_smul, map_pow, map_natCast, pow_add,
      sub_self])
  rw [smul_sub, map_sub, h0, sub_zero, Finsupp.smul_single, Lt_single, smul_eq_mul, ← mul_assoc,
    ← pow_add, Lb_p] at this
  convert this using 2
  exact ((Lb_tmul ι τ _ 1 w).trans (mul_one _)).symm
end
theorem le_of_dvd {x : PadicComplexIntegers₃ p} (hx : x ≠ 0) : ∃ e, ∀ n k, (p : PadicComplexIntegers₃ p) ^ n ∣ (p : PadicComplexIntegers₃ p) ^ k * x → n ≤ k + e := by
  obtain ⟨e, he⟩ := U.fin_dvd ![x, 0] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  have h := he 0 1 (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at h
  refine ⟨e, fun n k a => ?_⟩
  have b : (p : PadicComplexIntegers₃ p) ^ n ∣ (p : PadicComplexIntegers₃ p) ^ (k + e) := a.trans (pow_add (p : PadicComplexIntegers₃ p) k e ▸ mul_dvd_mul_left _ h)
  exact (pow_dvd_pow_iff (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) Fact.out).1 b
theorem functorExtGroup_semilinearMap_pullback {C : Type 1} [Category.{0} C] {S S' : Type} [CommRing S] [CommRing S'] {σ : S →+* S'}
    {F : C ⥤ ModuleCat.{0} S} {F' : C ⥤ ModuleCat.{0} S'} (a : (ab S).obj F ⟶ (ab S').obj F') (h : Semi σ a)
    {P P' : Fab C} (g : P' ⟶ P) {q : ℕ} (x : FunctorExtGroup P F q) :
    FunctorExtGroup.semilinearMap₂ a h (FunctorExtGroup.pb g x) = FunctorExtGroup.pb g (FunctorExtGroup.semilinearMap₂ a h x) :=
  Ext.comp_assoc_of_third_deg_zero _ x _ (zero_add q)
theorem functorExtGroup_pullback_smul_semilinearMap {C : Type 1} [Category.{0} C] {S S' : Type} [CommRing S] [CommRing S'] {σ : S →+* S'}
    {F : C ⥤ ModuleCat.{0} S} {F' : C ⥤ ModuleCat.{0} S'} (a : (ab S).obj F ⟶ (ab S').obj F') (h : Semi σ a)
    {P P' : Fab C} (g : P' ⟶ P) {q : ℕ} (x : FunctorExtGroup P F q) (s t : S') :
    FunctorExtGroup.pb g (s • t • FunctorExtGroup.semilinearMap₂ a h x) = t • s • FunctorExtGroup.semilinearMap₂ a h (FunctorExtGroup.pb g x) := by
  rw [map_smul, map_smul, smul_comm, functorExtGroup_semilinearMap_pullback]
variable {X : SmallScheme₃} (f : X ⟶ Sp R₀)
abbrev QuotientModPowerFunctor (n : ℕ) : TestObjectOverScheme ι f ⥤ ModuleCat.{0} (PadicComplexIntegers₃ p) := CategoryOfElements.π (pt ι f) ⋙ TestRingModPowFunctor p n
theorem edge_step {h : TestObjectOverScheme ι f ⥤ Type} (u : h ⟶ ptF _) (hu) {c k : ℕ}
    (hk : ∀ q a, d < q → q < d + d → Kill ((p : PadicComplexIntegers₃ p) ^ c) (FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u a)) (QuotientModPowerFunctor ι f n) q))
    (ξ : ((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).E d d)
    (hξ : (p : ℤ_[p]) ^ k • ((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).D d d (d + d) rfl ξ = 0) :
    (show ((nerve u hu).resolutionCouple (QuotientModPowerFunctor ι f n)).A d d from (p : PadicComplexIntegers₃ p) ^ (c * (d - 1) + k) •
      FunctorExtGroup.semilinearMap₂ (P := FreeAbelianFunctor.obj (cechNerveTuples u d)) (uL ι f n) (semi_uL ι f n) (((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).r d d ξ)) ∈
      (((nerve u hu).resolutionCouple (QuotientModPowerFunctor ι f n)).row d).B d := by
  let Φ : Couple.Hom (σZ p) ((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)) ((nerve u hu).resolutionCouple (QuotientModPowerFunctor ι f n)) :=
    (nerve u hu).resolutionCoupleMapSemilinear (uL ι f n) (semi_uL ι f n)
  have h1 := ((nerve u hu).resolutionCouple (QuotientModPowerFunctor ι f n)).edge_crit (c := (p : PadicComplexIntegers₃ p) ^ c) (rfl : d + d = d + d)
    (fun q' a' l e => hk q' a' l (by omega)) ((p : PadicComplexIntegers₃ p) ^ k) (Φ.e d d ξ) (by
      have := congrArg (Φ.e (d + d) 0) hξ
      rwa [map_zero, (Φ.e (d + d) 0).map_smulₛₗ, Φ.D, map_pow, map_natCast] at this)
  rw [← Φ.hr, ← pow_mul, ← pow_add] at h1
  exact h1
theorem face_step {h k : TestObjectOverScheme ι f ⥤ Type} (u : h ⟶ ptF _) (hu) (g : k ⟶ cechNerveTuples u d)
    (G : AddSubgroup (FunctorExtGroup (FreeAbelianFunctor.obj k) (QuotientModPowerFunctor ι f n) d))
    (hG : ∀ d' (e : d = d' + 1) (i : Fin (d' + 2)) (y : FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u d')) (QuotientModPowerFunctor ι f n) d),
      FunctorExtGroup.pb (FreeAbelianFunctor.map ((e ▸ g : k ⟶ cechNerveTuples u (d' + 1)) ≫ cechNerveFace u i)) y ∈ G) (z : FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u d)) (QuotientModPowerFunctor ι f n) d)
    (hz : (show ((nerve u hu).resolutionCouple (QuotientModPowerFunctor ι f n)).A d d from z) ∈ (((nerve u hu).resolutionCouple (QuotientModPowerFunctor ι f n)).row d).B d) :
    FunctorExtGroup.pb (FreeAbelianFunctor.map g) z ∈ G := by
  obtain _ | d := d
  · rw [show z = 0 from hz, map_zero]; exact zero_mem _
  obtain ⟨y, hy⟩ := hz
  rw [← show _ = z from (nerve_row_d_eq_sum_pullback u hu (QuotientModPowerFunctor ι f n) (d + 1) d y).symm.trans hy, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_zsmul, FunctorExtGroup.pullback_pullback₂, ← FreeAbelianFunctor.map_comp]
  exact zsmul_mem (hG d rfl i y) _
theorem face_one [SmoothOfRelativeDimension (d + 1) f] (P : FiniteMapToProjectiveSpace f (d + 1)) (ha : ∀ J : Finset (Fin (d + 1 + 1)), J.Nonempty → IsAffineOpen (P.ChartIntersection J))
    {R' : Type} [CommRing R'] (v₀ : Sp R' ⟶ X) (q : ∀ j, R' →+* P.W {j})
    (hq : ∀ j, spectrumMap₂ (q j) ≫ v₀ = (ha {j} (Finset.singleton_nonempty j)).fromSpec) (u : fib ι f v₀ ⟶ ptF _)
    (g : fib ι f (R := P.W Finset.univ) (ha _ Finset.univ_nonempty).fromSpec ⟶ cechNerveTuples u (d + 1))
    (hg : ∀ c y j, ((g.app c y).1 j).1 = y.1.comp ((P.ρ (Finset.subset_univ {j})).toRingHom.comp (q j)))
    (τ : (⋀[P.W Finset.univ]^(d + 1) Ω[P.W Finset.univ⁄R₀]) →ₗ[R₀] R₀)
    (τ1 : ∀ J : Finset (Fin _), J.Nonempty → J ≠ Finset.univ → ∀ (w : P.W J) (v : Fin (d + 1) → P.W J),
      τ (form R₀ (P.ρ (Finset.subset_univ J) w) fun i => P.ρ (Finset.subset_univ J) (v i)) = 0) {c : ℕ}
    (hS : ∀ {R₀ : Type} [CommRing R₀]
      (ι : R₀ →+* PadicComplexIntegers₃ p) {R : Type} [CommRing R] [Algebra R₀ R], LCh R₀ R (d + 1) →
      ∀ n (z : AffineModPowCohomology ι R n (d + 1)), ∃ m, Ψ ι n m = (p : IntegralBaseChange ι R) ^ c • z) (i : Fin (d + 2))
    (y : FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u d)) (QuotientModPowerFunctor ι f n) (d + 1)) : FunctorExtGroup.pb (FreeAbelianFunctor.map (g ≫ cechNerveFace u i)) y ∈
      VanishingClasses ι n f (R := P.W Finset.univ) _ (T.from_alg (f := f) (ha _ Finset.univ_nonempty)) τ c := by
  let J : Finset (Fin (d + 1 + 1)) := Finset.univ.erase i
  have hJ (j : Fin (d + 1)) : {i.succAbove j} ⊆ J := by simp [J, Fin.succAbove_ne]
  have hne : J.Nonempty := ⟨_, hJ 0 (Finset.mem_singleton_self _)⟩
  let g' : fib ι f (R := P.W J) (ha J hne).fromSpec ⟶ cechNerveTuples u d :=
    ⟨fun c => TypeCat.ofHom fun y => ⟨fun j => (ChartCoverNerve.fibMap ι ((P.ρ (hJ j)).toRingHom.comp (q _)) (by
      rw [← ChartCoverNerve.specMap_restriction_comp_fromSpec ha (hJ j) (Finset.singleton_nonempty _) hne, ← hq, ← Category.assoc,
        ← Spec.map_comp]; rfl)).app c y, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  have e := ChartCoverNerve.specMap_restriction_comp_fromSpec ha (Finset.subset_univ J) hne Finset.univ_nonempty
  have : g ≫ cechNerveFace u i = ChartCoverNerve.fibMap ι (P.ρ (Finset.subset_univ J)).toRingHom e ≫ g' := by
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine Subtype.ext (funext fun j => Subtype.ext ((hg c y _).trans (RingHom.ext fun a => ?_)))
    exact congrArg y.1 (ChartCoverNerve.ρ_ρ (hJ j) (Finset.subset_univ J) _).symm
  rw [this, FreeAbelianFunctor.map_comp, ← FunctorExtGroup.pullback_pullback₂]
  exact pb_fibMap_mem_Fa ι f (R := P.W J) (R' := P.W Finset.univ) _ (T.from_alg (f := f) (ha J hne)) _ _ _ e τ (τ1 J hne fun h =>
    Finset.notMem_erase i _ (h.ge (Finset.mem_univ i))) @hS (locally_charted_of_isAffineOpen f (ha J hne)) _
theorem core {R : Type} [CommRing R] [Algebra R₀ R] (v : Sp R ⟶ X) (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R))
    (τ : (⋀[R]^d Ω[R⁄R₀]) →ₗ[R₀] R₀) {c c' c₁ k : ℕ} (w : R) (T : Fin d → R) (hw : w * ∏ i, T i = 1)
    (hI : ∀ {R₀ : Type} [CommRing R₀]
      (ι : R₀ →+* PadicComplexIntegers₃ p) {R : Type} [CommRing R] [Algebra R₀ R], LCh R₀ R d →
      ∀ (τ : (⋀[R]^d Ω[R⁄R₀]) →ₗ[R₀] R₀) n (m : Fr ι d R), Ψ ι n m = 0 →
        (p : Oι ι) ^ n ∣ TraceFormOnFormalSums ι τ ((p : IntegralBaseChange ι R) ^ c' • m)) (hl : LCh R₀ R d)
    {h : TestObjectOverScheme ι f ⥤ Type} (u : h ⟶ ptF _) (hu) (g : fib ι f v ⟶ cechNerveTuples u d)
    (hk : ∀ q a, d < q → q < d + d → Kill ((p : PadicComplexIntegers₃ p) ^ c₁) (FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u a)) (QuotientModPowerFunctor ι f n) q))
    (hG : ∀ d' (e : d = d' + 1) (i : Fin (d' + 2)) (y : FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u d')) (QuotientModPowerFunctor ι f n) d),
      FunctorExtGroup.pb (FreeAbelianFunctor.map ((e ▸ g : fib ι f v ⟶ cechNerveTuples u (d' + 1)) ≫ cechNerveFace u i)) y ∈ VanishingClasses ι n f v hv τ c)
    (ξ : ((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).E d d)
    (hκ : IsKap ι f v T n (FunctorExtGroup.pb (FreeAbelianFunctor.map g) (((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).r d d ξ)))
    (hξ : (p : ℤ_[p]) ^ k • ((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).D d d (d + d) rfl ξ = 0) :
    (p : PadicComplexIntegers₃ p) ^ n ∣ (p : PadicComplexIntegers₃ p) ^ (c' + (c + (c₁ * (d - 1) + k))) * ι (τ (form R₀ w T)) := by
  obtain ⟨β, hβ⟩ := kap ι f v T w hw hκ
  have h3 := face_step ι f u hu g _ hG
    (β • (p : PadicComplexIntegers₃ p) ^ (c₁ * (d - 1) + k) • FunctorExtGroup.semilinearMap₂ (P := FreeAbelianFunctor.obj (cechNerveTuples u d)) (uL ι f n) (semi_uL ι f n)
      (((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).r d d ξ)) (Submodule.smul_mem _ β (edge_step ι f u hu hk ξ hξ))
  rw [functorExtGroup_pullback_smul_semilinearMap (uL ι f n) (semi_uL ι f n) (P := FreeAbelianFunctor.obj (cechNerveTuples u d)) (FreeAbelianFunctor.map g)
    (((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).r d d ξ) β ((p : PadicComplexIntegers₃ p) ^ (c₁ * (d - 1) + k))] at h3
  exact Fa_conclusion_of_dvd_Lt_of_DCl ι f v hv τ w T @hI hl hβ h3
theorem topClassNotTorsion_of_CH_of_LZ (hch : ChartTopCohomology p) (hz : ChartLocalizationKernel p) : T.TopClassNotTorsion p := by
  intro R₀ _ ι X f d hb hsp hX P hP ha R' _ v₀ hv₀ q hq u hu g hg
  have := hb.dom
  have : CharZero R₀ := ι.charZero
  have := hsp.1
  have := P.finπ
  have : IsProper f := by rw [← P.hπ]; infer_instance
  obtain ⟨τ, τ1, τ2⟩ := T.topFormFunctionalIntegral_holds f d P hX hP
  obtain ⟨cS, hS⟩ := gS hch hz d
  obtain ⟨cI, hI⟩ := gI hch d
  choose! cV hV using gV hch hz d
  obtain ⟨e, he⟩ := le_of_dvd ((map_ne_zero_iff ι hb.inj).2 τ2)
  let c₁ := ∑ q ∈ Finset.range (d + d), cV q
  refine ⟨cI + cS + c₁ * (d - 1) + e, fun n k ξ hκ hξ => ?_⟩
  have h := core ι f (R := P.W Finset.univ) (n := n) (k := k) _
    (T.from_alg (f := f) (ha _ Finset.univ_nonempty)) τ (c := cS) (c' := cI) (c₁ := c₁)
    (∏ i : Fin d, P.coordinateRatio (Finset.mem_univ i.succ) 0) (fun i => P.coordinateRatio (Finset.mem_univ 0) i.succ) ?_ @hI
    (locally_charted_of_isAffineOpen f (ha _ Finset.univ_nonempty)) u hu g (fun q' a' l e => ?_) ?_ ξ hκ hξ
  · have := he n _ h; omega
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    refine (P.coc i.succ 0 i.succ _ _ _).symm.trans ?_
    rw [P.one, map_one]
  · obtain ⟨R, _, _, hl, η, hη⟩ := ((Rep.fib v₀).nv u a').tot (d := d)
    exact (kill_of ι hη (hV q' l ι hl n)).mono (pow_dvd_pow _ (Finset.single_le_sum (f := cV)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 e)))
  · rintro d rfl i y
    have h := face_one ι f (n := n) P ha v₀ q hq u g hg τ τ1 @hS i y
    change FunctorExtGroup.pb (FreeAbelianFunctor.map (g ≫ cechNerveFace u i)) y ∈ _
    refine cast ?_ h
    congr! (config := {transparency := .reducible}) 4
end
end PerfectRingCohomology.K
end
section

namespace PerfectRingCohomology
variable {p : ℕ} [Fact p.Prime]
theorem K.hyp : K.Hyp p := ⟨L.ac, L.cmp', L.nat', L.torAll, L.chgAll, (good_coef E.good_modT_finsupp).2.2.1,
  (L.fntAll (p := p)).an, kosCont, kosEnds⟩
theorem topClassNotTorsion_holds : T.TopClassNotTorsion p := K.topClassNotTorsion_of_CH_of_LZ (K.ch K.hyp) (K.lz p (K.hypothesis_imp_localization_statement p K.hyp))
end PerfectRingCohomology
end
section

namespace PerfectRingCohomology.Z
theorem compatible_comparison_of_topClassNotTorsion (p : ℕ) [Fact p.Prime] (h : T.TopClassNotTorsion p) : T.ExistsCompatibleComparison p :=
  ⟨EtaleSheafToFunctor.alpha, EtaleSheafToFunctor.alpha_isCompatibleComparison, etaTop p h _ EtaleSheafToFunctor.alpha_char⟩
theorem coef (p : ℕ) [Fact p.Prime] : Good (TiltModTFunctor p) ∧ (∀ n, GoodOnDirectSums (UntiltModPowFunctor p n)) ∧
    (∀ n, Good (UntiltModPowFunctor p n)) ∧ (∀ n, GoodOnDirectSums (AmaxModPowFunctor p n)) ∧ ∀ n, Good (AmaxModPowFunctor p n) := good_coef E.good_modT_finsupp
theorem al (p : ℕ) [Fact p.Prime] : T.ExistsCompatibleComparison p := compatible_comparison_of_topClassNotTorsion p topClassNotTorsion_holds
theorem cr (p : ℕ) [Fact p.Prime] : T.SmoothProperCrystallineComparison p := CrystallinePoincareLemma.crystallinePoincareLemma_of (coef p).2.2.2.1 CrystallinePoincareLemma.glob
theorem cris_of_pc3 (h : ∀ p [Fact p.Prime], T.ComparisonDataExists p) : T.Cris := cris_of h cr asm1 al
end PerfectRingCohomology.Z
end
