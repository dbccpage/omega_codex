import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.TiltMaximalIdeal
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.TotalComplexes
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem uc_tw_eq_uc (c : PerfectTestObject p) (g : Γ p) (n : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) :
    uc (c.tw g) n φ = uc c n φ := rfl
theorem amaxMap_congr {B C : Pf p} (f₁ f₂ : B.T →+* C.T) (h₁ h₂) (e : f₁ = f₂) (x : B.M) :
    Pf.mM f₁ h₁ x = Pf.mM f₂ h₂ x := by subst e; rfl
theorem galoisTilt_mem_tiltIdeal (g : Γ p) : ∀ x ∈ (Pf.O p).tI, σF g x ∈ (Pf.O p).tI := fun x hx =>
  mem_span_singleton.2 ((associated_pb_galois_pb g).dvd.trans (map_dvd (σF g) (mem_span_singleton.1 hx)))
theorem alg_tw (c : Pf p) (g : Γ p) (a : AmaxRing p) :
    @DFunLike.coe _ _ _ _ (algebraMap (AmaxRing p) (c.tw g).M) a = algebraMap (AmaxRing p) c.M (σM g a) := by
  change Pf.mM (B := Pf.O p) (C := c) (c.s.comp (opaqueCopy (σF g))) (c.tw g).perfectStructureMap.tI a =
    Pf.mM (B := Pf.O p) (C := c) c.s c.perfectStructureMap.tI (Pf.mM (B := Pf.O p) (C := Pf.O p) (σF g) (galoisTilt_mem_tiltIdeal g) a)
  have h : ∀ x ∈ (Pf.O p).tI, (c.s.comp (σF g)) x ∈ c.tI := fun x hx => c.perfectStructureMap.tI _ (galoisTilt_mem_tiltIdeal g x hx)
  exact (amaxMap_congr _ _ _ h (congrArg c.s.comp (opaqueCopy_eq (σF g))) a).trans
    (Pf.amaxMap_comp (B := Pf.O p) (C := Pf.O p) (D := c) (σF g) c.s (galoisTilt_mem_tiltIdeal g) c.perfectStructureMap.tI h a).symm
theorem smul_amaxModPowMk (B : Pf p) (n : ℕ) (a : AmaxRing p) (y : B.M) :
    a • B.mq n y = B.mq n (algebraMap (AmaxRing p) B.M a * y) := by
  rw [← map_smul, Algebra.smul_def]
theorem smul_tw (c : Pf p) (g : Γ p) (n : ℕ) (a : AmaxRing p) (y : c.M) :
    @HSMul.hSMul (AmaxRing p) ((c.tw g).AmaxModPow n) ((c.tw g).AmaxModPow n) _ a ((c.tw g).mq n y) =
      @HSMul.hSMul (AmaxRing p) (c.AmaxModPow n) (c.AmaxModPow n) _ (σM g a) (c.mq n y) := by
  rw [smul_amaxModPowMk (c.tw g) n a y, smul_amaxModPowMk c n (σM g a) y, alg_tw]
  rfl
theorem smul_tw' (c : Pf p) (g : Γ p) (n : ℕ) (a : AmaxRing p) (y : c.AmaxModPow n) :
    @HSMul.hSMul (AmaxRing p) ((c.tw g).AmaxModPow n) ((c.tw g).AmaxModPow n) _ a y =
      @HSMul.hSMul (AmaxRing p) (c.AmaxModPow n) (c.AmaxModPow n) _ (σM g a) y := by
  obtain ⟨z, rfl⟩ := c.amaxQuotientMk_surjective n y
  exact smul_tw c g n a z
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function PadicHodge AlgebraicGeometry
namespace PerfectRingCohomology.Q
noncomputable section
theorem pull_smul {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {R : Type} [CommRing R] (G : C' ⥤ C)
    (F : C ⥤ ModuleCat.{0} R) (F' : C' ⥤ ModuleCat.{0} R) (e : G ⋙ (ab R).obj F ⟶ (ab R).obj F') (a a' : R)
    (φ : ∀ c, F.obj (G.obj c) → F'.obj c) (hφ : ∀ c y, e.app c (ULift.up y) = ULift.up (φ c y))
    (h : ∀ c y, φ c (a • y) = a' • φ c y) (q : ℕ) (x : FunctorExtGroup (ZZ C) F q) :
    pull G e q (a • x : FunctorExtGroup (ZZ C) F q) = (a' • (show FunctorExtGroup (ZZ C') F' q from pull G e q x) : FunctorExtGroup (ZZ C') F' q) :=
  CohomologyGaloisAction.pull_post G e e ((ab R).map (a • 𝟙 F)) ((ab R).map (a' • 𝟙 F'))
    (CohomologyGaloisAction.nat_of fun c y => (hφ c (@HSMul.hSMul R (F.obj (G.obj c)) (F.obj (G.obj c)) _ a y.down)).trans ((congrArg ULift.up (h c y.down)).trans
      (congrArg (fun z => (((ab R).map (a' • 𝟙 F')).app c) z) (hφ c y.down)).symm)) q x
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}}
  (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
theorem u_act (g : Fix ι) (i n : ℕ) (x : ZModPowCohomology ι f i n) :
    AmaxModPowCohomology.act ι f g i n ((uD (pt ι f)).U i n x) = (uD (pt ι f)).U i n (ZModPowCohomology.act ι f g i n x) :=
  CohomologyGaloisAction.pull_post (twE ι f g) (𝟙 _) (AmaxModPowCohomology.e ι f g n) ((uD (pt ι f)).u n) ((uD (pt ι f)).u n)
    (CohomologyGaloisAction.nat_of fun c y => congrArg ULift.up (uc_tw_eq_uc c.1 g.1 n y.down)) i x
end
end PerfectRingCohomology.Q
end
