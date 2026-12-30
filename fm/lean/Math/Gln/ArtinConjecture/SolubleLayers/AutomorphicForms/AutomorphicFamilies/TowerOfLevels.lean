import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.PatchedRing
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.CoefficientRingFinite
import Gln.ArtinConjecture.GaloisFields.Families.PatchedEigenspace.HeckeEigenvalue
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.FormDimensionBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalVector
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.Main
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open Filter NumberField Matrix
namespace ArtinSoluble.X.Fr.TowLev
open ArtinGalois.Fam (Datum Arith IsForm LevelWeightDiamondAlgebra aFree)
open ArtinGalois.Z (Geo Lev Under)
open L.PatchedFamilies

theorem exists_of_levels {p} [Fact p.Prime] {B : Z.Base p} {star Mx} {G : Geo B star Mx} {A : Type} [CommRing A] (I : ℕ → Ideal A) (hI : ∀ j, I (j + 1) ≤ I j)
    (rel : A → G.O → Prop) (ex : ∀ o, ∃ a, rel a o) (d : ∀ i, Matrix (Fin (G.rk (i + 1))) (Fin (G.rk i)) A) (T : RamanujanSelberg.Pl G.K → ℕ → ArtinGalois.Z.GradedMatrixEnd G.rk A)
    (P : (A →+* ℂ_[p]) → Z.Form → Prop)
    (h : ∀ j, ∃ (L : Lev G) (e : A →+* L.R), Function.Surjective e ∧ RingHom.ker e = I j ∧ (∀ a o, rel a o → e a = algebraMap _ _ o) ∧ (∀ i, L.C.d i = (d i).map e) ∧
      (∀ w ∉ ArtinGalois.Z.auxiliaryObject₂ G.K G.S, ∀ k ≤ G.N, ∀ i, L.Tm w k i = (T w k i).map e) ∧ ∀ (y : L.R →+* ℂ_[p]) π, P (y.comp e) π → L.OccursInComplex (.id _) y π) :
    ∃ (t : ArtinGalois.ZZ.Tower G) (e : ∀ j, A →+* (t.D j).R), (∀ j, Function.Surjective (e j)) ∧ (∀ j, RingHom.ker (e j) = I j) ∧ (∀ j a, t.tr j (e (j + 1) a) = e j a) ∧
      (∀ j a o, rel a o → e j a = algebraMap _ _ o) ∧ ∀ j (y : (t.D j).R →+* ℂ_[p]) π, P (y.comp (e j)) π → (t.D j).OccursInComplex (.id _) y π := by
  classical
  choose L e sur ker alg hd hT occ using h
  have (j : ℕ) : ∃ t : (L (j + 1)).R →ₐ[G.O] (L j).R, ∀ a, t (e (j + 1) a) = e j a := by
    obtain ⟨t, h⟩ : ∃ t : (L (j + 1)).R →+* (L j).R, ∀ a, t (e (j + 1) a) = e j a :=
      ⟨_, ((e (j + 1)).liftOfSurjective_comp_apply (sur _) ⟨e j, by rw [ker, ker]; exact hI j⟩)⟩
    exact ⟨⟨t, fun o => (ex o).elim fun a r => by rw [← alg _ a o r, ← alg _ a o r]; exact h a⟩, h⟩
  choose t ht using this
  refine ⟨⟨fun j => { L j with Tm := fun w k i => (T w k i).map (e j), summ := ?_ }, t, fun j => (sur j).forall.2 fun a => ⟨_, ht j a⟩,
    fun j i => show ((L (j + 1)).C.d i).map (t j) = (L j).C.d i by rw [hd, hd]; exact Matrix.ext fun _ _ => ht j _,
    fun j _ _ _ => Matrix.ext fun _ _ => ht j _⟩, e, sur, ker, ht, alg, fun j y π k => ?_⟩
  · obtain ⟨i, r, a, b⟩ := (L j).summ
    exact ⟨i, r, a, fun w m k l => by simpa only [hT j w m k l] using b w m k l⟩
  obtain ⟨pt, has, x, ⟨z, E⟩, n⟩ := occ j y π k
  refine ⟨pt, has, x, ⟨z, fun v hv w u k l => ?_⟩, n⟩
  have := E v hv w u k l
  rwa [hT j w (ArtinGaloisProofs.PatchedPointEigenvalue.not_mem_placesUnder_of_not_mem G.mod.finS.1 hv u) k (l.trans has.1.2.1.le)] at this

variable {J : ArtinGalois.Fam.Base} {D : Datum J} (c : ArtinGalois.Fam.Coef J) {B : Z.Base J.p}

theorem aFree_succ (n j) : aFree D c n (j + 1) ≤ aFree D c n j := by
  have dv {H A : Type} [Monoid H] [CommRing A] (f : H →* A) (g) : f (g ^ J.p ^ j) - 1 ∣ f (g ^ J.p ^ (j + 1)) - 1 := by
    rw [pow_succ, pow_mul, f.map_pow _ J.p]; exact sub_one_dvd_pow_sub_one _ _
  refine Ideal.span_le.2 ?_
  rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
  · exact Ideal.mem_of_dvd _ (dv ((algebraMap (ArtinGalois.Fam.WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).toMonoidHom.comp (Iwasawa.of c.O)) g) (Ideal.subset_span (.inl ⟨g, rfl⟩))
  · exact Ideal.mem_of_dvd _ (dv (A := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (ArtinGalois.Fam.WeightIwasawaAlgebra D c) (ArtinGalois.Fam.DiamondGroupModPow D n)) g) (Ideal.subset_span (.inr ⟨g, rfl⟩))

def IsFormWeightAtLevel (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* ℂ_[J.p]) (π : Z.Form) : Prop :=
  ∃ (χ : Arith D) (ψ φ : RamanujanSelberg.G D.K D.N → ℂ) (f : LevelWeightDiamondAlgebra D c n →+* PadicAlgCl J.p), IsForm n χ ψ ∧ IsOfFinOrder χ.μ ∧ ArtinGalois.ZW.IsOf π φ ∧
    (∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ a ↔ RamanujanSelberg.Sat w ψ a) ∧ ArtinGalois.Fam.EvS χ n f ∧ g = (algebraMap _ _).comp f

open ArtinGalois.Fam in
theorem smo : StrongMultiplicityOneHypothesis := have h := localParametersOfSameSpace_holds nonzeroMembersCuspidalSameSpace_holds; strong_multiplicity_one_holds h.1 h.2 uniqueComplexParameter_holds (sphericalVectorOfLocalParameters_holds₂ nonzeroMembersCuspidalSameSpace_holds h.1 h.2)

theorem exists_tower (dim : ArtinGalois.HidaTowerFiniteness.DimPos) (hS : ArtinGalois.Fam.WeightRingProperties) (lev : ArtinGalois.ZZ.TensoredComplexIsLevel) (lat : ArtinGalois.ZZ.CommensurableTensorLatticeExists) (h51 : ArtinGalois.Fam.InterpolatingComplexExists) (h53 : ArtinGalois.Fam.SpecializedCohomologyLowDegrees)
    (fits : ArtinGalois.ZZ.FitsZ B) (ok : D.SatisfiesStandingConditions) (n : ℕ) {star S T} (mod : B.IsModulus star D.K.fixingSubgroup S T)
    (off : ∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w) :
    ∃ G : Geo B star ∅, (G.G = D.K.fixingSubgroup ∧ G.S = S ∧ G.T = T ∧ G.O = ArtinGalois.ZZ.CoefficientSubring c) ∧ ∃ (t : ArtinGalois.ZZ.Tower G) (e : ∀ j, LevelWeightDiamondAlgebra D c n →+* (t.D j).R),
      (∀ j, Function.Surjective (e j)) ∧ (∀ j, RingHom.ker (e j) = aFree D c n j) ∧ (∀ j a, t.tr j (e (j + 1) a) = e j a) ∧
      (∀ j s (o : G.O), (∃ a : c.O, o.1 = (a.1 : ℂ_[J.p]) ∧ s = algebraMap c.O (LevelWeightDiamondAlgebra D c n) a) → e j s = algebraMap _ _ o) ∧
      ∀ j (y : (t.D j).R →+* ℂ_[J.p]) π, IsFormWeightAtLevel c n (y.comp (e j)) π → (t.D j).OccursInComplex (.id _) y π := by
  have W := (ArtinGaloisProofs.EigenvalueIntegrality.nonempty_basicWeightData D).some
  choose C sp using h51 J D c W ok.2 ok.1
  have Λ := (lat J B D c W fits).choose
  have le : D.K.fixingSubgroup ≤ B.E := (IntermediateField.fixingSubgroup_antitone D.hEK).trans fits.E.ge
  refine ⟨ArtinGalois.ZZ.complexGeometryAtModulus Λ (C.rk n) star ∅ S T le ⟨_, J.hp⟩ mod (PatchedComplexes.isO c), ⟨rfl, rfl, rfl, rfl⟩, exists_of_levels _ (aFree_succ c n) _
    (by rintro ⟨_, a, m, k⟩; exact ⟨_, ⟨a, m⟩, k.symm, rfl⟩) (by exact C.d n) (by exact fun w k => C.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w k))) (IsFormWeightAtLevel c n) fun j => ?_⟩
  choose L e sur ker alg hd hT using lev J B D c W C Λ n j star ∅ S T le ⟨_, J.hp⟩ mod (PatchedComplexes.isO c) fits ok sp (fun _ h => h.elim) off
  refine ⟨L, e, sur, ker, fun _ o h => h.elim fun a k => (congrArg e k.2).trans (alg a o k.1), hd, hT, fun y π h => ?_⟩
  choose χ ψ φ f₀ fo fin is sat ev₀ hy using h
  have sph := PatchedComplexes.sph fo
  have m0 : ∀ τ, χ.m τ = 0 := by
    choose ξ a b m _ using (hS J D c).2.2.2.1 _ _ fin χ.fδ
    rwa [← (hS J D c).2.2.2.2.1 ξ χ a b]
  have key : ArtinGalois.Z.HasWeights₂ π D.K Λ.k ∧ ∀ w a, ArtinGalois.Fam.SatAt w φ a ↔ ArtinGalois.Fam.SatAt w ψ a := by
    choose pos cu odd s k inf eq using is
    rw [eq]
    exact ⟨(Λ.wts n χ ψ _ fo m0 ⟨pos, fo.1, odd, sph, k, fun σ => (inf σ).imp fun _ h => ⟨h.1, (h.2.1.and sat).mono fun _ h a k => h.1 a ((h.2 a).2 k), h.2.2⟩, rfl⟩ :),
      fun w a => ⟨ZV.SMOUnr_holds _ _ φ ψ cu fo.1 s sph (sat.mono fun _ h a => (h a).1) w a, ZV.SMOUnr_holds _ _ ψ φ fo.1 cu sph s (sat.mono fun _ h a => (h a).2) w a⟩⟩
  have unr (v) (hv : v ∉ S) (w) (u : Under D.K v w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w ∧ ∃ a, ArtinGalois.Fam.SatAt w φ a := by
    have o := off v hv w u
    rw [Set.union_eq_left.2 PatchedComplexes.P_sub] at o
    choose θ m ne a s using (fo.2.2.2.1 _ o).2
    exact ⟨o, a, (key.2 w a).2 ⟨θ, m, ne, s⟩⟩
  choose o a sa using unr
  choose f ev using ArtinGaloisProofs.f2_21pt.exists_evF (c := c) smo hS fo sph
  rw [(((hS J D c).2.2.1 χ).2 n fo.2.1).1.unique ev₀ ev.1] at hy
  refine ⟨fun b => ?_, ⟨key.1, fun v hv => (ArtinGaloisProofs.PatchedPointEigenvalue.euler_satAt is v _ (sa v hv (Main.LayerFamilies.pl D.K v) rfl)).2⟩, ?_⟩
  · choose x m k using b.2
    exact (congrArg y (alg ⟨x, m⟩ b k.symm)).symm.trans ((RingHom.congr_fun hy _).trans ((congrArg (algebraMap _ ℂ_[J.p]) (ev.1.1.1 ⟨x, m⟩)).trans k))
  choose m hq using PatchedComplexes.deg_eq D
  suffices ∀ q, q = m + 1 → ∃ x ∈ ArtinGalois.Z.Eig B.ι (.id _) S L.C L.Tm q y π, x ∉ L.C.Bd y q from this _ hq.2
  refine forall_eq.2 ?_
  choose d pos dm using dim J D n χ ψ fo sph
  choose x k using PatchedComplexes.extend ℂ_[J.p] (ArtinGaloisProofs.F8E_7c.exists_generalizedEigenvector_of_occurs f C (m + 1) (hq.1 ▸ ArtinGaloisProofs.FormOccurrence.of_dimH2 C f D.β
    (pos.trans_eq (((h53 J D c W C ok.2 ok.1 sp n χ f ψ fin m0 fo.2.1 fo.1 sph ev).1 fo).2 d dm).symm)))
  have mp {a b : ℕ} {M : Matrix (Fin a) (Fin b) (LevelWeightDiamondAlgebra D c n)} {N} (h : N = M.map e) : (M.map (f.comp (algebraMap _ _))).map (algebraMap _ ℂ_[J.p]) = N.map y :=
    h ▸ Matrix.ext fun _ _ => (RingHom.congr_fun hy _).symm
  rw [mp (M := C.d n m) (hd m), mp (M := C.d n (m + 1)) (hd (m + 1))] at k
  refine ⟨x, ⟨k.1, fun v hv (w : RamanujanSelberg.Pl D.K) u i l => ?_⟩, k.2.1⟩
  choose r z eq using k.2.2 (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w i))
  rw [ArtinGaloisProofs.PatchedPointEigenvalue.eig_val (χ := χ) (φ := φ) (f := f) fits ⟨ev.1, fun w i a x y s => ev.2 w i a x y ((key.2 w.1 a).1 s)⟩ is v w u (o v hv w u) _ (sa v hv w u) i l,
    mp (M := C.opT n _ (m + 1)) (hT w (PatchedComplexes.notMem_placeSet_of_under mod.finS hv u) i (l.trans key.1.2.1.le) (m + 1))] at eq
  exact ⟨r, z, eq.symm⟩

end ArtinSoluble.X.Fr.TowLev
