import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
set_option autoImplicit false
set_option linter.unusedSectionVars false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterAbsValue

section coh
variable {k G : Type} [CommRing k] [Group G] (z : G) (hz : ∀ g : G, z * g = g * z)

def zEnd (A : Rep k G) : A ⟶ A :=
  Rep.ofHom ⟨A.ρ z, fun g => by rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hz]⟩

theorem zEnd_nat {A A' : Rep k G} (f : A ⟶ A') : zEnd z hz A ≫ f = f ≫ zEnd z hz A' :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => (Rep.hom_comm_apply f z a)))

theorem zEnd_triv : zEnd z hz (Rep.trivial k G k) = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl))

def centralElementChainMap (X : ChainComplex (Rep k G) ℕ) : X ⟶ X where
  f i := zEnd z hz (X.X i)
  comm' i j _ := zEnd_nat z hz _

theorem cochains_central (A : Rep k G) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) (zEnd z hz A) n = 𝟙 _ := by
  let P := Rep.barResolution k G
  have h0 : Homotopy (centralElementChainMap z hz P.complex) (𝟙 P.complex) :=
    ProjectiveResolution.liftHomotopy (𝟙 (Rep.trivial k G k)) _ _ (by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      refine HomologicalComplex.to_single_hom_ext ?_
      show zEnd z hz _ ≫ P.π.f 0 = P.π.f 0
      rw [zEnd_nat]
      refine (congrArg (P.π.f 0 ≫ ·) ?_).trans (Category.comp_id _)
      exact zEnd_triv z hz) (by simp)
  let Φ := ((linearYoneda k (Rep k G)).obj A).rightOp
  let M : (Rep.barComplex k G).linearYonedaObj k A ⟶ (Rep.barComplex k G).linearYonedaObj k A :=
    (HomologicalComplex.unopFunctor _ _).map ((Φ.mapHomologicalComplex _).map (centralElementChainMap z hz P.complex)).op
  have hM : Homotopy M (𝟙 _) :=
    (Homotopy.unop (Φ.mapHomotopy h0)).trans (Homotopy.ofEq (by simp; rfl))
  have e : groupCohomology.cochainsMap (MonoidHom.id G) (zEnd z hz A) =
      (groupCohomology.inhomogeneousCochainsIso A).hom ≫ M ≫ (groupCohomology.inhomogeneousCochainsIso A).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    refine HomologicalComplex.Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun f => ?_))
    show (Rep.freeLiftLEquiv k G (Fin i → G) A).symm (fun x => A.ρ z (f x)) =
      zEnd z hz _ ≫ (Rep.freeLiftLEquiv k G (Fin i → G) A).symm f
    rw [zEnd_nat, LinearEquiv.symm_apply_eq]
    funext x
    have h := congrFun ((Rep.freeLiftLEquiv k G (Fin i → G) A).apply_symm_apply f) x
    rw [← h]
    rfl
  have h1 := ((hM.compLeft (groupCohomology.inhomogeneousCochainsIso A).hom).compRight
    (groupCohomology.inhomogeneousCochainsIso A).inv).homologyMap_eq n
  rw [Category.comp_id, Iso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.assoc, ← e] at h1
  exact h1

end coh

section weight
open ArtinGalois.Fam
open DworkFamily.St (Ql)

def sc {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] : Rˣ →* GL n R :=
  Units.map (Matrix.scalar n).toMonoidHom

theorem sc_comm {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (x : Rˣ) (g : GL n R) :
    sc x * g = g * sc x :=
  Units.ext (Matrix.scalar_commute (x : R) (fun r => Commute.all _ _) g.val).eq

theorem map_sc {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Rˣ) :
    Matrix.GeneralLinearGroup.map f (sc x : GL n R) = sc (Units.map f.toMonoidHom x) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show f (Matrix.scalar n (x : R) a b) = Matrix.scalar n (f x) a b
  by_cases h : a = b <;> simp [Matrix.scalar_apply, Matrix.diagonal, h]

theorem th_sc {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (x : Rˣ) :
    inverseTransposeHom₄ (sc x : GL n R) = sc x⁻¹ := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show (((sc x : GL n R)⁻¹).val) b a = _
  rw [← map_inv]
  show Matrix.scalar n ((x⁻¹ : Rˣ) : R) b a = Matrix.scalar n ((x⁻¹ : Rˣ) : R) a b
  by_cases h : a = b <;> simp [Matrix.scalar_apply, Matrix.diagonal, h, Ne.symm]

theorem weyl_sc {L : Type} [Field L] [CharZero L] {n : ℕ} {a : Fin n → ℤ} (W : WeylData L n a) (ha : ∑ i, a i = 0)
    (x : Lˣ) {v : TensorPowerDetModel L n W.m} (hv : v ∈ W.S) : W.ξ (sc x) v = v := by
  have hS : W.S ⊓ LinearMap.eqLocus (W.ξ (sc x)) LinearMap.id = W.S := by
    refine (W.irr _ inf_le_left ?_).resolve_left ?_
    · rintro g y ⟨h1, h2⟩
      refine ⟨W.stab g y h1, ?_⟩
      show W.ξ (sc x) (W.ξ g y) = W.ξ g y
      rw [← Module.End.mul_apply, ← map_mul, sc_comm, map_mul, Module.End.mul_apply]
      exact congrArg _ h2
    · intro h
      apply W.ne
      rw [← Submodule.mem_bot L, ← h]
      refine ⟨W.vS, ?_⟩
      show tensorPowerDetRep L n W.m W.k (sc x) W.v = W.v
      rw [W.lw (sc x) fun i j hij => Matrix.diagonal_apply_ne _ hij.ne]
      have : ∀ i : Fin n, (sc x : GL (Fin n) L).val i i = (x : L) := fun i => Matrix.diagonal_apply_eq _ i
      simp only [this]
      have hp : ∀ s : Finset (Fin n), (∏ i ∈ s, (x : L) ^ a i) = (x : L) ^ (∑ i ∈ s, a i) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ x.ne_zero]
      rw [hp, ha, zpow_zero, one_smul]
  rw [← hS] at hv
  exact hv.2

variable {B : Base} (D : Datum B)

theorem basic_sum (τ : D.F →+* Ql B.p) : ∑ i, (basic D).l τ i = 0 := by
  have h : ∀ i : Fin D.N, (basic D).l τ (Fin.rev i) = -(basic D).l τ i := fun i => by
    have hr : ((Fin.rev i).val : ℤ) = 2 * (B.b : ℤ) - i.val := by
      have := i.isLt
      have hp := B.hp
      simp only [Fin.val_rev]
      change i.val < B.p at this
      show ((B.p - (i.val + 1) : ℕ) : ℤ) = _
      omega
    show (B.b : ℤ) - (Fin.rev i).val - B.κ * ((B.b : ℤ) - (Fin.rev i).val) =
      -((B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val))
    rw [hr]; ring
  have e := Equiv.sum_comp Fin.revPerm ((basic D).l τ)
  simp only [Fin.revPerm_apply, h, Finset.sum_neg_distrib] at e
  omega

theorem sigma_sc {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (h : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ) (x : (D.K)ˣ) (v : V) : σ (sc x) v = v := by
  obtain ⟨W, e, -, he⟩ := h
  refine e.injective (Subtype.ext ?_)
  rw [he]
  have h2 : ∀ y ∈ WeylModuleTensorSpan W, weylModuleRationalRepresentation D W (sc x) y = y := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨f, hf, rfl⟩
      show PiTensorProduct.map _ (PiTensorProduct.tprod _ f) = _
      rw [PiTensorProduct.map_tprod]
      refine congrArg _ (funext fun i => ?_)
      show (W i.tau).ξ (embeddingFactorHom D i (diagonalPadicEmbedding D (sc x))) (f i) = f i
      have hs : ∀ q : PadicGeneralLinearProduct D, q i.1 = sc (Units.map (algebraMap D.K (i.1.1.adicCompletion D.K)).toMonoidHom x) →
          ∃ u, embeddingFactorHom D i q = sc u := by
        intro q hq
        unfold embeddingFactorHom
        split_ifs
        · exact ⟨_, by rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, hq, map_sc]⟩
        · exact ⟨_, by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, hq, map_sc, th_sc]⟩
      obtain ⟨u, hu⟩ := hs (diagonalPadicEmbedding D (sc x)) (map_sc _ x)
      rw [hu]
      exact weyl_sc _ (basic_sum D i.tau) u (hf i)
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb]
    · intro r a _ ha; rw [map_smul, ha]
  exact h2 _ (e v).2

end weight
end ArtinGaloisProofs.CentralCharacterAbsValue
