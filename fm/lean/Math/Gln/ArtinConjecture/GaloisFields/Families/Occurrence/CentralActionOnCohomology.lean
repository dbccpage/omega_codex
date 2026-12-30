import Mathlib
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace ArtinGaloisProofs.ProductLevelOccurrence
variable {k G : Type} [CommRing k] [Group G]

def cAct (z : G) (hz : ∀ g, z * g = g * z) (A : Rep k G) : A ⟶ A :=
  Rep.ofHom ((A.ρ z).intertwiningMap_of_isIntertwiningMap _ _ fun g v => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hz g])

theorem cAct_apply (z : G) (hz : ∀ g, z * g = g * z) (A : Rep k G) (v : A) : (cAct z hz A).hom v = A.ρ z v := rfl

theorem cAct_nat (z : G) (hz : ∀ g, z * g = g * z) {A B : Rep k G} (f : A ⟶ B) :
    f ≫ cAct z hz B = cAct z hz A ≫ f := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  exact (Rep.hom_comm_apply f z v).symm

def centralChainEndomorphism (z : G) (hz : ∀ g, z * g = g * z) (P : ChainComplex (Rep k G) ℕ) : P ⟶ P where
  f i := cAct z hz (P.X i)
  comm' i j _ := (cAct_nat z hz (P.d i j)).symm

theorem nonempty_homotopy (z : G) (hz : ∀ g, z * g = g * z) {Z : Rep k G} (P : ProjectiveResolution Z)
    (hZ : cAct z hz Z = 𝟙 Z) : Nonempty (Homotopy (centralChainEndomorphism z hz P.complex) (𝟙 P.complex)) := by
  refine ⟨ProjectiveResolution.liftHomotopy (𝟙 Z) _ _ ?_ (by simp)⟩
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero]
  show cAct z hz (P.complex.X 0) ≫ P.π.f 0 = _
  rw [← cAct_nat z hz (P.π.f 0)]
  show P.π.f 0 ≫ cAct z hz Z = _
  rw [hZ]
  rfl

theorem cCochain_homotopy (z : G) (hz : ∀ g, z * g = g * z) (A : Rep k G) :
    Nonempty (Homotopy (groupCohomology.cochainsMap (MonoidHom.id G) (cAct z hz A)) (𝟙 _)) := by
  have hZ : cAct z hz (Rep.trivial k G k) = 𝟙 _ := by
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    rfl
  obtain ⟨h⟩ := nonempty_homotopy z hz (Rep.barResolution k G) hZ
  let P := (Rep.barResolution k G).complex
  let e := groupCohomology.inhomogeneousCochainsIso A
  let Q : CochainComplex (ModuleCat k) ℕ := P.linearYonedaObj k A
  let φ : Q ⟶ Q :=
    e.inv ≫ groupCohomology.cochainsMap (MonoidHom.id G) (cAct z hz A) ≫ e.hom
  have hcomp : ∀ (i : ℕ) (x : P.X i ⟶ A), φ.f i x = x ≫ cAct z hz A := fun i x => by
    apply (Rep.freeLiftLEquiv k G (Fin i → G) A).injective
    change Rep.freeLiftLEquiv k G (Fin i → G) A ((Rep.freeLiftLEquiv k G (Fin i → G) A).symm
      (fun g => (cAct z hz A).hom (Rep.freeLiftLEquiv k G (Fin i → G) A x g))) = _
    rw [LinearEquiv.apply_symm_apply]
    funext g
    rfl
  let q : ∀ i j, Q.X i ⟶ Q.X j := fun i j => ModuleCat.ofHom (Linear.leftComp k A (h.hom j i))
  have H : Homotopy φ (𝟙 Q) :=
    { hom := q
      zero := fun i j hij => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x : P.X i ⟶ A => ?_)
        show h.hom j i ≫ x = 0
        exact (congrArg (fun u => u ≫ x) (h.zero j i fun h' => hij h')).trans Limits.zero_comp
      comm := fun i => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x : P.X i ⟶ A => ?_)
        refine (hcomp i x).trans ?_
        have hc := congrArg (fun u => u ≫ x) (h.comm i)
        change cAct z hz (P.X i) ≫ x = _ at hc
        rw [← cAct_nat z hz x] at hc
        refine hc.trans ?_
        rcases i with _ | i
        · refine Eq.trans ?_ (congrArg (fun u => (ModuleCat.Hom.hom u) x) (congrArg (· + (𝟙 Q : Q ⟶ Q).f 0)
            (congrArg₂ (· + ·) (Homotopy.dNext_cochainComplex q 0) (Homotopy.prevD_zero_cochainComplex q)))).symm
          rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
          rw [zero_add, add_zero]
          refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
          exact congrArg₂ (· + ·) (Category.assoc _ _ _) (Category.id_comp x)
        · refine Eq.trans ?_ (congrArg (fun u => (ModuleCat.Hom.hom u) x) (congrArg (· + (𝟙 Q : Q ⟶ Q).f (i + 1))
            (congrArg₂ (· + ·) (Homotopy.dNext_cochainComplex q (i + 1)) (Homotopy.prevD_succ_cochainComplex q i)))).symm
          rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
          refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
          refine congrArg₂ (· + ·) ((Preadditive.add_comp _ _ _ _ _ _).trans ?_) (Category.id_comp x)
          exact (congrArg₂ (· + ·) (Category.assoc _ _ _) (Category.assoc _ _ _)).trans (add_comm _ _) }
  have H2 := ((H.compRight e.inv).compLeft e.hom)
  refine ⟨(Homotopy.ofEq ?_).trans (H2.trans (Homotopy.ofEq ?_))⟩
  · refine ((congrArg (fun u => e.hom ≫ u) ((Category.assoc _ _ _).trans ?_)).trans (Iso.hom_inv_id_assoc e _)).symm
    exact congrArg (fun u => e.inv ≫ u) ((Category.assoc _ _ _).trans
      ((congrArg (fun u => _ ≫ u) e.hom_inv_id).trans (Category.comp_id _)))
  · exact (congrArg (fun u => e.hom ≫ u) (Category.id_comp e.inv)).trans e.hom_inv_id

theorem map_cAct (z : G) (hz : ∀ g, z * g = g * z) (A : Rep k G) (i : ℕ) :
    groupCohomology.map (MonoidHom.id G) (cAct z hz A) i = 𝟙 _ := by
  obtain ⟨h⟩ := cCochain_homotopy z hz A
  exact (h.homologyMap_eq i).trans (HomologicalComplex.homologyMap_id _ _)

end ArtinGaloisProofs.ProductLevelOccurrence
