import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.WeightInclusion
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusionWeight
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion

variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n cc : ℕ}
variable {ρ : Representation R (LevelSubgroup D n cc) M} {ρ' : Representation R (LevelSubgroup D n (cc + 1)) M}

def Gd (ρ : Representation R (LevelSubgroup D n cc) M) (F : FiniteAdelicGL₁₁ D → M) (u : FiniteAdelicGL₁₁ D) : Prop :=
  ∃ hu : u ∈ LevelSubgroup D n cc, ∀ g, F (g * u) = ρ (⟨u, hu⟩⁻¹) (F g)

lemma isEquivariantForRep_mul {F : FiniteAdelicGL₁₁ D → M} {a b : FiniteAdelicGL₁₁ D} (ha : Gd ρ F a) (hb : Gd ρ F b) : Gd ρ F (a * b) := by
  obtain ⟨ha, hfa⟩ := ha
  obtain ⟨hb, hfb⟩ := hb
  refine ⟨(LevelSubgroup D n cc).mul_mem ha hb, fun g => ?_⟩
  rw [← mul_assoc, hfb, hfa, ArtinGaloisProofs.UOperatorCommutation.rho_mul]
  congr 1

variable (ρ) in
structure WeightUProductDescentData (ρ' : Representation R (LevelSubgroup D n (cc + 1)) M) where
  hr : Restr ρ ρ'
  hcc : 1 ≤ cc
  πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K
  hπU : ∀ w, IsUnif (D := D) (πU w)
  A : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (M →ₗ[R] M)
  hA : ∀ w t, IsLocAt D w.1 (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd (D := D) w.1 (πU w))) t →
    ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D n cc) ρ t (A w)
  ψU' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n (cc + 1)) ρ' ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ')
  hψ : ∀ w, IsUpOperator D (LevelSubgroup D n (cc + 1)) ρ' w.1 (πU w) (A w) (ψU' w)
  Fd : FuR D (LevelSubgroup D n (cc + 1)) ρ' ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ'
  hlast : ∀ a, ∃ G0, Fd = G0 ≫ ψU' a
  l : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}
  hl : ∀ a, a ∈ l

theorem inv_all (S : WeightUProductDescentData ρ ρ') (f : Fu D (LevelSubgroup D n (cc + 1)) ρ') (u : FiniteAdelicGL₁₁ D) (hu : u ∈ LevelSubgroup D n cc) (g : FiniteAdelicGL₁₁ D) :
    (S.Fd.hom.toLinearMap f).1 (g * u) = ρ (⟨u, hu⟩⁻¹) ((S.Fd.hom.toLinearMap f).1 g) := by
  have loc : ∀ a : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, ∀ v ∈ LevelSubgroup D n cc, IsSupportedOnPlaces (· = a.1) v →
      Gd ρ (S.Fd.hom.toLinearMap f).1 v := by
    intro a v hv hvs
    obtain ⟨G0, hG0⟩ := S.hlast a
    have ht := isLocAt_diagonal_loc a.1 (ArtinGaloisProofs.UOperatorCommutation.zd a.1 (S.πU a)) (ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (S.hπU a)))
    refine ⟨hv, fun g => ?_⟩
    rw [hG0]
    exact K_inv S.hr S.hcc a.2 (S.hπU a) ht (S.hA a _ ht) ((S.hψ a).2 _ ht) (G0.hom.toLinearMap f) hv hvs g
  have base : ∀ u ∈ LevelSubgroup D n (cc + 1), Gd ρ (S.Fd.hom.toLinearMap f).1 u := by
    intro u hu
    refine ⟨ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n cc hu, fun g => ?_⟩
    have := (S.Fd.hom.toLinearMap f).2 ⟨u, hu⟩ g
    rw [S.hr] at this
    exact this
  have step : ∀ L : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, ∀ u ∈ LevelSubgroup D n cc,
      (∀ a : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, a ∉ L → atW D a.1 u ∈ BlockCongruenceSubgroup D a.1 (D.N - 1) (cc + 1)) →
      Gd ρ (S.Fd.hom.toLinearMap f).1 u := by
    intro L
    induction L with
    | nil =>
      intro u hu h
      exact base u (ArtinGaloisProofs.LevelInclusion.lev_up hu fun w hw => h ⟨w, hw⟩ List.not_mem_nil)
    | cons a L ih =>
      intro u hu h
      have hm : ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = a.1) u ∈ LevelSubgroup D n cc := levelSubgroup_mask S.hcc _ u hu
      have hr : (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = a.1) u)⁻¹ * u ∈ LevelSubgroup D n cc :=
        (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem hm) hu
      have e : u = ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = a.1) u * ((ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = a.1) u)⁻¹ * u) := by group
      rw [e]
      refine isEquivariantForRep_mul (loc a _ hm (isSupportedOnPlaces_adelicRestrictToPlaces _ u)) (ih _ hr fun b hb => ?_)
      have hrs := isSupportedOnPlaces_compl_restrict_inv_mul (D := D) (· = a.1) u
      by_cases hba : b = a
      · subst hba
        rw [hrs b.1 (not_not.2 rfl)]
        exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ _ _
      · have hne : ¬ b.1 = a.1 := fun h' => hba (Subtype.ext h')
        have h1 := h b (fun hh => (List.mem_cons.1 hh).elim hba hb)
        rw [map_mul, map_inv, ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, if_neg hne, inv_one, one_mul]
        exact h1
  obtain ⟨hu', hg⟩ := step S.l u hu (fun a ha => absurd (S.hl a) ha)
  exact hg g

def rhoL (S : WeightUProductDescentData ρ ρ') : Fu D (LevelSubgroup D n (cc + 1)) ρ' →ₗ[R] Fu D (LevelSubgroup D n cc) ρ where
  toFun f := ⟨(S.Fd.hom.toLinearMap f).1, fun u g => inv_all S f u.1 u.2 g⟩
  map_add' f f' := Subtype.ext (by
    show (S.Fd.hom.toLinearMap (f + f')).1 = _
    rw [map_add]; rfl)
  map_smul' r f := Subtype.ext (by
    show (S.Fd.hom.toLinearMap (r • f)).1 = _
    rw [map_smul]; rfl)

def weightUProductDescentHom (S : WeightUProductDescentData ρ ρ') : FuR D (LevelSubgroup D n (cc + 1)) ρ' ⟶ FuR D (LevelSubgroup D n cc) ρ :=
  Rep.ofHom
    { toLinearMap := rhoL S
      isIntertwining' := fun γ => by
        apply LinearMap.ext; intro f; apply Subtype.ext; funext g
        have := LinearMap.congr_fun (S.Fd.hom.isIntertwining' γ) f
        exact congrArg (fun x => (x : Fu D (LevelSubgroup D n (cc + 1)) ρ').1 g) this }

lemma rho_incl (S : WeightUProductDescentData ρ ρ') : weightUProductDescentHom S ≫ incl S.hr = S.Fd := by
  apply Rep.hom_ext
  ext f g
  rfl

lemma rho_comm (S : WeightUProductDescentData ρ ρ') {X : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    {X' : FuR D (LevelSubgroup D n (cc + 1)) ρ' ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ'}
    (hX : X ≫ incl S.hr = incl S.hr ≫ X') (hF : X' ≫ S.Fd = S.Fd ≫ X') :
    X' ≫ weightUProductDescentHom S = weightUProductDescentHom S ≫ X := by
  apply incl_cancel S.hr
  rw [Category.assoc, rho_incl, Category.assoc, hX, ← Category.assoc, rho_incl, hF]

end ArtinGaloisProofs.LevelInclusionWeight
