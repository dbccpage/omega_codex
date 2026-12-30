import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixOperators
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open HomologicalComplex (homologyMap cyclesMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHomotopyTrivial
open ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem fix_K {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K) (x : Qb) (hx : x ∈ D.K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

theorem trivE_of_mem_Gal {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K) : FixesBaseFieldPointwise (B := B) g := fun x hx => fix_K hg x (D.hEK hx)

theorem galK_of_mem_Gal {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K) : GalK D g :=
  ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => fix_K hg x (D.hFK hx),
    fun x hx => by rw [fix_K hg x hx]; exact hx⟩

theorem gRes_id {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K) (h : GalK D g) : gRes D g h = RingHom.id D.K :=
  RingHom.ext fun x => Subtype.ext (fix_K hg x x.2)

theorem gK_eq_id_of_mem_gal {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K) (h : GalK D g) : gK D g h = MonoidHom.id _ := by
  rw [gK, if_pos (trivE_of_mem_Gal hg), gRes_id hg h]
  exact Matrix.GeneralLinearGroup.map_id

theorem perm_id {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K) (W0 : BasicWeightData D) (hγ : GalK D g) : IsPermV D W0 g hγ LinearMap.id := by
  intro m m' h
  have e : m' = m := funext fun i => h i i (by rw [gRes_id hg hγ]; rfl)
  rw [e]; rfl

theorem baseChange_apply_eq_self {O R V : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup V] [Module O V] (P : V →ₗ[O] V)
    (hP : ∀ x, P x = x) (y : TensorProduct O R V) : LinearMap.baseChange R P y = y := by
  rw [show P = LinearMap.id from LinearMap.ext hP, LinearMap.baseChange_id]
  rfl

theorem formula {g : AbsGaloisRat} (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (hγ : GalK D g) (hγ' : GalK D g⁻¹)
    (φ : Rep.res (gK D g⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hφ : IsGalOpI D c W0 n 𝔞 cc g hγ hγ' φ)
    (hP : ∀ x ∈ DescendedBasicLattice c W0, (LinearMap.id : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) x ∈ DescendedBasicLattice c W0)
    (h1 : ∀ x : D.K, (RingEquiv.refl (FiniteAdeleRing (𝓞 D.K) D.K)) (algebraMap D.K _ x) = algebraMap D.K _ (gRes D g hγ x))
    (hperm : IsPermV D W0 g hγ LinearMap.id) (f) (x : FiniteAdelicGL₁₁ D) :
    (φ.hom.toLinearMap f).1 (gA D (RingEquiv.refl _) g x) =
      LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (((LinearMap.id : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)).restrictScalars c.O).restrict hP) (f.1 x) :=
  hφ (RingEquiv.refl _) LinearMap.id hP h1 continuous_id hperm f x

theorem val_id (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n))
    (hP : ∀ x ∈ DescendedBasicLattice c W0, (LinearMap.id : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) x ∈ DescendedBasicLattice c W0) (y : LatticeCoefficientModule D c W0 n 𝔞) :
    LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (((LinearMap.id : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)).restrictScalars c.O).restrict hP) y = y :=
  baseChange_apply_eq_self (O := c.O) (V := DescendedBasicLattice c W0) _ (fun _ => Subtype.ext rfl) y

theorem gA_eq_id_of_trivE {g : AbsGaloisRat} (hE : FixesBaseFieldPointwise (B := B) g) (x : FiniteAdelicGL₁₁ D) : gA D (RingEquiv.refl _) g x = x := by
  rw [gA, if_pos hE]
  exact Units.ext (Matrix.ext fun i j => rfl)

theorem fix_all {g : AbsGaloisRat} (hE : FixesBaseFieldPointwise (B := B) g) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (hγ : GalK D g) (hγ' : GalK D g⁻¹)
    (φ : Rep.res (gK D g⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hφ : IsGalOpI D c W0 n 𝔞 cc g hγ hγ' φ)
    (h1 : ∀ x : D.K, (RingEquiv.refl (FiniteAdeleRing (𝓞 D.K) D.K)) (algebraMap D.K _ x) = algebraMap D.K _ (gRes D g hγ x))
    (hperm : IsPermV D W0 g hγ LinearMap.id) (f) (x : FiniteAdelicGL₁₁ D) : (φ.hom.toLinearMap f).1 x = f.1 x := by
  exact (congrArg (φ.hom.toLinearMap f).1 (gA_eq_id_of_trivE hE x)).symm.trans
    ((formula W0 n 𝔞 cc hγ hγ' φ hφ (fun y hy => hy) h1 hperm f x).trans (val_id W0 n 𝔞 (fun y hy => hy) _))

theorem cochains_fix {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M)
    (f : GL (Fin D.N) D.K →* GL (Fin D.N) D.K) (hf : f = MonoidHom.id _) (φ : Rep.res f (FuR D U ρ) ⟶ FuR D U ρ)
    (h : ∀ v x, (φ.hom.toLinearMap v).1 x = v.1 x) : groupCohomology.cochainsMap f φ = 𝟙 _ := by
  subst hf
  rw [show φ = 𝟙 (FuR D U ρ) from Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => Subtype.ext (funext (h v))))]
  exact groupCohomology.cochainsMap_id

theorem galMap_id {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (hγ : GalK D g) (hγ' : GalK D g⁻¹)
    (φ : Rep.res (gK D g⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hφ : IsGalOpI D c W0 n 𝔞 cc g hγ hγ' φ) : galMapI D c W0 n 𝔞 cc g hγ' φ = 𝟙 _ :=
  cochains_fix (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) (gK D g⁻¹ hγ') (gK_eq_id_of_mem_gal (inv_mem hg) hγ') φ
    (fix_all (trivE_of_mem_Gal hg) W0 n 𝔞 cc hγ hγ' φ hφ (fun x => by rw [gRes_id hg hγ]; rfl) (perm_id hg W0 hγ))

theorem level (hI : LiftIn) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat)
    (hC : C.Spec2 W0) (g : AbsGaloisRat) (hg : g ∈ DworkFamily.St.Gal D.K) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ha : IsOpenLevelIdeal n 𝔞) :
    Hq (C.opA n 𝔞 _ (C.opGc n g)) (𝟙 _) := by
  obtain ⟨hops, hG, -, hOF⟩ := hI
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  have hfinH := finite_Cc hops (fun B => descendedLatticeFreeSpanning_holds) D c W0 hD n 𝔞 hfin
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, h9, -, h11, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  obtain ⟨πU, hπ, hs⟩ := hC
  obtain ⟨c0, hc0⟩ := hs n 𝔞 ha
  obtain ⟨cc, k1, k8, k7, k0⟩ : ∃ cc, 1 ≤ cc ∧ c8 ≤ cc ∧ c7 ≤ cc ∧ c0 ≤ cc :=
    ⟨1 + c8 + c7 + c0, by omega, by omega, by omega, by omega⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, k1, hc7 cc k7⟩
  let U := LevelSubgroup D n cc
  let ρ := coefficientModuleRep D c W0 n 𝔞 cc
  choose ψT hψT using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) =>
    (h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψI hψI using fun w : PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH hψH using h8H B D c W0 n 𝔞 cc hop
  choose ψU hψU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπ w)
  have eP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b + 1 →
      IsPositiveDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b + 1 then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψP hψP using eP
  have eM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b →
      IsShiftedNegativeDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).2.1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψM hψM using eM
  have eG : ∀ (γ : AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ ψ, ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := fun γ hγ' =>
    if h : GalK D γ then (hc8 cc k8 hop γ h hγ' (hG B D n cc γ h k1)).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψG hψG using eG
  obtain ⟨f, hf, hfω⟩ := hc0 cc k0 ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM fun γ hγ hγ' => hψG γ hγ' hγ
  have q := fun ω => Hq.of_homotopy (hfω ω).some
  have hLU : ∀ w, Lifts f (cochainMapOfHom D (ψU w)) := fun w => ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩
  have hLP : ∀ w i, i < B.b + 2 → Lifts f (cochainMapOfHom D (ψP w i)) := fun w i hi =>
    ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))))⟩
  have hLM : ∀ w i, i < B.b + 1 → Lifts f (cochainMapOfHom D (ψM w i)) := fun w i hi =>
    ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))))))⟩
  have ofEq : ∀ ψ ψ' : FuR D U ρ ⟶ FuR D U ρ, ψ ≫ ψ' = ψ' ≫ ψ → ∀ i, Commute (hm (cochainMapOfHom D ψ) i) (hm (cochainMapOfHom D ψ') i) := by
    intro ψ ψ' h i
    have := congrArg (fun x => hm (cochainMapOfHom D x) i) h
    change hm (cochainMapOfHom D (ψ ≫ ψ')) i = hm (cochainMapOfHom D (ψ' ≫ ψ)) i at this
    have hc : ∀ a b : FuR D U ρ ⟶ FuR D U ρ, cochainMapOfHom D (a ≫ b) = cochainMapOfHom D a ≫ cochainMapOfHom D b := fun a b => Functor.map_comp _ a b
    rw [hc, hc, cohomologyEnd_comp₂, cohomologyEnd_comp₂] at this
    exact this.symm
  let Bs : RamanujanSelberg.Pl D.K → (FuR D U ρ ⟶ FuR D U ρ) → Prop := fun w ψ =>
    (∃ h : D.LiesAbovePlaceSet₂ D.P w, ψ = ψU ⟨w, h⟩) ∨ (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w ∧
      ((∃ i, IsPositiveDiagonalOperator D U ρ w i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨ ∃ i, IsShiftedNegativeDiagonalOperator D U ρ w i (positiveMonoidAction D c W0 n 𝔞) ψ))
  have hAt : ∀ w ψ, Bs w ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ := by
    rintro w ψ (⟨h, rfl⟩ | ⟨h, h' | h'⟩)
    exacts [Or.inr (Or.inl ⟨h, _, hψU ⟨w, h⟩⟩), Or.inr (Or.inr ⟨h, Or.inl h'⟩), Or.inr (Or.inr ⟨h, Or.inr (Or.inl h')⟩)]
  have hBB : ∀ w ψ w' ψ', Bs w ψ → Bs w' ψ' → ∀ i, Commute (hm (cochainMapOfHom D ψ) i) (hm (cochainMapOfHom D ψ') i) := by
    intro w ψ w' ψ' h h' i
    by_cases hne : w' = w
    · subst hne
      rcases h with ⟨hP, rfl⟩ | ⟨hR, h⟩
      · rcases h' with ⟨hP', rfl⟩ | ⟨hR, -⟩
        · exact Commute.refl _
        · exact absurd (not_mem_both_place_sets D n w' hP hR) id
      · rcases h' with ⟨hP', rfl⟩ | ⟨-, h'⟩
        · exact absurd (not_mem_both_place_sets D n w' hP' hR) id
        · refine ofEq _ _ (h11 B D c W0 n 𝔞 cc ψ ψ' w' hop hR ?_ ?_) i
          · exact h.elim Or.inl fun h => Or.inr (Or.inl h)
          · exact h'.elim Or.inl fun h => Or.inr (Or.inl h)
    · exact ofEq _ _ (h9 B D c W0 n 𝔞 cc ψ ψ' w hop (hAt _ _ h) (Or.inl ⟨w', hne, hAt _ _ h'⟩)) i
  let Cm : ℕ → (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := fun i b => ∀ w ψ, Bs w ψ → Commute (hm b i) (hm (cochainMapOfHom D ψ) i)
  have bU : ∀ w, Bs w.1 (ψU w) := fun w => Or.inl ⟨w.2, rfl⟩
  have bP : ∀ w i, i ≤ B.b + 1 → Bs w.1 (ψP w i) := fun w i hi => Or.inr ⟨w.2, Or.inl ⟨i, hψP w i hi⟩⟩
  have bM : ∀ w i, i ≤ B.b → Bs w.1 (ψM w i) := fun w i hi => Or.inr ⟨w.2, Or.inr ⟨i, hψM w i hi⟩⟩
  have hCm : ∀ i w ψ, Bs w ψ → Cm i (cochainMapOfHom D ψ) := fun i w ψ h w' ψ' h' => hBB w ψ w' ψ' h h' i
  obtain ⟨m, hm₁⟩ := C.bnd
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).fintype
  let op := Sum.elim
    (fun j : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} => match j with
      | Sum.inl w => cochainMapOfHom D (ψU w)
      | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1)))
    (fun j : ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)) =>
      match j with
      | Sum.inl (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
            (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
          (((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * (Nat.choose (B.b + 1) i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) • 𝟙 (LevelCochainComplex₃ D U ρ))
      | Sum.inr (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
            ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
          ((Nat.choose B.b i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D (ψP w (B.b + 1))))
  have hbase : ∀ i u, Cm i (op u) := by
    rintro i ((w | w) | (⟨w, j⟩ | ⟨w, j⟩)) w' ψ' hb
    · exact hCm i _ _ (bU w) w' ψ' hb
    · exact hCm i _ _ (bP w _ le_rfl) w' ψ' hb
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hCm i _ _ (bP w _ (by omega)) w' ψ' hb).smul_left _).sub_left ((Commute.one_left _).smul_left _)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hCm i _ _ (bM w _ (by omega)) w' ψ' hb).smul_left _).sub_left ((hCm i _ _ (bP w _ le_rfl) w' ψ' hb).smul_left _)
  have hcomm : ∀ i, i ≤ m → ∀ u v, Commute (hm (op u) i) (hm (op v) i) := by
    rintro i - u ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
    · exact hbase i u _ _ (bU w)
    · exact hbase i u _ _ (bP w _ le_rfl)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hbase i u _ _ (bP w _ (by omega))).smul_right _).sub_right ((Commute.one_right _).smul_right _)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hbase i u _ _ (bM w _ (by omega))).smul_right _).sub_right ((hbase i u _ _ (bP w _ le_rfl)).smul_right _)
  obtain ⟨e, he, hproj⟩ := exists_proj (Sum.elim (fun _ => true) (fun _ => false)) op m (fun i _ => hfinH cc k1 i)
    hcomm (Lifts f) (Lifts.one f) (fun a b ha hb => ha.comp hb) (fun a b ha hb => ha.sub hb) (by
      rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
      · exact hLU w
      · exact hLP w _ (by omega)
      · exact ((hLP w _ j.2).smul _).sub ((Lifts.one f).smul _)
      · exact ((hLM w _ j.2).smul _).sub ((hLP w _ (by omega)).smul _))
  have r1 : ∀ i, LinearMap.range (homologyMap f i).hom =
      ⨅ u, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u) (hm (op u) i) := fun i => (hf i).2.trans (part3_eq _ _ i)
  have hnice := nice_base C n 𝔞 fun i hi => hm₁ n i hi
  have E1 : Eff f e m := eff_of hnice (fun i => (hf i).1)
    (fun i hi => (r1 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r1 i) ▸ hx)) he
  have hg' : GalK D g⁻¹ := galK_of_mem_Gal (inv_mem hg)
  have h := q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, galK_of_mem_Gal hg, hg'⟩))))))
  have hid' := galMap_id hg W0 n 𝔞 cc (galK_of_mem_Gal hg) hg' _ (hψG g hg' (galK_of_mem_Gal hg))
  exact E1.unique hnice (by simpa only [hid', Category.comp_id, Category.id_comp] using h)

end ArtinGaloisProofs.GaloisHomotopyTrivial
