import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.Nilpotence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.Expansion
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.GlobalConjugation
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SamePlaceUOperatorsCommute
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

section gen
variable {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
  [Algebra O A]

lemma supportExpansion_one (C : RamanujanSelberg.Pl D.K → Prop) :
    ArtinGaloisProofs.OperatorSupportExpansion.Gen1 Lt A C (1 : Module.End A (TensorProduct O A Lt)) :=
  ⟨1, 1, 1, ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPPlaces_one C, by rw [ArtinGaloisProofs.OperatorSupportExpansion.scAct_one, one_smul]⟩

lemma supportExpansion_zero (C : RamanujanSelberg.Pl D.K → Prop) :
    ArtinGaloisProofs.OperatorSupportExpansion.Gen1 Lt A C (0 : Module.End A (TensorProduct O A Lt)) :=
  ⟨0, 1, 1, ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPPlaces_one C, (zero_smul _ _).symm⟩

lemma supportExpansion_twistedRep {U : Type} [Group U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (C : RamanujanSelberg.Pl D.K → Prop) (u : U)
    (hu : ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPPlaces C (act u)) : ArtinGaloisProofs.OperatorSupportExpansion.Gen1 Lt A C (twRep Lt A act ε u) := by
  unfold twRep
  split_ifs with h
  · show ArtinGaloisProofs.OperatorSupportExpansion.Gen1 Lt A C (twAct Lt A act ε u)
    unfold twAct
    split_ifs with h'
    · exact ⟨_, 1, _, hu, by rw [ArtinGaloisProofs.OperatorSupportExpansion.baseChange_restrict_eq_scaledAction_one]⟩
    · exact supportExpansion_zero Lt A C
  · exact supportExpansion_one Lt A C

lemma tw_comm {U : Type} [Group U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (u u' : U) (r : Ql B.p)
    (g : PadicGeneralLinearProduct D) (hε : ε u' = ε u) (hact : act u' = g * act u * g⁻¹) (v : TensorProduct O A Lt) :
    scAct D Lt A r g (twRep Lt A act ε u v) = twRep Lt A act ε u' (scAct D Lt A r g v) := by
  unfold twRep
  split_ifs with h
  · show scAct D Lt A r g (twAct Lt A act ε u v) = twAct Lt A act ε u' (scAct D Lt A r g v)
    rcases subsingleton_or_nontrivial (TensorProduct O A Lt) with hs | hs
    · exact Subsingleton.elim _ _
    · have hpres : ∀ u, ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt := by
        intro u0
        by_contra hu
        have h0 : twAct Lt A act ε u0 = 0 := dif_neg hu
        have h1 := h.2 u0 u0⁻¹
        rw [mul_inv_cancel, h.1, h0, zero_mul] at h1
        exact one_ne_zero h1
      exact ArtinGaloisProofs.UOperatorCommutation.comm_abs Lt A act ε u u' r g hpres hε hact v
  · rfl
end gen

variable {c : Coef B} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
  [Algebra c.O A]

def scaledCentralOperator (r : ∀ p : PlP D, p.1.adicCompletion D.K → Ql B.p) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    MaW D c Lt A →ₗ[A] MaW D c Lt A :=
  if h : (B.p : 𝓞 D.K) ∈ w.asIdeal then
    scAct D Lt A (r ⟨w, h⟩ π) (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0

lemma supportExpansion_uniformizerOperator (r : ∀ p : PlP D, p.1.adicCompletion D.K → Ql B.p) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif π) :
    ArtinGaloisProofs.OperatorSupportExpansion.Gen1 Lt A (· = w) (scaledCentralOperator Lt A r w π) := by
  unfold scaledCentralOperator
  split_ifs with hp
  · have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
    have hex : ∃ g, IsUniformiserDiagonalElement (D := D) ⟨w, hp⟩ π g := by
      refine ⟨Pi.mulSingle (⟨w, hp⟩ : PlP D) (ArtinGaloisProofs.DoubleCosetLeftReps.dg (ArtinGaloisProofs.UOperatorCommutation.zd w π) (ArtinGaloisProofs.UOperatorCommutation.zd_ne hπ0)),
        fun w' h => Pi.mulSingle_eq_of_ne h _, ?_⟩
      rw [Pi.mulSingle_eq_same, ArtinGaloisProofs.DoubleCosetLeftReps.diagonalUnit_val_eq_diagonal]; rfl
    have hz := Classical.epsilon_spec hex
    exact ⟨1, _, _, fun w' h => hz.1 w' (fun e => h (by rw [e])), (one_smul _ _).symm⟩
  · exact supportExpansion_zero Lt A _

variable (ε : FiniteAdelicGL₁₁ D → Aˣ) (n cc : ℕ)

lemma comm_uniformizerOperator (r : ∀ p : PlP D, p.1.adicCompletion D.K → Ql B.p) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (t : FiniteAdelicGL₁₁ D)
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t)
    (hε : ∀ u ∈ LevelSubgroup D n cc, t * u * t⁻¹ ∈ LevelSubgroup D n cc → ε (t * u * t⁻¹) = ε u) :
    ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) t (scaledCentralOperator Lt A r w π) := by
  intro u hu v
  unfold scaledCentralOperator
  split_ifs with hp
  swap
  · simp
  have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
    ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht⟩)
      (ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht)
  exact tw_comm Lt A (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => ε u.1) u ⟨_, hu⟩ _ _ (hε _ u.2 hu)
    (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact ArtinGaloisProofs.UOperatorCommutation.pPart_conj _ _) v

lemma exists_isUpOperator₂ (r : ∀ p : PlP D, p.1.adicCompletion D.K → Ql B.p) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif π)
    (hε : ∀ t, IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t →
      ∀ u ∈ LevelSubgroup D n cc, t * u * t⁻¹ ∈ LevelSubgroup D n cc → ε (t * u * t⁻¹) = ε u) :
    ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) w π (scaledCentralOperator Lt A r w π) ψ := by
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t
  · refine ⟨ArtinGaloisProofs.UOperatorCommutation.doubleCosetOperatorBy D _ _ ht.choose (scaledCentralOperator Lt A r w π), hπ, fun t ht' => ?_⟩
    have e : t = ht.choose := ArtinGaloisProofs.UOperatorCommutation.locAt_unique ht' ht.choose_spec
    rw [e]
    exact ArtinGaloisProofs.UOperatorCommutation.isDoubleCosetOperatorOnReps_dop (comm_uniformizerOperator Lt A ε n cc r w π _ ht.choose_spec (hε _ ht.choose_spec))
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

lemma exists_top {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
    (hε : ∀ u ∈ LevelSubgroup D n cc, u ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w → ε u = ε 1) (i : ℕ) :
    ∃ ψ, ArtinGalois.Fam.IsTop D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) w i ψ := by
  have htriv : ∀ u : LevelSubgroup D n cc, u.1 ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w → twistedWeightModuleRep D c Lt A n cc ε u = 1 :=
    fun u hu => ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv _ _ _ _ (ArtinGaloisProofs.DoubleCosetSumOperator.pPart_eq hw hu) (hε _ u.2 hu)
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D n cc) (ρ := twistedWeightModuleRep D c Lt A n cc ε)
      (Good := fun t => ∃ π, IsUnif π ∧ IsLocAt D w (Matrix.diagonal fun j => if j.val < i then π else 1) t)
      (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w) htriv (fun t ⟨_, _, ht⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 ht.2)
      (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ =>
        ArtinGaloisProofs.DoubleCosetSumOperator.ratio_mem hw (fun π (j : Fin D.N) => if j.val < i then π else 1)
        (fun π π' h h' j => by
          by_cases hj : j.val < i
          · simp only [hj, if_true]; exact ⟨ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ratio h h'⟩
          · simp [hj])
        hπ hπ' ht ht')
  exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩

lemma loc_reps (C : RamanujanSelberg.Pl D.K → Prop) {t : FiniteAdelicGL₁₁ D} (ht : ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces C t) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs ∧ (∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc) ∧
      ∀ x ∈ Rs, ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces C x := by
  obtain ⟨hs, ho, hc⟩ := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
  obtain ⟨Rs0, hR, hT⟩ := ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) ho hc t
  have hm : ∀ u ∈ LevelSubgroup D n cc, ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u ∈ LevelSubgroup D n cc := by
    intro u hu
    have hu' : u ∈ LevelSubgroupConditions D n cc := by rw [← hs]; exact hu
    show ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))
    rw [hs]
    intro w
    rw [ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces]
    split_ifs
    · exact hu' w
    · exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
        fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩
  obtain ⟨a, b, d⟩ := ArtinGaloisProofs.OperatorSupportExpansion.proj_reps hm ht hR
  exact ⟨_, a, b hT, d⟩

lemma expand {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} {Z : MaW D c Lt A →ₗ[A] MaW D c Lt A}
    (hZ : ArtinGaloisProofs.OperatorSupportExpansion.Gen1 Lt A (· = w) Z)
    {ψ : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) ⟶ FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε)}
    (h : IsUpOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) w π Z ψ) :
    ∃ (Rs : Finset (FiniteAdelicGL₁₁ D)) (a : FiniteAdelicGL₁₁ D → Module.End A (MaW D c Lt A)),
      (∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, a x (f.1 (g * x))) ∧
      ∀ x ∈ Rs, ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces (· = w) x ∧ ArtinGaloisProofs.OperatorSupportExpansion.Gen Lt A (· = w) (a x) := by
  have hd : ∀ j : Fin D.N, ArtinGaloisProofs.UOperatorCommutation.zd w π j ≠ 0 := ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h.1)
  have ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π))
      (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ hd)) :=
    ⟨by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, ArtinGaloisProofs.DoubleCosetLeftReps.diagonalUnit_val_eq_diagonal], fun _ h => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h _⟩
  obtain ⟨Rs, hR, hT, hS⟩ := loc_reps n cc (· = w) (t := ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ hd)) ht.2
  set t := ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ hd)
  refine ⟨Rs, fun x => if h : x * t⁻¹ ∈ LevelSubgroup D n cc then twistedWeightModuleRep D c Lt A n cc ε ⟨_, h⟩ ∘ₗ Z else 0,
    h.2 t ht Rs hR hT, fun x hx => ⟨hS x hx, ?_⟩⟩
  dsimp only
  rw [dif_pos (hT x hx), ← Module.End.mul_eq_comp]
  exact ArtinGaloisProofs.OperatorSupportExpansion.gen_mul
    (supportExpansion_twistedRep Lt A _ _ _ _ (ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPPlaces_pPart (ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPlaces_mul (hS x hx) (ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPlaces_inv ht.2)))) hZ

lemma upOperator_comm (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (hπ : ∀ w, IsUnif (D := D) (πU w)) (r : ∀ p : PlP D, p.1.adicCompletion D.K → Ql B.p)
    (ψ : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} →
      (FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) ⟶ FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε)))
    (h : ∀ w, IsUpOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) w.1 (πU w) (scaledCentralOperator Lt A r w.1 (πU w)) (ψ w))
    (w w' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) : ψ w ≫ ψ w' = ψ w' ≫ ψ w := by
  by_cases hne : w = w'
  · rw [hne]
  obtain ⟨Rs, a, h1, hS⟩ := expand Lt A ε n cc (supportExpansion_uniformizerOperator Lt A r w.1 _ (hπ w)) (h w)
  obtain ⟨Rs', b, h2, hS'⟩ := expand Lt A ε n cc (supportExpansion_uniformizerOperator Lt A r w'.1 _ (hπ w')) (h w')
  have hd : ArtinGaloisProofs.OperatorSupportExpansion.Disj (D := D) (· = w.1) (· = w'.1) :=
    fun u hu hu' => hne (Subtype.ext (hu.symm.trans hu'))
  exact ArtinGaloisProofs.OperatorSupportExpansion.comm_of (ψ w) (ψ w') Rs Rs' a b h1 h2 fun x hx y hy =>
    ⟨ArtinGaloisProofs.OperatorSupportExpansion.mul_comm_of_isSupportedOnPlaces_disjoint hd (hS x hx).1 (hS' y hy).1, ArtinGaloisProofs.OperatorSupportExpansion.gen_comm hd (hS x hx).2 (hS' y hy).2⟩

end ArtinGaloisProofs.SamePlaceUOperatorsCommute
