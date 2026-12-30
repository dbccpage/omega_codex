import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open Matrix (ProjGenLinGroup)
noncomputable section
namespace DerivedPatching.IwahoriCharacterSystem
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S}
theorem sub_mem_of_eq {R : Type} [Ring R] (J : Ideal R) {x y : R} (h : x = y) : x - y ∈ J := by simp [h]
theorem iwahoriLevelOn_of_mem {w : AdelicSymplecticBasics.Pl F} (h : w ∈ D) : IwahoriLevelOn D w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := if_pos h
theorem iwahoriLevelOn_of_notMem {w : AdelicSymplecticBasics.Pl F} (h : w ∉ D) : IwahoriLevelOn D w = TameTaylorWilesSystems.Kx w 2 := if_neg h
def productLevelChar (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) : prodGL (IwahoriLevelOn D) →* S where
  toFun g := ∏ w ∈ D, psi w (c w) (localComponentGL w g.1)
  map_one' := Finset.prod_eq_one fun w hw => by simpa using (psi_props (hc w hw)).1
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hm : ∀ g : prodGL (IwahoriLevelOn D), localComponentGL w g.1 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := fun g => by
      rw [← iwahoriLevelOn_of_mem hw]; exact mem_prod.1 g.2 w
    simpa using (psi_props (hc w hw)).2.1 _ (hm x) _ (hm y)
theorem productLevelChar_eq_one_of_mk_eq_one (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (g : prodGL (IwahoriLevelOn D)) (h : ProjGenLinGroup.mk g.1 = 1) :
    productLevelChar hc g = 1 := by
  rw [ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, hu⟩ := h
  refine Finset.prod_eq_one fun w hw => ?_
  have e : localComponentGL w g.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom u) := by
    rw [← hu]
    refine Units.ext (Matrix.ext fun a b => ?_)
    by_cases hab : a = b
    · subst hab; simp [localComponentGL]
    · simp [localComponentGL, hab]
  rw [e]
  exact psi_scalar (hc w hw) _ (by rw [← e, ← iwahoriLevelOn_of_mem hw]; exact mem_prod.1 g.2 w)
theorem chi_ker (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) :
    (ProjGenLinGroup.mk.subgroupMap (prodGL (IwahoriLevelOn D))).ker ≤ (productLevelChar hc).toHomUnits.ker := fun g hg =>
  MonoidHom.mem_ker.2 (Units.ext (by
    have h : ProjGenLinGroup.mk g.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hg)
    simpa using productLevelChar_eq_one_of_mk_eq_one hc g h))
def lvChi (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) : prodSubgroupPGL (IwahoriLevelOn D) →* Sˣ :=
  (ProjGenLinGroup.mk.subgroupMap (prodGL (IwahoriLevelOn D))).liftOfSurjective
    (MonoidHom.subgroupMap_surjective _ _) ⟨(productLevelChar hc).toHomUnits, chi_ker hc⟩
theorem chi_apply (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (g : ArithmeticGroupCohomology.GLa F 2) (hg : g ∈ prodGL (IwahoriLevelOn D))
    (h : ProjGenLinGroup.mk g ∈ prodSubgroupPGL (IwahoriLevelOn D)) :
    (lvChi hc ⟨_, h⟩ : S) = ∏ w ∈ D, psi w (c w) (localComponentGL w g) := by
  have e : (⟨_, h⟩ : prodSubgroupPGL (IwahoriLevelOn D)) = ProjGenLinGroup.mk.subgroupMap (prodGL (IwahoriLevelOn D)) ⟨g, hg⟩ := rfl
  rw [e]
  exact congrArg Units.val (MonoidHom.liftOfRightInverse_comp_apply
    (ProjGenLinGroup.mk.subgroupMap (prodGL (IwahoriLevelOn D))) _ _ ⟨(productLevelChar hc).toHomUnits, chi_ker hc⟩ ⟨g, hg⟩)
def iwahoriLevel (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) : Level S (PGa F) := ⟨prodSubgroupPGL (IwahoriLevelOn D), lvChi hc⟩
def heckeOperatorChar (D : Finset (AdelicSymplecticBasics.Pl F)) (c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S) (w : AdelicSymplecticBasics.Pl F) : TameTaylorWilesSystems.Gv w 2 → S :=
  if w ∈ D then psi w (c w) else 1
theorem isDoubleCosetAdmissible_iwahoriLevel (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (w : AdelicSymplecticBasics.Pl F) (p : (TameTaylorWilesSystems.Fv w)ˣ) :
    IsDoubleCosetAdmissible (iwahoriLevel hc) (localToAdelicPGL w) (IwahoriLevelOn D w) (heckeOperatorChar D c w) (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 2 1)) := by
  by_cases hw : w ∈ D
  · have e : heckeOperatorChar D c w = psi w (c w) := if_pos hw
    have P := psi_props (hc w hw)
    rw [e]
    refine ⟨?_, P.1, ?_, ?_, fun y hy => ⟨localToAdelicGL w y, loc_mem (J := IwahoriLevelOn D) hy, rfl⟩, fun y hy => ?_⟩
    · rw [iwahoriLevelOn_of_mem hw]; exact (TameTaylorWilesSystems.finIdx F w 2 _ _ _).1
    · rw [iwahoriLevelOn_of_mem hw]; exact P.2.1
    · rw [iwahoriLevelOn_of_mem hw]; exact P.2.2 p _
    · refine (chi_apply hc _ (loc_mem (J := IwahoriLevelOn D) hy) _).trans ?_
      rw [Finset.prod_eq_single_of_mem w hw, cmp_loc]
      intro u hu ne
      rw [cmp_loc_ne ne]; exact (psi_props (hc u hu)).1
  · have e : heckeOperatorChar D c w = 1 := if_neg hw
    rw [e]
    refine ⟨?_, rfl, fun _ _ _ _ => by simp, fun _ _ _ => rfl,
      fun y hy => ⟨localToAdelicGL w y, loc_mem (J := IwahoriLevelOn D) hy, rfl⟩, fun y hy => ?_⟩
    · rw [iwahoriLevelOn_of_notMem hw]; exact (TameTaylorWilesSystems.finIdx F w 2 _ _ _).1
    · refine (chi_apply hc _ (loc_mem (J := IwahoriLevelOn D) hy) _).trans (Finset.prod_eq_one fun u hu => ?_)
      rw [cmp_loc_ne (show u ≠ w from fun h => hw (h ▸ hu))]; exact (psi_props (hc u hu)).1
theorem iwahoriLevel_local_decomposition (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (w : AdelicSymplecticBasics.Pl F) (u : (iwahoriLevel hc).K) :
    ∃ g : IwahoriLevelOn D w, ∃ u' : (iwahoriLevel hc).K, (u : PGa F) = localToAdelicPGL w g * u' ∧ ∀ y, Commute (u' : PGa F) (localToAdelicPGL w y) := by
  obtain ⟨u, ⟨g, hg, rfl⟩⟩ := u
  have hw := mem_prod.1 hg w
  refine ⟨⟨_, hw⟩, ⟨ProjGenLinGroup.mk ((localToAdelicGL w (localComponentGL w g))⁻¹ * g),
    ⟨_, mul_mem (inv_mem (loc_mem (J := IwahoriLevelOn D) hw)) hg, rfl⟩⟩, ?_, fun y => ?_⟩
  · show ProjGenLinGroup.mk g = ProjGenLinGroup.mk _ * ProjGenLinGroup.mk _
    rw [← map_mul]; simp
  · refine Commute.map (comm_of fun u => ?_) ProjGenLinGroup.mk
    by_cases e : u = w
    · subst e
      rw [map_mul, map_inv, cmp_loc, inv_mul_cancel]; exact Commute.one_left _
    · rw [cmp_loc_ne e]; exact Commute.one_right _
end DerivedPatching.IwahoriCharacterSystem
open DerivedPatching.IwahoriCharacterSystem in
theorem DerivedPatching.pglTwo_system_exists : DerivedPatching.PGLTwoSystemExists := by
  intro F _ _ S _ D c I ϖ ⟨hc, _⟩
  obtain ⟨a, ha⟩ := actOf (iwahoriLevel hc) (I := I)
    (fun w => doubleCosetOperator (localToAdelicPGL w.1) (IwahoriLevelOn D w.1) (heckeOperatorChar D c w.1) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)))
    (fun w => doubleCosetOperator_mem_hecke (isDoubleCosetAdmissible_iwahoriLevel hc _ _) (iwahoriLevel_local_decomposition hc _)) (fun w w' => by
      by_cases e : w = w'
      · rw [e]
      · exact doubleCosetOperator_mul_comm (isDoubleCosetAdmissible_iwahoriLevel hc _ _) (isDoubleCosetAdmissible_iwahoriLevel hc _ _) fun y y' =>
          (loc_comm (fun h => e (Subtype.ext h)) y y').map ProjGenLinGroup.mk)
  exact ⟨⟨iwahoriLevel hc, rfl, fun g hg h => chi_apply hc g hg h, a, fun w => by
    rw [ha]; exact sub_mem_of_eq _ rfl⟩⟩
