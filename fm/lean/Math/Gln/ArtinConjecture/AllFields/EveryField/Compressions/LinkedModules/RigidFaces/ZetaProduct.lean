import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.XiZeros
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {C : Cut n} {𝔶 : Ideal (𝒰 W D.K n)}

theorem RigidZetaProduct.base (e : C.k' = 0) {B : Type} [CommRing B] [IsDomain B] [ArtinSoluble.CA.IsCNL B] [CharP B p] {π : 𝒰 W D.K n →+* B} [IsLocalHom π] (su : Function.Surjective π)
    (y : IsBase A (RingHom.ker π)) {S : A.Level} (l : Cond.all W n (.diag { zero := .univ, modp := True }) S.1 ≤ RingHom.ker π) : RigidZetaProduct.Moves A (quotRep C π 1) := by
  have : PerfectField (ResidueField B) := by
    have := AnalyticLocalRing.loc (O := W) (B := 𝒰 W D.K n)
    refine .of_ringEquiv (.ofBijective (ResidueField.map (π.comp (algebraMap W _))) ⟨RingHom.injective _, residue_surjective.forall.2 (su.forall.2 fun r => ?_)⟩)
    obtain ⟨c, m⟩ : ∃ c, r - algebraMap W _ c ∈ maximalIdeal _ := ⟨_, Ser.sub_const_mem_max r⟩
    have := map_nonunit π _ m
    rw [map_sub] at this
    exact ⟨residue W c, (Ideal.Quotient.eq.2 this).symm⟩
  have h := (VersalLevel.edge_le (C := C) (by trivial)).trans l
  obtain ⟨T, le, lv, l1⟩ := ((far_ge S.2).and (far_isLevel.and far_L1)).exists
  refine RigidZetaProduct.moves lv.1 l1 ((DirectSums.quotRep_isRep e h).mono le) (fun g m => ?_) (fun g => ?_) (fun i => ?_) <;> simp only [VersalLevel.quotRep_one e h, VersalLevel.quot_eq]
  · replace m : ↑g ∈ EisensteinLadder.pKer S.1 := Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 m U ⟨u.1, fun w a => u.2 w fun b => a (le b)⟩
    cases C.first
    exacts [(congrArg Matrix.transpose (VersalLevel.ratio_one l e trivial (g := g⁻¹) (inv_mem m))).trans Matrix.transpose_one, VersalLevel.ratio_one l e trivial m]
  · have tri (g : D.K.G) : ((VersalLevel.ratio W C g).map π).BlockTriangular id := fun i k (lt : k < i) => by
      have : π (Gal.wt (blockParameter₂ C.c C.k (uS W D.K n).t) i k) = 0 := (map_prod ..).trans (Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩) (by
        rw [if_pos ⟨le_rfl, lt⟩, Summands₂.blockParameter_eq (Summands₂.cut_le C)]; exact y.level.elim fun _ l => l (FlaggedLoci.mem_core (.zero _ trivial))))
      exact (RingHom.ker π).mul_mem_left _ ((RingHom.ker π).mul_mem_right _ this)
    cases C.first
    exacts [.inr (tri _), .inl (tri _)]
  have ex (i : Fin (n + 1)) : ∃ χ : D.K.G →* B, ∀ g, π (VersalLevel.dg W i g) = χ g := by simpa [sh] using VersalLevel.Off.chr (c := i) l ⟨i.is_le, fun _ _ _ => trivial⟩
  choose χ hχ using ex
  have res (i g) : residue B (χ i g) = 1 := by
    rw [← sub_eq_zero, ← (residue B).map_one, ← map_sub, residue_eq_zero_iff, ← hχ]
    simpa only [Sol.co, ElementCoordinate.val, Matrix.sub_apply, Matrix.one_apply_eq, VersalLevel.dg, map_sub, map_one] using map_nonunit π _ (Summands₂.universalSolution_coord_mem (O := W) (.x g (.y i i)))
  obtain ⟨u, eu, s⟩ : ∃ u : D.K.G →* Bˣ, (∀ g, π (VersalLevel.ratio W C g i i) = u g) ∧ ∀ v : D.K.Prime, v.place ∈ A.set → ¬ IsOfFinOrder (u (frob v)) := by
    refine ⟨(χ (sh C.c' (0 : Fin 1))).toHomUnits⁻¹ * (χ (sh C.c i)).toHomUnits, fun g => ?_, fun v a o => y.sep a (VersalLevel.sh_ne i).symm ((RingHom.sub_mem_ker_iff π).2 ?_)⟩
    · rw [VersalLevel.ratio, Matrix.smul_apply, VersalLevel.universalSolution_summand_diag, smul_eq_mul, map_mul, hχ, hχ]; rfl
    have := RigidZetaProduct.eq_one_of_order (p := p) (by simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, ← map_inv, Units.val_mul, MonoidHom.coe_toHomUnits, map_mul, res, mul_one]) (Units.isOfFinOrder_val.2 o)
    rw [Units.val_eq_one, MonoidHom.mul_apply, MonoidHom.inv_apply, inv_mul_eq_one] at this
    exact (hχ _ _).trans ((congrArg Units.val this).trans (hχ _ _).symm)
  cases C.first
  exacts [⟨u⁻¹, fun g => (eu g⁻¹).trans (by simp), by simpa using s⟩, ⟨u, eu, s⟩]

theorem moving (e : C.k' = 0) (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (O : Type) [CommRing O] [IsDomain O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O]
    (g : 𝒰 W D.K n →+* O) [IsLocalHom g] (𝔮 : Ideal O) [𝔮.IsPrime] (ρ : ArtinSoluble.MatRep D.K.G (Fin (C.k + 1)) O) χ L, 𝔮.comap g = 𝔶 → BlockStep₂.IsPair S ρ χ →
    (∀ a, (χ⁻¹ a : O) • ρ a = (quot W C a).map g) → IsShift χ (BlockStep₂.xi S ρ) L → Moving (ArtinSoluble.Iwasawa.mapCoeff _ (algebraMap O 𝔮.ResidueField) L) := by
  have := y.prime
  obtain ⟨S, l⟩ := y.level
  replace l : Cond.all W n (.diag { zero := .univ, modp := True }) S.1 ≤ 𝔶 := le_sup_left.trans l
  obtain ⟨B, _, _, _, π, su, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : ArtinSoluble.CA.IsCNL B) (π : 𝒰 W D.K n →+* B), Function.Surjective π ∧ RingHom.ker π = 𝔶 :=
    ⟨_ ⧸ 𝔶, _, inferInstance, DirectSums.isCNL_quotient_of_all_le l this.ne_top, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast π p).symm.trans (l (VersalLevel.p_mem trivial)))
  have := IsLocalHom.of_surjective π su
  have h := (VersalLevel.edge_le (C := C) (by trivial)).trans l
  filter_upwards [RigidZetaProduct.base e su y l, (far_ge S.2).filter_mono inf_le_left] with T H le O _ _ _ _ g _ 𝔮 _ ρ χ L c pair eq s
  have : CharP O p := (CharP.charP_iff_prime_eq_zero Fact.out).2 pair.char
  have : CharP (O ⧸ 𝔮) p := .of_ringHom_of_ne_zero (algebraMap O _) p (NeZero.ne p)
  have : CharP 𝔮.ResidueField p := .of_ringHom_of_ne_zero (algebraMap O _) p (NeZero.ne p)
  have := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk 𝔮) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔮) Ideal.Quotient.mk_surjective
  obtain ⟨f, ef⟩ : ∃ f : B →+* O ⧸ 𝔮, ∀ x, f (π x) = Ideal.Quotient.mk 𝔮 (g x) :=
    ⟨π.liftOfSurjective su ⟨(Ideal.Quotient.mk 𝔮).comp g, fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (c.ge m)⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  have : IsLocalHom f := ⟨su.forall.2 fun x u => by rw [ef, isUnit_map_iff, isUnit_map_iff] at u; exact u.map π⟩
  obtain ⟨rep, d⟩ := RigidZetaProduct.shift_dvd pair.rep pair s
  have a := (BlockStep₂.xi_map rep (Ideal.Quotient.mk 𝔮)).symm.dvd
  rw [show (ρ.twist χ⁻¹).map (Ideal.Quotient.mk 𝔮) = (quotRep C π 1).map f from MonoidHom.ext fun a => Matrix.ext fun i k => by
    change Ideal.Quotient.mk 𝔮 (((χ⁻¹ a : O) • ρ a) i k) = f (quotRep C π 1 a i k)
    rw [eq, VersalLevel.quotRep_one e h]; exact (ef _).symm] at a
  have := map_dvd (ArtinSoluble.Iwasawa.mapCoeff _ (algebraMap _ 𝔮.ResidueField)) (((map_dvd _ d).trans a).trans (BlockStep₂.xi_map (T := T) ((DirectSums.quotRep_isRep e h).mono le) f).dvd)
  rw [ArtinSoluble.Iwasawa.mapCoeff_mapCoeff, ArtinSoluble.Iwasawa.mapCoeff_mapCoeff] at this
  refine RigidZetaProduct.of_dvd this (H _ _ ((injective_iff_map_eq_zero _).2 (su.forall.2 fun x z => c.le ?_)))
  rw [RingHom.comp_apply, ef] at z
  exact (Ideal.algebraMap_residueField_eq_zero (x := g x)).1 z

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
