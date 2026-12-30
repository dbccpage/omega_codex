import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
namespace DivisibilityAtPlaceDescent
section plain
variable {R S : Type} [CommRing R] [CommRing S] {g g' g'' : ℕ} {φ : R →+* S}
  {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''} {X' : AbS S g} {Y' : AbS S g'} {Z' : AbS S g''}
  {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A} {e : Z'.A ⟶ Z.A}
theorem hom_baseChange_unique₃ (hY : IsBC φ Y Y' b) {u v : Hom X' Y'} {f : Hom X Y}
    (hu : Hom.m u ≫ b = a ≫ Hom.m f) (hv : Hom.m v ≫ b = a ≫ Hom.m f) : u = v :=
  Hom.ext' (hY.pb.hom_ext (hu.trans hv.symm) (by rw [Hom.over, Hom.over]))
theorem exists_hom_baseChange₃ (hX : IsBC φ X X' a) (hY : IsBC φ Y Y' b) (f : Hom X Y) :
    ∃ f' : Hom X' Y', Hom.m f' ≫ b = a ≫ Hom.m f :=
  ⟨_, ((bcHom_holds R S φ g g' X X' a Y Y' b hX hY).choose_spec f).1⟩
theorem hom_baseChange_comp₂ {f : Hom X Y} {f' : Hom X' Y'} {h : Hom Y Z} {h' : Hom Y' Z'}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (hh : Hom.m h' ≫ e = b ≫ Hom.m h) :
    Hom.m (Hom.comp h' f') ≫ e = a ≫ Hom.m (Hom.comp h f) := by
  simp only [Hom.comp_m, Category.assoc, hh]; rw [reassoc_of% hf]
theorem hom_baseChange_id : Hom.m (Hom.id X') ≫ a = a ≫ Hom.m (Hom.id X) :=
  (Category.id_comp _).trans (Category.comp_id _).symm
theorem hom_baseChange_nsmul (hX : IsBC φ X X' a) (hY : IsBC φ Y Y' b) (n : ℕ) {f : Hom X Y} {f' : Hom X' Y'}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) : Hom.m (n • f') ≫ b = a ≫ Hom.m (n • f) := by
  obtain ⟨β, hβ⟩ := bcHom_holds R S φ g g' X X' a Y Y' b hX hY
  rw [(hβ f).2 f' hf, ← map_nsmul]; exact (hβ _).1
theorem quasiInverse_baseChange {X Y : AbS R g} {X' Y' : AbS S g} {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A}
    (hX : IsBC φ X X' a) (hY : IsBC φ Y Y' b) {f : Hom X Y} {f' : Hom X' Y'}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (h : HasQuasiInverse f) : HasQuasiInverse f' := by
  obtain ⟨ψ, n, hn, E⟩ := h
  obtain ⟨ψ', hψ⟩ := exists_hom_baseChange₃ hY hX ψ
  exact ⟨ψ', n, hn, hom_baseChange_unique₃ hX (hom_baseChange_comp₂ hf hψ) (by rw [E]; exact hom_baseChange_nsmul hX hX n hom_baseChange_id)⟩
theorem multiplier_baseChange₄ {X Y : AbS R g} {X' Y' : AbS S g} {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A}
    (hX : IsBC φ X X' a) (hY : IsBC φ Y Y' b) {f : Hom X Y} {f' : Hom X' Y'}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) {c : Pic X.A} {c' : Pic Y.A} {m : ℕ} (h : Mult c c' f m) :
    Mult (pbc a c) (pbc b c') f' m := fun T s x y => by
  rw [Obj.pairing_pushforwardPoint hY c' s _ rfl, Obj.pairing_pushforwardPoint hX c s _ rfl, Hf.pushPoint_app hX hY hf s _ rfl,
    Hf.pushPoint_app hX hY hf s _ rfl, h]
end plain
section obj
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {R S : Type} [CommRing R] [CommRing S]
  {g : ℕ} {φ : R →+* S} {X Y Z : AbelianSchemeWithAction₂ O R g} {X' Y' Z' : AbelianSchemeWithAction₂ O S g}
  {a : X'.X.A ⟶ X.X.A} {b : Y'.X.A ⟶ Y.X.A} {e : Z'.X.A ⟶ Z.X.A}
theorem linear_baseChange (oa : IsActionBaseChange₂ φ X X' a) (ob : IsActionBaseChange₂ φ Y Y' b) {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (h : IsOrderLinearHom X.i Y.i f) : IsOrderLinearHom X'.i Y'.i f' := fun c =>
  hom_baseChange_unique₃ ob.bc (hom_baseChange_comp₂ (oa.lin c) hf) (by rw [h c]; exact hom_baseChange_comp₂ hf (ob.lin c))
theorem isLinearWithQuasiInverse_actionBaseChange (oa : IsActionBaseChange₂ φ X X' a) (ob : IsActionBaseChange₂ φ Y Y' b) {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (h : IsLinearWithQuasiInverse (X := X) (Y := Y) f) : IsLinearWithQuasiInverse (X := X') (Y := Y') f' :=
  ⟨linear_baseChange oa ob hf h.1, quasiInverse_baseChange oa.bc ob.bc hf h.2⟩
theorem dividesAt_baseChange (L : SplitPlaceIdempotents₂ O W) (w : W) (oa : IsActionBaseChange₂ φ X X' a) (ob : IsActionBaseChange₂ φ Y Y' b) (oe : IsActionBaseChange₂ φ Z Z' e)
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} {h : Hom X.X Z.X} {h' : Hom X'.X Z'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (hh : Hom.m h' ≫ e = a ≫ Hom.m h) (H : L.DividesAtPlace₂ w f h) : L.DividesAtPlace₂ w f' h' := by
  obtain ⟨c, ρ, hc, E⟩ := H
  obtain ⟨ρ', hρ⟩ := exists_hom_baseChange₃ ob.bc oe.bc ρ
  exact ⟨c, ρ', hc, hom_baseChange_unique₃ oe.bc (hom_baseChange_comp₂ (oa.lin c) hh) (by rw [E]; exact hom_baseChange_comp₂ hf hρ)⟩
theorem mul_comm_actionBaseChange (L : SplitPlaceIdempotents₂ O W) (oa : IsActionBaseChange₂ φ X X' a) (r : ℕ) :
    Hom.m (L.mul X' r) ≫ a = a ≫ Hom.m (L.mul X r) := hom_baseChange_nsmul oa.bc oa.bc _ hom_baseChange_id
theorem isogenyAt_baseChange₂ (L : SplitPlaceIdempotents₂ O W) (w : W) (r : ℕ) (oa : IsActionBaseChange₂ φ X X' a) (ob : IsActionBaseChange₂ φ Y Y' b)
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hf : Hom.m f' ≫ b = a ≫ Hom.m f) {c : Pic X.X.A} {c' : Pic Y.X.A}
    (H : L.AtW w r c c' f) : L.AtW w r (pbc a c) (pbc b c') f' where
  lin := linear_baseChange oa ob hf H.lin
  qi := by
    obtain ⟨k, E⟩ := H.qi
    obtain ⟨k', hk⟩ := exists_hom_baseChange₃ ob.bc oa.bc k
    exact ⟨k', hom_baseChange_unique₃ oa.bc (hom_baseChange_comp₂ hf hk) (by rw [E]; exact mul_comm_actionBaseChange L oa _)⟩
  mult := multiplier_baseChange₄ oa.bc ob.bc hf H.mult
  off u h1 h2 := ⟨dividesAt_baseChange L u oa ob oa hf (mul_comm_actionBaseChange L oa r) (H.off u h1 h2).1,
    dividesAt_baseChange L u oa oa ob (mul_comm_actionBaseChange L oa r) hf (H.off u h1 h2).2⟩
theorem isPol_baseChange (oa : IsActionBaseChange₂ φ X X' a) {c : Pic X.X.A} {t : ℕ} (H : IsPol X c t) : IsPol X' (pbc a c) t where
  ros q T s x y := by
    rw [Obj.pairing_pushforwardPoint oa.bc c s _ rfl, Obj.pairing_pushforwardPoint oa.bc c s _ rfl, orderActionOnPoints, orderActionOnPoints,
      Hf.pushPoint_app oa.bc oa.bc (oa.lin _) s _ rfl, Hf.pushPoint_app oa.bc oa.bc (oa.lin _) s _ rfl]
    exact H.ros q _ _ _ _
  ker T _ _ x hx := by
    letI : Algebra R T := ((algebraMap S T).comp φ).toAlgebra
    have hu : spm (algebraMap S T) ≫ spm φ = spm (algebraMap R T) := (AbelianSchemeRigidity.specMap_comp₂₉ φ (algebraMap S T)).symm
    apply Obj.pushforwardPoint_injective oa.bc _ _ hu
    rw [map_nsmul, map_zero]
    refine H.ker T _ fun T' ψ y => ?_
    obtain ⟨y', rfl⟩ := Obj.exists_pu_eq oa.bc (ψ ≫ spm (algebraMap S T)) _ (by rw [Category.assoc, hu]) y
    rw [← hx T' ψ y', Obj.pairing_pushforwardPoint oa.bc c _ (ψ ≫ spm (algebraMap R T)) (by rw [Category.assoc, hu])]
    rfl
end obj
section ord
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {g : ℕ} {X : AbS R g} {X' : AbS S g}
  {a : X'.A ⟶ X.A}
open FiniteSubgroupOrder
theorem ord_gen [Nontrivial S] (hX : IsBC (algebraMap R S) X X' a) {A : PointSubfunctor₂ X} {A' : PointSubfunctor₂ X'}
    (hK : ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] (x : X'.P T),
      A' T x ↔ A T (bx bcPt_holds hX T x)) {n : ℕ} (hO : Ord X A n) : Ord X' A' n := by
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, hrank, hrep⟩ := hO
  let inR : 𝒯 →ₐ[R] S ⊗[R] 𝒯 := Algebra.TensorProduct.includeRight
  obtain ⟨x₀', hx₀'⟩ := bx_surjective bcPt_holds hX (S ⊗[R] 𝒯) (P.map X inR x₀)
  refine ⟨S ⊗[R] 𝒯, inferInstance, inferInstance, x₀', inferInstance, inferInstance, ?_, ?_⟩
  · haveI : Nontrivial R := (algebraMap R S).domain_nontrivial
    rw [Module.finrank_baseChange]; exact hrank
  · intro T _ _
    letI : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
    haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have key : ∀ h' : S ⊗[R] 𝒯 →ₐ[S] T,
        bx bcPt_holds hX T (P.map X' h' x₀') = P.map X ((h'.restrictScalars R).comp inR) x₀ := by
      intro h'; rw [algebraPointBaseChange_map, hx₀', pmap_comp]
    intro x
    constructor
    · rw [hK]
      constructor
      · intro hk
        obtain ⟨h, hh⟩ := ((hrep T _).1).1 hk
        refine ⟨Algebra.TensorProduct.lift (Algebra.ofId S T) h (fun _ _ => Commute.all _ _),
          algebraPointBaseChange_injective bcPt_holds hX T ?_⟩
        rw [key, ← hh]; congr 1; ext t; simp [inR]
      · rintro ⟨h', rfl⟩
        rw [key]; exact ((hrep T _).1).2 ⟨_, rfl⟩
    · intro h₁ h₂ e
      have e' := congrArg (bx bcPt_holds hX T) e
      rw [key, key] at e'
      have e'' := (hrep T (0 : X.P T)).2 _ _ e'
      exact Algebra.TensorProduct.ext (Subsingleton.elim _ _) e''
end ord
open FiniteSubgroupOrder
section bc
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {R S : Type} [CommRing R] [CommRing S]
  {g : ℕ} {φ : R →+* S} {X Y Z : AbelianSchemeWithAction₂ O R g} {X' Y' Z' : AbelianSchemeWithAction₂ O S g}
  {a : X'.X.A ⟶ X.X.A} {b : Y'.X.A ⟶ Y.X.A} {e : Z'.X.A ⟶ Z.X.A}
theorem closedPair_res (L : SplitPlaceIdempotents₂ O W) (w : W) {T T' : SmallScheme₄} {t : T ⟶ Sp R} {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t')
    {x : X.X.Pt t} (H : L.IsPrimaryPoint₂ X w x) : L.IsPrimaryPoint₂ X w (Pt.res X.X ψ h x) := by
  obtain ⟨n, h1, h2⟩ := H
  exact ⟨n, by rw [← map_nsmul, h1, map_zero], by rw [orderActionOnPoints, Hom.app_res, show Hom.app (End.h (X.i ((1 - L.e w) ^ n))) t x = 0 from h2, map_zero]⟩
theorem primary_baseChange_point_iff (L : SplitPlaceIdempotents₂ O W) (w : W) [Algebra R S] (hX : IsBC (algebraMap R S) X.X X'.X a)
    (hl : ∀ c, Hom.m (End.h (X'.i c)) ≫ a = a ≫ Hom.m (End.h (X.i c))) (T : Type) [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (x : X'.X.P T) : L.IsPrimaryPoint₂ X' w x ↔ L.IsPrimaryPoint₂ X w (bx bcPt_holds hX T x) := by
  have e2 : ∀ c, orderActionOnPoints X.i c (bx bcPt_holds hX T x) = bx bcPt_holds hX T (orderActionOnPoints X'.i c x) :=
    fun c => (app_algebraPointBaseChange bcPt_holds hX hX T _ _ (hl c) x)
  have inj := algebraPointBaseChange_injective bcPt_holds hX T
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨n, by rw [← map_nsmul, h1, map_zero], by rw [e2, h2, map_zero]⟩
  · rintro ⟨n, h1, h2⟩
    exact ⟨n, inj (by rw [map_nsmul, h1, map_zero]), inj (by rw [← e2, h2, map_zero])⟩
theorem degreeAt_baseChange₂ (L : SplitPlaceIdempotents₂ O W) (w : W) [Nontrivial S] (oa : IsActionBaseChange₂ φ X X' a) (ob : IsActionBaseChange₂ φ Y Y' b)
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hf : Hom.m f' ≫ b = a ≫ Hom.m f) {d : ℕ} (H : L.HasDegreeAtPlace w f d) :
    L.HasDegreeAtPlace w f' d := by
  letI : Algebra R S := φ.toAlgebra
  have hX : IsBC (algebraMap R S) X.X X'.X a := oa.bc
  have hY : IsBC (algebraMap R S) Y.X Y'.X b := ob.bc
  refine ord_gen hX (fun T _ _ _ _ x => ?_) H
  have e1 := app_algebraPointBaseChange bcPt_holds hX hY T f f' hf x
  have injY := algebraPointBaseChange_injective bcPt_holds hY T
  exact and_congr ⟨fun h => by rw [e1, h, map_zero], fun h => injY (by rw [← e1, h, map_zero])⟩
    (primary_baseChange_point_iff L w hX oa.lin T x)
theorem epi_specMap_of_faithfullyFlat {T U : Type} [CommRing T] [CommRing U] (j : T →+* U) (h : j.FaithfullyFlat) : Epi (spm j) := by
  have h1 : Flat (spm j) := Flat.SpecMap_iff.2 h.flat
  have h2 : Surjective (spm j) := ⟨((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).1 h).2⟩
  exact Flat.epi_of_flat_of_surjective _
theorem dividesAt_descent [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [IsNoetherianRing R] [IsNoetherianRing S]
    (dv : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents₂ O W) (w : W) (hφ : φ.FaithfullyFlat) (oa : IsActionBaseChange₂ φ X X' a) (ob : IsActionBaseChange₂ φ Y Y' b)
    (oe : IsActionBaseChange₂ φ Z Z' e) {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} {h : Hom X.X Z.X} {h' : Hom X'.X Z'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (hh : Hom.m h' ≫ e = a ≫ Hom.m h) (hq : IsLinearWithQuasiInverse (X := X) (Y := Y) f)
    (hl : IsOrderLinearHom X.i Z.i h) (H : L.DividesAtPlace₂ w f' h') : L.DividesAtPlace₂ w f h := by
  have le' := ((dv O W L g S).2.2.2.2.2 w X' Y' Z' f' h' (isLinearWithQuasiInverse_actionBaseChange oa ob hf hq) (linear_baseChange oa oe hh hl)).1.1 H
  refine ((dv O W L g R).2.2.2.2.2 w X Y Z f h hq hl).1.2 ?_
  rintro T _ _ x ⟨hx, hp⟩
  refine ⟨?_, hp⟩
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.FaithfullyFlat R S := hφ
  have hX : IsBC (algebraMap R S) X.X X'.X a := oa.bc
  have hY : IsBC (algebraMap R S) Y.X Y'.X b := ob.bc
  have hZ : IsBC (algebraMap R S) Z.X Z'.X e := oe.bc
  let j : T →ₐ[R] T ⊗[R] S := Algebra.TensorProduct.includeLeft
  letI : Algebra S (T ⊗[R] S) := (Algebra.TensorProduct.includeRight : S →ₐ[R] T ⊗[R] S).toRingHom.toAlgebra
  haveI : IsScalarTower R S (T ⊗[R] S) := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R T r ⊗ₜ[R] (1 : S) = (1 : T) ⊗ₜ[R] (algebraMap R S r)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  obtain ⟨x', hx'⟩ := bx_surjective bcPt_holds hX (T ⊗[R] S) (P.map X.X j x)
  have hj : Epi (spm j.toRingHom) := epi_specMap_of_faithfullyFlat _ ((RingHom.faithfullyFlat_algebraMap_iff).2
    (inferInstance : Module.FaithfullyFlat T (T ⊗[R] S)))
  have k1 : Hom.app f' _ x' = 0 := algebraPointBaseChange_injective bcPt_holds hY _ (by
    rw [← app_algebraPointBaseChange bcPt_holds hX hY _ f f' hf, hx', map_zero]
    exact (Hom.app_res f _ _ x).trans (by rw [hx, map_zero]))
  have k2 : L.IsPrimaryPoint₂ X' w x' := (primary_baseChange_point_iff L w hX oa.lin _ x').2 (hx' ▸ closedPair_res L w _ _ hp)
  have k3 := (le' _ x' ⟨k1, k2⟩).1
  have k4 := app_algebraPointBaseChange bcPt_holds hX hZ _ h h' hh x'
  rw [k3, map_zero, hx'] at k4
  have k5 : P.map Z.X j (Hom.app h _ x) = P.map Z.X j 0 := by
    rw [map_zero]; exact (Hom.app_res h _ _ x).symm.trans k4
  exact Subtype.ext ((cancel_epi (spm j.toRingHom)).1 (congrArg Subtype.val k5))
end bc
end DivisibilityAtPlaceDescent
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
namespace FrobeniusTwistComposition
open DivisibilityAtPlaceDescent FiniteSubgroupOrder
section frob
variable {R : Type} [CommRing R] {g : ℕ}
theorem char_alg {T : Type} [CommRing T] [Algebra R T] {p : ℕ} (h : (p : R) = 0) : (p : T) = 0 := by
  rw [← map_natCast (algebraMap R T), h, map_zero]
theorem frob_uniq {p n : ℕ} (hp : p.Prime) (hl : (p : R) = 0) {σ : R →+* R} {X X' : AbS R g} {gA : X'.A ⟶ X.A}
    (hb : IsBC σ X X' gA) {F₁ F₂ : Hom X X'} (h₁ : IsFrob gA (p ^ n) F₁) (h₂ : IsFrob gA (p ^ n) F₂) : F₁ = F₂ := by
  refine Hf.hom_ext_pts fun Z t x => UnitaryAlgebraSetting.pt_eq_of_affine _ _ _ fun S _ _ u hu => ?_
  rw [← Hom.app_res, ← Hom.app_res]
  have hS : (p : S) = 0 := char_alg hl
  have e := fun y => powCharRingHom_apply p n hp hS y
  exact Subtype.ext (hb.pb.hom_ext ((h₁ S _ _ e).trans (h₂ S _ _ e).symm)
    ((Hom.app F₁ _ _).2.trans (Hom.app F₂ _ _).2.symm))
theorem frob_pack [IsNoetherianRing R] {p n : ℕ} (hp : p.Prime) (hl : (p : R) = 0) {σ : R →+* R}
    (hσ : ∀ y, σ y = y ^ p ^ n) {X X' : AbS R g} {gA : X'.A ⟶ X.A} (hb : IsBC σ X X' gA) {F : Hom X X'}
    (hF : IsFrob gA (p ^ n) F) : Hom.m F ≫ gA = X.A.frobenius p n hp (natCast_sections_eq_zero X.f hl) ∧
    (∀ (β : Hom X X) (β' : Hom X' X'), Hom.m β' ≫ gA = gA ≫ Hom.m β → Hom.comp F β = Hom.comp β' F) ∧
    ∀ M, UnitaryShimuraModels.Inv M → LocallyIsomorphicOnBase X (pb (Hom.m F) (pb gA M)) (tp M (p ^ n)) := by
  obtain ⟨F₀, h1, h2, h3⟩ := frob_ex R p n g σ X X' gA hp hl hσ hb
  obtain ⟨F₁, k1, -, -, k2, -⟩ := frob_holds R p n g σ X X' gA hp hl hσ hb
  obtain rfl := frob_uniq hp hl hb hF h2
  obtain rfl := frob_uniq hp hl hb h2 k1
  exact ⟨h1, h3, k2⟩
theorem mult_frob [IsNoetherianRing R] {p n : ℕ} (hp : p.Prime) (hl : (p : R) = 0) {σ : R →+* R}
    (hσ : ∀ y, σ y = y ^ p ^ n) {X X' : AbS R g} {gA : X'.A ⟶ X.A} (hb : IsBC σ X X' gA) {F : Hom X X'}
    (hF : IsFrob gA (p ^ n) F) (c : Pic X.A) : Mult c (pbc gA c) F (p ^ n) := by
  induction c using cl_ind with
  | h M hM =>
  intro T s x y
  have h0 := (locIso_iff X.f (invertible_pullback _ (invertible_pullback _ hM)) (invertible_tensorPower hM _)).1 ((frob_pack hp hl hσ hb hF).2.2 M hM)
  have h1 := bil_of_mem_loc h0 x y
  rw [bil_sub, cl_pullback₂ _ (invertible_pullback _ hM), cl_pullback₂ _ hM, cl_tensorPower hM, bil_picPullback_eq_bil_app, bil_nsmul, sub_eq_zero] at h1
  exact h1
end frob
section twist
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  {g : ℕ} (dv : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents₂ O W)
include dv
theorem tw_q (hl : (L.l : R) = 0) {n : ℕ} {X X' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') :
    IsLinearWithQuasiInverse (X := X) (Y := X') τ.F ∧ IsLinearWithQuasiInverse (X := X') (Y := X) τ.V ∧ Hom.comp τ.F τ.V = L.mul X' n := by
  have lin : IsOrderLinearHom X.i X'.i τ.F := fun b =>
    (frob_pack L.prime hl τ.hσ τ.bc τ.frob).2.1 _ _ (τ.lin b)
  have h := (dv O W L g R).2.2.2.1 X X' τ.F τ.V (L.l ^ n) (pow_pos L.prime.pos n) lin τ.VF
  exact ⟨⟨lin, τ.V, L.l ^ n, pow_pos L.prime.pos n, τ.VF⟩, h.1, h.2⟩
theorem exists_baseChange_twist (hl : (L.l : R) = 0) {φ : R →+* S} {n : ℕ} {X Y : AbelianSchemeWithAction₂ O R g} {X' X'' : AbelianSchemeWithAction₂ O S g}
    {a : X'.X.A ⟶ X.X.A} (oa : IsActionBaseChange₂ φ X X' a) (τ : L.FrobeniusTwist₂ n X Y) (τ' : L.FrobeniusTwist₂ n X' X'') :
    ∃ e' : X''.X.A ⟶ Y.X.A, IsActionBaseChange₂ φ Y X'' e' ∧ e' ≫ τ.gA = τ'.gA ≫ a ∧ Hom.m τ'.F ≫ e' = a ≫ Hom.m τ.F ∧
      Hom.m τ'.V ≫ a = e' ≫ Hom.m τ.V := by
  have hlS : (L.l : S) = 0 := by rw [← map_natCast φ, hl, map_zero]
  have hσ : τ'.σ.comp φ = φ.comp τ.σ := RingHom.ext fun r => by
    simp only [RingHom.comp_apply, τ'.hσ, τ.hσ, map_pow]
  have hk : IsBC (φ.comp τ.σ) X.X X''.X (τ'.gA ≫ a) := hσ ▸ AbelianSchemeRigidity.IsBC.comp' oa.bc τ'.bc
  have w : (τ'.gA ≫ a) ≫ X.X.f = (X''.X.f ≫ spm φ) ≫ spm τ.σ := by
    rw [hk.pb.w, AbelianSchemeRigidity.specMap_comp₂₉, Category.assoc]
  let e' : X''.X.A ⟶ Y.X.A := τ.bc.pb.lift _ _ w
  have h1 : e' ≫ τ.gA = τ'.gA ≫ a := τ.bc.pb.lift_fst _ _ _
  have h2 : e' ≫ Y.X.f = X''.X.f ≫ spm φ := τ.bc.pb.lift_snd _ _ _
  have oe : IsActionBaseChange₂ φ Y X'' e' := by
    refine ⟨AbelianSchemeRigidity.IsBC.cancel e' τ.bc hk h1 h2, fun c => τ.bc.pb.hom_ext ?_ ?_⟩
    · simp only [Category.assoc, h1, τ.lin]
      rw [reassoc_of% (τ'.lin c), oa.lin, reassoc_of% h1]
    · simp only [Category.assoc, h2, Hom.over]
      rw [reassoc_of% (Hom.over (End.h (X''.i c)))]
  have h3 : Hom.m τ'.F ≫ e' = a ≫ Hom.m τ.F := by
    refine τ.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h1, (frob_pack L.prime hl τ.hσ τ.bc τ.frob).1,
        reassoc_of% (frob_pack L.prime hlS τ'.hσ τ'.bc τ'.frob).1, Scheme.frobenius_comp]
    · rw [Category.assoc, Category.assoc, h2, reassoc_of% (Hom.over τ'.F), Hom.over, oa.bc.pb.w]
  obtain ⟨V₀, hV⟩ := exists_hom_baseChange₃ oe.bc oa.bc τ.V
  have h4 : V₀ = τ'.V := by
    have q := (tw_q dv L hlS τ').1
    refine ((dv O W L g S).2.2.2.2.1 X' X'' X' τ'.F V₀ τ'.V q).1 (hom_baseChange_unique₃ oa.bc (hom_baseChange_comp₂ h3 hV) ?_)
    rw [τ'.VF, τ.VF]
    exact mul_comm_actionBaseChange L oa n
  exact ⟨e', oe, h1, h3, h4 ▸ hV⟩
end twist
end FrobeniusTwistComposition
open DivisibilityAtPlaceDescent FrobeniusTwistComposition in
theorem baseChangeCalculus_of_divisibilityCalculus (dv : DivisibilityAtPlaceCalculus) : BCCalc := by
  intro O _ _ _ _ _ W _ L g R _ _ R' _ _ φ
  refine ⟨fun X => ?_, fun X Y Z X' Y' Z' a b e oa ob oe => ⟨fun c t H => isPol_baseChange oa H,
    fun hl n τ X'' τ' => exists_baseChange_twist dv L hl oa τ τ', fun f f' hf => ⟨linear_baseChange oa ob hf, isLinearWithQuasiInverse_actionBaseChange oa ob hf,
    fun c c' m H => multiplier_baseChange₄ oa.bc ob.bc hf H, fun w d _ H => degreeAt_baseChange₂ L w oa ob hf H,
    fun w r c c' H => isogenyAt_baseChange₂ L w r oa ob hf H, fun w h h' hh => ⟨dividesAt_baseChange L w oa ob oe hf hh,
    fun hφ hq hl H => dividesAt_descent dv L w hφ oa ob oe hf hh hq hl H⟩⟩⟩⟩
  obtain ⟨A, a, h⟩ := bcEx_holds R R' φ g X.X
  exact ⟨⟨A, (Md.bcE bcHom_holds h).comp X.i⟩, a, h, fun b => Md.endBaseChange_comp bcHom_holds h _⟩
namespace FrobeniusTwistComposition
open DivisibilityAtPlaceDescent FiniteSubgroupOrder
section inv
variable {R : Type} [CommRing R] {g : ℕ}
theorem isBaseChange_inv {σ ρ : R →+* R} (h1 : ρ.comp σ = RingHom.id R) (h2 : σ.comp ρ = RingHom.id R) {A B : AbS R g}
    {γ : B.A ⟶ A.A} (hb : IsBC ρ A B γ) : ∃ _ : IsIso γ, IsBC σ B A (inv γ) := by
  have e1 : spm ρ ≫ spm σ = 𝟙 _ := by rw [← AbelianSchemeRigidity.specMap_comp₂₉, h1, Hf.specMap_ringHom_id₅]
  have e2 : spm σ ≫ spm ρ = 𝟙 _ := by rw [← AbelianSchemeRigidity.specMap_comp₂₉, h2, Hf.specMap_ringHom_id₅]
  have i1 : IsIso (spm ρ) := ⟨spm σ, e1, e2⟩
  have i2 : IsIso γ := hb.pb.isIso_fst_of_isIso
  refine ⟨i2, AbelianSchemeRigidity.IsBC.cancel (inv γ) hb (h2 ▸ Hf.isBaseChange_refl A) (IsIso.inv_hom_id _) ?_⟩
  rw [IsIso.inv_comp_eq, reassoc_of% hb.pb.w, e1, Category.comp_id]
theorem pow_bij {l n : ℕ} (hb : Function.Bijective (fun y : R => y ^ l)) :
    Function.Bijective (fun y : R => y ^ l ^ n) := by
  rw [← pow_iterate]; exact hb.iterate n
theorem inv_ex {σ : R →+* R} (h : Function.Bijective σ) : ∃ ρ : R →+* R, ρ.comp σ = RingHom.id R ∧ σ.comp ρ = RingHom.id R :=
  ⟨((RingEquiv.ofBijective σ h).symm : R ≃+* R), RingHom.ext fun y => (RingEquiv.ofBijective σ h).symm_apply_apply y,
    RingHom.ext fun y => (RingEquiv.ofBijective σ h).apply_symm_apply y⟩
end inv
section twist
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} (L : SplitPlaceIdempotents₂ O W)
theorem tw_mk (hl : (L.l : R) = 0) (n : ℕ) (X X' : AbelianSchemeWithAction₂ O R g) (σ : R →+* R) (hσ : ∀ y, σ y = y ^ L.l ^ n)
    (gA : X'.X.A ⟶ X.X.A) (bc : IsBC σ X.X X'.X gA)
    (lin : ∀ b, Hom.m (End.h (X'.i b)) ≫ gA = gA ≫ Hom.m (End.h (X.i b))) : Nonempty (L.FrobeniusTwist₂ n X X') := by
  obtain ⟨F, k1, -, ⟨V, k2⟩, -⟩ := frob_holds R L.l n g σ X.X X'.X gA L.prime hl hσ bc
  exact ⟨⟨σ, hσ, gA, bc, lin, F, V, k1, k2⟩⟩
theorem tw_ex (hl : (L.l : R) = 0) (n : ℕ) (X : AbelianSchemeWithAction₂ O R g) : ∃ X', Nonempty (L.FrobeniusTwist₂ n X X') := by
  obtain ⟨A, gA, h⟩ := bcEx_holds R R (powCharRingHom R L.l n L.prime hl) g X.X
  exact ⟨⟨A, (Md.bcE bcHom_holds h).comp X.i⟩, tw_mk L hl n X _ _ (powCharRingHom_apply _ _ _ _) gA h
    fun b => Md.endBaseChange_comp bcHom_holds h _⟩
theorem tw_ex' (hl : (L.l : R) = 0) (n : ℕ) (X' : AbelianSchemeWithAction₂ O R g) (hb : Function.Bijective (fun y : R => y ^ L.l)) :
    ∃ X, Nonempty (L.FrobeniusTwist₂ n X X') := by
  let σ := powCharRingHom R L.l n L.prime hl
  have hσ : ∀ y, σ y = y ^ L.l ^ n := powCharRingHom_apply _ _ _ _
  obtain ⟨ρ, h1, h2⟩ := inv_ex (σ := σ) (by
    have : (σ : R → R) = fun y => y ^ L.l ^ n := funext hσ
    rw [this]; exact pow_bij hb)
  obtain ⟨A, γ, h⟩ := bcEx_holds R R ρ g X'.X
  obtain ⟨i, h'⟩ := isBaseChange_inv h1 h2 h
  refine ⟨⟨A, (Md.bcE bcHom_holds h).comp X'.i⟩, tw_mk L hl n _ X' σ hσ (inv γ) h' fun b => ?_⟩
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (Md.endBaseChange_comp bcHom_holds h _).symm
theorem tw_inv₀ {n : ℕ} {X X' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') {ρ : R →+* R} (h1 : ρ.comp τ.σ = RingHom.id R)
    (h2 : τ.σ.comp ρ = RingHom.id R) : ∃ _ : IsIso τ.gA, IsActionBaseChange₂ ρ X' X (inv τ.gA) := by
  obtain ⟨i, h'⟩ := isBaseChange_inv h2 h1 τ.bc
  refine ⟨i, h', fun b => ?_⟩
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (τ.lin b).symm
theorem sig_inv {n : ℕ} {X X' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (hb : Function.Bijective (fun y : R => y ^ L.l)) :
    ∃ ρ : R →+* R, ρ.comp τ.σ = RingHom.id R ∧ τ.σ.comp ρ = RingHom.id R := inv_ex (by
  have : (τ.σ : R → R) = fun y => y ^ L.l ^ n := funext τ.hσ
  rw [this]; exact pow_bij hb)
theorem twistMap_comm_inv {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction₂ O R g} {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} [IsIso τ.gA] [IsIso τ'.gA]
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (h : τ.Map τ' f f') : Hom.m f ≫ inv τ'.gA = inv τ.gA ≫ Hom.m f' := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact h.symm
theorem sig_eq {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n Y Y') : τ'.σ = τ.σ :=
  RingHom.ext fun y => by rw [τ.hσ, τ'.hσ]
variable (dv : DivisibilityAtPlaceCalculus)
include dv
theorem tw_uniq (hl : (L.l : R) = 0) {n : ℕ} {X X' X'' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n X X'') :
    ∃ θ : Hom X'.X X''.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom X'.i X''.i θ ∧ Hom.m θ ≫ τ'.gA = τ.gA ∧
      Hom.comp θ τ.F = τ'.F ∧ Hom.comp τ'.V θ = τ.V := by
  have hb' : IsBC τ.σ X.X X''.X τ'.gA := sig_eq L τ τ' ▸ τ'.bc
  obtain ⟨a, ha, e⟩ := Hf.exists_isBC_id_of_isBC τ.bc hb'
  obtain ⟨θ, hθ⟩ := exists_hom_baseChange₃ ha (Hf.isBaseChange_refl X''.X) (Hom.id X''.X)
  have hθ' : Hom.m θ = a := by simpa using hθ
  obtain ⟨i, -⟩ := isBaseChange_inv (RingHom.id_comp _) (RingHom.id_comp _) ha
  have hF : Hom.comp θ τ.F = τ'.F := Hom.ext' (hb'.pb.hom_ext (by
    rw [Hom.comp_m, Category.assoc, hθ', e, (frob_pack L.prime hl τ.hσ τ.bc τ.frob).1,
      (frob_pack L.prime hl τ'.hσ τ'.bc τ'.frob).1]) ((Hom.over _).trans (Hom.over _).symm))
  refine ⟨θ, hθ' ▸ i, fun b => hom_baseChange_unique₃ hb' (a := τ.gA) (f := End.h (X.i b)) ?_ ?_, hθ'.symm ▸ e, hF, ?_⟩
  · rw [Hom.comp_m, Category.assoc, hθ', e, τ.lin]
  · rw [Hom.comp_m, Category.assoc, τ'.lin, reassoc_of% (hθ' ▸ e : Hom.m θ ≫ τ'.gA = τ.gA)]
  · refine ((dv O W L g R).2.2.2.2.1 X X' X τ.F _ _ (tw_q dv L hl τ).1).1 ?_
    have : Hom.comp (Hom.comp τ'.V θ) τ.F = Hom.comp τ'.V (Hom.comp θ τ.F) := Hom.ext' (Category.assoc _ _ _).symm
    rw [this, hF, τ'.VF, τ.VF]
theorem map_comm (hl : (L.l : R) = 0) {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n Y Y')
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (h : τ.Map τ' f f') :
    Hom.comp τ'.F f = Hom.comp f' τ.F ∧ Hom.comp f τ.V = Hom.comp τ'.V f' := by
  have E : Hom.comp f' τ.F = Hom.comp τ'.F f := Hom.ext' (τ'.bc.pb.hom_ext (by
    rw [Hom.comp_m, Hom.comp_m, Category.assoc, Category.assoc, (show _ = _ from h),
      reassoc_of% (frob_pack L.prime hl τ.hσ τ.bc τ.frob).1, (frob_pack L.prime hl τ'.hσ τ'.bc τ'.frob).1,
      Scheme.frobenius_comp]) ((Hom.over _).trans (Hom.over _).symm))
  refine ⟨E.symm, ((dv O W L g R).2.2.2.2.1 X X' Y τ.F _ _ (tw_q dv L hl τ).1).1 ?_⟩
  refine Hf.hom_ext_pts fun Z t x => ?_
  simp only [Hom.comp_app]
  rw [← Hom.comp_app τ.V, τ.VF, app_nsmul_id, ← Hom.comp_app f' τ.F, E, Hom.comp_app,
    ← Hom.comp_app τ'.V, τ'.VF, app_nsmul_id, map_nsmul]
omit dv
def tw_comp {n m : ℕ} (hl : (L.l : R) = 0) {X X' X'' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ m X' X'') :
    L.FrobeniusTwist₂ (n + m) X X'' where
  σ := τ'.σ.comp τ.σ
  hσ y := by rw [RingHom.comp_apply, τ'.hσ, τ.hσ, ← pow_mul, pow_add]
  gA := τ'.gA ≫ τ.gA
  bc := AbelianSchemeRigidity.IsBC.comp' τ.bc τ'.bc
  lin b := by rw [reassoc_of% (τ'.lin b), τ.lin, Category.assoc]
  F := Hom.comp τ'.F τ.F
  V := Hom.comp τ.V τ'.V
  frob T _ _ σ' x hσ' := by
    have hT : (L.l : T) = 0 := char_alg hl
    have k := τ.frob T (powCharRingHom T L.l n L.prime hT) x (powCharRingHom_apply _ _ _ _)
    have k' := τ'.frob T (powCharRingHom T L.l m L.prime hT) (Hom.app τ.F _ x) (powCharRingHom_apply _ _ _ _)
    rw [Hom.comp_app, reassoc_of% k', k, ← Category.assoc, ← AbelianSchemeRigidity.specMap_comp₂₉]
    congr 2
    refine RingHom.ext fun y => ?_
    rw [RingHom.comp_apply, powCharRingHom_apply, powCharRingHom_apply, hσ', ← pow_mul, pow_add, mul_comm]
  VF := Hf.hom_ext_pts fun Z t x => by
    simp only [Hom.comp_app]
    rw [← Hom.comp_app τ'.V, τ'.VF, app_nsmul_id, map_nsmul, ← Hom.comp_app τ.V, τ.VF, app_nsmul_id, app_nsmul_id,
      smul_smul, pow_add, mul_comm]
end twist
end FrobeniusTwistComposition
open DivisibilityAtPlaceDescent FrobeniusTwistComposition in
theorem twistCalculus_of_calculus (dv : DivisibilityAtPlaceCalculus) (ad : AdjCalc) : TwCalc := by
  intro O _ _ _ _ _ W _ L g R _ _ hl
  refine ⟨fun n X => tw_ex L hl n X, fun n X' hb => tw_ex' L hl n X' hb, fun n X X' τ => ?_⟩
  have q := tw_q dv L hl τ
  have mu := fun c => mult_frob L.prime hl τ.hσ τ.bc τ.frob c
  refine ⟨q.1, q.2.1, q.2.2, fun c => ⟨mu c, ((ad R g X.X X'.X c _).1 τ.F τ.V _ (pow_pos L.prime.pos n) (mu c) τ.VF).1⟩,
    fun X'' τ' => tw_uniq L dv hl τ τ', fun m X'' τ' => ⟨tw_comp L hl τ τ', rfl, rfl, rfl⟩, fun hb c' t H => ?_,
    fun Y Y' τ' => ⟨fun f => ?_, fun hb f' => ?_, fun f f' h => ⟨(map_comm L dv hl τ τ' h).1,
      (map_comm L dv hl τ τ' h).2, fun hb => ?_⟩⟩⟩
  · obtain ⟨ρ, h1, h2⟩ := sig_inv L τ hb
    obtain ⟨i, o⟩ := tw_inv₀ L τ h1 h2
    refine ⟨pbc (inv τ.gA) c', ?_, isPol_baseChange o H⟩
    rw [picPullback_comp, IsIso.hom_inv_id, picPullback_id]
  · exact exists_hom_baseChange₃ τ.bc (sig_eq L τ τ' ▸ τ'.bc) f
  · obtain ⟨ρ, h1, h2⟩ := sig_inv L τ hb
    obtain ⟨i, o⟩ := tw_inv₀ L τ h1 h2
    obtain ⟨i', o'⟩ := tw_inv₀ L τ' (ρ := ρ) (by rw [sig_eq L τ τ', h1]) (by rw [sig_eq L τ τ', h2])
    obtain ⟨f, hf⟩ := exists_hom_baseChange₃ o.bc o'.bc f'
    refine ⟨f, ?_⟩
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp] at hf
    exact hf.symm
  · obtain ⟨ρ, h1, h2⟩ := sig_inv L τ hb
    obtain ⟨i, o⟩ := tw_inv₀ L τ h1 h2
    obtain ⟨i', o'⟩ := tw_inv₀ L τ' (ρ := ρ) (by rw [sig_eq L τ τ', h1]) (by rw [sig_eq L τ τ', h2])
    exact ⟨isLinearWithQuasiInverse_actionBaseChange o o' (twistMap_comm_inv L h), linear_baseChange o o' (twistMap_comm_inv L h)⟩
end MiddleDegreeVanishing
end
end
section
namespace MiddleDegreeVanishing.BaseChangeTwist
theorem exists_baseChange_frobenius_twist : type_of% @MiddleDegreeVanishing.FrobeniusTwistComposition.exists_baseChange_twist := @MiddleDegreeVanishing.FrobeniusTwistComposition.exists_baseChange_twist
end MiddleDegreeVanishing.BaseChangeTwist
end
