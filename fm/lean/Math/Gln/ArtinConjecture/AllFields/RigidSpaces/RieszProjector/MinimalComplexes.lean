import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.InfiniteSums
noncomputable section
namespace ArtinAllFields.OperatorCalculus.Mod
open CategoryTheory HomologicalComplex IsLocalRing

variable {R S : Type} [CommRing R] [CommRing S] {Y Z : Cx R} {i : ℤ}

theorem rank_one {x : R →+* S} (su : Function.Surjective x) {f : Y ⟶ Z} {r : ℕ} (h : RankAt x f i r) :
    ∃ (a : Y.X i ⟶ Z.X (i - 1)) (b : Y.X (i + 1) ⟶ Z.X i) (s : Y.X i ⟶ .of R (Fin r → R)) (t : ModuleCat.of R (Fin r → R) ⟶ Z.X i),
      Sm (RingHom.ker x) (f.f i - a ≫ Z.d _ _ - Y.d _ _ ≫ b - s ≫ t) := by
  obtain ⟨c, u, a, b, s, t, m⟩ := h
  obtain ⟨v, e⟩ := su.exists.1 u.exists_left_inv
  refine ⟨v • a, v • b, v • s, t, ?_⟩
  have := add_mem (Submodule.smul_mem _ v m) (Submodule.smul_mem_smul (show 1 - v * c ∈ RingHom.ker x by simp [e]) (Submodule.mem_top (x := f.f i)))
  refine (congrArg (Sm (RingHom.ker x)) ?_).mp this
  simp only [Linear.smul_comp, Linear.comp_smul]
  module

theorem null_one {x : R →+* S} (su : Function.Surjective x) {f : Y ⟶ Z} (h : RankAt x f i 0) :
    ∃ (a : Y.X i ⟶ Z.X (i - 1)) (b : Y.X (i + 1) ⟶ Z.X i), Sm (RingHom.ker x) (f.f i - a ≫ Z.d _ _ - Y.d _ _ ≫ b) := by
  obtain ⟨a, b, s, t, m⟩ := rank_one su h
  exact ⟨a, b, by simpa [(ModuleCat.isZero_of_subsingleton _).eq_zero_of_tgt s] using m⟩

theorem homologyMap_null {f : Y ⟶ Z} (h : RankAt (.id R) f i 0) : homologyMap f i = 0 := by
  obtain ⟨a, b, (m : Sm (⊥ : Ideal R) _)⟩ := null_one (x := .id R) Function.surjective_id h
  rw [Sm, Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_eq_zero] at m
  rw [← cancel_epi (Y.homologyπ i), ← cancel_mono (Z.homologyι i)]
  simp [m]

theorem isIso_of_d_zero (hY : ∀ i j, Y.d i j = 0) (hZ : ∀ i j, Z.d i j = 0) (f : Y ⟶ Z) [QuasiIso f] (i : ℤ) : IsIso (f.f i) := by
  have := Y.isIso_homologyπ _ i rfl (hY _ _)
  have := Z.isIso_homologyπ _ i rfl (hZ _ _)
  have := Y.isIso_iCycles i _ rfl (hY _ _)
  have := Z.isIso_iCycles i _ rfl (hZ _ _)
  have := IsIso.of_isIso_fac_right (homologyπ_naturality f i).symm
  exact .of_isIso_fac_left (cyclesMap_i f i).symm

variable [IsLocalRing R]

variable (R) in
abbrev fib (i : ℤ) : Cx R ⥤ ModuleCat (ResidueField R) := (tens (residue R)).cx ⋙ homologyFunctor _ _ i

theorem fib_null {f : Y ⟶ Z} (h : RankAt (residue R) f i 0) : (fib R i).map f = 0 :=
  homologyMap_null ((tens (residue R)).rankAt (x := .id _) h)

theorem fib_eq {f g : Y ⟶ Z} (h : Null (residue R) (f - g)) : (fib R i).map f = (fib R i).map g := by
  rw [← sub_eq_zero, ← Functor.map_sub, fib_null (h i)]

theorem free_of_retract {M N : ModuleCat.{0} R} [Module.Free R N] [Module.Finite R N] (a : M ⟶ N) (b : N ⟶ M) (e : a ≫ b = 𝟙 _) :
    Module.Free R M ∧ Module.Finite R M :=
  have := Module.Projective.of_free (R := R) (P := N)
  have := Module.Projective.of_split a.hom b.hom congr($(e).hom)
  have := Module.Finite.of_surjective b.hom fun y => ⟨a.hom y, congr($(e).hom y)⟩
  ⟨Module.free_of_flat_of_isLocalRing, this⟩

section
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem baseChange_zero [Algebra R S] (k : maximalIdeal R ≤ RingHom.ker (algebraMap R S)) {d : M →ₗ[R] N}
    (h : LinearMap.range d ≤ maximalIdeal R • ⊤) : d.baseChange S = 0 := by
  ext y
  refine (Submodule.smul_le (P := LinearMap.ker (TensorProduct.mk R S N 1))).2 (fun r m n _ => ?_) (h ⟨y, rfl⟩)
  rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul S, k m, zero_smul]

theorem bijective_of_residue [Module.Finite R M] [Module.Finite R N] [Module.Free R N] (f : M →ₗ[R] N) (A : Algebra R (ResidueField R))
    (e : A = ResidueField.algebra R) (h : Function.Bijective (@LinearMap.baseChange R (ResidueField R) _ _ _ _ A _ _ _ _ f)) :
    Function.Bijective f := by
  subst e
  obtain ⟨g, e⟩ := (split_injective_iff_lTensor_residueField_injective f).2 h.1
  obtain ⟨f', e'⟩ := (split_injective_iff_lTensor_residueField_injective (f ∘ₗ g)).2 (.of_comp_right (g := f.lTensor _) (by
    rw [← LinearMap.coe_comp, ← LinearMap.lTensor_comp, LinearMap.comp_assoc, e]; exact h.1) h.2)
  exact ⟨LinearMap.injective_of_comp_eq_id _ _ e, fun y => ⟨g y, LinearMap.injective_of_comp_eq_id _ _ e' congr(f ($e (g y)))⟩⟩

theorem exists_outer [IsNoetherian R M] [Module.Free R N] (d : M →ₗ[R] N) :
    ∃ h : N →ₗ[R] M, (∀ y, h (d (h y)) = h y) ∧ ∀ y, Sm (maximalIdeal R) (d (y - h (d y))) := by
  obtain ⟨_, ⟨h, e, rfl⟩, mx⟩ := (set_has_maximal_iff_noetherian.2 ‹_›) {P | ∃ h : N →ₗ[R] M, (∀ y, h (d (h y)) = h y) ∧ LinearMap.range h = P}
    ⟨_, 0, by simp, rfl⟩
  refine ⟨h, e, fun y => ?_⟩
  have z : h (d (y - h (d y))) = 0 := by simp [e]
  generalize y - h (d y) = y at z
  let b := Module.Free.chooseBasis R N
  rw [← b.linearCombination_repr (d y), Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (fun u => ?_) trivial
  obtain ⟨l, hl⟩ : ∃ l : N →ₗ[R] R, l (d y) = 1 := u.exists_left_inv.elim fun c h => ⟨c • b.coord k, h⟩
  refine mx _ ⟨h + (l - l ∘ₗ d ∘ₗ h).smulRight y, fun n => by simp [e, z, hl], rfl⟩ (lt_of_le_not_ge ?_ fun le => ?_)
  · rintro _ ⟨n, rfl⟩
    exact ⟨d (h n), by simp [e]⟩
  · obtain ⟨n, rfl⟩ := @le y ⟨d y, by simp [z, hl]⟩
    simp [(e n).symm.trans z] at hl

end

theorem isIso_of_minimal [∀ i, Module.Finite R (Y.X i)] [∀ i, Module.Free R (Z.X i)] [∀ i, Module.Finite R (Z.X i)] (hY : Minimal Y)
    (hZ : Minimal Z) (f : Y ⟶ Z) (q : QuasiIso ((tens (residue R)).cx.map f)) : IsIso f := by
  have z {Y : Cx R} (h : Minimal Y) (i j) : ((tens (residue R)).cx.obj Y).d i j = 0 :=
    let := (residue R).toAlgebra
    ModuleCat.hom_ext (baseChange_zero (S := ResidueField R) ker_residue.ge (h i j))
  have iso (i) : IsIso (f.f i) := (ConcreteCategory.isIso_iff_bijective _).2 (bijective_of_residue (f.f i).hom (residue R).toAlgebra
    (Algebra.algebra_ext _ _ fun _ => rfl) ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_of_d_zero (z hY) (z hZ) ((tens (residue R)).cx.map f) i)))
  exact Hom.isIso_of_components f

theorem exists_min [IsNoetherianRing R] (P : Cx R) [∀ i, Module.Free R (P.X i)] [∀ i, Module.Finite R (P.X i)] :
    ∃ (Q : Cx R) (a : Q ⟶ P) (b : P ⟶ Q), Minimal Q ∧ (∀ i, Module.Free R (Q.X i) ∧ Module.Finite R (Q.X i)) ∧
      a ≫ b = 𝟙 _ ∧ Htpy (b ≫ a) (𝟙 _) := by
  choose h e sm using fun i j => exists_outer (P.d j i).hom
  have dd (i j k y) : (P.d j k).hom ((P.d i j).hom y) = 0 := congr($(P.d_comp_d i j k).hom y)
  obtain ⟨w, hw, wf⟩ : ∃ w : P ⟶ P, (ho R).map w = 𝟙 _ ∧
      ∀ i y, (w.f i).hom y = y - (h (i + 1) i ((P.d _ _).hom y) + (P.d _ _).hom (h i (i - 1) y)) :=
    ⟨𝟙 P - bd fun i j => ModuleCat.ofHom (h i j), by simp, by simp [bd_f]⟩
  have cube : w ≫ w ≫ w = w ≫ w := hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun y => by simp [wf, dd, e])
  obtain ⟨Q, a, b, ab, ba⟩ := IsIdempotentComplete.idempotents_split P (w ≫ w) (by simp [cube])
  refine ⟨Q, a, b, fun i j => ?_, fun i => free_of_retract (a.f i) (b.f i) congr($(ab).f i), ab, by simp [ba, htpy_iff, hw]⟩
  by_cases r : i + 1 = j
  swap
  · simp [Q.shape i j r]
  subst r
  have : Q.d i (i + 1) = (a ≫ w ≫ w).f i ≫ P.d i (i + 1) ≫ b.f _ := by
    rw [← b.comm, ← comp_f_assoc, ← ba, reassoc_of% ab, ab, id_f, Category.id_comp]
  have k (y) : Sm (maximalIdeal R) ((P.d i (i + 1)).hom ((w.f i).hom y)) := by simpa [wf, dd] using sm (i + 1) i y
  rw [this]
  rintro _ ⟨y, rfl⟩
  exact (k _).map (b.f _).hom

end ArtinAllFields.OperatorCalculus.Mod
