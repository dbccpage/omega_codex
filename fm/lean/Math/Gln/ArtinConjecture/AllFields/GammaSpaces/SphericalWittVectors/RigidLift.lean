import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.TensorExtVanishing
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Comparison
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.AdamsObstruction
noncomputable section
open CategoryTheory Limits
namespace ArtinAllFields.GammaSpaceModel.Witt
open Ch ArtinAllFields.SphereSpectrum

section
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]

variable (M) in
abbrev dg0 : DifferentialGrading M := ⟨0, fun n => if n = 0 then ⊤ else ⊥⟩

theorem isDG_degree_zero : @IsDifferentialGraded R M _ _ _ (dg0 M) := by
  let _ := dg0 M
  have mem (n) (x : M) : x ∈ DifferentialGrading.X n ↔ n = 0 ∨ x = 0 := by
    show x ∈ ite _ _ _ ↔ _
    split <;> simp [*]
  refine ⟨fun r _ => (smul_zero r).symm, fun r n x => ?_, fun _ => rfl, fun _ => zero_mem _, ?_, fun n h => if_neg h.ne⟩
  · rw [mem, mem]; rintro (h | h) <;> simp [h]
  let g := (DirectSum.of (fun n => DifferentialGrading.X (M := M) n) 0).comp ((AddMonoidHom.id M).codRestrict _ fun x => (mem 0 x).2 (.inl rfl))
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun x => ?_, fun x => DirectSum.coeAddMonoidHom_of ..⟩
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n x =>
    obtain ⟨x, h⟩ := x
    rw [DirectSum.coeAddMonoidHom_of]
    obtain rfl | rfl := (mem _ _).1 h
    · rfl
    · exact (map_zero g).trans (map_zero _).symm
  | add x y a b => rw [map_add, map_add, a, b]

variable [DifferentialGrading M] [DifferentialGrading N] (h : IsDifferentialGraded R M) (z : ∀ x : M, x ∈ DifferentialGrading.X 0)
include h z

theorem eq_zero_of_deg {n : ℤ} {x : M} (hx : x ∈ DifferentialGrading.X n) (hn : n ≠ 0) : x = 0 := by
  rw [← h.part_self (z x), h.part_apply _ hx, if_neg (by omega)]

theorem d_eq_zero (x : M) : d x = 0 := eq_zero_of_deg h z (h.d_mem (z x)) (by omega)

theorem deg_zero (z' : ∀ x : N, x ∈ DifferentialGrading.X 0) (f : M →+ N) : Deg 0 f := fun n x hx => by
  by_cases hn : n = 0
  · subst hn; exact z' _
  · rw [eq_zero_of_deg h z hx hn, map_zero]; exact zero_mem _
end

variable {p : ℕ} {I : Type} [SmallCategory I] (V : I ⥤ ModuleCat.{0} (ZMod p))

abbrev cx0 : Cx p I where
  M i := V.obj i
  dg _ := dg0 _
  isDG _ := isDG_degree_zero
  map φ := (V.map φ).hom.toAddMonoidHom
  isHom {i j} _ := letI := dg0 (V.obj i); letI := dg0 (V.obj j)
    ⟨deg_zero (isDG_degree_zero (R := ZMod p)) (fun _ => AddSubgroup.mem_top _) (fun _ => AddSubgroup.mem_top _) _, fun _ => (map_zero _).symm⟩
  map_id _ _ := by simp
  map_comp _ _ _ := by simp

def Disc (X : Cx p I) : Prop := ∀ i (x : X.M i), x ∈ DifferentialGrading.X 0

theorem discrete_degreeZeroComplex : Disc (cx0 V) := fun _ x => AddSubgroup.mem_top x

variable {X Y : Cx p I}

theorem Disc.d (h : Disc X) (i) (x : X.M i) : d x = 0 := d_eq_zero (X.isDG i) (h i) x

theorem Disc.isMap (h : Disc X) (k : Disc Y) (f : ∀ i, X.M i →ₗ[ZMod p] Y.M i)
    (nat : ∀ {i j} (φ : i ⟶ j) x, f j (X.map φ x) = Y.map φ (f i x)) : IsMap (𝟭 I) X Y 0 fun i x => f i x :=
  ⟨⟨fun i => (f i).map_add, fun i => deg_zero (X.isDG i) (h i) (k i) (f i).toAddMonoidHom, nat⟩,
    fun i x => (k.d i _).trans (by rw [h.d]; exact (f i).map_zero.symm)⟩

theorem Disc.qis (h : Disc X) (k : Disc Y) (f : ∀ i, X.M i →ₗ[ZMod p] Y.M i)
    (nat : ∀ {i j} (φ : i ⟶ j) x, f j (X.map φ x) = Y.map φ (f i x)) (bij : ∀ i, Function.Bijective (f i)) : IsDiagramQuasiIso X Y fun i x => f i x :=
  ⟨h.isMap k f nat, fun i => ⟨fun x y _ e => ⟨0, (bij i).1 (by simpa [k.d] using e)⟩,
    fun y _ => ((bij i).2 y).imp fun x e => ⟨0, h.d i x, by simpa⟩⟩⟩

def Disc.tens {Z : Cx p I} (h : Disc X) (k : Disc Y) (l : Disc Z) (mul : ∀ j, X.M j →ₗ[ZMod p] Y.M j →ₗ[ZMod p] Z.M j)
    (t : ∀ j, IsTensorProduct (mul j)) (nat : ∀ {i j} (φ : i ⟶ j) x y, Z.map φ (mul i x y) = mul j (X.map φ x) (Y.map φ y)) : X.Tens Y Z where
  mul := mul
  isTensorProduct := t
  deg j {m n x y} hx hy := by
    by_cases hm : m = 0
    · simpa [hm] using deg_zero (Y.isDG j) (k j) (l j) (mul j x).toAddMonoidHom hy
    · simp [eq_zero_of_deg (X.isDG j) (h j) hx hm]
  d_mul j _ _ _ _ := by simp [h.d, k.d, l.d]
  nat := nat

theorem nonempty_single : Nonempty ((cxD p I).obj (cx0 V) ≅ (DerivedCategory.singleFunctor _ 0).obj V) := by
  let K := (cochain p I).obj (cx0 V)
  have z (X : Cx p I) (h : Disc X) (n : ℤ) (hn : n ≠ 0) : IsZero (((cochain p I).obj X).X n) := Functor.isZero _ fun i =>
    have z (x : (X.isDG i).piece (-n)) : x = 0 := Subtype.ext (eq_zero_of_deg (X.isDG i) (h i) (n := -n) x.2 (by omega))
    @ModuleCat.isZero_of_subsingleton _ _ _ (subsingleton_of_forall_eq _ z)
  have : K.IsStrictlyGE 0 := (K.isStrictlyGE_iff 0).2 fun n h => z _ (discrete_degreeZeroComplex V) n (by omega)
  have : K.IsStrictlyLE 0 := (K.isStrictlyLE_iff 0).2 fun n h => z _ (discrete_degreeZeroComplex V) n (by omega)
  obtain ⟨M, ⟨e⟩⟩ := K.exists_iso_single 0
  have e₀ : K.X 0 ≅ V := NatIso.ofComponents (fun i => letI := dg0 (V.obj i)
    (LinearEquiv.ofTop ((isDG_degree_zero (R := ZMod p) (M := V.obj i)).piece 0) (eq_top_iff.2 fun x _ => by exact discrete_degreeZeroComplex V i x)).toModuleIso)
    fun _ => by rfl
  have e₁ := (HomologicalComplex.eval _ _ (0 : ℤ)).mapIso e.symm
  have e₂ : M ≅ V := (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) M).symm ≪≫ e₁ ≪≫ e₀
  exact ⟨DerivedCategory.Q.mapIso (e ≪≫ Functor.mapIso _ e₂)⟩

variable [Fact p.Prime] {V}

theorem Rigid.hom (h : Rigid V) {M N : D (ZMod p) I} (a : (cxD p I).obj (cx0 V) ≅ M) (b : (cxD p I).obj (cx0 V) ≅ N) (n : ℤ) (hn : 1 ≤ n)
    (φ : M ⟶ N⟦n⟧) : φ = 0 := by
  obtain ⟨e⟩ := nonempty_single V
  have := hasExt_of_hasDerivedCategory.{1} (I ⥤ ModuleCat.{0} (ZMod p))
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
  have := subsingleton_of_forall_eq _ (h k)
  rw [← cancel_epi (e.symm ≪≫ a).hom, ← cancel_mono ((b.symm ≪≫ e).hom⟦((k + 1 : ℕ) : ℤ)⟧')]
  exact (Abelian.Ext.homEquiv (X := V) (Y := V) (n := k + 1)).symm.injective (this.elim _ _)

theorem Rigid.nonempty (h : Rigid V) : Nonempty (GammaLift (cx0 V)) := by
  obtain ⟨e⟩ := nonempty_single V
  obtain ⟨A, ⟨a⟩⟩ := exists_moore ((DerivedCategory.singleFunctor _ 0).obj V) fun n hn => Rigid.hom h e e n (by omega)
  exact ⟨.ofIso A (e ≪≫ a.symm)⟩

theorem Rigid.gSph_id_of_rigid (h : Rigid V) (a b : GammaLift (cx0 V)) : GSph a b 0 fun _ x => x :=
  (gammaSpherical_iff_spherical (𝟙 (cx0 V))).2 (spherical_of_ext (Rigid.hom h a.iso b.iso) _)

theorem rigid_discrete {α : Type} (V : Discrete α ⥤ ModuleCat.{0} (ZMod p)) : Rigid V := by
  have : Projective V := ⟨fun f e _ => ⟨Discrete.natTrans fun i => Projective.factorThru (f.app i) (e.app i),
    NatTrans.ext (funext fun _ => Projective.factorThru_comp _ _)⟩⟩
  intro _ n x
  exact Abelian.Ext.eq_zero_of_projective x

end ArtinAllFields.GammaSpaceModel.Witt
