import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryOrdinary
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes.BlockTriangle
open CategoryTheory CochainComplex Sh _root_.ArtinAllFields.Cx
variable {p N M : ℕ} {A : Type} [CommRing A] {ι κ : Type 1}

set_option backward.isDefEq.respectTransparency false in
theorem cone_map {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Limits.HasBinaryBiproducts 𝒞] [Category 𝒟] [Preadditive 𝒟] [Limits.HasBinaryBiproducts 𝒟]
    (Φ : 𝒞 ⥤ 𝒟) [Φ.Additive] {X Y : CochainComplex 𝒞 ℤ} (f : X ⟶ Y) (a b h k) :
    (Φ.mapHomologicalComplex _).map (mappingCone.map f f a b h) ≫ (mappingCone.mapHomologicalComplexIso f Φ).hom =
      (mappingCone.mapHomologicalComplexIso f Φ).hom ≫ mappingCone.map _ _ ((Φ.mapHomologicalComplex _).map a) ((Φ.mapHomologicalComplex _).map b) k := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  ext n
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  simp [mappingCone.map, mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso, ← Φ.map_comp, -Functor.map_comp]

section
variable {X Y Z X' Y' Z' : ArtinAllFields.OperatorCalculus.Cx A} (p) (a : ι → (X ⟶ X)) (b : ι → (Y ⟶ Y)) (c : ι → (Z ⟶ Z))

structure All : Prop where
  out : ∀ {R : Type} [CommRing R] {γ : A →+* R} (Φ : ArtinAllFields.OperatorCalculus.Coeff γ), IsUnit (p : R) → Tri (fun T => Φ.cx.map (a T)) (fun T => Φ.cx.map (b T)) fun T => Φ.cx.map (c T)

structure Same : Prop where
  out : ∀ {R : Type} [CommRing R] {γ : A →+* R} (Φ : ArtinAllFields.OperatorCalculus.Coeff γ), IsUnit (p : R) → Eqv (fun T => Φ.cx.map (a T)) fun T => Φ.cx.map (b T)

variable {p a b c} {a' : ι → (X' ⟶ X')} {b' : ι → (Y' ⟶ Y')} {c' : ι → (Z' ⟶ Z')}

theorem All.congr (h : All p a b c) (x : Same p a a') (y : Same p b b') (z : Same p c c') : All p a' b' c' := ⟨fun Φ u => (h.1 Φ u).congr (x.1 Φ u) (y.1 Φ u) (z.1 Φ u)⟩
theorem Same.refl : Same p a a := ⟨fun _ _ => .refl⟩
theorem Same.symm (h : Same p a b) : Same p b a := ⟨fun Φ u => (h.1 Φ u).symm⟩

theorem Same.ex (h : ∃ e : X ≅ Y, Carries e.hom a b) (T : κ → ι) : Same p (fun k => a (T k)) fun k => b (T k) :=
  h.elim fun e h => ⟨fun Φ _ => .iso (Φ.cx.mapIso e) fun k => ((CommSq.mk (h (T k))).map Φ.cx).w⟩

theorem Same.isog {f : X ⟶ Y} {k : ℕ} (i : Isog ((p : A) ^ k) f) (h : Carries f a b) : Same p a b := by
  obtain ⟨g, ⟨x⟩, ⟨y⟩⟩ := i
  refine ⟨fun {R} _ γ Φ u => .of (Isog.isHomotopyEquivalence_of_isog_of_isUnit (u := (p : R) ^ k) ⟨Φ.cx.map g, ?_⟩ (u.pow k)) fun T => ((CommSq.mk (h T)).map Φ.cx).w⟩
  have s (r : A) {X : ArtinAllFields.OperatorCalculus.Cx A} (f : X ⟶ X) : Φ.cx.map (r • f) = γ r • Φ.cx.map f := HomologicalComplex.hom_ext _ _ fun n => Φ.smul r (f.f n)
  rw [← Φ.cx.map_comp, ← Φ.cx.map_comp, ← Φ.cx.map_id, ← Φ.cx.map_id, ← map_natCast γ, ← map_pow, ← s, ← s]
  exact ⟨⟨Φ.F.mapHomotopy x⟩, ⟨Φ.F.mapHomotopy y⟩⟩

theorem all_cone (f : X ⟶ Y) (k : ∀ T, f ≫ b T = a T ≫ f) : All p a b fun T => mappingCone.map _ _ _ _ (k T) :=
  ⟨fun Φ _ => (tri_cone (Φ.cx.map f) fun T => ((CommSq.mk (k T)).map Φ.cx).w).congr .refl .refl
    (Eqv.iso (mappingCone.mapHomologicalComplexIso f Φ.F) fun _ => cone_map ..).symm⟩
end

variable [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  (x : StageRingProduct R →+* A) (𝒜 : ℕ → Set (Pos D.K)) (y : Datum N (StageRingProduct R) S) (B : Sh.Blk N M D.K) (T : ι → D.Ops N S R) (α β : Tower M D.K R)

theorem ps_prod [Algebra ℤ_[p] A] {K : Type} [Field K] [NumberField K] (X : Side p K) {V : Set (Pl K)} (fin : V.Finite) (δ : Fin M → (Af K)ˣ →* Aˣ) :
    ps X V δ = ps X V fun k => ∏ᶠ v ∈ V, (δ k).comp (part {v}) := by
  have e (k a) : (∏ᶠ v ∈ V, (δ k).comp (part {v})) (part V a) = δ k (part V a) := by
    simp only [finprod_mem_eq_finite_toFinset_prod _ fin, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
    rw [← map_prod, FixedFieldPlaces.prod_part, part_part, Set.inter_self]
  have : X.wt V δ = X.wt V fun k => ∏ᶠ v ∈ V, (δ k).comp (part {v}) := MonoidHom.ext fun t => by
    simp only [Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, e]
  delta ps psRel; rw [this]

attribute [local irreducible] patch patchOp

structure Three : Prop where
  out : All p (fun a => D.patchedOperatorEnd x 𝒜 (T a) y) (fun a => (D.blockPatchedOperator x 𝒜 (T a) y B).app α) fun a => (D.blockPatchedOperator x 𝒜 (T a) y B).app β

theorem all_blockComplex_mappingCone (f : α ⟶ β) : All p (fun a => (D.blockPatchedOperator x 𝒜 (T a) y B).app α) (fun a => (D.blockPatchedOperator x 𝒜 (T a) y B).app β)
    fun a => (D.blockPatchedOperator x 𝒜 (T a) y B).app fun i => mappingCone (f i) := by
  delta Num.blockPatchedOperator Num.bcx
  generalize (fun i : StageIndex₂ => parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) = 𝔅
  obtain ⟨e, -, h⟩ := patch_cone D.X (D.lev S) x 𝔅 𝒜 f
  exact (all_cone _ fun a => (patchOp D.X (D.lev S) x 𝔅 𝒜 (T a)).naturality f).congr .refl .refl (Same.ex ⟨e, h⟩ T).symm

variable {x 𝒜 y B α β} (ok : y.Ok) (ae : FactorsThroughGerm x) (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) (inv : ∀ m, B.Inv D.X (𝒜 m)) (le : B.V ⊆ wild p _)
include ok ae su inv le

theorem same_block_operators_of_quasiIsogeny (h : IsTower B.V α) (h' : IsTower B.V β) (f : α ⟶ β) (c : ℕ) (q : ∀ i : StageIndex₂, IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) (f i)) :
    Same p (fun a => (D.blockPatchedOperator x 𝒜 (T a) y B).app α) fun a => (D.blockPatchedOperator x 𝒜 (T a) y B).app β := by
  obtain ⟨b, hb⟩ := h.within
  obtain ⟨b', hb'⟩ := h'.within
  have st := ok.ring
  have := Sh.ChartFlagComparison.isog_patch ae D.X (D.lev S) (fun i => parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) 𝒜 f (p ^ c) (4 * (b + b') + 4) <| .of_forall fun i =>
    (isEx_par D.X (D.isChar ok i) (le.trans (D.isLev S _).wild) (su _) (inv _)).isog (fun k l => hb i k (by omega)) (fun k l => hb' i k (by omega))
      (fun k => ⟨h.mod i k, h'.mod i k⟩) (q i)
  rw [map_pow, map_natCast, ← pow_mul] at this
  exact .isog (f := (D.bcx x 𝒜 y B).map f) this fun a => ((D.blockPatchedOperator x 𝒜 (T a) y B).naturality f).symm

theorem tri_blk (ix : Fin M → Fin N) (hi : ∀ v k, ix k = B.idx v k) (f : ∀ i, α i ⟶ β i) (t : IsTower B.V α) (c : ℕ)
    (q : ∀ i, ∃ q : α i ⟶ one.obj (ps D.X B.V fun k => D.stageCharacter₂ y i (ix k)), IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) q) : Three x 𝒜 y B T β fun i => mappingCone (f i) := by
  choose q hq using q
  have l (m) := le.trans (D.isLev S m).wild
  have fin := (D.isLev S 0).finite.subset (l 0)
  have s := same_block_operators_of_quasiIsogeny T ok ae su inv le t (isTower_one fun i => isMod_ps D.X fin (ok.ring _).nil fun k => Sh.ChartFlagComparison.smooth (D.isChar ok i) (l _) (ix k)) q c hq
  obtain ⟨e, h⟩ := D.exists_blockComplex_iso ok x le (fun i => one.obj (ps D.X B.V fun k => D.stageCharacter₂ y i (ix k)))
    (funext fun i => congrArg one.obj ((ps_prod D.X fin _).trans (by simp only [← hi])))
  exact ⟨((all_blockComplex_mappingCone x 𝒜 y B T α β f).congr s .refl .refl).congr (Same.ex ⟨_, (h 𝒜 inv).1⟩ T) .refl .refl⟩

end ArtinAllFields.EF.RankInduction₂.InductionComplexes.BlockTriangle
