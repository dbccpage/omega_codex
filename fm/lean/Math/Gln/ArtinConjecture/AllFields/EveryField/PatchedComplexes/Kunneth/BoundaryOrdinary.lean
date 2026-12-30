import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
open scoped Classical ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr
namespace ArtinAllFields.EF.Sh
open CategoryTheory _root_.ArtinAllFields.Cx ExactFreeChains
variable {p N M n : ℕ} [Fact p.Prime]

theorem PatchedKunneth.same_block {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S A} {δ : Fin N → (Af K)ˣ →* Rˣ} {B : Blk N M K}
    (h : IsChar p S δ) (le : B.V ⊆ S) (inv : B.Inv X A) {δ' : Fin M → (Af K)ˣ →* Rˣ} (eq : ∀ v ∈ B.V, ∀ i a, δ' i (part {v} a) = δ (B.idx v i) (part {v} a)) :
    Same X S S A (indSub (parRel X S δ B) (ps X B.V δ')) (X.principalSeriesAt R S δ) (LinearMap.proj 1 ∘ₗ (indSub (psRel X B.V δ') (.trivial R Unit R)).subtype) := by
  have fin := h.lev.finite
  have fn := fin.subset le
  obtain ⟨e, he⟩ := Par.par_ps X fin h.nil le eq
  refine ⟨fun f m => (coef_ps R X S δ).le ⟨fun x => ?_, Rest.comp m.2 _⟩, fun s f m z a ha => Subtype.ext (funext fun g => ?_), fun g m => ?_⟩
  · have := (e.hom.hom ⟨_, m.1 x⟩).2
    rwa [funext (he _)] at this
  · obtain ⟨ι, _, hι⟩ := Par.exists_levi X fn
    have := ((Par.mem_par fin le).1 (m.1 a)).eqv (hι g).2 1
    rw [one_mul, (part S).map_one, mul_one] at this
    rw [← ((Par.mem_ps fn).1 (f a).2).off, ← this]
    refine mul_eq_zero_of_right _ ((congrArg (f _).1 (inv_mul_cancel _)).trans (z _ fun F sh => ?_))
    exact (ha F sh).imp_right (.imp_right (inv _ _ _ _ _ (Par.tri_part (hι g).2 S)))
  · have one (b : GA K N) : part S (part Sᶜ b) = 1 := by simp [part_part]
    obtain ⟨G, k, rfl⟩ := (same_ind X (S := S) (𝔅 := psRel X S δ) (fun b => ⟨1, by simp [one, Side.IsTri], by simp⟩) (.inl rfl) _).surj g ((coef_ps R X S δ).ge m)
    refine ⟨_, (same_ind X (S := S) (𝔅 := parRel X S δ B) (fun b => (Par.mem_rel fn).2 ⟨1, (one b).symm ▸ Par.tri_one, by simp⟩) (.inl rfl) _).sub (e.inv.hom ∘ G)
      ⟨fun x => (indMap _ e.inv ⟨_, k.1 x⟩).2, Rest.comp k.2 e.inv.hom.toLinearMap⟩, funext fun a => (he _ 1).symm.trans ?_⟩
    exact congrArg (fun f : ps X S δ ⟶ ps X S δ => (f.hom (G a)).1 1) e.inv_hom_id

theorem PatchedKunneth.one_square {R G : Type} [CommRing R] [Group G] {Φ Ψ : Rep.{0} R G ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Φ.Additive] [Ψ.Additive] (T : Φ ⟶ Ψ) (V) {Y Y'} (e : Φ.obj V ≅ Y)
    (e' : Ψ.obj V ≅ Y') {f} (h : T.app V ≫ e'.hom = e.hom ≫ f) :
    (Functor.whiskerLeft one (totMap T)).app V ≫ (((totOne Ψ).app V).symm ≪≫ e').hom = (((totOne Φ).app V).symm ≪≫ e).hom ≫ f := by
  have : ((totOne Φ).app V).hom ≫ (Functor.whiskerLeft one (totMap T)).app V = T.app V ≫ ((totOne Ψ).app V).hom := totOne_totMap T V
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Iso.eq_inv_comp, reassoc_of% this, Iso.hom_inv_id_assoc, h]

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {y : Datum N (StageRingProduct R) S} (ok : y.Ok)
include ok

open Polynomial in
theorem Datum.Ok.exists_roots (nb : y.Numbered) (f : Fin n → Fin N) : ∃ z : Datum n (StageRingProduct R) S, z.δ = y.δ ∘ f ∧ z.Numbered ∧ z.Ok := by
  have _i (j) := (ok.ring j).isLocal
  have : Nontrivial (StageRingProduct R) := (Pi.evalRingHom (fun i : StageIndex₂ => R i.1) (0, 0)).domain_nontrivial
  let Q (v : Tame S) : (StageRingProduct R)[X] := Lagrange.nodal .univ fun i => (y.δ (f i) v.φ).val - 1
  have mon (v) : (Q v).Monic := Lagrange.nodal_monic
  refine ⟨⟨y.δ ∘ f, fun v i => (y.poly v %ₘ Q v).coeff i, fun v => esym fun i => (y.δ (f i) v.φ).val⟩, rfl, ⟨fun _ => rfl, fun v i => ?_⟩, ok.deep, ok.ring,
    fun i => ⟨fun k => (ok.small i).δ (f k), fun v k u => ?_⟩⟩
  · refine (nb.τ v (f i)).trans (congrArg _ (Eq.symm ?_))
    rw [Datum.poly]
    simp only [C_mul_X_pow_eq_monomial]
    rw [sum_modByMonic_coeff (mon v) (by simp [Q])]
    exact eval₂_modByMonic_eq_self_of_root (Lagrange.eval_nodal_at_node (v := fun i => (y.δ (f i) v.φ).val - 1) (Finset.mem_univ i))
  · let g : StageRingProduct R →+* _ := (IsLocalRing.residue (R i.1)).comp (Pi.evalRingHom _ i)
    have z (k) : g (y.η v k) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 ((ok.small i).η v k)
    refine (u.map (IsLocalRing.residue _)).ne_zero ((coeff_map (p := y.poly v %ₘ Q v) g k).symm.trans ?_)
    simp [map_modByMonic g (mon v), Datum.poly, Polynomial.map_sum, z]

variable [∀ j, Algebra ℤ_[p] (R j)] (x : StageRingProduct R →+* A) {B : Blk N M D.K} (le : B.V ⊆ wild p _) (π : Tower M D.K R)
  (hπ : π = fun i => one.obj (ps D.X B.V fun k => ∏ᶠ v ∈ B.V, (D.stageCharacter₂ y i (B.idx v k)).comp (part {v})))
include le hπ

theorem Num.exists_blockComplex_iso : ∃ e : ∀ 𝒜, (∀ m, B.Inv D.X (𝒜 m)) → ((D.bcx x 𝒜 y B).obj π ≅ D.patchedFlagComplex x 𝒜 y), ∀ 𝒜 h,
    (Carries (e 𝒜 h).hom (fun T : D.Ops N S R => (D.blockPatchedOperator x 𝒜 T y B).app π) fun T => D.patchedOperatorEnd x 𝒜 T y) ∧
    ∀ 𝒜' h' (l : 𝒜' ≤ 𝒜), (e 𝒜 h).hom ≫ (show D.patchedFlagComplex x 𝒜 y ⟶ D.patchedFlagComplex x 𝒜' y from (patchingFunctor x).map fun _ => Ch.IsDifferentialGraded.toHom _ _ (Ch.Sys.map _ _ id id)) =
      (patchRes _ _ x _ l).app π ≫ (e 𝒜' h').hom := by
  obtain ⟨δ, rfl, eq⟩ : ∃ δ : ∀ i : StageIndex₂, Fin M → (Af D.K)ˣ →* (R i.1)ˣ, (π = fun i => one.obj (ps D.X B.V (δ i))) ∧
      ∀ i, ∀ v ∈ B.V, ∀ k a, δ i k (part {v} a) = D.stageCharacter₂ y i (B.idx v k) (part {v} a) := ⟨_, hπ, fun i v m k a => by
    have fin := (D.isLev S 0).finite.subset (le.trans (D.isLev S 0).wild)
    rw [finprod_mem_eq_finite_toFinset_prod _ fin, MonoidHom.finsetProd_apply, Finset.prod_eq_single_of_mem v (fin.mem_toFinset.2 m) fun w _ ne => ?_]
    · rw [MonoidHom.comp_apply, part_part, Set.inter_self]
    · rw [MonoidHom.comp_apply, part_part, Set.singleton_inter_eq_empty.2 (show w ∉ {v} from ne), Lc.part_empty, map_one]⟩
  clear hπ
  have s (𝒜 : ℕ → _) (h : ∀ m, B.Inv D.X (𝒜 m)) (i : StageIndex₂) := PatchedKunneth.same_block D.X (D.isChar ok i) (le.trans (D.isLev S _).wild) (h i.2) (eq i)
  have sq {Y₁ Y₂ Y₃ Y₄ : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (a : Y₁ ⟶ Y₂) (b : Y₂ ⟶ Y₄) (c : Y₁ ⟶ Y₃) (d : Y₃ ⟶ Y₄) (h : ∀ i, a i ≫ b i = c i ≫ d i) :
      (patchingFunctor x).map a ≫ (patchingFunctor x).map b = (patchingFunctor x).map c ≫ (patchingFunctor x).map d := by
    rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ (funext h)
  refine ⟨fun 𝒜 h => (patchingFunctor x).mapIso (Pi.isoMk fun i =>
    ((totOne (chains D.X (D.lev S i.2) (parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) (𝒜 i.2))).app (ps D.X B.V (δ i))).symm ≪≫ (s 𝒜 h i).iso),
    fun 𝒜 h => ⟨fun T => sq _ _ _ _ fun i => ?_, fun 𝒜' h' l => Eq.symm (sq _ _ _ _ fun i => ?_)⟩⟩
  · exact PatchedKunneth.one_square ((T i).nat _ _) (ps D.X B.V (δ i)) _ _ ((s 𝒜 h i).carries (T i))
  · refine PatchedKunneth.one_square (chainsRestrict D.X _ _ (l i.2)) (ps D.X B.V (δ i)) (s 𝒜 h i).iso (s 𝒜' h' i).iso ?_
    refine square (e := id) (isMap_sysOf D.X _ _ (𝟙 _) (l i.2)) (s 𝒜' h' i).isMap (s 𝒜 h i).isMap ?_ D.X.valid_sys D.X.valid_sys D.X.valid_sys D.X.valid_sys fun _ _ _ => rfl
    exact ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ z => by
      rw [List.map_id]; exact fun a m => z a fun F s => (m F s).imp_right (.imp_right (l i.2 ·))⟩

theorem PatchedKunneth.blockComplex_iso_ordinaryComplex {𝒜} (h : 𝒜 = ⊥ ∨ 𝒜 = ⊤) : ∃ e : (D.bcx x 𝒜 y B).obj π ≅ D.patchedFlagComplex x 𝒜 y,
    Carries e.hom (fun T : D.Ops N S R => (D.blockPatchedOperator x 𝒜 T y B).app π) fun T => D.patchedOperatorEnd x 𝒜 T y :=
  let ⟨e, k⟩ := D.exists_blockComplex_iso ok x le π hπ
  have inv (m) : B.Inv D.X (𝒜 m) := by obtain rfl | rfl := h; exacts [fun _ _ _ _ _ _ m => False.elim m, fun _ _ _ _ _ _ _ => trivial]
  ⟨e 𝒜 inv, (k 𝒜 inv).1⟩

end ArtinAllFields.EF.Sh
