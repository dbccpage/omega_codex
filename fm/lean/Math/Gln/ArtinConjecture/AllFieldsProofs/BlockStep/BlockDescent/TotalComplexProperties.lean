import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.TotalComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory CategoryTheory.Limits ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh

variable {A : Type} [CommRing A] {r : ℕ} {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞]

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) (j : ℕ)

theorem εA_nat (V V' : 𝒞) (f : V ⟶ V') (n : ℤ) (x : (Y.KoszulTensorFunctor.obj V).X n) :
    ((Y.KoszulTensorFunctor.map f).f n).hom ((Y.εA h j V).f n x) = (Y.εA h j V').f n (((Y.KoszulTensorFunctor.map f).f n).hom x) :=
  funext fun J => funext fun m => (h.ε_nat V V' f J m.1 (x J m)).symm

abbrev zT (π : CochainComplex 𝒞 ℤ) : AdditiveChainMapModIdeal ((tot Y.ConeFunctor).obj π) ((tot Y.ConeFunctor).obj π) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) :=
  AdditiveChainMapModIdeal.ofHom ((totMap (Y.zConeNatTrans h)).app π) _
abbrev ΘT (π : CochainComplex 𝒞 ℤ) : AdditiveChainMapModIdeal ((tot Y.ConeFunctor).obj π) ((tot Y.KoszulTensorFunctor).obj π) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) :=
  AdditiveChainMapModIdeal.ofHom ((totMap (Y.ΘN h)).app π) _
abbrev εT {π : CochainComplex 𝒞 ℤ} {w : ℕ} (hw : Within w π) :
    AdditiveChainMapModIdeal ((tot Y.KoszulTensorFunctor).obj π) ((tot Y.KoszulTensorFunctor).obj π) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) :=
  totalEndMap (fun V => Y.εA h j V) (Y.εA_nat h j) hw

def TotalComplexProperties {π : CochainComplex 𝒞 ℤ} {w : ℕ} (hw : Within w π) (n : ℤ) : Prop := Good (Y.zT h j π) (Y.εT h j hw) (Y.ΘT h j π) n

theorem GT_single {V : CochainComplex 𝒞 ℤ} {a : ℤ} (hz : ∀ i ≠ a, IsZero (V.X i)) {w : ℕ} (hw : Within w V)
    (Gc : ∀ m, Y.G h j (V.X a) m) (n : ℤ) : Y.TotalComplexProperties h j hw n := by
  have hn : a + (n - a) = n := by ring
  refine good_transfer_H (columnToTotalCohomology hz _ hn) (columnToTotalCohomology hz _ hn) (columnToTotalCohomology_bijective hz _ hn) (columnToTotalCohomology_bijective hz _ hn) (fun c => ?_) (fun c => ?_)
    (fun c => ?_) (Gc (n - a))
  · obtain ⟨x, hx, rfl⟩ := cls_surj c
    show (columnToTotalCohomology (Φ := Y.ConeFunctor) hz (Ideal.span {Y.ϖ} ^ j) hn) ((Y.zA h j (V.X a)).H _ (cls x hx)) =
      (Y.zT h j V).H n ((columnToTotalCohomology (Φ := Y.ConeFunctor) hz (Ideal.span {Y.ϖ} ^ j) hn) (cls x hx))
    rw [AdditiveChainMapModIdeal.H_cls, columnToTotalCohomology_cls, columnToTotalCohomology_cls, AdditiveChainMapModIdeal.H_cls]
    exact cls_congr _ (congr(($(totOf_totMap (Φ := Y.ConeFunctor) (V := V) (a := a) (b := n - a) (n := n) (Y.zConeNatTrans h))).hom x)).symm
  · obtain ⟨x, hx, rfl⟩ := cls_surj c
    show (columnToTotalCohomology (Φ := Y.KoszulTensorFunctor) hz (Ideal.span {Y.ϖ} ^ j) hn) ((Y.εA h j (V.X a)).H _ (cls x hx)) =
      (Y.εT h j hw).H n ((columnToTotalCohomology (Φ := Y.KoszulTensorFunctor) hz (Ideal.span {Y.ϖ} ^ j) hn) (cls x hx))
    rw [AdditiveChainMapModIdeal.H_cls, columnToTotalCohomology_cls, columnToTotalCohomology_cls, AdditiveChainMapModIdeal.H_cls]
    exact cls_congr _ (totalEndMap_of _ _ hw hn x).symm
  · obtain ⟨x, hx, rfl⟩ := cls_surj c
    rw [AdditiveChainMapModIdeal.H_cls, columnToTotalCohomology_cls, columnToTotalCohomology_cls, AdditiveChainMapModIdeal.H_cls]
    exact cls_congr _ (congr(($(totOf_totMap (Φ := Y.ConeFunctor) (V := V) (a := a) (b := n - a) (n := n) (Y.ΘN h))).hom x)).symm
end FunctorialDescentData

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) (j : ℕ)

theorem G_zero {X : 𝒞} (hX : IsZero X) (n : ℤ) : Y.G h j X n :=
  good_triv (H_subsingleton (ModuleCat.isZero_iff_subsingleton.1 ((HomologicalComplex.eval _ _ n).map_isZero (Y.ConeFunctor.map_isZero hX))))
    (H_subsingleton (ModuleCat.isZero_iff_subsingleton.1 ((HomologicalComplex.eval _ _ n).map_isZero (Y.KoszulTensorFunctor.map_isZero hX))))

theorem red_of_retract {X X' : 𝒞} (f : X ⟶ X') (g : X' ⟶ X) (hfg : f ≫ g = 𝟙 X) (hgf : g ≫ f = 𝟙 X') : Y.Red g := by
  intro Φ _ i
  refine ⟨fun y => ⟨((Φ.map f).f i).hom y, ?_⟩, fun v hv => ⟨0, ?_⟩⟩
  · have := congr(((Φ.map $hfg).f i).hom y); simpa using this
  · have := congr(((Φ.map $hgf).f i).hom v); simp at this; rw [smul_zero, ← this, hv, map_zero]

theorem zero_of_retract {X X' : 𝒞} (ι' : X ⟶ X') (ρ : X' ⟶ X) (h1 : ι' ≫ ρ = 𝟙 X) (hX' : IsZero X') : IsZero X :=
  (IsZero.iff_id_eq_zero _).2 (by rw [← h1, hX'.eq_of_tgt ι' 0, Limits.zero_comp])

theorem G_iso {X X' : 𝒞} (f : X ⟶ X') (g : X' ⟶ X) (hfg : f ≫ g = 𝟙 X) (hgf : g ≫ f = 𝟙 X') (n : ℤ)
    (hG : Y.G h j X' n) : Y.G h j X n := by
  have e1 : ∀ (Φ : 𝒞 ⥤ Cx A) (m : ℤ) (x : (Φ.obj X).X m), ((Φ.map g).f m).hom (((Φ.map f).f m).hom x) = x := fun Φ m x => by
    have := congr(((Φ.map $hfg).f m).hom x); simpa using this
  have e2 : ∀ (Φ : 𝒞 ⥤ Cx A) (m : ℤ) (x : (Φ.obj X').X m), ((Φ.map f).f m).hom (((Φ.map g).f m).hom x) = x := fun Φ m x => by
    have := congr(((Φ.map $hgf).f m).hom x); simpa using this
  refine good_transfer (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map g) _) (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map g) _) (fun n x => ?_) (fun n x => ?_) (fun n x => ?_) n
    (H_bij _ (fun m y => ⟨_, e1 Y.ConeFunctor m y⟩) (fun m x hx => by rw [← e2 Y.ConeFunctor m x]; exact lin_mem _ hx) n)
    (H_bij _ (fun m y => ⟨_, e1 Y.KoszulTensorFunctor m y⟩) (fun m x hx => by rw [← e2 Y.KoszulTensorFunctor m x]; exact lin_mem _ hx) n) hG
  · exact (congr(((($((Y.zConeNatTrans h).naturality g)).f n).hom x))).symm
  · exact (Y.εA_nat h j X' X g n x)
  · exact (congr(((($((Y.ΘN h).naturality g)).f n).hom x))).symm

theorem GT_zero {V : CochainComplex 𝒞 ℤ} {w : ℕ} (hw : Within w V) (hz : ∀ i, IsZero (V.X i)) (n : ℤ) : Y.TotalComplexProperties h j hw n :=
  good_triv (H_subsingleton (ModuleCat.isZero_iff_subsingleton.1 (isZero_tot fun a _ _ => Tot.isZero_obj (hz a))))
    (H_subsingleton (ModuleCat.isZero_iff_subsingleton.1 (isZero_tot fun a _ _ => Tot.isZero_obj (hz a))))
end FunctorialDescentData

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) (j : ℕ)

theorem GT_trunc (w : ℕ) (m : ℕ) : ∀ (lo : ℤ) (V : CochainComplex 𝒞 ℤ) (hw : Within w V),
    (∀ i, i < lo ∨ lo + m ≤ i → IsZero (V.X i)) → (∀ a n, Y.G h j (V.X a) n) → ∀ n, Y.TotalComplexProperties h j hw n := by
  induction m with
  | zero => intro lo V hw z _ n; exact Y.GT_zero h j hw (fun i => z i (by omega)) n
  | succ m ih =>
    intro lo V hw z Gc
    obtain ⟨V', -, ι', ρ, a₁, a₂, a₃, a₄, -⟩ := Tot.exists_part (z (lo - 1) (by omega)) (lo < ·) (𝟙 V)
    obtain ⟨V'', -, σ, q, b₁, b₂, b₃, b₄, -⟩ := Tot.exists_part (z (lo - 1) (by omega)) (¬ lo < ·) (𝟙 V)
    simp only [not_not] at b₃
    let f : V' ⟶ V := ⟨ι', fun a b (e : a + 1 = b) => by
      by_cases k : lo < a
      · simp [a₄, a₂ b (by omega)]
      · simp [a₄, a₃ a k]⟩
    let g : V ⟶ V'' := ⟨q, fun a b (e : a + 1 = b) => by
      by_cases k : lo < b
      · simp [b₄, b₃ b k]
      · simp [b₄, reassoc_of% b₂ a (by omega)]⟩
    have all (a) : (f ≫ g).f a = 0 ∧ ρ a ≫ ι' a + q a ≫ σ a = 𝟙 _ := by
      by_cases k : lo < a
      · simp [f, g, a₂ a k, b₃ a k]
      · simp [f, g, a₃ a k, b₂ a k]
    have fg : f ≫ g = 0 := HomologicalComplex.hom_ext _ _ fun a => (all a).1
    have spl : ∀ a, ∃ r s, f.f a ≫ r = 𝟙 _ ∧ s ≫ g.f a = 𝟙 _ ∧ r ≫ f.f a + g.f a ≫ s = 𝟙 _ :=
      fun a => ⟨ρ a, σ a, a₁ a, b₁ a, (all a).2⟩
    have hw' : Within w V' := fun a ha => zero_of_retract (ι' a) (ρ a) (a₁ a) (hw a ha)
    have hw'' : Within w V'' := fun a ha => zero_of_retract (σ a) (q a) (b₁ a) (hw a ha)
    have z' : ∀ i, i < lo + 1 ∨ lo + 1 + m ≤ i → IsZero (V'.X i) := fun a k => by
      rw [IsZero.iff_id_eq_zero, ← a₁]
      rcases k with k | k
      · simp [a₃ a (by omega)]
      · simp [(z a (by omega)).eq_of_tgt (ι' a) 0]
    have z'' : ∀ i ≠ lo, IsZero (V''.X i) := fun a k => by
      rw [IsZero.iff_id_eq_zero, ← b₁]
      by_cases k' : lo < a
      · simp [b₃ a k']
      · simp [(z a (by omega)).eq_of_tgt (σ a) 0]
    have G' : ∀ a n, Y.G h j (V'.X a) n := fun a n => by
      by_cases k : lo < a
      · exact Y.G_iso h j (ι' a) (ρ a) (a₁ a) (a₂ a k) n (Gc a n)
      · exact Y.G_zero h j ((IsZero.iff_id_eq_zero _).2 (by rw [← a₁ a, (a₃ a k).1, Limits.zero_comp])) n
    have G'' : ∀ n, Y.G h j (V''.X lo) n := fun n => Y.G_iso h j (σ lo) (q lo) (b₁ lo) (b₂ lo (lt_irrefl lo)) n (Gc lo n)
    have IH := ih (lo + 1) V' hw' z' G'
    have S := Y.GT_single h j z'' hw'' G''
    have sC := isShortExactModIdeal_split (isSplit_tot Y.ConeFunctor fg spl) (Ideal.span {Y.ϖ} ^ j)
    have sT := isShortExactModIdeal_split (isSplit_tot Y.KoszulTensorFunctor fg spl) (Ideal.span {Y.ϖ} ^ j)
    let eC : ShortExactHom (AdditiveChainMapModIdeal.ofHom ((tot Y.ConeFunctor).map f) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom ((tot Y.ConeFunctor).map g) (Ideal.span {Y.ϖ} ^ j))
        (AdditiveChainMapModIdeal.ofHom ((tot Y.ConeFunctor).map f) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom ((tot Y.ConeFunctor).map g) (Ideal.span {Y.ϖ} ^ j)) :=
      ⟨Y.zT h j V', Y.zT h j V, Y.zT h j V'', fun n x => congr(((($((totMap (Y.zConeNatTrans h)).naturality f)).f n).hom x)),
        fun n x => congr(((($((totMap (Y.zConeNatTrans h)).naturality g)).f n).hom x))⟩
    let eT : ShortExactHom (AdditiveChainMapModIdeal.ofHom ((tot Y.KoszulTensorFunctor).map f) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom ((tot Y.KoszulTensorFunctor).map g) (Ideal.span {Y.ϖ} ^ j))
        (AdditiveChainMapModIdeal.ofHom ((tot Y.KoszulTensorFunctor).map f) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom ((tot Y.KoszulTensorFunctor).map g) (Ideal.span {Y.ϖ} ^ j)) :=
      ⟨Y.εT h j hw', Y.εT h j hw, Y.εT h j hw'', fun n x => (totalEndMap_map _ (Y.εA_nat h j) hw hw' f n x).symm,
        fun n x => (totalEndMap_map _ (Y.εA_nat h j) hw'' hw g n x).symm⟩
    let eΘ : ShortExactHom (AdditiveChainMapModIdeal.ofHom ((tot Y.ConeFunctor).map f) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom ((tot Y.ConeFunctor).map g) (Ideal.span {Y.ϖ} ^ j))
        (AdditiveChainMapModIdeal.ofHom ((tot Y.KoszulTensorFunctor).map f) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom ((tot Y.KoszulTensorFunctor).map g) (Ideal.span {Y.ϖ} ^ j)) :=
      ⟨Y.ΘT h j V', Y.ΘT h j V, Y.ΘT h j V'', fun n x => congr(((($((totMap (Y.ΘN h)).naturality f)).f n).hom x)),
        fun n x => congr(((($((totMap (Y.ΘN h)).naturality g)).f n).hom x))⟩
    have hS := side_valid sC eC
    have hU := side_valid sT eT
    have hB := bridge_ok_of_shortExact sC sT eC eT eΘ
    have nz : ∀ n, Nil ((Y.zT h j V).eH n) := fun n => nil_mid hS n (IH n).1 (S n).1
    have ne : ∀ n, Nil ((Y.εT h j hw).eH n) := fun n => nil_mid hU n (IH n).2.1 (S n).2.1
    intro n
    refine ⟨nz n, ne n, surj_mid hS hU hB n (nz n) (ne n) (S n).2.2.1 (IH (n + 1)).2.2.2 (IH n).2.2.1, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by ring⟩
    exact inj_mid hS hU hB k (IH (k + 1)).1 (IH (k + 1)).2.1 (S (k + 1)).2.2.2 (S k).2.2.1 (IH (k + 1)).2.2.2
end FunctorialDescentData

end ArtinAllFieldsProofs.KoszulConeDescent
