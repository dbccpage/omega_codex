import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

lemma lc_filt_fin {J : Type} [SmallCategory J] [IsFiltered J] {ι : Type} [Finite ι] (j : J)
    (P : ι → (k : J) → (j ⟶ k) → Prop) (hP : ∀ i (k k' : J) (a : j ⟶ k) (b : k ⟶ k'), P i k a → P i k' (a ≫ b))
    (h : ∀ i, ∃ (k : J) (a : j ⟶ k), P i k a) : ∃ (k : J) (a : j ⟶ k), ∀ i, P i k a := by
  classical
  have := Fintype.ofFinite ι
  choose k a ha using h
  let O : Finset J := insert j (Finset.univ.image k)
  have hj : j ∈ O := Finset.mem_insert_self _ _
  have hk : ∀ i, k i ∈ O := fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let H : Finset (Σ' (Y Z : J) (_ : Y ∈ O) (_ : Z ∈ O), Y ⟶ Z) :=
    Finset.univ.image (fun i => ⟨j, k i, hj, hk i, a i⟩)
  refine ⟨IsFiltered.sup O H, IsFiltered.toSup O H hj, fun i => ?_⟩
  rw [← IsFiltered.toSup_commutes O H hj (hk i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)]
  exact hP i _ _ _ _ (ha i)

lemma lc_aff (V : X.Etale) (x : V.left) : ∃ (W : X.Etale) (q : W ⟶ V), IsAffine W.left ∧ x ∈ Set.range q.left := by
  obtain ⟨R, i, _, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (X := V.left) (x := x) (U := ⊤) trivial
  exact ⟨Scheme.Etale.mk (i ≫ eh V), etaleHomMk i rfl, inferInstanceAs (IsAffine (Spec R)), hx⟩

section pb
variable {W₁ W₂ U : X.Etale} (g₁ : W₁ ⟶ U) (g₂ : W₂ ⟶ U)
def etaleFibreProduct : X.Etale := Scheme.Etale.mk (pullback.fst g₁.left g₂.left ≫ eh W₁)
def etaleFibreProductFst : etaleFibreProduct g₁ g₂ ⟶ W₁ := etaleHomMk (pullback.fst g₁.left g₂.left) rfl
def etaleFibreProductSnd : etaleFibreProduct g₁ g₂ ⟶ W₂ := etaleHomMk (pullback.snd g₁.left g₂.left) (by
  show pullback.snd g₁.left g₂.left ≫ eh W₂ = pullback.fst g₁.left g₂.left ≫ eh W₁
  rw [← e_w g₂, ← Category.assoc, ← pullback.condition, Category.assoc, e_w])
lemma etaleFibreProduct_w : etaleFibreProductFst g₁ g₂ ≫ g₁ = etaleFibreProductSnd g₁ g₂ ≫ g₂ := e_ext pullback.condition
variable {g₁ g₂} in
def lcLift {Z : X.Etale} (a : Z ⟶ W₁) (b : Z ⟶ W₂) (h : a ≫ g₁ = b ≫ g₂) : Z ⟶ etaleFibreProduct g₁ g₂ :=
  etaleHomMk (pullback.lift a.left b.left (congrArg (fun m => m.left) h)) (by
    show _ ≫ pullback.fst g₁.left g₂.left ≫ eh W₁ = eh Z
    exact (pullback.lift_fst_assoc _ _ _ _).trans (e_w a))
variable {g₁ g₂} in
lemma lcLift_1 {Z : X.Etale} (a : Z ⟶ W₁) (b : Z ⟶ W₂) (h : a ≫ g₁ = b ≫ g₂) : lcLift a b h ≫ etaleFibreProductFst g₁ g₂ = a :=
  e_ext (pullback.lift_fst _ _ _)
variable {g₁ g₂} in
lemma lcLift_2 {Z : X.Etale} (a : Z ⟶ W₁) (b : Z ⟶ W₂) (h : a ≫ g₁ = b ≫ g₂) : lcLift a b h ≫ etaleFibreProductSnd g₁ g₂ = b :=
  e_ext (pullback.lift_snd _ _ _)
lemma etaleFibreProduct_compact [CompactSpace W₁.left] [CompactSpace W₂.left] [QuasiSeparatedSpace U.left] :
    CompactSpace (etaleFibreProduct g₁ g₂).left :=
  inferInstanceAs (CompactSpace (pullback (C := Scheme) g₁.left g₂.left))
end pb

lemma glue_4lc (G : Sh Λ X) {ι : Type} {U : X.Etale} {W : ι → X.Etale} (g : ∀ i, W i ⟶ U)
    (hg : ∀ x : U.left, ∃ i, x ∈ Set.range (g i).left) (v : ∀ i, G.obj.obj (op (W i)))
    (hv : ∀ i i', G.obj.map (etaleFibreProductFst (g i) (g i')).op (v i) = G.obj.map (etaleFibreProductSnd (g i) (g i')).op (v i')) :
    ∃ τ, ∀ i, G.obj.map (g i).op τ = v i := by
  have hS : Sieve.ofArrows W g ∈ X.smallEtaleTopology U := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).2
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hg x))
  have hsh := ((isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose _ (forget (ModuleCat.{0} Λ))).obj G).property) _ hS
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hsh
  obtain ⟨τ, hτ, -⟩ := hsh v (fun i i' Z gi gi' h => by
    show G.obj.map gi.op (v i) = G.obj.map gi'.op (v i')
    obtain ⟨l, e1, e2⟩ : ∃ l, l ≫ etaleFibreProductFst (g i) (g i') = gi ∧ l ≫ etaleFibreProductSnd (g i) (g i') = gi' :=
      ⟨_, lcLift_1 gi gi' h, lcLift_2 gi gi' h⟩
    rw [← e1, ← e2, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
      ModuleCat.comp_apply, ModuleCat.comp_apply, hv])
  exact ⟨τ, hτ⟩

end EtaleCohomologyTheory
