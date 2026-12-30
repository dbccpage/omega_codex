import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.MackeyPairingTransfer

theorem zetaOne (hk : CuspidalityInputs) (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (hs : Function.Surjective (algebraMap A B)) : Iso (zeta A B) (triv : Fam A) := by
  have hbt : (⊥ : Subalgebra A B) = ⊤ := by
    refine top_le_iff.mp fun x _ => ?_
    obtain ⟨a, rfl⟩ := hs x
    exact Subalgebra.algebraMap_mem _ a
  have hf : Module.finrank A B = 1 := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp hbt
  have hl := hk.l1 A B
  have hr : Rank (automorphicInductionSatake A (triv : Fam B)) (1 * Module.finrank A B) :=
    hl.rank_induction _ 1 (Filter.Eventually.of_forall fun _ => rfl)
  rw [hf, ← hl.zetaE] at hr
  filter_upwards [hr] with v hv
  have hz := hl.zetaR v
  rw [hf] at hz
  show zeta A B v = {1}
  rw [← Multiset.replicate_one, Multiset.eq_replicate]
  exact ⟨hv, fun z hz' => by simpa using hz z hz'⟩

theorem deg1 (hk : CuspidalityInputs) (hadj : AdjunctionInExtensions) (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (hs : Function.Surjective (algebraMap A B)) (x y : Fam A) (hx : Aut x) (hy : Aut y)
    (hbx : Aut (bc B x)) (hby : Aut (bc B y)) : homPoleOrder (bc B x) (bc B y) = homPoleOrder x y := by
  have hz := zetaOne hk A B hs
  have h0 := hk.l0 A
  have h1 := (hadj A B).norm x y hbx hby
  have h2 : Iso (tensorSatake (hom x y) (zeta A B)) (hom x y) := by
    have := h0.tensorIso₂ _ _ _ _ (h0.refl (hom x y)) hz
    rwa [h0.comm (hom x y) triv, h0.oneL] at this
  have h3 := (hk.poleOrderCalculus₂ A).2.1 _ _ _ h2 h1
  have h4 := (hk.pr A).pole x y hx hy
  exact (hk.poleOrderCalculus₂ A).1 _ _ _ h3 h4

theorem trans1 (htr : BaseChangeInductionTransitive) {K M M' : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Field M'] [NumberField M']
    (i : K →+* M) (i' : K →+* M') (u : M →+* M') (h : u.comp i = i') (b : Fam K) :
    @bc M _ _ M' _ _ u.toAlgebra (@bc K _ _ M _ _ i.toAlgebra b) = @bc K _ _ M' _ _ i'.toAlgebra b := by
  letI := i.toAlgebra
  letI := u.toAlgebra
  letI := i'.toAlgebra
  haveI : IsScalarTower K M M' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun h x).symm
  exact (htr K M M').1 b

theorem transfer (hk : CuspidalityInputs) (hadj : AdjunctionInExtensions) (htr : BaseChangeInductionTransitive) {K M M' : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Field M'] [NumberField M'] (i j : K →+* M) (i' j' : K →+* M') (u : M →+* M') (hu : Function.Surjective u)
    (hi : u.comp i = i') (hj : u.comp j = j') (b : Fam K)
    (ha : Aut (@bc K _ _ M _ _ i.toAlgebra b)) (hb : Aut (@bc K _ _ M _ _ j.toAlgebra b))
    (ha' : Aut (@bc K _ _ M' _ _ i'.toAlgebra b)) (hb' : Aut (@bc K _ _ M' _ _ j'.toAlgebra b)) :
    homPoleOrder (@bc K _ _ M' _ _ i'.toAlgebra b) (@bc K _ _ M' _ _ j'.toAlgebra b) =
      homPoleOrder (@bc K _ _ M _ _ i.toAlgebra b) (@bc K _ _ M _ _ j.toAlgebra b) := by
  rw [← trans1 htr i i' u hi, ← trans1 htr j j' u hj] at *
  letI := u.toAlgebra
  exact deg1 hk hadj M M' hu _ _ ha hb ha' hb'

theorem poleSum (hk : CuspidalityInputs) {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι) (f : ι → Fam F) (n : ι → ℕ)
    (h : ∀ i ∈ s, Pole (f i) (n i)) : Pole (∑ i ∈ s, f i) (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hk.poleOrderCalculus₂ F).2.2.2.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hk.poleOrderCalculus₂ F).2.2.1 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end TransferCuspidality.MackeyPairingTransfer
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.MackeyPairingTransfer
section
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

def algHomCodRestrict (f : K →ₐ[F] L) (E : IntermediateField F L) (h : ∀ x, f x ∈ E) : K →ₐ[F] E where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a b)
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a b)
  commutes' r := Subtype.ext (f.commutes r)

theorem val_comp_algHomCodRestrict (f : K →ₐ[F] L) (E : IntermediateField F L) (h : ∀ x, f x ∈ E) : E.val.comp (algHomCodRestrict f E h) = f := by
  ext; rfl

def comp2 (f g : K →ₐ[F] L) : IntermediateField F L := f.fieldRange ⊔ g.fieldRange

theorem left_mem_compositum (f g : K →ₐ[F] L) (x : K) : f x ∈ comp2 f g :=
  le_sup_left (a := f.fieldRange) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

theorem right_mem_compositum (f g : K →ₐ[F] L) (x : K) : g x ∈ comp2 f g :=
  le_sup_right (a := f.fieldRange) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

def embL (f g : K →ₐ[F] L) : K →ₐ[F] comp2 f g := algHomCodRestrict f _ (left_mem_compositum f g)
def compositumEmbeddingRight (f g : K →ₐ[F] L) : K →ₐ[F] comp2 f g := algHomCodRestrict g _ (right_mem_compositum f g)

theorem rangeSup {M : Type} [Field M] [Algebra F M] (ψ : M →ₐ[F] L) (i j : K →ₐ[F] M)
    (h : i.fieldRange ⊔ j.fieldRange = ⊤) : ψ.fieldRange = (ψ.comp i).fieldRange ⊔ (ψ.comp j).fieldRange := by
  rw [AlgHom.fieldRange_eq_map, ← h, IntermediateField.map_sup, AlgHom.map_fieldRange, AlgHom.map_fieldRange]

theorem embTop (f g : K →ₐ[F] L) : (embL f g).fieldRange ⊔ (compositumEmbeddingRight f g).fieldRange = ⊤ := by
  apply IntermediateField.map_injective (comp2 f g).val
  rw [IntermediateField.map_sup, AlgHom.map_fieldRange, AlgHom.map_fieldRange, embL, compositumEmbeddingRight, val_comp_algHomCodRestrict, val_comp_algHomCodRestrict,
    ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem embed [NumberField F] [NumberField K] {M : Type} [Field M] [NumberField M] [Algebra F M] [Normal F L]
    (τ : K →ₐ[F] L) (i j : K →ₐ[F] M) (h : i.fieldRange ⊔ j.fieldRange = ⊤) : Nonempty (M →ₐ[F] L) := by
  refine IntermediateField.nonempty_algHom_of_adjoin_splits (S := (i.fieldRange ∪ j.fieldRange : Set M)) ?_ h
  intro s hs
  have key : ∀ x : K, ((minpoly F x).map (algebraMap F L)).Splits := fun x => by
    rw [← minpoly.algHom_eq τ τ.injective]; exact Normal.splits ‹_› (τ x)
  refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
  rcases hs with hs | hs
  · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hs
    rw [minpoly.algHom_eq i i.injective]; exact key x
  · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hs
    rw [minpoly.algHom_eq j j.injective]; exact key x

theorem trGal [Normal F L] [FiniteDimensional F L] (σ1 σ2 : K →ₐ[F] L) : ∃ g : Gal(L/F), g.toAlgHom.comp σ1 = σ2 := by
  let χ : σ1.fieldRange →ₐ[F] L := σ2.comp (AlgEquiv.ofInjectiveField σ1).symm.toAlgHom
  let g0 := χ.liftNormal L
  refine ⟨AlgEquiv.ofBijective g0 g0.bijective, ?_⟩
  ext x
  have := χ.liftNormal_commutes L (AlgEquiv.ofInjectiveField σ1 x)
  have h1 : algebraMap σ1.fieldRange L (AlgEquiv.ofInjectiveField σ1 x) = σ1 x := rfl
  have h2 : χ (AlgEquiv.ofInjectiveField σ1 x) = σ2 x := by
    show σ2 ((AlgEquiv.ofInjectiveField σ1).symm (AlgEquiv.ofInjectiveField σ1 x)) = σ2 x
    rw [AlgEquiv.symm_apply_apply]
  show g0 (σ1 x) = σ2 x
  rw [← h1, ← h2]; exact this
end
end TransferCuspidality.MackeyPairingTransfer
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.MackeyPairingTransfer
section
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra F L]

def automorphicBaseChangeToComposita (b : Fam K) : Prop := ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M),
  i.fieldRange ⊔ j.fieldRange = ⊤ → Aut (@bc K _ _ M _ _ i.toRingHom.toAlgebra b)

def nt (b : Fam K) (f g : K →ₐ[F] L) : ℕ :=
  homPoleOrder (@bc K _ _ (comp2 f g) _ _ (embL f g).toRingHom.toAlgebra b) (@bc K _ _ (comp2 f g) _ _ (compositumEmbeddingRight f g).toRingHom.toAlgebra b)

theorem autL {b : Fam K} (hA : automorphicBaseChangeToComposita (F := F) b) (f g : K →ₐ[F] L) :
    Aut (@bc K _ _ (comp2 f g) _ _ (embL f g).toRingHom.toAlgebra b) := hA _ _ _ (embTop f g)

theorem aut_baseChange_embeddingRight {b : Fam K} (hA : automorphicBaseChangeToComposita (F := F) b) (f g : K →ₐ[F] L) :
    Aut (@bc K _ _ (comp2 f g) _ _ (compositumEmbeddingRight f g).toRingHom.toAlgebra b) := hA _ _ _ (by rw [sup_comm]; exact embTop f g)

theorem embL_eq_embR (f g : K →ₐ[F] L) (h : f = g) : embL f g = compositumEmbeddingRight f g := by subst h; rfl

theorem surjective_embeddingLeft_of_eq (f g : K →ₐ[F] L) (h : f = g) : Function.Surjective (embL f g) := by
  subst h
  intro y
  have hy : (y : L) ∈ f.fieldRange ⊔ f.fieldRange := y.2
  rw [sup_idem] at hy
  obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp hy
  exact ⟨x, Subtype.ext hx⟩

theorem embNe (f g : K →ₐ[F] L) (h : f ≠ g) : embL f g ≠ compositumEmbeddingRight f g := by
  intro he
  apply h
  ext x
  exact congrArg (fun φ : K →ₐ[F] comp2 f g => ((φ x : comp2 f g) : L)) he

theorem diag (hk : CuspidalityInputs) (hadj : AdjunctionInExtensions) {b : Fam K} (hb : IsCuspidalFamily b) (hA : automorphicBaseChangeToComposita (F := F) b) (f g : K →ₐ[F] L) (h : f = g) :
    nt b f g = 1 := by
  unfold nt
  have hL := autL hA f g
  rw [← embL_eq_embR f g h] at *
  letI := (embL f g).toRingHom.toAlgebra
  rw [deg1 hk hadj K (comp2 f g) (surjective_embeddingLeft_of_eq f g h) b b ((hk.dec K).ofCusp b hb) ((hk.dec K).ofCusp b hb) hL hL,
    (hk.pr K).cusp b b hb hb, if_pos ((hk.l0 K).refl b)]
end
end TransferCuspidality.MackeyPairingTransfer
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.MackeyPairingTransfer
section
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra F L]

def bL (b : Fam K) (f g : K →ₐ[F] L) : Fam (comp2 f g) := @bc K _ _ (comp2 f g) _ _ (embL f g).toRingHom.toAlgebra b
def bR (b : Fam K) (f g : K →ₐ[F] L) : Fam (comp2 f g) := @bc K _ _ (comp2 f g) _ _ (compositumEmbeddingRight f g).toRingHom.toAlgebra b

theorem term (hk : CuspidalityInputs) (b : Fam K) (f g : K →ₐ[F] L) :
    tensorSatake (bL b f g) (bR (dual b) f g) = hom (bL b f g) (bR b f g) := by
  unfold bL bR
  letI := (compositumEmbeddingRight f g).toRingHom.toAlgebra
  rw [(hk.l1 K (comp2 f g)).baseChange_dual, ← (hk.l0 _).homE]

theorem val_comp_embeddingLeft (f g : K →ₐ[F] L) : (comp2 f g).val.comp (embL f g) = f := val_comp_algHomCodRestrict _ _ _
theorem val_comp_embeddingRight (f g : K →ₐ[F] L) : (comp2 f g).val.comp (compositumEmbeddingRight f g) = g := val_comp_algHomCodRestrict _ _ _
end
end TransferCuspidality.MackeyPairingTransfer

namespace TransferCuspidality
open TransferCuspidality.MackeyPairingTransfer

theorem mackey : CuspidalityInputs → AdjunctionInExtensions → BaseChangeInductionTransitive → LocalMackeyFormula → Mackey := by
  intro hk hadj htr hmac F K _ _ _ _ _ b hb hab hA
  obtain ⟨L, _, _, _, T, hgal, ⟨τ⟩, -, huq, hM⟩ := hmac F K K
  have hA' : automorphicBaseChangeToComposita (F := F) b := hA
  have hiso := hM (fun t => comp2 t.1.1 t.1.2) (fun t => embL t.1.1 t.1.2) (fun t => compositumEmbeddingRight t.1.1 t.1.2)
    (fun t => (comp2 t.1.1 t.1.2).val) (fun t => ⟨embTop _ _, val_comp_embeddingLeft _ _, val_comp_embeddingRight _ _⟩) b (dual b)
  have hsum : homPoleOrder (automorphicInductionSatake F b) (automorphicInductionSatake F b) = ∑ t : T, nt b t.1.1 t.1.2 := by
    have hP : Pole (∑ t : T, automorphicInductionSatake F (hom (bL b t.1.1 t.1.2) (bR b t.1.1 t.1.2))) (∑ t : T, nt b t.1.1 t.1.2) :=
      poleSum hk Finset.univ _ _ fun t _ => hk.grp F _ _ _ ((hk.pr _).pole _ _ (autL hA' _ _) (aut_baseChange_embeddingRight hA' _ _))
    have hE : hom (automorphicInductionSatake F b) (automorphicInductionSatake F b) = tensorSatake (automorphicInductionSatake F b) (automorphicInductionSatake F (dual b)) := by
      rw [(hk.l1 F K).induction_dual, (hk.l0 F).homE]
    have hs : (∑ t : T, automorphicInductionSatake F (tensorSatake (bL b t.1.1 t.1.2) (bR (dual b) t.1.1 t.1.2))) =
        ∑ t : T, automorphicInductionSatake F (hom (bL b t.1.1 t.1.2) (bR b t.1.1 t.1.2)) :=
      Finset.sum_congr rfl fun t _ => by rw [term hk]
    have hI : Iso (hom (automorphicInductionSatake F b) (automorphicInductionSatake F b)) (∑ t : T, automorphicInductionSatake F (hom (bL b t.1.1 t.1.2) (bR b t.1.1 t.1.2))) := by
      rw [hE, ← hs]; exact hiso
    exact (hk.poleOrderCalculus₂ F).1 _ _ _ ((hk.pr F).pole _ _ hab hab) ((hk.poleOrderCalculus₂ F).2.1 _ _ _ ((hk.l0 F).symm _ _ hI) hP)
  haveI := hgal
  obtain ⟨t0, ht0⟩ : ∃ t0 : T, t0.1.1 = t0.1.2 := by
    obtain ⟨t, ⟨htT, g, h1, h2⟩, -⟩ := huq (τ, τ)
    refine ⟨⟨t, htT⟩, ?_⟩
    ext x
    apply g.injective
    have e1 : g (t.1 x) = τ x := AlgHom.congr_fun h1 x
    have e2 : g (t.2 x) = τ x := AlgHom.congr_fun h2 x
    exact e1.trans e2.symm
  have huniq : ∀ t : T, t.1.1 = t.1.2 → t = t0 := by
    intro t ht
    obtain ⟨g, hg⟩ := trGal t.1.1 t0.1.1
    have h1 : (1 : Gal(L/F)).toAlgHom.comp t0.1.1 = t0.1.1 := AlgHom.ext fun _ => rfl
    have h2 : (1 : Gal(L/F)).toAlgHom.comp t0.1.2 = t0.1.1 := AlgHom.ext fun x => by
      show t0.1.2 x = t0.1.1 x
      rw [ht0]
    have := (huq (t0.1.1, t0.1.1)).unique (y₁ := t.1) (y₂ := t0.1) ⟨t.2, g, hg, by rw [← ht]; exact hg⟩ ⟨t0.2, 1, h1, h2⟩
    exact Subtype.ext this
  have hsplit : ∑ t : T, nt b t.1.1 t.1.2 = 1 ↔ ∀ t : T, t ≠ t0 → nt b t.1.1 t.1.2 = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0), diag hk hadj hb hA' _ _ ht0]
    constructor
    · intro h t ht
      have h' : ∑ x ∈ Finset.univ.erase t0, nt b x.1.1 x.1.2 = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp h' t (by simp [ht])
    · intro h
      rw [Finset.sum_eq_zero fun t ht => h t (by simpa using ht)]
      rfl
  rw [(hk.pr F).crit _ hab, hsum, hsplit]
  constructor
  · intro hz M _ _ _ i j hij hgen
    rw [(hk.pr M).disj _ _ (hA M i j hgen) (hA M j i (by rw [sup_comm]; exact hgen))]
    obtain ⟨φ⟩ := embed τ i j hgen
    obtain ⟨t, ⟨htT, g, h1, h2⟩, -⟩ := huq (φ.comp i, φ.comp j)
    let ψ : M →ₐ[F] L := g.symm.toAlgHom.comp φ
    have hψi : ψ.comp i = t.1 := by
      ext x
      have e : g (t.1 x) = φ (i x) := AlgHom.congr_fun h1 x
      show g.symm (φ (i x)) = t.1 x
      rw [← e, AlgEquiv.symm_apply_apply]
    have hψj : ψ.comp j = t.2 := by
      ext x
      have e : g (t.2 x) = φ (j x) := AlgHom.congr_fun h2 x
      show g.symm (φ (j x)) = t.2 x
      rw [← e, AlgEquiv.symm_apply_apply]
    have hr : ψ.fieldRange = comp2 t.1 t.2 := by rw [rangeSup ψ i j hgen, hψi, hψj]; rfl
    let tt : T := ⟨t, htT⟩
    have hmem : ∀ x, ψ x ∈ comp2 tt.1.1 tt.1.2 := fun x => hr ▸ AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩
    let u : M →ₐ[F] comp2 tt.1.1 tt.1.2 := algHomCodRestrict ψ _ hmem
    have hu : Function.Surjective u := by
      intro y
      have hy : (y : L) ∈ ψ.fieldRange := by rw [hr]; exact y.2
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp hy
      exact ⟨x, Subtype.ext hx⟩
    have hui : u.toRingHom.comp i.toRingHom = (embL tt.1.1 tt.1.2).toRingHom :=
      RingHom.ext fun x => Subtype.ext (AlgHom.congr_fun hψi x)
    have huj : u.toRingHom.comp j.toRingHom = (compositumEmbeddingRight tt.1.1 tt.1.2).toRingHom :=
      RingHom.ext fun x => Subtype.ext (AlgHom.congr_fun hψj x)
    have htr' := transfer hk hadj htr i.toRingHom j.toRingHom (embL tt.1.1 tt.1.2).toRingHom
      (compositumEmbeddingRight tt.1.1 tt.1.2).toRingHom u.toRingHom hu hui huj b (hA M i j hgen)
      (hA M j i (by rw [sup_comm]; exact hgen)) (autL hA' _ _) (aut_baseChange_embeddingRight hA' _ _)
    rw [← htr']
    refine hz tt fun he => hij ?_
    have hd : tt.1.1 = tt.1.2 := by rw [he]; exact ht0
    ext x
    apply ψ.injective
    exact (AlgHom.congr_fun hψi x).trans ((AlgHom.congr_fun hd x).trans (AlgHom.congr_fun hψj x).symm)
  · intro hall t ht
    have hne : t.1.1 ≠ t.1.2 := fun h => ht (huniq t h)
    exact ((hk.pr _).disj _ _ (autL hA' _ _) (aut_baseChange_embeddingRight hA' _ _)).mp
      (hall (comp2 t.1.1 t.1.2) _ _ (embNe _ _ hne) (embTop _ _))
end TransferCuspidality

end
end
