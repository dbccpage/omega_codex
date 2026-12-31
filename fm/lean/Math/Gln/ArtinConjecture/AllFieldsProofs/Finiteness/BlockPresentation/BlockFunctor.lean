import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.ChainsTensor
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.BlockPresentation.InductionTensor
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.BlockPresentation.ExactFunctor
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison.ComparisonMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.ExactFunctorPresentation
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
open scoped TensorProduct

section gen
variable {R : Type} [CommRing R] {J : Type} [Group J]

def isoOf {V W : Rep.{0} R J} (e : V ≃ₗ[R] W) (h : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) : V ≅ W where
  hom := mkHom e.toLinearMap h
  inv := mkHom e.symm.toLinearMap fun g w => e.injective (by
    show e (e.symm (W.ρ g w)) = e (V.ρ g (e.symm w))
    rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  hom_inv_id := hom_ext' fun v => e.symm_apply_apply v
  inv_hom_id := hom_ext' fun w => e.apply_symm_apply w

def rcIso (X C : Rep.{0} R J) (A : ModuleCat.{0} R) : (X ⊗ C) ⊗ Rep.trivial R J A ≅ (X ⊗ Rep.trivial R J A) ⊗ C :=
  isoOf (TensorProduct.rightComm R X C A) fun g t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t a b => simp only [map_add, a, b]
    | tmul s a =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' b c => simp only [TensorProduct.add_tmul, map_add, b, c]
      | tmul x c =>
        show TensorProduct.rightComm R X C A ((X.ρ g x ⊗ₜ C.ρ g c) ⊗ₜ a) = ((X ⊗ Rep.trivial R J A) ⊗ C).ρ g
          (TensorProduct.rightComm R X C A ((x ⊗ₜ c) ⊗ₜ a))
        rw [TensorProduct.rightComm_tmul, TensorProduct.rightComm_tmul]; rfl

theorem rcIso_apply (X C : Rep.{0} R J) (A : ModuleCat.{0} R) (x : X) (c : C) (a : A) :
    (rcIso X C A).hom.hom ((x ⊗ₜ c) ⊗ₜ a) = (x ⊗ₜ a) ⊗ₜ c := TensorProduct.rightComm_tmul R x c a

theorem lin_eq_iota (V : Rep.{0} R J) (A : ModuleCat.{0} R) (a : A) :
    lin V (V ⊗ Rep.trivial R J A) (fun v => v ⊗ₜ[R] a) = iota V A a :=
  hom_ext' fun v => congrFun (lin_apply (V := V) (V' := V ⊗ Rep.trivial R J A) ((TensorProduct.mk R V A).flip a)
    fun _ _ => rfl) v

theorem isSmooth_of_trivial_on_open [TopologicalSpace J] (H : Subgroup J) (hH : IsOpen (H : Set J)) {V : Rep.{0} R J}
    (hV : ∀ x ∈ H, V.ρ x = 1) : IsSmoothRep V := fun v => by
  filter_upwards [hH.mem_nhds H.one_mem] with g hg
  rw [hV g hg]; rfl

end gen

section cind
variable {K : Type} [Field K] [NumberField K] {M : ℕ} {T : Set (Pl K)} {J : Subgroup (GA K M)}
  {R : Type} [CommRing R]

theorem cind_map_apply_eq_comp {V V' : Rep.{0} R J} (f : V ⟶ V') (x : (compactInductionFunctor R T J).obj V) :
    (((compactInductionFunctor R T J).map f).hom x).1 = f.hom ∘ x.1 := rfl

theorem compactInduction_exact (hJ : IsCompactOpenSubgroupAt T J) {U V W : Rep.{0} R J} (f : U ⟶ V) (g : V ⟶ W) (hU : IsSmoothRep U) (hV : IsSmoothRep V)
    (e : Function.Exact f.hom g.hom) : Function.Exact ((compactInductionFunctor R T J).map f).hom ((compactInductionFunctor R T J).map g).hom := by
  obtain ⟨C, hC⟩ := hJ.exists_sum
  obtain ⟨eU, hU'⟩ := hC R U hU
  obtain ⟨eV, hV'⟩ := hC R V hV
  intro y
  constructor
  · intro hy
    have mem : ∀ v : V, g.hom v = 0 → ∃ u, f.hom u = v := fun v h => (e v).1 h
    let s : V → U := fun v => if h : g.hom v = 0 ∧ v ≠ 0 then (mem v h.1).choose else 0
    have hs0 : s 0 = 0 := by simp [s]
    have hs : ∀ c, f.hom (s (eV y c)) = eV y c := by
      intro c
      have gc : g.hom (eV y c) = 0 := by
        rw [hV']; exact congrFun (congrArg Subtype.val hy) c
      by_cases z : eV y c = 0
      · rw [z, hs0, map_zero]
      · simp only [s, dif_pos (And.intro gc z)]; exact (mem _ gc).choose_spec
    refine ⟨eU.symm (Finsupp.mapRange s hs0 (eV y)), eV.injective (Finsupp.ext fun c => ?_)⟩
    rw [hV', cind_map_apply_eq_comp, Function.comp_apply, ← hU', LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, hs]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (funext fun a => e.apply_apply_eq_zero (x.1 a))

theorem isAt_cind_obj (V : Rep.{0} R J) : IsAt T ((compactInductionFunctor R T J).obj V) :=
  ChartFlagComparison.isAt_ind (fun b => by simp [part_part, Lc.part_empty]) le_rfl V

theorem comp_exact {Φ : Rep.{0} R (GA K M) ⥤ ArtinAllFields.OperatorCalculus.Cx R} (hEx : IsEx T Φ) (hJ : IsCompactOpenSubgroupAt T J) (m : ℤ)
    {U V W : Rep.{0} R J} (f : U ⟶ V) (g : V ⟶ W) (hU : IsSmoothRep U) (hV : IsSmoothRep V) (e : Function.Exact f.hom g.hom) :
    Function.Exact ((Φ.map ((compactInductionFunctor R T J).map f)).f m).hom ((Φ.map ((compactInductionFunctor R T J).map g)).f m).hom :=
  hEx.exact _ _ (isAt_cind_obj U) (isAt_cind_obj V) (isAt_cind_obj W) (compactInduction_exact hJ f g hU hV e) m

end cind

section stage
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

set_option maxHeartbeats 1000000 in
theorem tens_at (ok : y.Ok) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _) {J : Subgroup (GA D.K M)}
    (hJ : IsCompactOpenSubgroupAt B.V J) (i : StageIndex₂) (hA : 𝒜 i.2 = ∅ ∨ 𝒜 i.2 = Set.univ) (hch : IsMod (D.lev S i.2) (D.chartMod y i))
    (H : Subgroup J) [H.Normal] (hH : IsOpen (H : Set J)) (m : ℤ) (A : ModuleCat.{0} (R i.1)) :
    ∃ τ : (((chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)).obj ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).obj
      ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H))) ⊗ D.chartMod y i)).X m : Type) ⊗[R i.1] A ≃ₗ[R i.1] ((chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)).obj ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).obj
      ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H) ⊗ Rep.trivial (R i.1) J A)) ⊗ D.chartMod y i)).X m,
      ∀ x a, τ (x ⊗ₜ a) = (((chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)).map
        ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).map ((compactInductionFunctor (R i.1) B.V J).map (iota _ A a)) ▷ D.chartMod y i)).f m).hom x := by
  have := ok.ring i.1
  have hP : ∀ x ∈ H, (Rep.ofMulAction (R i.1) J (J ⧸ H)).ρ x = 1 := ofMulAction_trivial H
  have hPsm : IsSmoothRep (Rep.ofMulAction (R i.1) J (J ⧸ H)) := isSmooth_of_trivial_on_open H hH hP
  have lev := D.isLev S i.2
  have chr := D.isChar ok i
  obtain ⟨ec, hec⟩ := compactInduction_tensor_trivial hJ (R i.1) (Rep.ofMulAction (R i.1) J (J ⧸ H)) hPsm A
  obtain ⟨ep, hep⟩ := par_tensor D.X (lev.finite.subset lev.wild) (ok.ring i.1).nil (ChartFlagComparison.smooth chr lev.wild) B le
    ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H))) (isSmoothRep_ind _ _) A
  let Θ := ep ≪≫ (par D.X (wild p D.K) (D.stageCharacter₂ y i) B).mapIso ec
  have hΘ : ∀ a, iota _ A a ≫ Θ.hom =
      (par D.X (wild p D.K) (D.stageCharacter₂ y i) B).map ((compactInductionFunctor (R i.1) B.V J).map (iota _ A a)) := fun a =>
    hom_ext' fun f => Subtype.ext (funext fun g => Subtype.ext (funext fun h => by
      show (ec.hom.hom ((ep.hom.hom (f ⊗ₜ a)).1 g)).1 h = (f.1 g).1 h ⊗ₜ a
      rw [hep, hec]))
  have hU : IsAt (D.lev S i.2) ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).obj
      ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H))) ⊗ D.chartMod y i) := by
    have h1 := ChartFlagComparison.isMod_wild D.X chr le _ (IsCompactOpenSubgroupAt.isMod hJ hPsm)
    have h2 := IsMod.tensor (S := D.lev S i.2) h1 hch (by rw [Set.union_self])
    exact ⟨h2.smooth, h2.at_⟩
  obtain ⟨ect, hect, -⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.chains_tensor (R := R i.1) (N := N) D.X lev hA
  let σ := rcIso ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H))))
    (D.chartMod y i) A ≪≫ whiskerRightIso Θ (D.chartMod y i)
  have hσ : ∀ a, iota _ A a ≫ σ.hom =
      (par D.X (wild p D.K) (D.stageCharacter₂ y i) B).map ((compactInductionFunctor (R i.1) B.V J).map (iota _ A a)) ▷ D.chartMod y i := by
    intro a
    rw [← hΘ a]
    refine hom_ext' fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t u v => simp only [map_add, u, v]
    | tmul x c =>
      show (Θ.hom ▷ D.chartMod y i).hom ((rcIso _ (D.chartMod y i) A).hom.hom ((x ⊗ₜ c) ⊗ₜ a)) = _
      rw [rcIso_apply]; rfl
  let Z := (HomologicalComplex.eval (ModuleCat.{0} (R i.1)) (ComplexShape.up ℤ) m).mapIso
    ((ect A _ hU).symm ≪≫ (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)).mapIso σ)
  refine ⟨Z.toLinearEquiv, fun x a => ?_⟩
  have e1 := hect A _ hU m x a
  rw [lin_eq_iota] at e1
  show (((chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)).map σ.hom).f m).hom
      (((ect A _ hU).inv.f m).hom (x ⊗ₜ a)) = _
  rw [e1, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← Functor.map_comp, hσ]

end stage

section stage2
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

set_option maxHeartbeats 1000000 in
theorem pres_at (ok : y.Ok) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _) {J : Subgroup (GA D.K M)}
    (hJ : IsCompactOpenSubgroupAt B.V J) (i : StageIndex₂) (hA : 𝒜 i.2 = ∅ ∨ 𝒜 i.2 = Set.univ) (hch : IsMod (D.lev S i.2) (D.chartMod y i))
    (H : Subgroup J) [H.Normal] (hH : IsOpen (H : Set J))
    (W : Rep.{0} (R i.1) J) (hW : ∀ x ∈ H, W.ρ x = 1)
    (φ : W → (Rep.ofMulAction (R i.1) J (J ⧸ H) ⟶ W))
    (hφ : ∀ w q c, (φ w).hom (MonoidAlgebra.single q c) = c • W.ρ (Quotient.out q) w)
    (m : ℤ) (Ψ : ((ArtinAllFieldsProofs.BlockStagewiseFiniteness.blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H)))).X m ⊗[R i.1] W →ₗ[R i.1] ((ArtinAllFieldsProofs.BlockStagewiseFiniteness.blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj W)).X m)
    (hΨ : ∀ (x : ((ArtinAllFieldsProofs.BlockStagewiseFiniteness.blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H)))).X m) (w : W),
      Ψ (x ⊗ₜ w) = (((ArtinAllFieldsProofs.BlockStagewiseFiniteness.blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (φ w))).f m).hom x) :
    Function.Surjective Ψ ∧ LinearMap.ker Ψ ≤ Submodule.span (R i.1) {z | ∃ (q : J ⧸ H)
      (x : ((ArtinAllFieldsProofs.BlockStagewiseFiniteness.blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H)))).X m) (w : W),
        z = (((ArtinAllFieldsProofs.BlockStagewiseFiniteness.blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul (R i.1) H q))).f m).hom x ⊗ₜ w
          - x ⊗ₜ W.ρ (Quotient.out q) w} := by
  have := ok.ring i.1
  have hEx : IsEx B.V (ArtinAllFieldsProofs.BlockStagewiseFiniteness.blkFun D y 𝒜 B i) :=
    ChartFlagComparison.isEx_wild D.X (D.isChar ok i) le (ChartFlagComparison.isEx_right (isEx_id D.X (D.isLev S i.2) hA) hch)
  exact pres_of (compactInductionFunctor (R i.1) B.V J ⋙ par D.X (wild p D.K) (D.stageCharacter₂ y i) B ⋙ tensorRight (D.chartMod y i) ⋙
      chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2) ⋙
        HomologicalComplex.eval (ModuleCat.{0} (R i.1)) (ComplexShape.up ℤ) m)
    (fun f g hU hV _ e => comp_exact hEx hJ m f g (isSmooth_of_trivial_on_open H hH hU) (isSmooth_of_trivial_on_open H hH hV) e)
    (fun A => tens_at D ok B le hJ i hA hch H hH m A) W hW φ hφ Ψ hΨ

end stage2

end ArtinAllFieldsProofs.ExactFunctorPresentation
