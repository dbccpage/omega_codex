import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.CapProducts
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.CompactChains
import Gln.ArtinConjecture.AllFields.IwahoriLevel.IwahoriSubgroup
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh CochainComplex HomComplex Topology
open scoped CyclicPatchedModules
variable {A : Type} [CommRing A] {n m k : ℤ}

section
variable {X Y Z : ArtinAllFields.OperatorCalculus.Cx A} {γ γ' : CyclicPatchedModules.Mat X Y} {z z' : Cochain X Y n}

def MatrixEqCochain (γ : CyclicPatchedModules.Mat X Y) (z : Cochain X Y n) : Prop := ∀ a b h, γ a b = (z.v a b h).hom

def toMat (z : Cochain X Y n) : CyclicPatchedModules.Mat X Y := fun a b => if h : a + n = b then (z.v a b h).hom else 0
theorem is_toMat (z : Cochain X Y n) : MatrixEqCochain (toMat z) z := fun _ _ h => dif_pos h
theorem toMat_zero : toMat (0 : Cochain X Y n) = 0 := by funext a b; simp [toMat]

theorem is_mat (f : X ⟶ Y) : MatrixEqCochain (CyclicPatchedModules.mat f) (.ofHom f) := fun a b h => by
  obtain rfl : a = b := by omega
  simp

theorem MatrixEqCochain.smul (h : MatrixEqCochain γ z) (r : A) : MatrixEqCochain (r • γ) (r • z) := fun a b e => congrArg (r • ·) (h a b e)

theorem MatrixEqCochain.comp (h : MatrixEqCochain γ z) {β} {y : Cochain Y Z m} (h' : MatrixEqCochain β y) (e : n + m = k) : MatrixEqCochain (β ∘[n] γ) (z.comp y e) := fun a b q => by
  rw [Cochain.comp_v _ _ _ a _ b rfl (by omega), ModuleCat.hom_comp, ← h, ← h']; rfl

theorem MatrixEqCochain.comm (h : MatrixEqCochain γ z) (e : n + 1 = m) : MatrixEqCochain (CyclicPatchedModules.comm n γ) ((-(n.negOnePow : ℤ) : A) • δ n m z) := fun a b q => by
  subst e
  rw [Cochain.smul_v, δ_v n _ rfl z a b q (a + n) _ (by omega) rfl, Int.negOnePow_succ]
  ext v
  rcases Int.units_eq_one_or n.negOnePow with s | s <;> simp only [CyclicPatchedModules.comm, s] <;> simp [CyclicPatchedModules.comp, CyclicPatchedModules.dif, h a _ rfl, h (a + 1) b (by omega)] <;> abel

theorem MatrixEqCochain.isChainMap_of_cocycle (h : MatrixEqCochain γ z) (cl : δ n (n + 1) z = 0) : CyclicPatchedModules.IsChainMapMod ⊥ n γ := fun a b q => by rw [h.comm rfl a b (by omega), cl]; simp

theorem MatrixEqCochain.null (h : MatrixEqCochain γ z) (h' : MatrixEqCochain γ' z') : CochainHomotopic z z' → CyclicPatchedModules.Null ⊥ n (γ - γ') := fun ⟨H, e⟩ a b q => by
  refine ⟨(H.v a _ (by omega)).hom, (n.negOnePow • H.v (a + 1) b (by omega)).hom, ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, h a b q, h' a b q, ← ModuleCat.hom_sub, ← Cochain.sub_v, ← e, δ_v _ _ (by omega) _ a b q _ _ rfl rfl,
    ← Linear.comp_units_smul, sub_sub]
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero]; rfl
end

variable {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A)

section
variable {X Y Z : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {a b c : ℤ}

def pm (f : ∀ i, (X i).X a ⟶ (Y i).X b) : ((patchingFunctor x).obj X).X a ⟶ ((patchingFunctor x).obj Y).X b :=
  (ArtinAllFields.OperatorCalculus.tens x).F.map (ArtinAllFields.OperatorCalculus.piMod.map (X := fun i => (X i).X a) (Y := fun i => (Y i).X b) f)

theorem patchedMap_add₂ (f g : ∀ i, (X i).X a ⟶ (Y i).X b) : (pm x fun i => f i + g i) = pm x f + pm x g :=
  Eq.trans (congrArg (ArtinAllFields.OperatorCalculus.tens x).F.map (by rfl)) (ArtinAllFields.OperatorCalculus.tens x).F.map_add

theorem patchedMap_smul₂ (r : StageRingProduct R) (f : ∀ i, (X i).X a ⟶ (Y i).X b) : (pm x fun i => r i • f i) = x r • pm x f :=
  Eq.trans (congrArg (ArtinAllFields.OperatorCalculus.tens x).F.map (by rfl)) ((ArtinAllFields.OperatorCalculus.tens x).smul r _)

theorem patchedMap_comp₃ (f : ∀ i, (X i).X a ⟶ (Y i).X b) (g : ∀ i, (Y i).X b ⟶ (Z i).X c) : (pm x fun i => f i ≫ g i) = pm x f ≫ pm x g :=
  Eq.trans (congrArg (ArtinAllFields.OperatorCalculus.tens x).F.map (by rfl)) ((ArtinAllFields.OperatorCalculus.tens x).F.map_comp _ _)

variable (g g' : ∀ i, Cochain (X i) (Y i) n)

theorem patchedCochain_v (h) : (patchedCochain x g).v a b h = pm x fun i => (g i).v a b h := rfl

def patchCochainAddHom : (∀ i, Cochain (X i) (Y i) n) →+ Cochain ((patchingFunctor x).obj X) ((patchingFunctor x).obj Y) n := .mk' (patchedCochain x) fun g g' =>
  Cochain.ext _ _ fun _ _ _ => by simp only [patchedCochain_v, Pi.add_apply, Cochain.add_v, patchedMap_add₂]

theorem patchedCochain_zero : (patchedCochain x fun i => (0 : Cochain (X i) (Y i) n)) = 0 := (patchCochainAddHom x).map_zero
theorem patchedCochain_smul (r : StageRingProduct R) : (patchedCochain x fun i => r i • g i) = x r • patchedCochain x g := by ext : 1; simp only [patchedCochain_v, Cochain.smul_v, patchedMap_smul₂]

theorem patchedCochain_sum {ι : Type} (s : Finset ι) (g : ι → ∀ i, Cochain (X i) (Y i) n) : (patchedCochain x fun i => ∑ l ∈ s, g l i) = ∑ l ∈ s, patchedCochain x (g l) := by
  rw [← Finset.sum_fn]; exact map_sum (patchCochainAddHom x) g s

theorem patchedCochain_comp (f : ∀ i, Cochain (Y i) (Z i) m) (e : n + m = k) : (patchedCochain x g).comp (patchedCochain x f) e = patchedCochain x fun i => (g i).comp (f i) e :=
  Cochain.ext _ _ fun a b q => by
    rw [Cochain.comp_v _ _ _ a _ b rfl (by omega), patchedCochain_v, patchedCochain_v, patchedCochain_v, ← patchedMap_comp₃]
    exact congrArg _ (funext fun i => (Cochain.comp_v _ _ _ a _ b rfl (by omega)).symm)

theorem patchedCochain_ofHom (f : X ⟶ Y) : Cochain.ofHom ((patchingFunctor x).map f) = patchedCochain x fun i => .ofHom (f i) := by
  ext : 1; simp only [patchedCochain_v, Cochain.ofHom_v]; rfl

theorem patchedCochain_δ (e : n + 1 = m) : δ n m (patchedCochain x g) = patchedCochain x fun i => δ n m (g i) := Cochain.ext _ _ fun a b q => by
  have z : ∀ (u : ℤˣ) (f : ∀ i, (X i).X a ⟶ (Y i).X b), (pm x fun i => u • f i) = u • pm x f := fun u f =>
    map_zsmul (AddMonoidHom.mk' (pm x) (patchedMap_add₂ x)) u f
  simp only [patchedCochain_v, δ_v n m e _ a b q _ _ rfl rfl, patchedMap_add₂, z, patchedMap_comp₃]; rfl

variable {g g'} {γ γ' : CyclicPatchedModules.Mat ((patchingFunctor x).obj X) ((patchingFunctor x).obj Y)}

theorem is_mat_patF_map_patchedCochain (f : X ⟶ Y) : MatrixEqCochain (CyclicPatchedModules.mat ((patchingFunctor x).map f)) (patchedCochain x fun i => .ofHom (f i)) := patchedCochain_ofHom x f ▸ is_mat _

variable {x}

theorem MatrixEqCochain.pcomp (h : MatrixEqCochain γ (patchedCochain x g)) {β} {f : ∀ i, Cochain (Y i) (Z i) m} (h' : MatrixEqCochain β (patchedCochain x f)) (e : n + m = k) :
    MatrixEqCochain (β ∘[n] γ) (patchedCochain x fun i => (g i).comp (f i) e) := patchedCochain_comp x g f e ▸ h.comp h' e

theorem MatrixEqCochain.psmul (h : MatrixEqCochain γ (patchedCochain x g)) (r : StageRingProduct R) : MatrixEqCochain (x r • γ) (patchedCochain x fun i => r i • g i) := by rw [patchedCochain_smul]; exact h.smul _

theorem MatrixEqCochain.isChain_of_patchedCochain (h : MatrixEqCochain γ (patchedCochain x g)) (cl : ∀ i, δ n (n + 1) (g i) = 0) : CyclicPatchedModules.IsChainMapMod ⊥ n γ := h.isChainMap_of_cocycle (by simp only [patchedCochain_δ, cl, patchedCochain_zero])

theorem MatrixEqCochain.null_sub_of_patCo (h : MatrixEqCochain γ (patchedCochain x g)) (h' : MatrixEqCochain γ' (patchedCochain x g')) (k : ∀ i, CochainHomotopic (g i) (g' i)) : CyclicPatchedModules.Null ⊥ n (γ - γ') := by
  choose H e using k
  exact h.null h' ⟨patchedCochain x H, by rw [patchedCochain_δ x H (by omega), funext e]; exact (patchCochainAddHom x).map_sub g g'⟩

theorem MatrixEqCochain.square (h : MatrixEqCochain γ (patchedCochain x g)) {X' Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {g' : ∀ i, Cochain (X' i) (Y' i) n} {γ'} (h' : MatrixEqCochain γ' (patchedCochain x g'))
    (f : ∀ i, X i ⟶ X' i) (f' : ∀ i, Y i ⟶ Y' i) (k : ∀ i, CochainHomotopic (f i ◃ g' i) (g i ▹ f' i)) :
    CyclicPatchedModules.Null ⊥ n (γ' ∘[0] CyclicPatchedModules.mat ((patchingFunctor x).map (X := X) f) - CyclicPatchedModules.mat ((patchingFunctor x).map (X := Y) (Y := Y') f') ∘[n] γ) :=
  ((is_mat_patF_map_patchedCochain x f).pcomp h' (zero_add n)).null_sub_of_patCo (h.pcomp (is_mat_patF_map_patchedCochain x f') (add_zero n)) k

open TensorProduct in
theorem Red.baseChange {B M N : Type} [CommRing B] [Algebra B A] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] {I : Ideal B}
    {f : M →ₗ[B] N} (r : Red I f) : Red (I.map (algebraMap B A)) (f.baseChange A) := by
  refine .of (LinearMap.lTensor_surjective A r.surj) (fun c m => Module.mem_annihilator.1 (Ideal.map_le_iff_le_comap.2 (fun c m => ?_) m)) fun x z => ?_
  · refine Ideal.mem_comap.2 (Module.mem_annihilator.2 fun y => ?_)
    induction y with
    | zero => simp
    | tmul x y => rw [algebraMap_smul, ← tmul_smul, r.kills c m, tmul_zero]
    | add x y a b => rw [smul_add, a, b, add_zero]
  · obtain ⟨y, rfl⟩ := (lTensor_exact A (LinearMap.exact_subtype_ker_map _) r.surj x).1 z
    clear z
    rw [← Submodule.restrictScalars_mem B, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
    induction y with
    | zero => simp
    | tmul x y => exact small (TensorProduct.mk B A M x) (r.ker.le y.2)
    | add x y a b => rw [map_add]; exact add_mem a b

variable (x) in
theorem red_patF_map {I : Ideal (StageRingProduct R)} (fg : I.FG) (f : X ⟶ Y) (r : ∀ i, Red (I.map (Pi.evalRingHom _ i)) ((f i).f a).hom) :
    Red (I.map x) (((patchingFunctor x).map f).f a).hom := by
  let _ := x.toAlgebra
  refine Red.baseChange (f := ((ArtinAllFields.OperatorCalculus.piMap f).f a).hom) (.of (Function.Surjective.piMap fun i => (r i).surj)
    (fun c m y => funext fun i => (r i).kills _ (Ideal.mem_map_of_mem _ m) _) ?_)
  suffices ∀ v : ∀ i, (X i).X a, (∀ i, v i ∈ I.map (Pi.evalRingHom _ i) • (⊤ : Submodule (R i.1) ((X i).X a))) →
    v ∈ I • (⊤ : Submodule (StageRingProduct R) (∀ i, (X i).X a)) from fun v z => this v fun i => (r i).ker.le (congrFun z i)
  clear r
  induction I, (show Submodule.FG I from fg) using Submodule.fg_induction with
  | singleton c =>
    simp only [Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    intro v h
    choose w _ e using h
    exact ⟨w, trivial, funext e⟩
  | sup I J i j hI hJ =>
    simp only [Ideal.map_sup, Submodule.sup_smul, Submodule.mem_sup]
    intro v h
    choose w m w' m' e using h
    exact ⟨w, hI i w m, w', hJ j w' m', funext e⟩
end

theorem isSm_quo_perm {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J : Subgroup G} (o : IsOpen (J : Set G)) (s) :
    IsSmoothRep (quo (perm A J) s) := by
  have := QuotientGroup.discreteTopology o
  rintro ⟨v : G ⧸ J →₀ A⟩
  filter_upwards [v.support.eventually_all.2 fun q _ => (stabilizer_isOpen G q).mem_nhds (one_mem _)] with g e
  exact congrArg Submodule.Quotient.mk ((Finsupp.mapDomain_congr (f := (g • ·)) (g := id) e).trans Finsupp.mapDomain_id)

open _root_.ArtinAllFields.Cx MonoidalCategory
variable {p N : ℕ} [Fact p.Prime]

theorem nice_of {K ι : Type} [Field K] [NumberField K] [Fintype ι] (X : Side p K) (S) {C : Rep.{0} A (GA K N)} (sm : IsSmoothRep C) (U : ι → (tensorRight C ⟶ tensorRight C)) (c)
    (s : ι → A) : ∃ h : Nice ((Kos.ofNat (fun a => NatTrans.mapHomologicalComplex (U a) _) c s ⋙ kos) ⋙ tot (chains X S (idRel N A S) ⊥)),
      ∀ T, h.Nat fun _ => (totMap T).app _ := by
  have nat : ∀ (F : Rep.{0} A (GA K N) ⥤ Rep.{0} A (GA K N)) [F.Additive] [F.Linear A] (U : F ⟶ F) (s : A),
      (Dg.termwiseGradedAction (R := A) F).Nat fun V => (NatTrans.mapHomologicalComplex U _).app V - s • 𝟙 _ := fun F _ _ U s V W n z => Cochain.ext _ _ fun a b q => by
    simp only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
    exact ((U - s • 𝟙 F).naturality (z.v a b q)).symm
  obtain ⟨a⟩ := nonempty_gradedMapAction_koszul (R := A) (Kos.ofNat (fun a => NatTrans.mapHomologicalComplex (U a) _) c s) (Dg.termwiseGradedAction (tensorRight C)) fun i => nat _ (U i) (s i)
  obtain ⟨b, hb⟩ := exists_gradedMapAction_tot (chains X S (idRel N A S) ⊥)
  exact ⟨⟨a.comp b, plain_tot _ _ fun i => plain_chains X S (plainR_kos _ (fun n => by exact plainR_tensor sm n) i), cong 1 K N, Lc.isOpen_cong, Lc.isCompact_cong⟩,
    fun T _ _ _ z => hb T (a.map z)⟩

theorem isOpen_iwQ {K ι : Type} [Field K] [NumberField K] [Finite ι] (g : ι → Gen K) : IsOpen (iwQ p N g : Set (GA K N)) := by
  rw [iwQ, Subgroup.coe_iInf]
  refine isOpen_iInter_of_finite fun j => ?_
  have := Loc.isOpen_iwahori₈ (ι := Fin N) (Loc.isTame_powUnits (e := p ^ depth p (g j).w) (g j).w ((pow_dvd_pow p (Nat.div_le_self _ 2)).trans pow_padicValNat_dvd))
  exact this.preimage (Lc.continuous_evalGL (g j).w)

theorem exists_nice {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} (y : Datum N (StageRingProduct R) S) (i : StageIndex₂) :
    ∃ h : Nice (stage D y i), ∀ T, h.Nat (stageOp D y T i).app := by
  classical
  have sm : IsSmoothRep (D.chartMod y i) := isSm_quo_perm (isOpen_iwQ _) _
  obtain ⟨h, e⟩ := nice_of D.X (D.lev S i.2) sm (fun a => (tensoringRight _).map (D.symMod y i a)) (D.symAt_comm y i) fun a => y.s a.1 a.2 i
  exact ⟨h, fun T => e _⟩
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
