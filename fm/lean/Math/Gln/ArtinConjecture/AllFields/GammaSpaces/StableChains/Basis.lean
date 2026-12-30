import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

namespace FinPt
lemma ind_fn {K : FinPt} (s : Set K) (k : K) [Decidable (k ∈ s)] : (ind s).fn k = if k ∈ s then some () else none := by
  simp only [ind, hom_fn]; congr
@[simp] lemma ind_fn_eq_some {K : FinPt} (s : Set K) (k : K) (u : Unit) : (ind s).fn k = some u ↔ k ∈ s := by
  simp [ind]
@[simp] lemma ind_fn_eq_some' {K : FinPt} (s : Set K) (k : K) (u : Unit) : @Eq (Option Unit) ((ind s).fn k) (some u) ↔ k ∈ s :=
  ind_fn_eq_some s k u
lemma eq_ind {K : FinPt} (f : K ⟶ one) (s : Set K) (h : ∀ k, f.fn k = some () ↔ k ∈ s) : f = ind s :=
  hom_ext fun k => Option.ext fun u => (h k).trans (ind_fn_eq_some s k u).symm
lemma comp_ind {K L : FinPt} (f : K ⟶ L) (s : Set L) : f ≫ ind s = ind {k | ∃ l, f.fn k = some l ∧ l ∈ s} :=
  eq_ind _ _ fun k => by simp [Option.bind_eq_some_iff]
lemma ind_unit (u : one) : ind {u} = 𝟙 one := (eq_ind _ _ fun k => by simp).symm
end FinPt

instance Gam.fintype (a : Gam) : Fintype (Gam.ι.obj a) := Fin.fintype a
instance Gam.decEq (a : Gam) : DecidableEq (Gam.ι.obj a) := instDecidableEqFin a

variable (R : Type) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

section lin
variable {X Y : GammaSet₂}
open FinPt

@[simp] lemma lin_map_mk (f : X ⟶ Y) (x : X.obj .one) : (lin R).map f (linMk R x) = linMk R (f.app _ x) :=
  congrArg Submodule.Quotient.mk Finsupp.mapDomain_single

lemma linMk_rel (x : X.obj (.of Bool)) : linMk R (X.map (ind .univ) x) =
    linMk R (X.map (ind (K := .of Bool) {true}) x) + linMk R (X.map (ind (K := .of Bool) {false}) x) :=
  (Submodule.Quotient.eq (linRel R X)).2 (Submodule.subset_span ⟨x, sub_sub _ _ _⟩)

def linDesc (g : X.obj .one → V) (h : ∀ x : X.obj (.of Bool), g (X.map (ind .univ) x) =
    g (X.map (ind (K := .of Bool) {true}) x) + g (X.map (ind (K := .of Bool) {false}) x)) : (lin R).obj X →ₗ[R] V :=
  (linRel R X).liftQ (Finsupp.linearCombination R g) <| Submodule.span_le.2 <| by
    rintro _ ⟨x, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single, one_smul, h x]
    abel

@[simp] lemma linDesc_mk (g : X.obj .one → V) (h) (x : X.obj .one) : linDesc R g h (linMk R x) = g x :=
  (Finsupp.linearCombination_single R (v := g) 1 x).trans (one_smul _ _)

variable {R} in
lemma lin_ext {S W : Type*} [Ring S] [AddCommGroup W] [Module S W] {φ : R →+* S} {f g : (lin R).obj X →ₛₗ[φ] W}
    (h : ∀ x, f (linMk R x) = g (linMk R x)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x))

variable {R} in
lemma lin_hom_ext {W : ModuleCat R} {f g : (lin R).obj X ⟶ W} (h : ∀ x, f (linMk R x) = g (linMk R x)) : f = g :=
  ModuleCat.hom_ext (lin_ext h)

lemma span_linMk (X : GammaSet₂) : Submodule.span R (Set.range (linMk R (X := X))) = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span R _), LinearMap.ker_eq_top]
  exact lin_ext fun x => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, rfl⟩)

lemma linMk_union {K : FinPt} (x : X.obj K) {s t : Set K} (h : Disjoint s t) :
    linMk R (X.map (ind (s ∪ t)) x) = linMk R (X.map (ind s) x) + linMk R (X.map (ind t) x) := by
  classical
  let f : K ⟶ .of Bool := hom fun k => if k ∈ s then some true else if k ∈ t then some false else none
  have h1 : f ≫ ind .univ = ind (s ∪ t) := eq_ind _ _ fun k => by by_cases a : k ∈ s <;> by_cases b : k ∈ t <;> simp [f, a, b]
  have h2 : f ≫ ind (K := .of Bool) {true} = ind s := eq_ind _ _ fun k => by
    by_cases a : k ∈ s <;> by_cases b : k ∈ t <;> simp [f, a, b]
  have h3 : f ≫ ind (K := .of Bool) {false} = ind t := eq_ind _ _ fun k => by
    by_cases a : k ∈ s <;> by_cases b : k ∈ t <;> simp [f, a, b]
    exact Set.disjoint_left.1 h a b
  rw [← h1, ← h2, ← h3]
  simp only [Functor.map_comp, ConcreteCategory.comp_apply]
  exact linMk_rel R _

@[simp] lemma linMk_empty {K : FinPt} (x : X.obj K) : linMk R (X.map (ind ∅) x) = 0 := by
  simpa using linMk_union R x (s := ∅) (t := ∅) (by simp)

@[simp] lemma linMk_null {K : FinPt} (x : X.obj K) : linMk R (X.map (null K .one) x) = 0 := by
  rw [eq_ind (null K .one) ∅ (by simp [null]), linMk_empty]

lemma linMk_ind {K : FinPt} (x : X.obj K) (s : Finset K) :
    linMk R (X.map (ind (s : Set K)) x) = ∑ k ∈ s, linMk R (X.map (ind {k}) x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.coe_insert, Set.insert_eq, linMk_union R x (by simpa), ih]

lemma linMk_map {K : FinPt} [Fintype K] (x : X.obj K) (f : K ⟶ .one) :
    linMk R (X.map f x) = ∑ k with f.fn k = some (), linMk R (X.map (ind {k}) x) := by
  rw [← linMk_ind, ← eq_ind f _ (by simp)]

lemma linMk_map_ind {K L : FinPt} [Fintype K] [DecidableEq L] (x : X.obj K) (f : K ⟶ L) (l : L) :
    linMk R (X.map (ind {l}) (X.map f x)) = ∑ k with f.fn k = some l, linMk R (X.map (ind {k}) x) := by
  rw [← linMk_ind, ← ConcreteCategory.comp_apply, ← X.map_comp, comp_ind]
  simp
end lin

abbrev BarCell (X : GammaSet₂) (n : ℕ) : Type :=
  Σ σ : Fin (n + 1) ⥤ Gam, X.obj (Gam.ι.obj (σ.obj 0)) × Gam.ι.obj (σ.obj (Fin.last n))

def BarCell.map {X Y : GammaSet₂} (f : X ⟶ Y) {n : ℕ} (c : BarCell X n) : BarCell Y n := ⟨c.1, f.app _ c.2.1, c.2.2⟩

def BarCell.face {X : GammaSet₂} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (c : BarCell X n.unop.len)
    (k : Gam.ι.obj (c.1.obj (θ.unop.toOrderHom (Fin.last _)))) : BarCell X m.unop.len :=
  ⟨θ.unop.toOrderHom.monotone.functor ⋙ c.1, (c.1 ⋙ Gam.ι ⋙ X).map (homOfLE (Fin.zero_le _)) c.2.1, k⟩

def BarCell.fibre {X : GammaSet₂} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (c : BarCell X n.unop.len) :
    Finset (Gam.ι.obj (c.1.obj (θ.unop.toOrderHom (Fin.last _)))) :=
  {k | (Gam.ι.map (c.1.map (homOfLE (Fin.le_last _)))).fn k = some c.2.2}

section bar
variable {X Y : GammaSet₂} {n m : SimplexCategoryᵒᵖ}

def barMk (c : BarCell X n.unop.len) : (lin R).obj (barObj X n) := linMk R (X := barObj X n) ⟨c.1, c.2.1, FinPt.ind {c.2.2}⟩

lemma linMk_bar (b : Bar X n.unop.len .one) :
    linMk R (X := barObj X n) b = ∑ k with b.2.2.fn k = some (), barMk R (n := n) ⟨b.1, b.2.1, k⟩ :=
  linMk_map R (X := barObj X n) ⟨b.1, b.2.1, 𝟙 _⟩ b.2.2

def barDesc (g : BarCell X n.unop.len → V) : (lin R).obj (barObj X n) →ₗ[R] V :=
  linDesc R (X := barObj X n) (fun b => ∑ k, if b.2.2.fn k = some () then g ⟨b.1, b.2.1, k⟩ else 0) <| by
    rintro ⟨σ, x, f⟩
    have this (k) : (if (f ≫ FinPt.ind .univ).fn k = some () then g ⟨σ, x, k⟩ else 0) =
        (if (f ≫ FinPt.ind (K := .of Bool) {true}).fn k = some () then g ⟨σ, x, k⟩ else 0) +
        (if (f ≫ FinPt.ind (K := .of Bool) {false}).fn k = some () then g ⟨σ, x, k⟩ else 0) := by
      rcases h : f.fn k with _ | _ | _ <;> simp only [FinPt.comp_fn, h] <;> simp
    exact (Finset.sum_congr rfl fun k _ => this k).trans Finset.sum_add_distrib

@[simp] lemma barDesc_mk (g : BarCell X n.unop.len → V) (c : BarCell X n.unop.len) : barDesc R g (barMk R c) = g c := by
  rw [barDesc, barMk, linDesc_mk]
  exact (Fintype.sum_eq_single c.2.2 fun k h => if_neg fun e => h ((FinPt.ind_fn_eq_some _ _ _).1 e)).trans
    (if_pos ((FinPt.ind_fn_eq_some _ _ _).2 rfl))

variable {R} in
lemma bar_ext {S W : Type*} [Ring S] [AddCommGroup W] [Module S W] {φ : R →+* S} {f g : (lin R).obj (barObj X n) →ₛₗ[φ] W}
    (h : ∀ c, f (barMk R c) = g (barMk R c)) : f = g :=
  lin_ext fun b => by rw [linMk_bar R b]; simp only [map_sum, h]

def barBasis (X : GammaSet₂) (n : SimplexCategoryᵒᵖ) : Module.Basis (BarCell X n.unop.len) R ((lin R).obj (barObj X n)) :=
  ⟨.ofLinear (barDesc R fun c => .single c 1) (Finsupp.linearCombination R (barMk R))
    (Finsupp.lhom_ext' fun c => LinearMap.ext_ring (by simp)) (bar_ext fun c => by simp)⟩

@[simp] lemma barBasis_apply (c : BarCell X n.unop.len) : barBasis R X n c = barMk R c :=
  (Finsupp.linearCombination_single R (v := barMk R) 1 c).trans (one_smul _ _)

lemma bar_map_mk (f : X ⟶ Y) (c : BarCell X n.unop.len) : (lin R).map ((bar.map f).app n) (barMk R c) = barMk R (c.map f) :=
  lin_map_mk R _ _

lemma barMap_mk (θ : n ⟶ m) (c : BarCell X n.unop.len) :
    (lin R).map (barMap X θ) (barMk R c) = ∑ k ∈ c.fibre θ, barMk R (c.face θ k) :=
  (lin_map_mk R _ _).trans <| linMk_map_ind R (X := barObj X m) (K := Gam.ι.obj (c.1.obj (θ.unop.toOrderHom (Fin.last _))))
    ⟨θ.unop.toOrderHom.monotone.functor ⋙ c.1, (c.1 ⋙ Gam.ι ⋙ X).map (homOfLE (Fin.zero_le _)) c.2.1, 𝟙 _⟩
    (Gam.ι.map (c.1.map (homOfLE (Fin.le_last _)))) c.2.2
end bar

section sch
variable {X Y : GSp} {n m : SimplexCategoryᵒᵖ}

def stableChainGenerator (b : Bar (X.obj n) n.unop.len .one) : ((stableSimplicialChains R).obj X).obj n := linMk R (X := barObj (X.obj n) n) b
def stableChainMk (c : BarCell (X.obj n) n.unop.len) : ((stableSimplicialChains R).obj X).obj n := barMk R c
def stableChainDesc (g : BarCell (X.obj n) n.unop.len → V) : ((stableSimplicialChains R).obj X).obj n →ₗ[R] V := barDesc R g
def stableChainBasis (X : GSp) (n : SimplexCategoryᵒᵖ) : Module.Basis (BarCell (X.obj n) n.unop.len) R (((stableSimplicialChains R).obj X).obj n) :=
  barBasis R _ n

lemma stableChainMk_eq (c : BarCell (X.obj n) n.unop.len) : stableChainMk R c = stableChainGenerator R ⟨c.1, c.2.1, FinPt.ind {c.2.2}⟩ := rfl
lemma stableChainGenerator_eq (b : Bar (X.obj n) n.unop.len .one) :
    stableChainGenerator R b = ∑ k with b.2.2.fn k = some (), stableChainMk R (X := X) (n := n) ⟨b.1, b.2.1, k⟩ := linMk_bar R b
@[simp] lemma stableChainDesc_mk (g : BarCell (X.obj n) n.unop.len → V) (c) : stableChainDesc R g (stableChainMk R c) = g c := barDesc_mk R g c
@[simp] lemma stableChainBasis_apply (c) : stableChainBasis R X n c = stableChainMk R c := barBasis_apply R c

variable {R} in
lemma stableSimplicialChains_hom_ext {S W : Type*} [Ring S] [AddCommGroup W] [Module S W] {φ : R →+* S} {f g : ((stableSimplicialChains R).obj X).obj n →ₛₗ[φ] W}
    (h : ∀ c, f (stableChainMk R c) = g (stableChainMk R c)) : f = g := bar_ext h

variable {R} in
lemma stableChain_hom_ext_mk {W : ModuleCat R} {f g : ((stableSimplicialChains R).obj X).obj n ⟶ W} (h : ∀ c, f (stableChainMk R c) = g (stableChainMk R c)) : f = g :=
  ModuleCat.hom_ext (stableSimplicialChains_hom_ext h)

variable {R} in
lemma stableChain_hom_ext_generator {W : ModuleCat R} {f g : ((stableSimplicialChains R).obj X).obj n ⟶ W} (h : ∀ b, f (stableChainGenerator R b) = g (stableChainGenerator R b)) : f = g :=
  lin_hom_ext h

@[simp] lemma map_app_stableChainMk (f : X ⟶ Y) (c : BarCell (X.obj n) n.unop.len) :
    ((stableSimplicialChains R).map f).app n (stableChainMk R c) = stableChainMk R (c.map (f.app n)) := lin_map_mk R _ _

@[simp] lemma map_app_stableChainGenerator (f : X ⟶ Y) (b : Bar (X.obj n) n.unop.len .one) :
    ((stableSimplicialChains R).map f).app n (stableChainGenerator R b) = stableChainGenerator R ⟨b.1, (f.app n).app _ b.2.1, b.2.2⟩ := lin_map_mk R _ _

lemma face_stableChainGenerator (θ : n ⟶ m) (b : Bar (X.obj n) n.unop.len .one) :
    ((stableSimplicialChains R).obj X).map θ (stableChainGenerator R b) = stableChainGenerator R (X := X) (n := m) (((flatResolution.obj X).map θ).app .one b) := lin_map_mk R _ _

lemma face_stableChainMk (θ : n ⟶ m) (c : BarCell (X.obj n) n.unop.len) :
    ((stableSimplicialChains R).obj X).map θ (stableChainMk R c) = ∑ k ∈ c.fibre θ, stableChainMk R ((c.map (X.map θ)).face θ k) :=
  (lin_map_mk R _ _).trans ((lin_map_mk R _ _).symm.trans (barMap_mk R θ (c.map (X.map θ))) :)

instance free_sch (X : GSp) (n) : Module.Free R (((stableSimplicialChains R).obj X).obj n) := .of_basis (stableChainBasis R X n)
instance free_chains₂ (X : GSp) (n) : Module.Free R (((ch R).obj X).X n) := free_sch R X _

lemma GSp.mono_iff (f : X ⟶ Y) : Mono f ↔ ∀ n K, Function.Injective ((f.app n).app K) := by
  simp only [NatTrans.mono_iff_mono_app, mono_iff_injective]

lemma injective_stableChain_map_of_mono (f : X ⟶ Y) [hf : Mono f] (n) : Function.Injective (((stableSimplicialChains R).map f).app n) := by
  have h : Function.Injective (BarCell.map (f.app n) (n := n.unop.len)) := by
    rintro ⟨σ, x, k⟩ ⟨τ, y, l⟩ e
    obtain rfl : σ = τ := congrArg Sigma.fst e
    obtain ⟨e, rfl : k = l⟩ := Prod.ext_iff.1 (eq_of_heq (Sigma.ext_iff.1 e).2)
    rw [show x = y from (GSp.mono_iff f).1 hf n _ e]
  have : stableChainDesc R (Function.extend (BarCell.map (f.app n)) (stableChainMk R (X := X) (n := n)) 0) ∘ₗ (((stableSimplicialChains R).map f).app n).hom = .id :=
    stableSimplicialChains_hom_ext fun c => by simp [h.extend_apply]
  exact LinearMap.injective_of_comp_eq_id _ _ this

instance preservesMono_stableChain : (stableSimplicialChains R).PreservesMonomorphisms :=
  ⟨fun f _ => (NatTrans.mono_iff_mono_app _).2 fun n => (ModuleCat.mono_iff_injective _).2 (injective_stableChain_map_of_mono R f n)⟩

instance preservesMono_chains : (ch R).PreservesMonomorphisms :=
  ⟨fun f _ => HomologicalComplex.mono_of_mono_f _ fun _ => (ModuleCat.mono_iff_injective _).2 (injective_stableChain_map_of_mono R f _)⟩

instance preservesColimits_stableChain : PreservesColimitsOfSize.{0, 0} (stableSimplicialChains R) := by
  refine preservesColimits_of_evaluation _ fun n => ⟨fun {J} _ => ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  let E (K : FinPt) : GSp ⥤ Type := (evaluation _ _).obj n ⋙ (evaluation _ _).obj K
  have h (K) : IsColimit ((E K).mapCocone c) := isColimitOfPreserves ((evaluation _ _).obj n ⋙ (evaluation _ _).obj K) hc
  refine .ofExistsUnique fun s => ?_
  let t (σ : Fin (n.unop.len + 1) ⥤ Gam) (k : Gam.ι.obj (σ.obj (Fin.last _))) : Cocone (F ⋙ E (Gam.ι.obj (σ.obj 0))) :=
    { pt := s.pt
      ι.app j := ↾fun x => s.ι.app j (stableChainMk R (X := F.obj j) (n := n) ⟨σ, x, k⟩)
      ι.naturality i j u := ConcreteCategory.hom_ext _ _ fun x =>
        (congrArg (s.ι.app j) (map_app_stableChainMk R (n := n) (F.map u) ⟨σ, x, k⟩).symm).trans (ConcreteCategory.congr_hom (s.w u) _) }
  refine existsUnique_of_exists_of_unique ⟨ModuleCat.ofHom (stableChainDesc R (X := c.pt) (n := n) (V := s.pt)
    fun e => (h _).desc (t e.1 e.2.2) e.2.1), fun j => stableChain_hom_ext_mk fun e => ?_⟩ fun a b ha hb => stableChain_hom_ext_mk ?_
  · have k (g : _ → s.pt) : stableChainDesc R (X := c.pt) (n := n) g (((stableSimplicialChains R).map (c.ι.app j)).app n (stableChainMk R e)) = g (e.map ((c.ι.app j).app n)) := by
      rw [map_app_stableChainMk]; exact stableChainDesc_mk R g _
    refine (k fun e => (h _).desc (t e.1 e.2.2) e.2.1).trans ?_
    exact ConcreteCategory.congr_hom ((h _).fac (t e.1 e.2.2) j) e.2.1
  · rintro ⟨σ, x, k⟩
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit (h _) x
    have e := map_app_stableChainMk R (n := n) (c.ι.app j) ⟨σ, y, k⟩
    exact (congrArg a e.symm).trans ((ConcreteCategory.congr_hom ((ha j).trans (hb j).symm) _).trans (congrArg b e))

instance preservesColimits_chains : PreservesColimitsOfSize.{0, 0} (ch R) :=
  ⟨fun {J} _ => HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
    inferInstanceAs (PreservesColimitsOfShape J (stableSimplicialChains R ⋙ (evaluation _ _).obj (op ⦋n⦌)))⟩
end sch

end ArtinAllFields.GammaSpaceModel
