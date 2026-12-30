import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.FreeDiagrams
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.LongExactSequence
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J]

namespace SphericalLifts.BarKanExtension
variable (u : I ⥤ J) (A : I ⥤ GSp) {n m l : SimplexCategoryᵒᵖ} {K L : FinPt} {a b c i : I}

def mv (φ : a ⟶ b) (x : ((A.obj a).obj n).obj K) : ((A.obj b).obj n).obj K := ((A.map φ).app n).app K x
def fc (θ : n ⟶ m) (x : ((A.obj a).obj n).obj K) : ((A.obj a).obj m).obj K := ((A.obj a).map θ).app K x

section
variable (φ : a ⟶ b) (ψ : b ⟶ c) (θ : n ⟶ m) (η : m ⟶ l) (f : K ⟶ L) (x : ((A.obj a).obj n).obj K)
theorem mv_id {φ : a ⟶ a} (h : φ = 𝟙 a) : mv A φ x = x := by rw [mv, h, A.map_id]; rfl
theorem mv_mv {χ} (h : φ ≫ ψ = χ) : mv A ψ (mv A φ x) = mv A χ x := by unfold mv; rw [← h, A.map_comp]; rfl
theorem barSimplicialOp_id : fc A (𝟙 n) x = x := by rw [fc, (A.obj a).map_id]; rfl
theorem fc_mv_comm : fc A θ (mv A φ x) = mv A φ (fc A θ x) := (congrArg (fun t => t.app K x) ((A.map φ).naturality θ)).symm
theorem mv_map : mv A φ (((A.obj a).obj n).map f x) = ((A.obj b).obj n).map f (mv A φ x) := ((A.map φ).app n).naturality_apply f x
theorem both_map : mv A φ (fc A θ (((A.obj a).obj n).map f x)) = ((A.obj b).obj m).map f (mv A φ (fc A θ x)) :=
  ((A.obj a).map θ ≫ (A.map φ).app m).naturality_apply f x
theorem both_comp {χ} (h : χ = φ ≫ ψ) : mv A χ (fc A (θ ≫ η) x) = mv A ψ (fc A η (mv A φ (fc A θ x))) := by
  rw [fc_mv_comm, mv_mv _ _ _ _ h.symm, fc, Functor.map_comp]; rfl
end

structure Cell (j : J) (n : SimplexCategoryᵒᵖ) (K : FinPt) where
  σ : Fin (n.unop.len + 1) ⥤ I
  x : ((A.obj (σ.obj 0)).obj n).obj K
  c : ∀ k, u.obj (σ.obj k) ⟶ j
  w : ∀ {k l} (f : k ⟶ l), u.map (σ.map f) ≫ c l = c k

variable {u A} in
theorem Cell.ext {j : J} {σ : Fin (n.unop.len + 1) ⥤ I} {x y : ((A.obj (σ.obj 0)).obj n).obj K} {c c' : ∀ k, u.obj (σ.obj k) ⟶ j} {v w}
    (h : x = y) (k : ∀ k, c k = c' k) : @Cell.mk I J _ _ u A j n K σ x c v = @Cell.mk I J _ _ u A j n K σ y c' w := by
  obtain rfl := funext k
  rw [h]

def term (j : J) (n : SimplexCategoryᵒᵖ) : GammaSet₂ where
  obj := Cell u A j n
  map f := ↾fun t => ⟨t.σ, ((A.obj _).obj n).map f t.x, t.c, t.w⟩
  map_id K := ConcreteCategory.hom_ext _ _ fun t => Cell.ext (ConcreteCategory.congr_hom (((A.obj _).obj n).map_id K) t.x) fun _ => rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun t => Cell.ext (ConcreteCategory.congr_hom (((A.obj _).obj n).map_comp f g) t.x) fun _ => rfl

abbrev start {n : ℕ} (k : Fin (n + 1)) : 0 ⟶ k := homOfLE k.zero_le

def face (j : J) (θ : n ⟶ m) : term u A j n ⟶ term u A j m where
  app K := ↾fun t : Cell u A j n K => (⟨θ.unop.toOrderHom.monotone.functor ⋙ t.σ, mv A (t.σ.map (start (θ.unop.toOrderHom 0))) (fc A θ t.x),
    fun k => t.c (θ.unop.toOrderHom k), fun _ => t.w _⟩ : Cell u A j m K)
  naturality K _ f := ConcreteCategory.hom_ext _ _ fun t : Cell u A j n K => Cell.ext (both_map A _ θ f t.x) fun _ => rfl

def space (j : J) : GSp where
  obj := term u A j
  map := face u A j
  map_id n := GammaSet₂.hom_ext fun K (t : Cell u A j n K) => Cell.ext ((mv_id A _ (t.σ.map_id 0)).trans (barSimplicialOp_id A t.x)) fun _ => rfl
  map_comp θ η := GammaSet₂.hom_ext fun K (t : Cell u A j _ K) => Cell.ext
    (both_comp A _ _ θ η t.x (t.σ.map_comp (start _) (θ.unop.toOrderHom.monotone.functor.map (start (η.unop.toOrderHom 0))))) fun _ => rfl

def lan : J ⥤ GSp where
  obj := space u A
  map {j j'} φ :=
    { app n :=
        { app K := ↾fun t : Cell u A j n K => (⟨t.σ, t.x, fun k => t.c k ≫ φ, fun f => by rw [← Category.assoc, t.w]⟩ : Cell u A j' n K)
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  map_id _ := GSp.hom_ext fun _ _ _ => Cell.ext rfl fun _ => Category.comp_id _
  map_comp _ _ := GSp.hom_ext fun _ _ _ => Cell.ext rfl fun _ => (Category.assoc _ _ _).symm

def unit : lan (𝟭 I) A ⟶ u ⋙ lan u A where
  app i :=
    { app n :=
        { app K := ↾fun t : Cell (𝟭 I) A i n K =>
            (⟨t.σ, t.x, fun k => u.map (t.c k), fun f => (u.map_comp _ _).symm.trans (congrArg u.map (t.w f))⟩ : Cell u A (u.obj i) n K)
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  naturality _ _ _ := GSp.hom_ext fun _ _ _ => Cell.ext rfl fun _ => u.map_comp _ _

def aug : lan (𝟭 I) A ⟶ A where
  app i :=
    { app n :=
        { app K := ↾fun t : Cell (𝟭 I) A i n K => mv A (t.c 0) t.x
          naturality K _ f := ConcreteCategory.hom_ext _ _ fun t : Cell (𝟭 I) A i n K => mv_map A (t.c 0) f t.x }
      naturality n _ θ := GammaSet₂.hom_ext fun K (t : Cell (𝟭 I) A i n K) =>
        (mv_mv A _ _ _ (t.w (start (θ.unop.toOrderHom 0)))).trans (fc_mv_comm A (t.c 0) θ t.x).symm }
  naturality i _ φ := GSp.hom_ext fun n K (t : Cell (𝟭 I) A i n K) => (mv_mv A (t.c 0) φ t.x rfl).symm

def sec (i : I) : A.obj i ⟶ (lan (𝟭 I) A).obj i where
  app n :=
    { app K := ↾fun x => (⟨(Functor.const _).obj i, x, fun _ => 𝟙 i, fun _ => Category.id_comp _⟩ : Cell (𝟭 I) A i n K)
      naturality _ _ _ := rfl }
  naturality _ _ θ := GammaSet₂.hom_ext fun _ x => Cell.ext (mv_id A (fc A θ x) rfl).symm fun _ => rfl

def toPick (f : a ⟶ i) : ∀ s : Bool, a ⟶ cond s i a
  | false => 𝟙 a
  | true => f

def ofPick (f : a ⟶ i) : ∀ s : Bool, cond s i a ⟶ i
  | false => f
  | true => 𝟙 i

def pick (φ : a ⟶ b) (f : a ⟶ i) : ∀ s t : Bool, s ≤ t → (cond s i a ⟶ cond t i b)
  | false, false, _ => φ
  | false, true, _ => f
  | true, true, _ => 𝟙 i
  | true, false, h => absurd h (by decide)

theorem pick_id {φ : a ⟶ a} (e : φ = 𝟙 a) (f : a ⟶ i) : ∀ s h, pick φ f s s h = 𝟙 _
  | false, _ => e
  | true, _ => rfl

theorem pick_comp {φ : a ⟶ b} {ψ : b ⟶ c} {χ} {f : a ⟶ i} {g} (e : χ = φ ≫ ψ) (w : φ ≫ g = f) :
    ∀ r s t (h : r ≤ s) (k : s ≤ t), pick χ f r t (h.trans k) = pick φ f r s h ≫ pick ψ g s t k
  | false, false, false, _, _ => e
  | false, false, true, _, _ => w.symm
  | false, true, true, _, _ | true, true, true, _, _ => (Category.comp_id _).symm
  | true, false, _, h, _ => absurd h (by decide)
  | _, true, false, _, h => absurd h (by decide)

theorem pick_w {φ : a ⟶ b} {f : a ⟶ i} {g} (w : φ ≫ g = f) :
    ∀ s t h, pick φ f s t h ≫ ofPick g t = ofPick f s ∧ toPick f s ≫ pick φ f s t h = φ ≫ toPick g t
  | false, false, _ => ⟨w, (Category.id_comp φ).trans (Category.comp_id φ).symm⟩
  | false, true, _ => ⟨Category.comp_id f, (Category.id_comp f).trans w.symm⟩
  | true, true, _ => ⟨Category.comp_id _, (Category.comp_id f).trans w.symm⟩
  | true, false, h => absurd h (by decide)

def slide (α : Fin (n.unop.len + 1) →o Bool) (t : Cell (𝟭 I) A i n K) : Cell (𝟭 I) A i n K where
  σ :=
    { obj k := cond (α k) i (t.σ.obj k)
      map f := pick (t.σ.map f) (t.c _) _ _ (α.monotone f.le)
      map_id k := pick_id (t.σ.map_id k) _ _ _
      map_comp f g := pick_comp (t.σ.map_comp f g) (t.w f) _ _ _ _ _ }
  x := mv A (toPick (t.c 0) (α 0)) t.x
  c k := ofPick (t.c k) (α k)
  w f := (pick_w (t.w f) _ _ _).1

def htpy (i : I) : SimplicialObjectHomotopy (𝟙 _) ((aug A).app i ≫ sec A i) where
  h n α :=
    { app K := ↾(slide A (i := i) (K := K) α)
      naturality K _ f := ConcreteCategory.hom_ext _ _ fun t : Cell (𝟭 I) A i n K => Cell.ext (mv_map A _ f t.x) fun _ => rfl }
  nat {n m} θ α := GammaSet₂.hom_ext fun K (t : Cell (𝟭 I) A i n K) => by
    have k {a b c e : I} {f : a ⟶ b} {g : b ⟶ e} {f' : a ⟶ c} {g'} (h : f ≫ g = f' ≫ g') (x : ((A.obj a).obj n).obj K) :
        mv A g (fc A θ (mv A f x)) = mv A g' (mv A f' (fc A θ x)) := by rw [fc_mv_comm, mv_mv _ _ _ _ h, mv_mv _ _ _ _ rfl]
    exact Cell.ext (k (pick_w (t.w (start (θ.unop.toOrderHom 0))) _ _ (α.monotone (Fin.zero_le _))).2 t.x) fun _ => rfl
  h₀ n := GammaSet₂.hom_ext fun K (t : Cell (𝟭 I) A i n K) => Cell.ext (mv_id A t.x rfl) fun _ => rfl
  h₁ _ := rfl

theorem isEqv_aug (R : Type) [CommRing R] (i) : IsEqv R ((aug A).app i) := (isEqv_iff_isIso R _).2 fun n =>
  ⟨(H R n).map (sec A i), by rw [← Functor.map_comp, ← (htpy A i).H_eq R, (H R n).map_id], by
    rw [← Functor.map_comp, show sec A i ≫ (aug A).app i = 𝟙 _ from GSp.hom_ext fun _ _ x => mv_id A x rfl, (H R n).map_id]⟩

abbrev Gen (n : SimplexCategoryᵒᵖ) (K : FinPt) : Type := Σ σ : Fin (n.unop.len + 1) ⥤ I, ((A.obj (σ.obj 0)).obj n).obj K

def gen (t : Gen A n K) : (((lan u A).obj (u.obj (t.1.obj (.last _)))).obj n).obj K :=
  (⟨t.1, t.2, fun k => u.map (t.1.map (homOfLE k.le_last)), fun _ => ((t.1 ⋙ u).map_comp _ _).symm⟩ : Cell u A _ n K)

theorem bijective_gen (j n K) : Function.Bijective fun s : Σ t : Gen A n K, u.obj (t.1.obj (.last _)) ⟶ j => mv (lan u A) s.2 (gen u A s.1) :=
  Function.bijective_iff_has_inverse.2 ⟨fun t : Cell u A j n K => ⟨⟨t.σ, t.x⟩, t.c _⟩,
    fun ⟨t, f⟩ => congrArg (Sigma.mk t) (show u.map (t.1.map (𝟙 _)) ≫ f = f by simp), fun t : Cell u A j n K => Cell.ext rfl fun _ => t.w _⟩

variable (p) in
theorem isBasis (T : SimplexCategoryᵒᵖ → FinPt → Type) (o : ∀ {n K}, T n K → I) (g : ∀ {n K} (t : T n K), ((A.obj (o t)).obj n).obj K)
    (h : ∀ i n K, Function.Bijective fun s : Σ t : T n K, o t ⟶ i => mv A s.2 (g s.1)) :
    (stableChainComplex p A).IsBasis (B := Σ (n : ℕ) (σ : Fin (n + 1) ⥤ Gam), T (.op ⟨n⟩) (Gam.ι.obj (σ.obj 0)) × Gam.ι.obj (σ.obj (.last n)))
      (fun b => o b.2.2.1) fun b => Tot.of _ b.1 (stableChainMk (ZMod p) (X := A.obj _) (n := .op ⟨b.1⟩) ⟨b.2.1, g b.2.2.1, b.2.2.2⟩) := by
  have key {B : Type} {S : ℕ → Type} (C : ChainComplex (ModuleCat.{0} (ZMod p)) ℕ) (β : ∀ n, Module.Basis (S n) (ZMod p) (C.X n))
      (e : B → Σ n, S n) (v : B → Tot C) (k : ∀ b, v b = Tot.of C _ (β _ (e b).2)) (he : Function.Bijective e) :
      Function.Bijective (Finsupp.linearCombination (ZMod p) v) := by
    obtain ⟨r, h₁, h₂⟩ := Function.bijective_iff_has_inverse.1 he
    let G := Tot.desc (C := C) fun n => (β n).constr ℕ fun s => Finsupp.single (r ⟨n, s⟩) (1 : ZMod p)
    have hG (n s) : G (Tot.of C n (β n s)) = .single (r ⟨n, s⟩) 1 := by simp [G]
    have a : G ∘ₗ Finsupp.linearCombination (ZMod p) v = .id := Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by simp [k, hG, h₁ b])
    have b (n) : Finsupp.linearCombination (ZMod p) v ∘ₗ G ∘ₗ Tot.of C n = Tot.of C n := (β n).ext fun s => by
      simp only [LinearMap.comp_apply, hG, Finsupp.linearCombination_single, one_smul]; rw [k, h₂]
    exact Function.bijective_iff_has_inverse.2 ⟨G, LinearMap.congr_fun a, fun x => Tot.induct x (fun n => LinearMap.congr_fun (b n))
      fun x y a b => by rw [map_add, map_add, a, b]⟩
  refine ⟨fun b => ⟨b.1, Tot.of_mem _ _⟩, fun i => key ((ch (ZMod p)).obj (A.obj i)) (fun n => stableChainBasis _ (A.obj i) (.op ⟨n⟩))
    (fun s => ⟨s.1.1, s.1.2.1, mv A s.2 (g s.1.2.2.1), s.1.2.2.2⟩) _ (fun s => ?_) ⟨?_, ?_⟩⟩
  · exact (Tot.map_of ((ch (ZMod p)).map (A.map s.2)) _ _).trans (congrArg _ ((map_app_stableChainMk _ (A.map s.2) _).trans (stableChainBasis_apply _ _).symm))
  · rintro ⟨⟨n, σ, t, k⟩, φ⟩ ⟨⟨n', σ', t', k'⟩, φ'⟩ e
    obtain ⟨rfl : n = n', e⟩ := Sigma.mk.inj e
    obtain ⟨rfl : σ = σ', e⟩ := Sigma.mk.inj (eq_of_heq e)
    obtain ⟨e, rfl : k = k'⟩ := Prod.mk.inj (eq_of_heq e)
    cases (h i _ _).1 (a₁ := ⟨t, φ⟩) (a₂ := ⟨t', φ'⟩) e
    rfl
  · rintro ⟨n, σ, x, k⟩
    obtain ⟨⟨t, φ⟩, rfl⟩ := (h i _ _).2 x
    exact ⟨⟨⟨n, σ, t, k⟩, φ⟩, rfl⟩

end SphericalLifts.BarKanExtension

open SphericalLifts.BarKanExtension in
variable (p) in
theorem exists_barKan (u : I ⥤ J) (A : I ⥤ GSp) : ∃ (A' : I ⥤ GSp) (C : J ⥤ GSp) (ε : A' ⟶ A) (η : A' ⟶ u ⋙ C) (B : Type) (o : B → I) (x : _),
    stableHomologyEquivalences p I ε ∧ (stableChainComplex p A').IsBasis o x ∧ (stableChainComplex p C).IsBasis (fun b => u.obj (o b)) fun b => chFn p η _ (x b) := by
  refine ⟨_, _, aug A, unit u A, _, _, _, isEqv_aug A _,
    isBasis p (lan (𝟭 I) A) (Gen A) (fun t => t.1.obj (.last _)) (gen (𝟭 I) A) (bijective_gen (𝟭 I) A), ?_⟩
  refine (congrArg _ (funext fun b => ?_)).mpr (isBasis p (lan u A) (Gen A) (fun t => u.obj (t.1.obj (.last _))) (gen u A) (bijective_gen u A))
  exact (Tot.map_of _ _ _).trans (congrArg _ (map_app_stableChainMk _ ((unit u A).app _) _))

end ArtinAllFields.GammaSpaceModel
