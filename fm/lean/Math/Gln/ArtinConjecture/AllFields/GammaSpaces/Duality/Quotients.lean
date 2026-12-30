import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.TheoryDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.BorelConstruction
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual.LayeredBorel
variable {E E' E'' Q : GSp} {m n : SimplexCategoryᵒᵖ} {K L : FinPt}

structure Part (E : GSp) where
  mem : ∀ {n K}, GammaElement E n K → Prop
  face_mem₂ : ∀ {m n K} (θ : m ⟶ n) {x : GammaElement E m K}, mem x → mem (fc θ x)
  gm_mem : ∀ {n K L} (u : K ⟶ L) {x : GammaElement E n K}, mem x → mem (gm u x)

def star : GammaElement (𝟙_ GSp) n K := PUnit.unit

lemma isPushout_of {f : E' ⟶ E} (hf : Inj f) (q : E ⟶ Q) (o : 𝟙_ GSp ⟶ Q) (h1 : ∀ n K (z : GammaElement Q n K), ap o star = z ∨ ∃ x, ap q x = z)
    (h2 : ∀ n K (x : GammaElement E n K), ap q x = ap o star ↔ ∃ y, ap f y = x) (h3 : ∀ n K (x y : GammaElement E n K), ap q x = ap q y → ap q x ≠ ap o star → x = y) :
    IsPushout f (toUnit _) q o := by
  refine .flip (.of_forall_isPushout_app fun n => .of_forall_isPushout_app fun K => ?_)
  have : Mono ((o.app n).app K) := (mono_iff_injective _).2 fun _ _ _ => rfl
  exact Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun y => ((h2 n K _).2 ⟨y, rfl⟩).symm, fun _ _ h => hf n K h.2,
      fun _ x h => ((h2 n K x).1 h.symm).imp fun _ h => ⟨rfl, h⟩⟩)
    (Set.eq_univ_of_forall fun z => (h1 n K z).imp_left fun h => ⟨_, h⟩) fun x y hx _ h => h3 n K x y h (mt (h2 n K x).1 hx)

namespace Part
variable (A B : Part E)

def sup : Part E := ⟨fun x => A.mem x ∨ B.mem x, fun θ _ => Or.imp (A.face_mem₂ θ) (B.face_mem₂ θ), fun u _ => Or.imp (A.gm_mem u) (B.gm_mem u)⟩
def comap (f : E' ⟶ E) : Part E' := ⟨fun x => B.mem (ap f x), fun θ _ h => by simpa using B.face_mem₂ θ h, fun u _ h => by simpa using B.gm_mem u h⟩
@[simp] lemma mem_sup (x : GammaElement E n K) : (A.sup B).mem x ↔ A.mem x ∨ B.mem x := .rfl
@[simp] lemma mem_comap (f : E' ⟶ E) (x : GammaElement E' n K) : (B.comap f).mem x ↔ B.mem (ap f x) := .rfl

def sub : GSp := gammaSpaceMk (fun n K => {x : GammaElement E n K // A.mem x}) (fun θ x => ⟨_, A.face_mem₂ θ x.2⟩) (fun u x => ⟨_, A.gm_mem u x.2⟩) fun _ _ _ => by simp
def ι : A.sub ⟶ E := mkHom _ _ (fun x => x.1) (fun _ _ => rfl) fun _ _ => rfl
lemma inj : Inj A.ι := fun _ _ => Subtype.val_injective
instance : Mono A.ι := A.inj.mono
lemma mem_ι (x : GammaElement A.sub n K) : A.mem (ap A.ι x) := x.2
lemma mem_iff (x : GammaElement E n K) : A.mem x ↔ ∃ y, ap A.ι y = x := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩
lemma exists_lift (f : E' ⟶ E) (h : ∀ n K (x : GammaElement E' n K), A.mem (ap f x)) : ∃ g, g ≫ A.ι = f :=
  ⟨mkHom _ _ (fun x => ⟨_, h _ _ x⟩) (fun _ _ => Subtype.ext (app_simplicialOp _ _ _)) fun _ _ => Subtype.ext (ap_gm _ _ _), rfl⟩

open scoped Classical in
def cl (x : GammaElement E n K) : Option {x : GammaElement E n K // ¬ B.mem x} := if h : B.mem x then none else some ⟨x, h⟩

lemma bind_cl {T : Type} (f : GammaElement E n K → Option T) (x) (h : B.mem x → f x = none) : ((B.cl x).bind fun y => f y.1) = f x := by
  unfold cl; split_ifs with e <;> simp_all

def quo : GSp := gammaSpaceMk (fun n K => Option {x : GammaElement E n K // ¬ B.mem x}) (fun θ z => z.bind fun x => B.cl (fc θ x.1))
  (fun u z => z.bind fun x => B.cl (gm u x.1)) <| by
    have a m n K (θ : m ⟶ n) (x : GammaElement E m K) := B.bind_cl (fun x => B.cl (fc θ x)) x fun h => dif_pos (B.face_mem₂ θ h)
    have b n K L (u : K ⟶ L) (x : GammaElement E n K) := B.bind_cl (fun x => B.cl (gm u x)) x fun h => dif_pos (B.gm_mem u h)
    rintro n K (_ | x)
    · simp
    · simp [a, b, show B.cl x.1 = some x from dif_neg x.2]

def base : GammaElement B.quo n K := none
def pt : 𝟙_ GSp ⟶ B.quo := mkHom _ _ (fun _ => B.base) (fun _ _ => rfl) fun _ _ => rfl
def π : E ⟶ B.quo := mkHom _ _ B.cl (fun θ x => (B.bind_cl (fun x => B.cl (fc θ x)) x fun h => dif_pos (B.face_mem₂ θ h)).symm)
  fun u x => (B.bind_cl (fun x => B.cl (gm u x)) x fun h => dif_pos (B.gm_mem u h)).symm

@[simp] lemma ap_pt (x : GammaElement _ n K) : ap B.pt x = B.base := rfl
@[simp] lemma simplicialOp_base (θ : m ⟶ n) : fc θ (B.base (K := K)) = B.base := rfl
@[simp] lemma gm_base (u : K ⟶ L) : gm u (B.base (n := n)) = B.base := rfl
@[simp] lemma π_eq_base (x : GammaElement E n K) : ap B.π x = B.base ↔ B.mem x := by change B.cl x = none ↔ _; simp [cl]
@[simp] lemma base_eq_π (x : GammaElement E n K) : B.base = ap B.π x ↔ B.mem x := eq_comm.trans (B.π_eq_base x)
lemma π_eq_π (x y : GammaElement E n K) : ap B.π x = ap B.π y ↔ x = y ∨ B.mem x ∧ B.mem y := by
  change B.cl x = B.cl y ↔ _; unfold cl; grind
lemma cases : ∀ z : GammaElement B.quo n K, B.base = z ∨ ∃ x, ap B.π x = z
  | none => .inl rfl
  | some x => .inr ⟨x.1, dif_neg x.2⟩

def elim {T : Type} (t : T) (f : GammaElement E n K → T) (z : GammaElement B.quo n K) : T := Option.elim z t fun x => f x.1
@[simp] lemma elim_base {T : Type} (t : T) (f : GammaElement E n K → T) : B.elim t f B.base = t := rfl
lemma elim_π {T : Type} (t : T) (f : GammaElement E n K → T) (x) (h : B.mem x → f x = t) : B.elim t f (ap B.π x) = f x := by
  change (B.cl x).elim _ _ = _; unfold cl; split_ifs with e <;> simp_all

lemma isPushout : IsPushout B.ι (toUnit _) B.π B.pt :=
  isPushout_of B.inj _ _ (fun _ _ => B.cases) (by simp [← mem_iff]) (by simp only [π_eq_π, ap_pt, ne_eq, π_eq_base]; tauto)

variable {B} in
def map {B' : Part E'} (f : E ⟶ E') (h : ∀ n K (x : GammaElement E n K), B.mem x → B'.mem (ap f x)) : B.quo ⟶ B'.quo :=
  B.isPushout.desc (f ≫ B'.π) B'.pt (ap_ext fun n K x => (B'.π_eq_base _).2 (h n K _ (B.mem_ι x)))

section
variable {B} {B' : Part E'} (f : E ⟶ E') (h : ∀ n K (x : GammaElement E n K), B.mem x → B'.mem (ap f x))
@[reassoc (attr := simp)] lemma π_map : B.π ≫ map f h = f ≫ B'.π := IsPushout.inl_desc ..
@[reassoc (attr := simp)] lemma pt_map : B.pt ≫ map f h = B'.pt := IsPushout.inr_desc ..
@[simp] lemma map_π (x : GammaElement E n K) : ap (map f h) (ap B.π x) = ap B'.π (ap f x) := ap_congr (π_map f h) x
@[simp] lemma map_base : ap (map f h) (B.base : GammaElement _ n K) = B'.base := ap_congr (pt_map f h) star
end

def incl : (B.comap A.ι).quo ⟶ B.quo := map A.ι fun _ _ _ => (B.mem_comap _ _).1

lemma inj_incl : Inj (incl A B) := fun n K x y => by
  obtain rfl | ⟨x, rfl⟩ := cases _ x <;> obtain rfl | ⟨y, rfl⟩ := cases _ y <;> simp [incl, π_eq_π, (A.inj n K).eq_iff]

lemma le_sup (n K) (x : GammaElement E n K) : B.mem x → (A.sup B).mem (ap (𝟙 _) x) := .inr

lemma isPushout_incl : IsPushout (incl A B) (toUnit _) (map (B' := A.sup B) (𝟙 _) (le_sup A B)) (pt _) := by
  refine isPushout_of (inj_incl A B) _ _ (fun n K z => (cases _ z).imp_right fun ⟨x, h⟩ => ⟨ap B.π x, by simp [h]⟩) (fun n K x => ⟨?_, ?_⟩) fun n K x y => ?_
  · obtain rfl | ⟨x, rfl⟩ := cases _ x
    · exact fun _ => ⟨base _, by simp [incl]⟩
    · simp only [map_π, ap_pt, π_eq_base, mem_sup, ap_id, A.mem_iff]
      rintro (⟨y, rfl⟩ | h)
      exacts [⟨ap (π _) y, by simp [incl]⟩, ⟨base _, by simp [incl, h]⟩]
  · rintro ⟨y, rfl⟩
    obtain rfl | ⟨y, rfl⟩ := cases _ y <;> simp [incl, mem_ι]
  · obtain rfl | ⟨x, rfl⟩ := cases _ x <;> obtain rfl | ⟨y, rfl⟩ := cases _ y <;> simp [π_eq_π] <;> tauto
end Part

lemma acyclic_of_forall_nul_eq (R : Type) [CommRing R] (h : ∀ n K (x : GammaElement E n K), basePointUnder x = x) : Acyclic R E := fun i =>
  have : IsIso (Formal.baseIncl.app E) := Inj.isIso ((GSp.mono_iff _).1 inferInstance)
    fun n K (x : GammaElement E n K) => ⟨gm (E := E) (K.null .nil) x, (gm_gm (K.null .nil) (FinPt.null _ K) x).trans (h n K x)⟩
  (acyclic_cst R ((level .nil).obj E) i).of_iso ((H R i).mapIso (asIso (Formal.baseIncl.app E)).symm)

variable {p : ℕ} [Fact p.Prime] (S : StableTheory p) (j : ℤ)

lemma map_map (f : E ⟶ E') (g : E' ⟶ E'') (x) : (S.H j).map g ((S.H j).map f x) = (S.H j).map (f ≫ g) x := by simp

lemma unit_zero (x : (S.H j).obj (𝟙_ GSp)) : x = 0 := (S.acyclic j (X := 𝟙_ GSp) (acyclic_cst _ (𝟙_ SSet))).elim _ _

lemma exact {f : E' ⟶ E} (_ : Mono f) {q : E ⟶ Q} {o} (s : IsPushout f (toUnit _) q o) (x) (h : (S.H j).map q x = 0) : ∃ y, (S.H j).map f y = x :=
  (S.exact₂ s j x 0 (by simp [h])).imp fun _ => And.left

lemma htpy (f : Fin 2 → (E ⟶ Q)) (h : ∀ {n K}, (Fin (n.unop.len + 1) →o Fin 2) → GammaElement E n K → GammaElement Q n K)
    (h1 : ∀ m n K (θ : m ⟶ n) α (x : GammaElement E m K), h (OrderHom.comp α θ.unop.toOrderHom) (fc θ x) = fc θ (h α x))
    (h2 : ∀ n K L (u : K ⟶ L) α (x : GammaElement E n K), h α (gm u x) = gm u (h α x)) (e : ∀ b n K (x : GammaElement E n K), h (OrderHom.const _ b) x = ap (f b) x) :
    (S.H j).map (f 0) = (S.H j).map (f 1) := by
  let C := cst.obj (SSet.stdSimplex.obj (.mk 1)) ⊗ E
  let i (b : Fin 2) : E ⟶ C := mkHom _ _ (fun x => (SSet.stdSimplex.const 1 b _, x)) (fun _ _ => rfl) fun _ _ => rfl
  let k : C ⟶ Q := mkHom _ _ (fun x => h (SSet.stdSimplex.asOrderHom x.1) x.2) (fun θ x => h1 _ _ _ θ (SSet.stdSimplex.asOrderHom x.1) x.2) fun u x => h2 _ _ _ u _ x.2
  have := S.isIso j (isEqv_simplex _ 1 E)
  have e b : i b ≫ k = f b := ap_ext (e b)
  have : (S.H j).map (i 0) = (S.H j).map (i 1) := by rw [← cancel_mono ((S.H j).map (snd _ E)), ← Functor.map_comp, ← Functor.map_comp]; rfl
  simp only [← e, Functor.map_comp, this]

lemma null {B : Part E} {B' : Part E'} (f : E ⟶ E') (hf) (h : ∀ {n K}, (Fin (n.unop.len + 1) →o Fin 2) → GammaElement E n K → GammaElement E' n K)
    (hB : ∀ n K α (x : GammaElement E n K), B.mem x → B'.mem (h α x))
    (h1 : ∀ m n K (θ : m ⟶ n) α (x : GammaElement E m K), ap B'.π (h (OrderHom.comp α θ.unop.toOrderHom) (fc θ x)) = ap B'.π (fc θ (h α x)))
    (h2 : ∀ n K L (u : K ⟶ L) α (x : GammaElement E n K), h α (gm u x) = gm u (h α x)) (e0 : ∀ n K (x : GammaElement E n K), h (OrderHom.const _ 0) x = ap f x)
    (e1 : ∀ n K (x : GammaElement E n K), B'.mem (h (OrderHom.const _ 1) x)) (x) : (S.H j).map (Part.map (B := B) (B' := B') f hf) x = 0 := by
  have e n K α (x : GammaElement E n K) := B.elim_π B'.base (fun x => ap B'.π (h α x)) x (by simpa using hB n K α x)
  suffices (S.H j).map (Part.map f hf) = (S.H j).map (toUnit _ ≫ B'.pt) by rw [this, ← map_map, unit_zero S j ((S.H j).map _ x), map_zero]
  refine htpy S j ![Part.map f hf, toUnit _ ≫ B'.pt] (fun α => B.elim B'.base fun x => ap B'.π (h α x)) (fun m n K θ α x => ?_)
    (fun n K L u α x => ?_) fun b n K x => ?_ <;> obtain rfl | ⟨x, rfl⟩ := B.cases x
  · rfl
  · rw [← app_simplicialOp, e, e, h1, app_simplicialOp]
  · rfl
  · rw [← ap_gm, e, e, h2, ap_gm]
  · fin_cases b <;> simp
  · rw [e]; fin_cases b <;> simp [e0, e1]

end ArtinAllFields.GammaSpaceModel.Dual.LayeredBorel
