import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.Retractions
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.InductionDefs
open CategoryTheory Limits Opposite MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist
open Cell

variable {Γ Δ A : Type} [Group Γ] [Group Δ] [CommGroup A]

structure Cosets (u : Δ →* Γ) where
  Q : Type
  [inst : MulAction Γ Q]
  o : Q
  t : Q → Γ
  δ : Γ → Q → Δ
  inj : Function.Injective u
  t_o : t o = 1
  t_smul (q) : t q • o = q
  smul_o (d) : u d • o = o
  u_δ (g q) : u (δ g q) = (t (g • q))⁻¹ * g * t q
attribute [instance] Cosets.inst
attribute [simp] Cosets.t_o Cosets.smul_o Cosets.u_δ

theorem nonempty_cosets {u : Δ →* Γ} (hu : Function.Injective u) : Nonempty (Cosets u) := by
  have ex (q : Γ ⧸ u.range) : ∃ t : Γ, (t : Γ ⧸ u.range) = q ∧ (q = (1 : Γ) → t = 1) :=
    (Classical.em (q = (1 : Γ))).elim (fun e => ⟨1, e.symm, fun _ => rfl⟩) fun e => ⟨q.out, q.out_eq, fun h => (e h).elim⟩
  choose t ht h1 using ex
  have ex (g : Γ) (q) : ∃ d, u d = (t (g • q))⁻¹ * g * t q := by
    rw [mul_assoc]
    exact QuotientGroup.eq.1 ((ht (g • q)).trans (congrArg (g • ·) (ht q).symm))
  choose δ hδ using ex
  exact ⟨Γ ⧸ u.range, (1 : Γ), t, δ, hu, h1 _ rfl, by simpa using ht, by simp [QuotientGroup.eq], hδ⟩

abbrev BB (Γ A : Type) := SingleObj Γ × SingleObj A
abbrev BB.o : BB Γ A := (.star _, .star _)
abbrev BB.map (A : Type) [CommGroup A] (u : Δ →* Γ) : BB Δ A ⥤ BB Γ A := u.toFunctor.prod (𝟭 _)

def mp (X : BB Γ A ⥤ GSp) (g : Γ) (a : A) : X.obj .o ⟶ X.obj .o := X.map (X := .o) (Y := .o) (g, a)
@[simp] theorem mp_one (X : BB Γ A ⥤ GSp) : mp X 1 1 = 𝟙 _ := X.map_id _
@[reassoc (attr := simp)] theorem mp_mp (X : BB Γ A ⥤ GSp) (g h a b) : mp X g a ≫ mp X h b = mp X (h * g) (b * a) := (X.map_comp _ _).symm

def mkHom {X Y : BB Γ A ⥤ GSp} (f : X.obj .o ⟶ Y.obj .o) (h : ∀ g a, mp X g a ≫ f = f ≫ mp Y g a) : X ⟶ Y := ⟨fun _ => f, fun _ _ g => h g.1 g.2⟩

def copies (Q : Type) (X : GSp) : GSp := cst.obj ((Functor.const _).obj Q) ⊗ X

namespace copies
variable {Q : Type} {X Y : GSp}
def ι (q : Q) : X ⟶ copies Q X := ⟨fun _ => ⟨fun _ => ↾fun x => (q, x), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
def desc (f : Q → (X ⟶ Y)) : copies Q X ⟶ Y where
  app n := ⟨fun K => ↾fun x => ((f x.1).app n).app K x.2, fun _ _ g => ConcreteCategory.hom_ext _ _ fun x => NatTrans.naturality_apply ((f x.1).app n) g x.2⟩
  naturality _ _ θ := GammaSet₂.hom_ext fun K x => congrArg (·.app K x.2) ((f x.1).naturality θ)
def map (f : X ⟶ Y) : copies Q X ⟶ copies Q Y := _ ◁ f
@[reassoc (attr := simp)] theorem ι_desc (f : Q → (X ⟶ Y)) (q) : ι q ≫ desc f = f q := rfl
@[reassoc (attr := simp)] theorem ι_map (f : X ⟶ Y) (q : Q) : ι q ≫ map f = f ≫ ι q := rfl
theorem ext {f g : copies Q X ⟶ Y} (h : ∀ q, ι q ≫ f = ι q ≫ g) : f = g :=
  GSp.hom_ext fun n K x => congrArg (fun v : X ⟶ Y => (v.app n).app K x.2) (h x.1)
end copies

namespace Cosets
variable {u : Δ →* Γ} (S : Cosets u)

@[simp] theorem δ_one (q) : S.δ 1 q = 1 := S.inj (by simp)
theorem δ_mul (g h q) : S.δ (g * h) q = S.δ g (h • q) * S.δ h q := S.inj (by simp [mul_smul, mul_assoc])
@[simp] theorem δ_o (d) : S.δ (u d) S.o = d := S.inj (by simp)

theorem eq_o {c g : Δ} (hfix : ∀ x : Γ, x⁻¹ * u c * x ∈ u.range → x ∈ u.range) (hg : c ∈ Subgroup.zpowers g) {q} (h : u g • q = q) : q = S.o := by
  have h : u c • q = q := (Subgroup.zpowers_le (H := (MulAction.stabilizer Γ q).comap u)).2 h hg
  obtain ⟨d, e⟩ := hfix (S.t q) ⟨S.δ (u c) q, by simp [h]⟩
  rw [← S.t_smul q, ← e, S.smul_o]

def move (X : BB Δ A ⥤ GSp) (g : Γ) (a : A) : copies S.Q (X.obj .o) ⟶ copies S.Q (X.obj .o) :=
  copies.desc fun q => mp X (S.δ g q) a ≫ copies.ι (g • q)

theorem move_one (X : BB Δ A ⥤ GSp) : S.move X 1 1 = 𝟙 _ := copies.ext (by simp [move])
theorem move_mul (X : BB Δ A ⥤ GSp) (g h a b) : S.move X (h * g) (b * a) = S.move X g a ≫ S.move X h b :=
  copies.ext (by simp [move, δ_mul, mul_smul])

def ind (X : BB Δ A ⥤ GSp) : BB Γ A ⥤ GSp where
  obj _ := copies S.Q (X.obj .o)
  map g := S.move X g.1 g.2
  map_id _ := S.move_one X
  map_comp g h := S.move_mul X g.1 h.1 g.2 h.2

def unit (X : BB Δ A ⥤ GSp) : X ⟶ BB.map A u ⋙ S.ind X :=
  mkHom (copies.ι S.o) fun d a => show mp X d a ≫ copies.ι S.o = copies.ι S.o ≫ S.move X (u d) a by simp [move]

theorem exists_lift {W : BB Δ A ⥤ GSp} {X : BB Γ A ⥤ GSp} (f : W ⟶ BB.map A u ⋙ X) :
    ∃ g : S.ind W ⟶ X, S.unit W ≫ Functor.whiskerLeft _ g = f := by
  let v : W.obj .o ⟶ X.obj .o := f.app .o
  have n (d a) : mp W d a ≫ v = v ≫ mp X (u d) a := f.naturality (X := .o) (Y := .o) (d, a)
  let w := copies.desc fun q => v ≫ mp X (S.t q) 1
  have h (g a) : S.move W g a ≫ w = w ≫ mp X g a := copies.ext (by simp [move, w, reassoc_of% n, mul_assoc])
  exact ⟨mkHom w h, NatTrans.ext (funext fun _ => show copies.ι S.o ≫ w = v by simp [w])⟩

include S in
theorem exists_extend {p : ℕ} {X : BB Γ A ⥤ GSp} {Z : BB Δ A ⥤ GSp} (s : BB.map A u ⋙ X ⟶ Z) (_ : Mono s) (hs : stableHomologyEquivalences p _ s) :
    ∃ (Z' : BB Γ A ⥤ GSp) (t : X ⟶ Z') (e : Z ⟶ BB.map A u ⋙ Z'), stableHomologyEquivalences p _ t ∧ s ≫ e = Functor.whiskerLeft _ t := by
  have ex {W} (s : W ⟶ Z) [Mono s] (hs : stableHomologyEquivalences p _ s) :
      ∃ i : S.ind W ⟶ S.ind Z, Mono i ∧ stableHomologyEquivalences p _ i ∧ s ≫ S.unit Z = S.unit W ≫ Functor.whiskerLeft _ i := by
    have n (d a) : mp W d a ≫ s.app .o = s.app .o ≫ mp Z d a := s.naturality _
    have h (g a) : S.move W g a ≫ copies.map (s.app .o) = copies.map (s.app .o) ≫ S.move Z g a := copies.ext (by simp [move, reassoc_of% n])
    have m : Mono (copies.map (Q := S.Q) (s.app .o)) := (GSp.mono_iff _).2 fun n K =>
      Function.injective_id.prodMap ((GSp.mono_iff (s.app .o)).1 inferInstance n K)
    exact ⟨mkHom _ h, (NatTrans.mono_iff_mono_app _).2 fun _ => m, fun _ => (hs .o).cst_tensor _ _, rfl⟩
  obtain ⟨i, _, hi, w⟩ := ex s hs
  obtain ⟨g, hg⟩ := S.exists_lift (𝟙 (BB.map A u ⋙ X))
  refine ⟨_, pushout.inr i g, S.unit Z ≫ Functor.whiskerLeft _ (pushout.inl i g),
    fun a => (isEqv_pushout _ ((IsPushout.of_hasPushout i g).map ((evaluation _ _).obj a))).1.1 (hi a), ?_⟩
  rw [reassoc_of% w, ← Functor.whiskerLeft_comp, pushout.condition, Functor.whiskerLeft_comp, reassoc_of% hg]

variable (Y : SimplicialGSet (Δ × A)) {Λ : Type} [Group Λ]

def sx (v : Λ →* Γ) : SimplicialGSet (Λ × A) where
  S n := S.Q × Y.S n
  inst _ :=
    { smul g x := (v g.1 • x.1, (S.δ (v g.1) x.1, g.2) • x.2)
      one_smul x := show (v 1 • x.1, (S.δ (v 1) x.1, (1 : A)) • x.2) = x by simp [Prod.mk_one_one]
      mul_smul g h x := show (v (g.1 * h.1) • x.1, (S.δ (v (g.1 * h.1)) x.1, g.2 * h.2) • x.2) =
        (v g.1 • v h.1 • x.1, (S.δ (v g.1) (v h.1 • x.1), g.2) • (S.δ (v h.1) x.1, h.2) • x.2) by simp [smul_smul, δ_mul] }
  face θ x := (x.1, Y.face θ x.2)
  face_smul θ _ x := Prod.ext rfl (Y.face_smul θ _ x.2)

def incl : Y ⟶ S.sx Y u where
  f x := (S.o, x)
  smul g x := show (S.o, g • x) = (u g.1 • S.o, (S.δ (u g.1) S.o, g.2) • x) by simp

theorem dim_induced_simplicialSet (v : Λ →* Γ) {d : ℕ} (h : Dim Y d) : Dim (S.sx Y v) d := fun n x =>
  have ⟨m, θ, y, hm, e⟩ := h n x.2
  ⟨m, θ, (x.1, y), hm, Prod.ext rfl e⟩

theorem exists_free {X : BB Γ A ⥤ GSp} (f : toK.obj Y ⋙ free ⟶ BB.map A u ⋙ X) : ∃ g : toK.obj (S.sx Y (.id Γ)) ⋙ free ⟶ X,
    Functor.whiskerRight (toK.map (S.incl Y)) free ≫ Functor.whiskerLeft (BB.map A u) g = f := by
  obtain ⟨g, rfl⟩ := S.exists_lift f
  let a : free.obj (S.sx Y (.id Γ)).sset ⟶ copies S.Q (free.obj Y.sset) :=
    ⟨fun _ => ⟨fun _ => ↾fun x => (x.1.1, x.1.2, x.2), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  exact ⟨mkHom (Y := S.ind (toK.obj Y ⋙ free)) a (fun _ _ => rfl) ≫ g, rfl⟩

end Cosets

variable {κ Λ : Type} [Field κ] [CommGroup Λ]

theorem fixDiag_iso {X Y : Tr.Space κˣ} (α : Δ →* Aut X) (β : Δ →* Aut Y) (f : X ⟶ Y) (w : ∀ d, (α d).hom ≫ f = f ≫ (β d).hom)
    (hi : ∀ n, Function.Injective (f.hom.app n)) (g : Δ) (hs : ∀ n y, (β g).hom.hom.app n y = y → ∃ x, f.hom.app n x = y) (ρ : Λ →* Δ)
    (c : ∀ t, Commute g (ρ t)) : Nonempty (fixDiag (β g) (β.comp ρ) ≅ fixDiag (α g) (α.comp ρ)) := by
  have c₁ (t) : Commute (α g) (α.comp ρ t) := (c t).map α
  have c₂ (t) : Commute (β g) (β.comp ρ t) := (c t).map β
  rw [fixDiag, fixDiag, dif_pos c₁, dif_pos c₂]
  let v := Tr.fixLift (β g) (Tr.fixι (α g) ≫ f) (by rw [Category.assoc, ← w, ← Category.assoc, Tr.fixι_comp])
  have i (n) : IsIso (v.hom.app n) := (isIso_iff_bijective _).2 ⟨fun x y e => Subtype.ext (hi n (congrArg Subtype.val e)), fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hs n y hy
    exact ⟨⟨x, hi n ((congrArg (fun v : X ⟶ Y => v.hom.app n x) (w g)).trans hy)⟩, rfl⟩⟩
  have : IsIso v.hom := NatIso.isIso_of_isIso_app _
  let e := asIso v
  exact ⟨Iso.symm <| NatIso.ofComponents (fun _ => e) fun t => Action.Hom.ext <| NatTrans.ext <| funext fun n =>
    ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (congrArg (fun v : X ⟶ Y => v.hom.app n x.1) (w (ρ t)))⟩

theorem Cosets.fixDiag_iso {u : Δ →* Γ} (S : Cosets u) (Y : SimplicialGSet (Δ × κˣ)) (g : Δ) (hg : ∀ q, u g • q = q → q = S.o) (ρ : Λ →* Δ)
    (c : ∀ t, Commute g (ρ t)) : Nonempty (fixDiag (act (toK.obj (S.sx Y (.id Γ))) (u g)) ((act (toK.obj (S.sx Y (.id Γ)))).comp (u.comp ρ)) ≅
      fixDiag (act (toK.obj Y) g) ((act (toK.obj Y)).comp ρ)) :=
  Twist.fixDiag_iso (act (toK.obj Y)) ((act (toK.obj (S.sx Y (.id Γ)))).comp u)
    ⟨(toK.map (S.incl Y)).app BB.o, fun a => NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun (x : Y.S n.unop) =>
      show (S.o, ((1 : Δ), a) • x) = ((1 : Γ) • S.o, (S.δ 1 S.o, a) • x) by simp⟩
    (fun d => Action.Hom.ext ((toK.map (S.incl Y)).naturality (X := BB.o) (Y := BB.o) (d, (1 : κˣ))))
    (fun _ _ _ e => congrArg Prod.snd e) g (fun _ y e => ⟨y.2, Prod.ext (hg y.1 (congrArg Prod.fst e)).symm rfl⟩) ρ c

end ArtinAllFields.GammaSpaceModel.Twist
