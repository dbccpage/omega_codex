import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.MooreSpace
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.FiniteDimension
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.CyclicTowerDefs
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false

variable {p n r : ℕ} [Fact p.Prime] {κ : Type} [Field κ] {Λ : Type} [CommGroup Λ] {σ : MulAut Λ} (T : Tower p κ n σ)
  {T' T'' : Tower p κ n σ} (m : Fin (r + 2) → κˣ × Λ) {d d' : SimplexCategoryᵒᵖ}

namespace SimplicialKoszul

def push (μ : ZMod (p ^ n) → κˣ × Λ) (x : T.X.V.obj d) : T.X.V.obj d := (∏ γ, (μ γ).1) • T.ρ (∏ γ, (σ ^ γ.val) (μ γ).2) • x

theorem push_one (x : T.X.V.obj d) : push T 1 x = x := by simp [push]

theorem push_mul (μ ν) (x : T.X.V.obj d) : push T (μ * ν) x = push T μ (push T ν x) := by
  simp only [push, Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul, Finset.prod_mul_distrib, mul_smul]
  rw [smul_comm (T.ρ _) (_ : κˣ)]

@[reducible] def pre (r : ℕ) : Space κˣ :=
  spaceMk (fun d => (ZMod (p ^ n) → (d.unop ⟶ .mk (r + 2))) × T.X.V.obj d) (fun φ z => (fun γ => φ.unop ≫ z.1 γ, T.X.V.map φ z.2))
    (fun c z => (z.1, c • z.2)) (by simp) (by simp) (by simp) (by simp [mul_smul]) fun φ c z => Prod.ext rfl (face_smul φ c z.2).symm

def rel (d) (z w : (pre T r).V.obj d) : Prop := ∃ μ : ZMod (p ^ n) → κˣ × Λ, (∀ γ, Glue m (z.1 γ) (μ γ) (w.1 γ)) ∧ w.2 = push T μ z.2

def space : Space κˣ :=
  quot (pre T r) (rel T m)
    (fun φ z w ⟨μ, h, e⟩ => ⟨μ, fun γ => (h γ).face φ.unop,
      show T.X.V.map φ w.2 = push T μ (T.X.V.map φ z.2) by rw [e, push, face_smul, face_aut]; rfl⟩)
    fun d c z w ⟨μ, h, e⟩ => ⟨μ, h, show c • w.2 = push T μ (c • z.2) by rw [e, push, push, smul_comm (T.ρ _) c, smul_comm c (_ : κˣ)]⟩

def mk (a : ZMod (p ^ n) → (d.unop ⟶ .mk (r + 2))) (x : T.X.V.obj d) : (space T m).V.obj d := Quot.mk _ (a, x)

theorem mk_surjective (y : (space T m).V.obj d) : ∃ a x, mk T m a x = y := by obtain ⟨a, x⟩ := y; exact ⟨a, x, rfl⟩

theorem smul_mk (c : κˣ) (a) (x : T.X.V.obj d) : c • mk T m a x = mk T m a (c • x) := rfl

theorem mk_eq {a b} {x y : T.X.V.obj d} :
    mk T m a x = mk T m b y ↔ ∃ μ : ZMod (p ^ n) → κˣ × Λ, (∀ γ, Glue m (a γ) (μ γ) (b γ)) ∧ y = push T μ x :=
  Equivalence.quot_mk_eq_iff (r := rel T m d) ⟨fun z => ⟨1, fun γ => .refl _, (push_one ..).symm⟩,
    fun ⟨μ, h, e⟩ => ⟨μ⁻¹, fun γ => (h γ).symm, by rw [e, ← push_mul, inv_mul_cancel, push_one]⟩,
    fun ⟨μ, h, e⟩ ⟨ν, h', e'⟩ => ⟨ν * μ, fun γ => (h γ).trans (h' γ), by rw [e', e, push_mul]⟩⟩ (a, x) (b, y)

theorem finDim_space : FinDim (space T m) := by
  refine FinDim.quot (Seen.finDim ((Seen.all Finset.univ fun γ : ZMod (p ^ n) => Seen.of (Z := (pre T r).V)
    (Y := SSet.stdSimplex.obj (.mk (r + 2))) ⟨r + 2 + 1, inferInstance⟩ (fun d z => SSet.stdSimplex.objEquiv.symm (z.1 γ)) fun _ _ => rfl).and
    (Seen.of (Z := (pre T r).V) T.finDim (fun d z => z.2) fun _ _ => rfl)) fun d z w h => ?_) _ _ _
  exact Prod.ext (funext fun γ => SSet.stdSimplex.objEquiv.symm.injective (h.1 γ (Finset.mem_univ γ))) h.2

theorem space_ext {Y : Space κˣ} {f g : space T m ⟶ Y} (h : ∀ d a x, f.hom.app d (mk T m a x) = g.hom.app d (mk T m a x)) : f = g :=
  hom_ext' fun d y => by obtain ⟨a, x, rfl⟩ := mk_surjective T m y; exact h ..

variable {T} in
def map (c : ℕ) (f : T.X ⟶ T'.X) (hf : ∀ t, (T.ρ t).hom ≫ f = f ≫ (T'.ρ ((σ ^ c) t)).hom) : space T m ⟶ space T' m :=
  homMk (fun d => Quot.lift (fun z => mk T' m (fun γ => z.1 (γ - c)) (f.hom.app d z.2)) fun z w ⟨μ, h, e⟩ =>
      (mk_eq T' m).2 ⟨fun γ => μ (γ - c), fun γ => h _, by
        have h₁ : ∏ γ, (μ γ).1 = ∏ γ, (μ (γ - c)).1 := Fintype.prod_equiv (.addRight (c : ZMod (p ^ n))) _ _ (by simp)
        have h₂ : (σ ^ c) (∏ γ, (σ ^ γ.val) (μ γ).2) = ∏ γ : ZMod (p ^ n), (σ ^ γ.val) (μ (γ - c)).2 := by
          rw [map_prod]
          refine Fintype.prod_equiv (.addLeft (c : ZMod (p ^ n))) _ _ fun γ => ?_
          simp [ZMod.val_add, ← pow_eq_pow_mod _ T.σ_pow, pow_add]
        rw [e, push, push, hom_smul, ← h₁, ← h₂]
        exact congrArg (fun u : T.X ⟶ T'.X => (∏ γ, (μ γ).1) • (u.hom.app d z.2 : T'.X.V.obj d)) (hf _)⟩)
    (by rintro d d' φ ⟨a, x⟩; exact congrArg (mk T' m _) (NatTrans.naturality_apply f.hom φ x))
    (by rintro d c ⟨a, x⟩; exact congrArg (mk T' m _) (hom_smul f c x))

theorem map_mk (c : ℕ) (f : T.X ⟶ T'.X) (hf a) (x : T.X.V.obj d) :
    (map m c f hf).hom.app d (mk T m a x) = mk T' m (fun γ => a (γ - c)) (f.hom.app d x) := rfl

theorem map_id {c : ℕ} {f : T.X ⟶ T.X} {hf} (hc : (c : ZMod (p ^ n)) = 0) (h : f = 𝟙 _) : map m c f hf = 𝟙 _ :=
  space_ext T m fun d a x => by subst h; simp only [map_mk, hc, sub_zero]; rfl

theorem map_comp {c c' : ℕ} {f : T.X ⟶ T'.X} {f' : T'.X ⟶ T''.X} (hf hf') : map m c f hf ≫ map m c' f' hf' =
    map m (c' + c) (f ≫ f') fun t => by rw [reassoc_of% hf, hf', pow_add, Category.assoc]; rfl :=
  space_ext T m fun d a x => by simp only [map_mk, Nat.cast_add, ← sub_sub]; rfl

theorem map_congr {c c' : ℕ} {f f' : T.X ⟶ T'.X} {hf hf'} (hc : c = c') (h : f = f') : map m c f hf = map m c' f' hf' := by subst hc h; rfl

def rot (c : ℕ) : End (space T m) := map m c (T.g ^ c).hom fun t => congrArg Iso.hom (T.conj_pow c t)

theorem rot_pow (c : ℕ) : rot T m 1 ^ c = rot T m c := by
  induction c with
  | zero => exact (map_id T m Nat.cast_zero rfl).symm
  | succ c h => rw [pow_succ, h]; exact (map_comp ..).trans (map_congr T m rfl (congrArg Iso.hom (pow_add T.g c 1).symm))

theorem rot_order : rot T m 1 ^ p ^ n = 1 := (rot_pow ..).trans (map_id T m (ZMod.natCast_self _) (congrArg Iso.hom T.g_pow))

def shift : Λ →* End (space T m) where
  toFun s := map m 0 (T.ρ s).hom fun t => congrArg Iso.hom ((Commute.all s t).map T.ρ).eq
  map_one' := map_id T m Nat.cast_zero (congrArg Iso.hom (map_one T.ρ))
  map_mul' s t := by rw [End.mul_def, map_comp]; exact map_congr T m rfl (congrArg Iso.hom (map_mul T.ρ s t))

end SimplicialKoszul

def Tower.cut : Tower p κ n σ where
  X := SimplicialKoszul.space T m
  finDim := SimplicialKoszul.finDim_space T m
  g := Aut.unitsEndEquivAut _ (Units.ofPowEqOne _ _ (SimplicialKoszul.rot_order T m) (NeZero.ne _))
  ρ := (Aut.unitsEndEquivAut _).toMonoidHom.comp (SimplicialKoszul.shift T m).toHomUnits
  g_pow := by rw [← map_pow, Units.pow_ofPowEqOne, map_one]
  σ_pow := T.σ_pow
  conj t := Iso.ext (show SimplicialKoszul.shift T m t ≫ SimplicialKoszul.rot T m 1 = SimplicialKoszul.rot T m 1 ≫ SimplicialKoszul.shift T m (σ t) by
    simp only [SimplicialKoszul.shift, SimplicialKoszul.rot, MonoidHom.coe_mk, OneHom.coe_mk, SimplicialKoszul.map_comp]
    exact SimplicialKoszul.map_congr T m rfl (congrArg Iso.hom (T.conj_pow 1 t)))

theorem Tower.cut_g_pow (c : ℕ) : ((T.cut m).g ^ c).hom = SimplicialKoszul.rot T m c := (map_pow (Aut.toEnd _) (T.cut m).g c).trans (SimplicialKoszul.rot_pow T m c)

variable {T} (f : T.X ⟶ T'.X) (hf : ∀ t, (T.ρ t).hom ≫ f = f ≫ (T'.ρ t).hom)

def Tower.cutMap : (T.cut m).X ⟶ (T'.cut m).X := SimplicialKoszul.map m 0 f hf

theorem Tower.cutMap_ρ (t : Λ) : ((T.cut m).ρ t).hom ≫ cutMap m f hf = cutMap m f hf ≫ ((T'.cut m).ρ t).hom := by
  show SimplicialKoszul.shift T m t ≫ SimplicialKoszul.map m 0 f hf = SimplicialKoszul.map m 0 f hf ≫ SimplicialKoszul.shift T' m t
  simp only [SimplicialKoszul.shift, MonoidHom.coe_mk, OneHom.coe_mk, SimplicialKoszul.map_comp]
  exact SimplicialKoszul.map_congr T m rfl (hf t)

theorem Tower.cutMap_g (hg : T.g.hom ≫ f = f ≫ T'.g.hom) : (T.cut m).g.hom ≫ cutMap m f hf = cutMap m f hf ≫ (T'.cut m).g.hom := by
  show SimplicialKoszul.rot T m 1 ≫ SimplicialKoszul.map m 0 f hf = SimplicialKoszul.map m 0 f hf ≫ SimplicialKoszul.rot T' m 1
  simp only [SimplicialKoszul.rot, SimplicialKoszul.map_comp]
  exact SimplicialKoszul.map_congr T m rfl (by rwa [pow_one, pow_one])

end ArtinAllFields.Tr
