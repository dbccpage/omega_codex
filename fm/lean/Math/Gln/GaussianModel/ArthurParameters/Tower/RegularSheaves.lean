import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Defs
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.DirectSums
import Gln.GaussianModel.Ramanujan.Sheaf.Abelian

namespace ArthurParameters.Spectator.Sheaf

open RamanujanBound Variety CategoryTheory Limits Module

noncomputable section

variable {k : Type} [Field k] {r : ℕ} {𝔅 ℜ : (base k r).Alg} {K M N : Sheaf 𝔅} {i : ℤ}

@[ext] theorem Map.ext {f g : M.Map N i} (h : ∀ x, f.hom x = g.hom x) : f = g := by
  cases f; cases g; congr; exact LinearMap.ext h

theorem Map.mem' (f : M.Map N i) {a b : ℤ} {x} (h : x ∈ M.mod.deg a) (e : a + i = b := by omega) : f.hom x ∈ N.mod.deg b := e ▸ f.mem h

instance (N : Sheaf 𝔅) : IsScalarTower k 𝔅.B N.mod := .to₁₃₄ k (base k r).A _ _

instance instCategory : Category (Sheaf 𝔅) where
  Hom M N := M.Map N 0
  id _ := ⟨.id, fun h => by simpa⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun h => g.mem' (f.mem h)⟩

@[ext] theorem hom_ext {f g : M ⟶ N} (h : ∀ x, f.hom x = g.hom x) : f = g := Map.ext h

@[simp] theorem id_hom : (𝟙 M : M ⟶ M).hom = .id := rfl

@[simp] theorem comp_hom (f : K ⟶ M) (g : M ⟶ N) : (f ≫ g).hom = g.hom ∘ₗ f.hom := rfl

theorem hom_mem (f : M ⟶ N) {j : ℤ} {x} (h : x ∈ M.mod.deg j) : f.hom x ∈ N.mod.deg j := f.mem' h

theorem hom_injective : Function.Injective fun f : M ⟶ N => f.hom := fun _ _ e => hom_ext (LinearMap.congr_fun e)

instance : Zero (M ⟶ N) := ⟨0, fun _ => zero_mem _⟩
instance : Add (M ⟶ N) := ⟨fun f g => ⟨f.hom + g.hom, fun h => add_mem (f.mem h) (g.mem h)⟩⟩
instance : Neg (M ⟶ N) := ⟨fun f => ⟨-f.hom, fun h => neg_mem (f.mem h)⟩⟩
instance : Sub (M ⟶ N) := ⟨fun f g => ⟨f.hom - g.hom, fun h => sub_mem (f.mem h) (g.mem h)⟩⟩
instance : SMul ℕ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun h => nsmul_mem (f.mem h) n⟩⟩
instance : SMul ℤ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun h => zsmul_mem (f.mem h) n⟩⟩
instance : SMul k (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun h => Submodule.smul_mem _ n (f.mem h)⟩⟩

instance : AddCommGroup (M ⟶ N) :=
  hom_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instPreadditive : Preadditive (Sheaf 𝔅) where
  add_comp _ _ _ _ _ g := hom_ext fun _ => g.hom.map_add ..
  comp_add _ _ _ _ _ _ := rfl

instance instLinear : Linear k (Sheaf 𝔅) where
  homModule M N := Function.Injective.module k (⟨⟨fun f : M ⟶ N => f.hom, rfl⟩, fun _ _ => rfl⟩ : _ →+ _) hom_injective fun _ _ => rfl
  smul_comp _ _ _ c _ g := hom_ext fun _ => g.hom.map_smul_of_tower c _
  comp_smul _ _ _ _ _ _ := rfl

@[simp] theorem zero_hom : (0 : M ⟶ N).hom = 0 := rfl

@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem sub_hom (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := rfl

@[simp] theorem smul_hom (c : k) (f : M ⟶ N) : (c • f).hom = c • f.hom := rfl

@[simp] theorem sum_hom {ι : Type} (s : Finset ι) (f : ι → (M ⟶ N)) : (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum (AddMonoidHom.mk' (fun f : M ⟶ N => f.hom) add_hom) f s

abbrev under (f : M ⟶ N) : M.mod ⟶ N.mod := ⟨f.hom.restrictScalars _, hom_mem f⟩

variable (N) in
abbrev twist (n : ℕ) : Sheaf 𝔅 where
  mod := N.mod.twist (n : ℤ)
  action := N.action
  tower := N.tower
  smul_mem h m := Mod.mem_of_eq N.mod (N.smul_mem h m) (add_assoc ..).symm
  finite j := N.finite (j + n)
  good j := Mod.good_twist.2 (N.good (j + n))

abbrev Map.twist (f : M.Map N i) (a b : ℕ) (e : a + i = b := by omega) : M.twist a ⟶ N.twist b :=
  ⟨f.hom, fun {j _} h => f.mem' (a := j + a) (b := j + 0 + b) h⟩

variable {ι : Type} [Fintype ι] (F : ι → Sheaf 𝔅)

abbrev pi : Sheaf 𝔅 where
  mod := Mod.pi fun i => (F i).mod
  smul_mem h m i t := (F i).smul_mem h (m i t)
  finite j := Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 ((F i).finite j))
  good j := Mod.good_pi.2 fun i => (F i).good j

abbrev proj (i : ι) : pi F ⟶ F i := ⟨LinearMap.proj (φ := fun i => (F i).mod) i, fun h => by simpa using h i trivial⟩

variable {F} in
abbrev lift (f : ∀ i, M ⟶ F i) : M ⟶ pi F := ⟨LinearMap.pi fun i => (f i).hom, fun h i _ => (f i).mem h⟩

open Classical in
abbrev single (i : ι) : F i ⟶ pi F := ⟨LinearMap.single _ (fun i => (F i).mod) i, fun h j _ => by
  obtain rfl | n := eq_or_ne j i
  exacts [by simpa, by simp [n]]⟩

theorem total : ∑ i, proj F i ≫ single F i = 𝟙 _ := hom_ext fun x => by
  classical
  rw [sum_hom, LinearMap.sum_apply]; convert! Finset.univ_sum_single x

@[reassoc (attr := simp)] theorem single_proj (i) : single F i ≫ proj F i = 𝟙 _ := hom_ext fun x => by
  classical exact Pi.single_eq_same (M := fun i => (F i).mod) i x

theorem single_proj_of_ne {i j} (n : j ≠ i) : single F i ≫ proj F j = 0 := hom_ext fun x => by
  classical exact Pi.single_eq_of_ne (M := fun i => (F i).mod) n x

variable (N) in
def size (b : ℕ) : ℝ := ∑ j ∈ .range (b + 1), finrank k (N.mod.deg (j : ℤ))

def InjOn (S : Set ℕ) (f : M ⟶ N) : Prop := ∀ j ∈ S, ∀ x ∈ M.mod.deg (j : ℤ), f.hom x = 0 → x = 0

structure LeftExact (S : Set ℕ) (f : K ⟶ M) (g : M ⟶ N) : Prop where
  zero : f ≫ g = 0
  inj : InjOn S f
  exact : ∀ j ∈ S, ∀ y ∈ M.mod.deg (j : ℤ), g.hom y = 0 → ∃ x ∈ K.mod.deg (j : ℤ), f.hom x = y

structure Short (S : Set ℕ) (f : K ⟶ M) (g : M ⟶ N) : Prop extends LeftExact S f g where
  onto : ∀ j ∈ S, ∀ y ∈ N.mod.deg (j : ℤ), ∃ x ∈ M.mod.deg (j : ℤ), g.hom x = y

variable (N ℜ) in
structure Right where
  ρ : ℜ.B →+* Module.End 𝔅.B N.mod
  mem {i j : ℤ} {x m} : x ∈ ℜ.deg i → m ∈ N.mod.deg j → ρ x m ∈ N.mod.deg (i + j)
  nonneg : ∀ j < (0 : ℤ), ℜ.deg j = ⊥

variable (N) in
@[reducible] def twists : ℤ → Sheaf 𝔅
  | (n : ℕ) => N.twist n
  | .negSucc _ => pi fun _ : Empty => N

theorem isZero_twists {j : ℤ} (h : j < 0) : IsZero (N.twists j) := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero h
  exact (IsZero.iff_id_eq_zero _).2 (hom_ext fun _ => funext nofun)

namespace Right

variable (α : N.Right ℜ)

abbrev hom (a b : ℕ) {x} (h : x ∈ ℜ.deg (b - a : ℤ)) : N.twist a ⟶ N.twist b :=
  ⟨α.ρ x, fun {j _} m => Mod.mem_of_eq N.mod (α.mem h m) (show (b - a + (j + a) : ℤ) = j + 0 + b by omega)⟩

def act : ∀ (a b : ℤ) (x), x ∈ ℜ.deg (b - a : ℤ) → (N.twists a ⟶ N.twists b)
  | (a : ℕ), (b : ℕ), _, h => α.hom a b h
  | _, _, _, _ => 0

abbrev family : GrMod ℜ.deg (Sheaf 𝔅) := .mk' N.twists α.act
  (by
    rintro (a | a) (b | b) x y _ _
    · exact hom_ext (LinearMap.congr_fun (α.ρ.map_add x y))
    all_goals exact (add_zero 0).symm)
  (by
    rintro (a | a) _
    · exact hom_ext (LinearMap.congr_fun α.ρ.map_one)
    · exact (isZero_twists (Int.negSucc_lt_zero a)).eq_of_src ..)
  (by
    rintro (a | a) b c x y hx hy _
    swap; · exact (isZero_twists (Int.negSucc_lt_zero a)).eq_of_src ..
    obtain c | c := c
    swap; · exact (isZero_twists (Int.negSucc_lt_zero c)).eq_of_tgt ..
    obtain b | b := b
    · exact hom_ext (LinearMap.congr_fun (α.ρ.map_mul y x))
    obtain rfl : x = 0 := (α.nonneg _ (by simp; omega)).le hx
    exact hom_ext fun m => (LinearMap.congr_fun (show α.ρ (y * 0) = 0 by simp) m).trans rfl)

theorem family_act (a b : ℕ) {x} (h : x ∈ ℜ.deg (b - a : ℤ)) : α.family.act (a : ℤ) (b : ℤ) x = α.hom a b h := 
  GrMod.mk'_act (G := (base k r).G) h

end Right

abbrev _root_.ArthurParameters.Spectator.BimoduleSheaf.toRight (N : BimoduleSheaf 𝔅 ℜ) (h : ∀ j < (0 : ℤ), ℜ.deg j = ⊥) : N.Right ℜ := ⟨N.right, N.right_mem, h⟩

end

end ArthurParameters.Spectator.Sheaf
