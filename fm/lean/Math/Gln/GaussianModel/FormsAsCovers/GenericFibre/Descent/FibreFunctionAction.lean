import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits Set RamanujanBound FormsAsCovers.Shear.Good

variable {C M : Type*} [Category C] [Category M] [Abelian M] {ι : Type*} {X : M} {V : ℕ → M}

def sumLift (f : ∀ l, X ⟶ V l) : ∀ n, X ⟶ sumTo V n
  | 0 => 0
  | n + 1 => biprod.lift (sumLift f n) (f n)

theorem comp_sumLift {Y : M} {f : ∀ l, X ⟶ V l} {i : Y ⟶ X} : ∀ {n}, (∀ l < n, i ≫ f l = 0) → i ≫ sumLift f n = 0
  | 0, _ => comp_zero
  | n + 1, h => show i ≫ biprod.lift (sumLift f n) (f n) = 0 by
    apply biprod.hom_ext <;> simp [comp_sumLift (n := n) fun l _ => h l (by omega), h n]

section
variable [Abelian C] (K : C ⥤ M) [K.Additive] [PreservesBinaryBiproducts K]

def sumIso (V : ℕ → C) : ∀ n, K.obj (sumTo V n) ≅ sumTo (K.obj <| V ·) n
  | 0 => K.mapZeroObject
  | n + 1 => K.mapBiprod .. ≪≫ biprod.mapIso (sumIso V n) (.refl _)

theorem map_sumLift {X : C} {V : ℕ → C} (f : ∀ l, X ⟶ V l) : ∀ n, K.map (sumLift f n) ≫ (sumIso K V n).hom = sumLift (fun l => K.map (f l)) n
  | 0 => (isZero_zero M).eq_of_tgt ..
  | n + 1 => show K.map (biprod.lift (sumLift f n) (f n)) ≫ (K.mapBiprod ..).hom ≫ biprod.map (sumIso K V n).hom (𝟙 _) = biprod.lift _ _ by
    rw [← Category.assoc, biprod.map_lift_mapBiprod]; apply biprod.hom_ext <;> simp [map_sumLift f n]

variable [SemiLength M]

theorem exists_sumLift {X V : ℕ → C} (w : ∀ l, X l ⟶ V l) (n : ℕ) :
    ∃ (B : C) (p : ∀ l, B ⟶ X l), len (K.obj (sumTo V n)) ≤ RamanujanBound.rank (K.map (sumLift (fun l => p l ≫ w l) n)) +
      ∑ l ∈ .range n, (len (K.obj (V l)) - RamanujanBound.rank (K.map (w l))) := by
  have := Abelian.hasFiniteBiproducts (C := C)
  let p (l) : (⨁ fun l : Fin n => X l) ⟶ X l := if h : l < n then biproduct.π (fun l : Fin n => X l) ⟨l, h⟩ else 0
  suffices ∀ m ≤ n, len (K.obj (sumTo V m)) ≤ RamanujanBound.rank (K.map (sumLift (fun l => p l ≫ w l) m)) +
    ∑ l ∈ .range m, (len (K.obj (V l)) - RamanujanBound.rank (K.map (w l))) from ⟨_, p, this n le_rfl⟩
  intro m le
  induction m with
  | zero => exact (len_of_isZero (K.map_isZero (isZero_zero C))).trans_le (by simp)
  | succ m ih =>
    let i := biproduct.ι (fun l : Fin n => X l) ⟨m, le⟩
    let u := biprod.lift (sumLift (fun l => p l ≫ w l) m) (p m ≫ w m)
    have z : i ≫ sumLift (fun l => p l ≫ w l) m = 0 := comp_sumLift fun l h => by simp [i, p, h.trans le, biproduct.ι_π_ne_assoc, h.ne']
    have a := rank_frobenius (K.map i) (K.map u) (K.map biprod.fst)
    have b := rank_comp_le_left (K.map (i ≫ u)) (K.map biprod.snd)
    rw [← K.map_comp, show (i ≫ u) ≫ biprod.snd = w m by simp [i, u, p, show m < n from le]] at b
    rw [← K.map_comp, ← K.map_comp, ← K.map_comp, biprod.lift_fst, z, K.map_zero, RamanujanBound.rank_zero] at a
    show len (K.obj (_ ⊞ _)) ≤ RamanujanBound.rank (K.map u) + _
    rw [len_congr (K.mapBiprod ..), len_biprod, Finset.sum_range_succ]; linarith [ih (by omega)]

end

variable [SemiLength M]

def Chain.Lifts (K : C ⥤ M) {G : M} {b : ι → (G ⟶ G)} {ξ S θ} (V : C) (c : Chain b ξ S θ (K.obj V)) : Prop :=
  ∀ T : Finset ι, ↑T ⊆ S → ∃ (B : C) (u : B ⟶ V) (z : ∀ l, K.obj B ⟶ c.Y (l + 1)), len (K.obj V) ≤ RamanujanBound.rank (K.map u) + 2 * θ ∧
    K.map u ≫ c.iso.hom = sumLift (fun l => z l ≫ c.y l ≫ c.p l) c.n ∧ ∀ f ∈ T, ∃ (v : B ⟶ V) (g : ∀ l, K.obj B ⟶ c.Y l),
      (∀ l, g l ≫ c.j l = z l ≫ c.j (l + 1) ≫ b f) ∧ K.map v ≫ c.iso.hom = sumLift (fun l => g l ≫ c.p l) c.n

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {M' : Type*} [Category M'] [Abelian M'] (K : D ⥤ M) (Φ : M ⥤ M') (F : D)

def IsHeartFibre (ξ : End F) (S : Set (End F)) (θ : ℝ) (V : D) : Prop :=
  ∃ (G : M) (b : End F → (G ⟶ G)), IsPart (fun f : End F => K.map (biprod.map f f)) b ∧ ∃ c : Chain b ξ S θ (K.obj V), c.Lifts K V

def HasPiecesOn {σ : Stability D} {J : Type} {β : ℝ} {size : ℝ → ℕ} (W : Labels.Twists σ J β size) (t : D → ℝ) (r g t' : M' → ℝ)
    (fibre : ℝ → D → Prop) : Prop := ∀ α > 0, ∀ ε₀ > 0, ∃ ε ∈ Ioc (0 : ℝ) ε₀, ∃ θ > 0, ∀ l ∈ Icc (1 / 4 : ℝ) 4, ∀ V, ∀ m > 0,
  W.Regular V → len (K.obj V) ≤ m → (∀ A B, IsExt A V B → Shear.InHeart σ A → Shear.InHeart σ B → 0 ≤ W.tilt l A + ε * t A) →
    W.tilt l V + ε * t V ≤ θ * m → fibre (θ * m) V → Floor (fun X => g X - l * r X + ε * t' X) (α * ε * m) (Φ.obj (K.obj V))

end FormsAsCovers.GenericFibreTheory
