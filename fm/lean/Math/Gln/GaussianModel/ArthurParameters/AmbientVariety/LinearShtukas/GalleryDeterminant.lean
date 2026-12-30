import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.WallLattices
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.RestrictionOfScalars
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.ShtukaFamilies

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ArthurParameters.Ground

open RamanujanBound Ambient Matrix Cartan Chevalley Word
open scoped MatrixGroups

variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] (w : List C.Node) (b : n) (s : C.Node) (f : 𝔊.Hom R S)

variable (𝔊 n R) in
abbrev Inc : Type 1 := Inclusion (Fin (𝔊.N n)) (𝔊.ι R)

abbrev turn (A : GL n (𝔊.Δ R)) : 𝔊.Inc n R := .unit (Units.map toW.toMonoidHom A)

theorem map_comp (x y : 𝔊.Inc n R) : (x.comp y).map f.toRingHom f.comm = (x.map f.toRingHom f.comm).comp (y.map f.toRingHom f.comm) := by
  simp only [Inclusion.map, Inclusion.comp, Matrix.map_mul, fromCols_map]; rfl

theorem map_turn (A : GL n (𝔊.Δ R)) : (turn A).map f.toRingHom f.comm = turn (A.map f.disc) := by
  simp only [Inclusion.map, turn, Inclusion.unit]; congr 1; exacts [map_toW f A.1, by simp]

def rise (a : n) : ℕ := (G.stride + 1 + (G.wall b s a - G.depth b a)).toNat
def fall (a : n) : ℕ := (G.stride + 1 + (G.depth b a - G.wall b s a)).toNat

theorem coe_rise (a) : rise G b s a = (G.stride + 1 : ℕ) + (G.wall b s a - G.depth b a) := by have := abs_le.1 (G.wall_bounds b s a); rw [rise]; omega
theorem coe_fall (a) : fall G b s a = (G.stride + 1 : ℕ) + (G.depth b a - G.wall b s a) := by have := abs_le.1 (G.wall_bounds b s a); rw [fall]; omega
theorem rise_add_fall (a) : rise G b s a + fall G b s a = 2 * (G.stride + 1) := by have := coe_rise G b s a; have := coe_fall G b s a; omega

abbrev galleryStepIncrement (m : SL(2, 𝔊.Δ R)) : 𝔊.Inc n R := (𝔊.power R (rise G b s)).comp ((turn (G.sl s.aff.root m)).comp (𝔊.power R (fall G b s)))

def walk (μ : Gal (𝔊.Δ R)) (j : ℕ) : ℕ → 𝔊.Inc n R
  | 0 => turn 1
  | l + 1 => if h : j ≤ l ∧ l < w.length then (galleryStepIncrement G b w[l] (μ l)⁻¹).comp (walk μ j l) else turn 1

variable (μ : Gal (𝔊.Δ R)) {j l : ℕ}

theorem walk_self : walk G w b μ j j = turn 1 := by cases j <;> simp [walk]

theorem walk_succ (p : j ≤ l) (q : l < w.length) : walk G w b μ j (l + 1) = (galleryStepIncrement G b w[l] (μ l)⁻¹).comp (walk G w b μ j l) := dite_eq_left ⟨p, q⟩

theorem map_walk {ν : Gal (𝔊.Δ S)} (h : ∀ i < w.length, i < l → (μ i).map f.disc = ν i) :
    (walk G w b μ j l).map f.toRingHom f.comm = walk G w b ν j l := by
  induction l with
  | zero => rw [walk, walk, map_turn, map_one]
  | succ l ih =>
    rw [walk, walk]; split_ifs with c
    · rw [map_comp, map_comp, map_comp, ih fun i p q => h i p (by omega), power_map, power_map, map_turn, map_sl, map_inv _ (μ l), h l c.2 (by omega)]
    · rw [map_turn, map_one]

theorem length_comp (x y : 𝔊.Inc n R) : (x.comp y).length = x.length + y.length := Fintype.card_sum

theorem length_walk (p : j ≤ l) (q : l ≤ w.length) : (walk G w b μ j l).length = 2 * (G.stride + 1) * (l - j) * Fintype.card n := by
  induction l, p using Nat.le_induction with
  | base => rw [walk_self]; simp [Inclusion.length]
  | succ l p ih =>
    rw [walk_succ G w b μ p q, length_comp, ih (by omega), Nat.succ_sub p]; simp [Inclusion.length, ← Finset.sum_add_distrib, rise_add_fall]; ring

variable [IsReduced R]

def Spells (x : 𝔊.Inc n R) (d d' : n → ℤ) (l : ℕ) (g : GL n (𝔊.L R)) : Prop :=
  ∃ B, x.b = toW B ∧ B.map (algebraMap _ _) = (𝔊.τ R).1 ^ l • (((𝔊.disc R).scale d)⁻¹ * g * (𝔊.disc R).scale d').1

variable {d d' d'' : n → ℤ} {e : n → ℕ} {g h : GL n (𝔊.L R)}

theorem Spells.comp {x y : 𝔊.Inc n R} : Spells x d d' j g → Spells y d' d'' l h → Spells (x.comp y) d d'' (j + l) (g * h) := fun ⟨A, a, p⟩ ⟨B, b, q⟩ =>
  ⟨A * B, by rw [map_mul, ← a, ← b], by rw [Matrix.map_mul, p, q, smul_mul_smul_comm, ← Units.val_mul, pow_add]; congr 2; group⟩

theorem spells_turn {A : GL n (𝔊.Δ R)} (e : A.map (algebraMap _ _) = ((𝔊.disc R).scale d)⁻¹ * g * (𝔊.disc R).scale d') : Spells (turn A) d d' 0 g :=
  ⟨A, rfl, by rw [← e, pow_zero, one_smul]; rfl⟩

theorem spells_power (h : ∀ a, e a = l + (d' a - d a)) : Spells (𝔊.power R e) d d' l 1 := ⟨_, rfl, Matrix.ext fun a b => by
  rw [Matrix.smul_apply, Disc.scale_apply]; obtain rfl | n := eq_or_ne a b
  · simpa [diag, _root_.zpow_add] using congr((𝔊.τ R ^ $(h a)).1)
  · simp [diag, n]⟩

theorem spells_walk (p : j ≤ l) (q : l ≤ w.length) :
    Spells (walk G w b μ j l) (G.depth b) (G.depth b) (2 * (G.stride + 1) * (l - j)) ((G.chain (𝔊.disc R) w μ l)⁻¹ * G.chain (𝔊.disc R) w μ j) := by
  induction l, p using Nat.le_induction with
  | base => rw [walk_self, Nat.sub_self]; exact spells_turn (by simp)
  | succ l p ih =>
    rw [walk_succ G w b μ p q, G.chain_succ _ _ _ q, Nat.succ_sub p]
    convert ((spells_power (coe_rise G b w[l])).comp ((spells_turn (G.scale_wall_conj_affineRootSL2 (𝔊.disc R) b w[l] (μ l)⁻¹).symm).comp
      (spells_power (coe_fall G b w[l])))).comp (ih (by omega)) using 1
    exacts [by rw [Nat.succ_eq_add_one]; ring, by simp [mul_assoc]]

variable {G} {z : ι → Rˣ}

theorem det_top_act (k : G.Keeps (𝔊.disc R) d) (p : G.HasTorus (𝔊.disc R) Δ.res g z) (h : ∀ a, e a = l + d' a) (le : ∀ a, e a ≤ 𝔊.r) :
    (top ((𝔊.disc R).act d g).1 e).det = char (∑ a, d' a • G.wt a) z := by
  rw [det_top le (fun a => toLex (d a, G.wt a ⬝ᵥ C.reg)) fun a b l n => by simp [k.triangular p Δ.res_t l, n], ← prod_char z d' l]
  simp [k.triangular p Δ.res_t le_rfl, ← h]

theorem square_act (k : G.Keeps (𝔊.disc R) d) (k' : G.Keeps (𝔊.disc R) d') (p : G.HasTorus (𝔊.disc R) Δ.res g z) (h : ∀ a, e a = l + (d' a - d a))
    (le : ∀ a, e a ≤ 𝔊.r) :
    (𝔊.power R e).Square (toW ((𝔊.disc R).act d g).1) (𝔊.power R e) (toW ((𝔊.disc R).act d' g).1) (char (∑ a, (d' a - d a) • G.wt a) z).1 := by
  refine det_top_act k p h le ▸ square_power le (Matrix.ext fun a b => (𝔊.disc R).injective ?_)
  have {d} (k : G.Keeps (𝔊.disc R) d) : algebraMap _ _ ((𝔊.disc R).act d g a b) = _ := congr($(k.map_act p.mem) a b).trans (Disc.scale_apply ..)
  have t := congr((𝔊.τ R ^ $(show d b - d a + e b = e a + (d' b - d' a) by rw [h, h]; ring)).1 * g a b)
  simpa [diag, this k, this k', _root_.zpow_add, mul_assoc, mul_comm (g a b)] using t

variable {w μ} {ν : Gal (𝔊.Δ R)} (room : 2 * (G.stride + 1) ≤ 𝔊.r)
include room

theorem pace_square_pow_wallDeg {m m'} {u : Rˣ} (p : G.HasTorus (𝔊.disc R) Δ.res g (z * fun i => u ^ s.aff.root.co i)) (q : G.HasTorus (𝔊.disc R) Δ.res h z)
    (e : g * G.affineRootSL2 (𝔊.disc R) s.aff m = G.affineRootSL2 (𝔊.disc R) s.aff m' * h) :
    (galleryStepIncrement G b s m).Square (toW ((𝔊.disc R).act (G.depth b) g).1) (galleryStepIncrement G b s m') (toW ((𝔊.disc R).act (G.depth b) h).1) (u ^ G.wallDeg b s).1 := by
  have k := G.keeps_depth (𝔊.disc R) b
  have k' := G.keeps_wall (𝔊.disc R) b s
  have : (𝔊.disc R).act (G.wall b s) g * G.sl s.aff.root m = G.sl s.aff.root m' * (𝔊.disc R).act (G.wall b s) h := (𝔊.disc R).gl_injective <| by
    rw [map_mul, map_mul, k'.map_act p.mem, k'.map_act q.mem, ← G.scale_wall_conj_affineRootSL2 (𝔊.disc R) b, ← G.scale_wall_conj_affineRootSL2 (𝔊.disc R) b, eq_mul_inv_of_mul_eq e]; group
  refine (congrArg _ ?_).mp ((square_act k k' p (coe_rise G b s) fun a => by have := rise_add_fall G b s a; omega).comp
    ((Inclusion.Square.unit (a := Units.map toW.toMonoidHom (G.sl s.aff.root m)) (b := Units.map toW.toMonoidHom (G.sl s.aff.root m'))
      (by simpa using congr(toW ($this).1))).comp (square_act k' k q (coe_fall G b s) fun a => by have := rise_add_fall G b s a; omega)))
  simp only [← neg_sub (G.wall b s _), neg_smul, Finset.sum_neg_distrib, char_neg, map_mul, char_zpow, one_mul, ← Units.val_mul, mul_inv_cancel_comm]; rfl

theorem square_walk {κ : ℕ → GL n (𝔊.L R)} {z : ℕ → ι → Rˣ} {u : Fin w.length → Rˣ} (torus : ∀ l ≤ w.length, G.HasTorus (𝔊.disc R) Δ.res (κ l) (z l))
    (succ : ∀ l : Fin w.length, z (l + 1) = z l * fun i => u l ^ w[l].aff.root.co i)
    (eq : ∀ l, κ l = (G.chain (𝔊.disc R) w ν l)⁻¹ * κ 0 * G.chain (𝔊.disc R) w μ l) (p : j ≤ l) (q : l ≤ w.length) :
    (walk G w b μ j l).Square (toW ((𝔊.disc R).act (G.depth b) (κ l)).1) (walk G w b ν j l) (toW ((𝔊.disc R).act (G.depth b) (κ j)).1)
      (∏ i : Fin w.length with j ≤ i.1 ∧ i.1 < l, u i ^ G.wallDeg b w[i]).1 := by
  induction l, p using Nat.le_induction with
  | base => rw [walk_self, walk_self, Finset.filter_false_of_mem (by omega)]; exact .unit (by simp)
  | succ l p ih =>
    have : ({i | j ≤ i ∧ i < l + 1} : Finset (Fin w.length)) = insert ⟨l, q⟩ ({i | j ≤ i ∧ i < l} : Finset (Fin w.length)) := by ext; simp [Fin.ext_iff]; omega
    rw [walk_succ G w b μ p q, walk_succ G w b ν p q, this, Finset.prod_insert (by simp)]
    refine (pace_square_pow_wallDeg b w[l] room (u := u ⟨l, q⟩) ((congrArg _ (succ ⟨l, q⟩)).mp (torus _ q)) (torus l (by omega)) ?_).comp (ih (by omega))
    rw [eq (l + 1), eq l, G.chain_succ _ _ _ q, G.chain_succ _ _ _ q, map_inv, map_inv]; group

end ArthurParameters.Ground
