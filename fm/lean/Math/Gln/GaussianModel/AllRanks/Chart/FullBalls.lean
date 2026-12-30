import Gln.GaussianModel.AllRanks.Chart.Coordinates
import Gln.GaussianModel.AllRanks.Chain.Defs

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Set
open scoped SchwartzMap FourierTransform

variable {n j : ℕ} {N : Window} {R R' : ℝ}

namespace BallForms

variable (F : BallForms n j)

def Q : Matrix (Fin j) (Fin j) ℝ := form F.g F.q F.q'

theorem Q_posDef : F.Q.PosDef := form_posDef F.q_nonneg F.q'_nonneg fun t ht => by
  simpa [Tube.quad_add, quad_gram] using Tube.quad_pos F.posDef ht

def turn (γ : GL (Fin j) ℤ) : BallForms n j where
  g := F.g * ofInt γ.1
  q := (ofInt γ.1)ᵀ * F.q * ofInt γ.1
  q' := F.q'
  rank_le := F.rank_le
  q_nonneg := by simpa using F.q_nonneg.conjTranspose_mul_mul_same (ofInt γ.1)
  q'_nonneg := F.q'_nonneg
  posDef := by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using F.posDef.conjTranspose_mul_mul_same (B := ofInt γ.1)
      (mulVec_injective_iff_isUnit.2 (GeneralLinearGroup.map (Int.castRingHom ℝ) γ).isUnit)

theorem Q_turn (γ) : (F.turn γ).Q = (ofInt γ.1)ᵀ * F.Q * ofInt γ.1 := form_conj (g := F.g) (q := F.q) (q' := F.q') (ofInt γ.1)

def coords (F : BallForms n n) : Coord n := .mk F.g F.q F.q'

variable (F : BallForms n n)

@[simp] theorem coords_g : F.coords.g = F.g := rfl
@[simp] theorem coords_q : F.coords.q = F.q := rfl
@[simp] theorem coords_q' : F.coords.q' = F.q' := rfl
@[simp] theorem coords_Q : F.coords.Q = F.Q := rfl
@[simp] theorem coords_turn (γ) : (F.turn γ).coords = F.coords.act γ := rfl

theorem coords_flow (a) : (F.flow a).coords = F.coords.flow (Real.exp (2 * a)) :=
  Coord.ext rfl (by change Real.exp (-2 * a) • F.q = _; simp [Real.exp_neg]) rfl

end BallForms

namespace Tube.Coord

variable {x : Coord n}

structure Proper (x : Coord n) : Prop extends x.Valid where
  posDef : x.Q.PosDef

theorem ShapeLE.proper (h : x.ShapeLE R) : x.Proper := ⟨h.1, h.posDef⟩

theorem _root_.Grand.BallForms.proper (F : BallForms n n) : F.coords.Proper := ⟨⟨F.q_nonneg, F.q'_nonneg⟩, F.Q_posDef⟩

theorem Proper.length (h : x.Proper) : (x.q + x.gᵀ * x.g).PosDef :=
  posDef_of_quad (h.q.1.add (by simpa using isHermitian_conjTranspose_mul_self x.g)) fun t ht => by
    rw [quad_add, quad_gram]; exact (quad_pos h.posDef ht).trans_le (form_le_length _ _ h.q' t)

open Classical in
def forms (x : Coord n) : BallForms n n :=
  if h : x.Proper then ⟨x.g, x.q, x.q', le_rfl, h.q, h.q', h.length⟩ else ⟨1, 0, 0, le_rfl, .zero, .zero, by simpa using PosDef.one⟩

@[simp] theorem Proper.coords_forms (h : x.Proper) : x.forms.coords = x := by ext1 <;> simp [forms, h]

theorem Proper.forms_g (h : x.Proper) : x.forms.g = x.g := by simp [forms, h]
theorem Proper.forms_q (h : x.Proper) : x.forms.q = x.q := by simp [forms, h]
theorem Proper.forms_q' (h : x.Proper) : x.forms.q' = x.q' := by simp [forms, h]

@[simp] theorem _root_.Grand.BallForms.forms_coords (F : BallForms n n) : F.coords.forms = F := by simp [forms, F.proper]

theorem Proper.act (h : x.Proper) (γ) : (x.act γ).Proper := by simpa [h] using (x.forms.turn γ).proper

theorem Proper.flow (h : x.Proper) {s : ℝ} (p : 0 < s) : (x.flow s).Proper := by
  simpa [BallForms.coords_flow, h, Real.exp_log p] using (x.forms.flow (2⁻¹ * Real.log s)).proper

end Tube.Coord

namespace FramedBall

variable (f : FramedBall n N j)

def turn (γ : GL (Fin j) ℤ) : FramedBall n N j := ⟨f.toBallForms.turn γ, f.tors, f.cell * γ.1.map (Int.cast : ℤ → ZMod N.size)⟩

@[simp] theorem ball_turn (γ) : (f.turn γ).ball = f.ball :=
  ((ball_eq_iff_matrix (f := f) (f' := f.turn γ)).2 ⟨rfl, rfl, γ, rfl, rfl, fun i => by simp only [turn, sub_self]; exact f.tors.zero_mem⟩).symm

def move (a : ℝ) : FramedBall n N j := ⟨f.flow a, f.tors, f.cell⟩

theorem exists_turn {f f' : FramedBall n N j} (h : f.ball = f'.ball) : ∃ γ, f'.toBallForms = f.toBallForms.turn γ ∧
    f'.tors = f.tors ∧ ∀ i, (f'.cell - (f.turn γ).cell).col i ∈ f.tors := by
  obtain ⟨a, b, γ, c, d, e⟩ := ball_eq_iff_matrix.1 h
  exact ⟨γ, BallForms.ext c d a, b, e⟩

end FramedBall

@[ext] structure Tube.Datum (n : ℕ) (N : Window) where
  tors : AddSubgroup (N.Cell n)
  cell : Matrix (Fin n) (Fin n) (ZMod N.size)

def FramedBall.datum (f : FramedBall n N n) : Datum n N := ⟨f.tors, f.cell⟩

namespace Tube.Datum

variable (d : Datum n N)

def atoms : AddSubgroup ((Fin n → ℤ) × N.Cell n) :=
  d.tors.comap (.snd _ _ - d.cell.mulVecLin.toAddMonoidHom.comp (((Int.castAddHom (ZMod N.size)).compLeft (Fin n)).comp (.fst _ _)))

theorem mem_atoms {p} : p ∈ d.atoms ↔ p.2 - d.cell *ᵥ (fun i => (p.1 i : ZMod N.size)) ∈ d.tors := Iff.rfl

def turn (γ : GL (Fin n) ℤ) : Datum n N := ⟨d.tors, d.cell * γ.1.map (Int.cast : ℤ → ZMod N.size)⟩

def frame (x : Coord n) : FramedBall n N n := ⟨x.forms, d.tors, d.cell⟩

@[simp] theorem frame_forms (x) : (d.frame x).toBallForms = x.forms := rfl
@[simp] theorem frame_tors (x) : (d.frame x).tors = d.tors := rfl
@[simp] theorem frame_cell (x) : (d.frame x).cell = d.cell := rfl
@[simp] theorem frame_datum (x) : (d.frame x).datum = d := rfl

def ball (x : Coord n) : AtomicBall n N := (d.frame x).ball

def Clean : Prop := d.tors = ⊥ ∧ IsUnit d.cell

@[simps] def clean (k : GL (Fin n) (ZMod N.size)) : Datum n N := ⟨⊥, k.1⟩

open Classical in
def sum (F : Coord n → ℝ) (B : AtomicBall n N) : ℝ :=
  if h : ∃ f : FramedBall n N n, f.ball = B then
    ∑ᶠ γ, if (h.choose.datum.turn γ).atoms = d.atoms then F (h.choose.coords.act γ) else 0 else 0

theorem sum_of_rank (F : Coord n → ℝ) {B : AtomicBall n N} (h : B.rank ≠ n) : d.sum F B = 0 :=
  dite_eq_right fun ⟨f, e⟩ => h (e ▸ AtomicBall.rank_ball f)

end Tube.Datum

@[simp] theorem FramedBall.frame_coords (f : FramedBall n N n) : f.datum.frame f.coords = f := by simp [Datum.frame, datum]

@[simp] theorem FramedBall.ball_coords (f : FramedBall n N n) : f.datum.ball f.coords = f.ball := by simp [Datum.ball]

namespace AtomicBall

variable (B : AtomicBall n N)

def move (a : ℝ) : AtomicBall n N := (B.exists_frame.choose_spec.choose.move a).ball

@[simp] theorem move_ball (f : FramedBall n N j) (a) : f.ball.move a = (f.move a).ball := by
  suffices ∀ j' (f' : FramedBall n N j'), f'.ball = f.ball → (f'.move a).ball = (f.move a).ball from
    this _ _ f.ball.exists_frame.choose_spec.choose_spec
  intro j' f' h
  obtain rfl : j' = j := by simpa using congr(rank $h)
  obtain ⟨b, c, γ, d, e, k⟩ := FramedBall.ball_eq_iff_matrix.1 h
  exact FramedBall.ball_eq_iff_matrix.2 ⟨congr(Real.exp (2 * a) • $b), c, γ, d, by simp [FramedBall.move, BallForms.flow, e], k⟩

open Classical in
def density : ℝ := if h : ∃ f : FramedBall n N n, f.ball = B then Nat.card B.tors * h.choose.coords.density else 0

theorem density_ball (f : FramedBall n N n) : f.ball.density = Nat.card f.tors * f.coords.density := by
  have h : ∃ f' : FramedBall n N n, f'.ball = f.ball := ⟨f, rfl⟩
  obtain ⟨γ, e, -⟩ := FramedBall.exists_turn h.choose_spec.symm
  simp [density, dite_eq_left h, e]

theorem density_of_rank {B : AtomicBall n N} (h : B.rank ≠ n) : B.density = 0 := dite_eq_right fun ⟨f, e⟩ => h (e ▸ rank_ball f)

def ShapeLE (R : ℝ) : Prop := ∃ f : FramedBall n N n, f.ball = B ∧ f.coords.ShapeLE R

def HeightLE (R : ℝ) : Prop := ∃ f : FramedBall n N n, f.ball = B ∧ f.coords.HeightLE R

variable {B}

theorem ShapeLE.mono (h : B.ShapeLE R) (l : R ≤ R') : B.ShapeLE R' := h.imp fun _ h => ⟨h.1, h.2.mono l⟩
theorem HeightLE.mono (h : B.HeightLE R) (l : R ≤ R') : B.HeightLE R' := h.imp fun _ h => ⟨h.1, h.2.mono l⟩
theorem HeightLE.shapeLE (h : B.HeightLE R) : B.ShapeLE R := h.imp fun _ h => ⟨h.1, h.2.1⟩
theorem ShapeLE.one_le (h : B.ShapeLE R) : 1 ≤ R := h.choose_spec.2.one_le
theorem HeightLE.one_le (h : B.HeightLE R) : 1 ≤ R := h.shapeLE.one_le
theorem ShapeLE.rank_eq (h : B.ShapeLE R) : B.rank = n := by obtain ⟨f, rfl, -⟩ := h; simp
theorem HeightLE.rank_eq (h : B.HeightLE R) : B.rank = n := h.shapeLE.rank_eq

variable (B)

def zeroMass (φ : Euc (Fin n) → ℝ) : ℝ := ∫ v, φ v ∂BallForms.gauss B.q'

def dualMass (φ : Euc (Fin n) → ℝ) : ℝ := B.meanMass * ∫ v, φ v ∂BallForms.gauss B.exists_frame.choose_spec.choose.block⁻¹.toBlocks₂₂ᵀ

end AtomicBall

namespace Tube

def Omega (N : Window) (R : ℝ) : Set (Chain n) := {c | ∃ t ∈ c.times N.mod, (c.ball N t).HeightLE R}

def OmegaStar (N : Window) (R : ℝ) : Set (Chain n) := {c | ∃ t ∈ c.times N.mod, (c.ball N t).ShapeLE R}

theorem Omega_mono (l : R ≤ R') : Omega (n := n) N R ⊆ Omega N R' := fun _ ⟨t, a, b⟩ => ⟨t, a, b.mono l⟩
theorem OmegaStar_mono (l : R ≤ R') : OmegaStar (n := n) N R ⊆ OmegaStar N R' := fun _ ⟨t, a, b⟩ => ⟨t, a, b.mono l⟩
theorem Omega_subset : Omega (n := n) N R ⊆ OmegaStar N R := fun _ ⟨t, a, b⟩ => ⟨t, a, b.shapeLE⟩

open Classical in
def stay (N : Window) (R : ℝ) (c : Chain n) : ℝ := c.total N fun B => if B.HeightLE R then 1 else 0

def step (Δ : ℝ) : ℝ := if Δ ≤ 0 then 1 else Real.smoothTransition (2⁻¹ + 26 * ((1 - Δ) / (1 + Δ)))

def stepAt (j : ℤ) (Δ : ℝ) : ℝ := step (Δ / (11 / 10) ^ j)

def exactCut (N : Window) (j : ℤ) (a : ℝ) (B : AtomicBall n N) : ℝ := stepAt j (B.move a).density

def half (χ : AtomicBall n N → ℝ) (φ : Test (Fin n) ℝ) (c : Chain n) : ℝ := c.total N fun B => χ B * B.mass φ

def hodge (χ : AtomicBall n N → ℝ) (φ : Euc (Fin n) → ℝ) (c : Chain n) : ℝ := c.total N fun B => χ B * B.zeroMass φ

def hodge' (N : Window) (j : ℤ) (φ : Euc (Fin n) → ℝ) (c : Chain n) : ℝ := hodge (exactCut N (-j) 0) φ c.mirror

end Tube

end Grand
