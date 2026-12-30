import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Transfer
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n k R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field k] [CommRing R] [CommRing T]
  {w : List C.Node} {g g' g'' : ℕ → GL n R⸨X⸩} {u v : Fin w.length → Rˣ} {m m' : Gal R}

variable (G) in
abbrev Torus (g : GL n R⸨X⸩) (z : ι → Rˣ) : Prop := G.HasTorus (loop R) PowerSeries.constantCoeff g z

theorem torus_loopTorus (z : ι → Rˣ) : Torus G (G.loopTorus z) z := ⟨1, one_mem _, _, (one_mul _).symm, fun _ => by ext; simp⟩

theorem torus_map {g z} (h : Torus G g z) (f : R →+* T) : Torus G (.map (Loop.map f) g) fun i => Units.map f (z i) := by
  obtain ⟨u, m, y, rfl, e⟩ := h
  exact ⟨_, (Loop.maps _).mem_group G m, _, by rw [map_mul, (hom_loop _).affTorus], fun i => by
    rw [← funext e]; rfl⟩

theorem mem_of_torus {g : GL n R⸨X⸩} (h : Torus G g 1) : g ∈ G.ProUnipotentIwahori (loop R) := by
  obtain ⟨u, m, y, rfl, e⟩ := h
  exact mul_mem m ((G.affTorus_mem_proUnipotentIwahori _).2 fun i => Loop.t_dvd.2 (by simpa [sub_eq_zero] using congr(($(e i)).1)))

variable (G w g g' u) in
def Scaled : Prop := ∃ z : ℕ → ι → Rˣ, (∀ j ≤ w.length, Torus G ((g j)⁻¹ * g' j) (z j)) ∧ ∀ j : Fin w.length, z (j + 1) = z j * fun i => u j ^ w[j].aff.root.co i

theorem scaled_one (h : ∀ j ≤ w.length, (g j)⁻¹ * g' j ∈ G.ProUnipotentIwahori (loop R)) : Scaled G w g g' 1 :=
  ⟨1, fun j l => hasTorus_one (h j l), fun _ => by ext; simp⟩

namespace Scaled
variable (h : Scaled G w g g' u)
include h

theorem mem {j} (l : j ≤ w.length) : (g j)⁻¹ * g' j ∈ G.I (loop R) := h.elim fun _ p => (p.1 j l).mem

theorem symm : Scaled G w g' g u⁻¹ :=
  have ⟨z, p, q⟩ := h; ⟨z⁻¹, fun j l => by simpa using (p j l).inv, fun j => by ext1; simp [q, mul_comm]⟩

theorem trans (h' : Scaled G w g' g'' v) : Scaled G w g g'' (u * v) :=
  have ⟨⟨z, p, q⟩, y, r, s⟩ := And.intro h h'
  ⟨z * y, fun j l => by simpa [mul_assoc] using (p j l).mul (r j l), fun j => by ext1; simp [q, s, mul_zpow, mul_mul_mul_comm]⟩

theorem map (f : R →+* T) : Scaled G w (fun j => .map (Loop.map f) (g j)) (fun j => .map (Loop.map f) (g' j)) fun j => Units.map f (u j) :=
  have ⟨_, p, q⟩ := h; ⟨_, fun j l => by simpa only [map_mul, map_inv] using torus_map (p j l) f, fun j => by ext1; simp [q]⟩

end Scaled

theorem exists_scaled {a b : GL n R⸨X⸩} (h : ∀ j ≤ w.length, (a * G.chamber w m j)⁻¹ * (b * G.chamber w m' j) ∈ G.I (loop R)) :
    ∃ u, Scaled G w (a * G.chamber w m ·) (b * G.chamber w m' ·) u := by
  choose! z p using fun j l => exists_hasTorus PowerSeries.constantCoeff (h j l)
  have this (j : Fin w.length) : ∃ u : Rˣ, z (j + 1) = z j * fun i => u ^ w[j].aff.root.co i := by
    have q : Torus G ((G.loopSL w[j].aff (m j))⁻¹ * ((a * G.chamber w m j)⁻¹ * (b * G.chamber w m' j)) * G.loopSL w[j].aff (m' j)) (z (j + 1)) := by
      simpa [G.chamber_succ w _ j.2, mul_assoc] using p _ j.2
    obtain ⟨u, -, r, -⟩ := (p j j.2.le).step PowerSeries.constantCoeff_X q.mem
    exact ⟨u, q.unique PowerSeries.constantCoeff_X r⟩
  choose u q using this
  exact ⟨u, z, p, q⟩

theorem exists_gallery_plus (adj : ∀ j (_ : j < w.length), ∃ h, ∃ i ∈ G.I (loop R), g (j + 1) = g j * i * G.loopSL w[j].aff h * i⁻¹) {d} (l : d ≤ w.length) :
    ∃ m, ∀ j ≤ d, (g j)⁻¹ * (g 0 * G.chamber w m j) ∈ G.ProUnipotentIwahori (loop R) := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨⟨m, p⟩, h, i, mem, e⟩ := And.intro (ih (by omega)) (adj d l)
    obtain ⟨z, t⟩ := exists_hasTorus PowerSeries.constantCoeff mem
    have q := mem_of_torus (mul_inv_cancel z ▸ t.mul (torus_loopTorus z).inv)
    obtain ⟨a, ea⟩ := mul_left_surjective ((SL2.twist (char w[d].aff.root.wt z) h)⁻¹ *
      SL2.upper (G.loopCoord w[d].aff ((i * (G.loopTorus z)⁻¹)⁻¹ * ((g d)⁻¹ * (g 0 * G.chamber w m d))))) 1
    have r := (G.step_mem w[d] (mul_mem (inv_mem q) (p d le_rfl)) (SL2.twist (char w[d].aff.root.wt z) h) a).2.2 (by simp only [ea]; simp)
    have same {j} (l : j ≤ d) := G.chamber_congr (w := w) (j := j) (m := Function.update m d a) (m' := m) fun i k => ⟨rfl, Function.update_of_ne (k.trans_le l).ne a m⟩
    refine ⟨Function.update m d a, fun j k => (Nat.le_succ_iff.1 k).elim (fun k => same k ▸ p j k) ?_⟩
    rintro rfl
    rw [← mul_inv_eq_of_eq_mul (G.loopTorus_mul ..)] at r
    simpa [G.chamber_succ w _ l, same le_rfl, e, mul_assoc] using mul_mem q r

theorem shiftAt_succ (χ : AddChar (Degree ι) R) {j} (l : j < w.length) :
    shiftAt w χ (j + 1) = shiftAt w χ j * fun i => (χ.val_isUnit (Pi.single j 1, 0)).unit ^ w[j].aff.root.co i := by
  ext; simp only [Pi.mul_apply, Units.val_mul, unit_zpow, shiftAt, IsUnit.unit_spec, charDeg_succ, χ.map_add_eq_mul]; simp [l]

theorem chamber_min (j) : G.chamber w m (min j w.length) = G.chamber w m j := by
  obtain l | l := le_total j w.length
  · rw [min_eq_left l]
  rw [min_eq_right l]
  induction l with
  | refl => rfl
  | step l ih => simp [chamber, ih, step, List.getElem?_eq_none l]

theorem chamber_plain {d} (χ : AddChar (Fin d → ℤ) R) (j) : G.chamber w (scale (degrees (slope w)) (χ.compAddMonoidHom (plain _ d)) m) j =
    G.chamber w m j * G.loopTorus (shiftAt w (χ.compAddMonoidHom (plain _ d)) j) := by
  have p : shiftAt w (χ.compAddMonoidHom (plain _ d)) 0 = 1 := by ext; simp [shiftAt, charDeg, plain, ← Pi.zero_def]
  rw [chamber_scale, p, map_one, inv_one, one_mul]; congr 1
  ext; simp [plain, ← Pi.zero_def]

variable [Algebra k R]

theorem exists_same {P : Type} [AddCommGroup P] (T : Tower k P) {d} (h : ∀ j < d, ∀ χ : AddChar _ R, letI l := scale T.γ (χ.compAddMonoidHom (plain P d)) m
      T.Same j l m' → ((l j)⁻¹ * SL2.upper (T.coef j l m') * m' j) 1 0 = 0) {j} (l : j ≤ d) :
    ∃ χ : AddChar _ R, T.Same j (scale T.γ (χ.compAddMonoidHom (plain P d)) m) m' := by
  induction j with
  | zero => exact ⟨1, nofun⟩
  | succ j ih =>
    obtain ⟨χ, p⟩ := ih (by omega)
    have z := h j l χ p
    generalize e : scale T.γ (χ.compAddMonoidHom (plain P d)) m = a at p z
    obtain ⟨b, eb⟩ : ∃ b, a j * b = SL2.upper (T.coef j a m') * m' j := ⟨_, mul_inv_cancel_left ..⟩
    rw [mul_assoc, ← eb, inv_mul_cancel_left] at z
    obtain ⟨u, eu⟩ : IsUnit (b 0 0) := .of_mul_eq_one (b 1 1) (by simpa [z] using SL2.det_eq b)
    let ψ : AddChar (Fin d → ℤ) R := ⟨fun g => (u ^ g ⟨j, l⟩).1, by simp, by simp [_root_.zpow_add]⟩
    have early (i) (k : i < j) : scale T.γ ((ψ * χ).compAddMonoidHom (plain P d)) m i = a i := by
      simp [← e, scale, ψ, plain, degrees, k.ne', T.slope_eq_zero k.le]
    have last (i) : scale T.γ ((ψ * χ).compAddMonoidHom (plain P d)) m j i 0 = (a j * b) i 0 := by
      rw [SL2.mul_apply, z, ← eu]; fin_cases i <;> simp [← e, ψ, plain, degrees, T.slope_eq_zero le_rfl] <;> ring
    refine ⟨ψ * χ, Nat.forall_lt_succ_right.2 ⟨(Tower.Same.of_eq early).trans p, ?_⟩⟩
    rw [last, last, eb, T.cocycle (Tower.Same.of_eq early) p, T.coef_eq_zero early]
    simp only [SL2.mul_apply]; simp

namespace Twisted
variable (F : G.ConeData w k) (χ : AddChar (Fin w.length → ℤ) R) {j : ℕ}

abbrev rescale (m : Gal R) : Gal R := scale F.tower.γ (χ.compAddMonoidHom (plain _ _)) m

theorem chamber_rescale (l : j ≤ F.len) : G.chamber w (rescale F χ m) j = G.chamber w m j * G.loopTorus (shiftAt w (χ.compAddMonoidHom (plain _ _)) j) :=
  .trans (G.chamber_congr fun i k => ⟨rfl, by simp [scale, degrees, Twist.Rational.tower, Twist.slope, k.trans_le l]; rfl⟩) (chamber_plain χ j)

theorem chamber_gal_rescale : G.chamber w (F.gal (rescale F χ m)) j =
    G.chamber w (F.gal m) j * G.loopTorus (shiftAt w ((χ.compAddMonoidHom (plain _ _)).compAddMonoidHom F.deg) j) :=
  (congrArg (G.chamber w · j) (F.gal_scale (G.tower w k) _ m)).trans (chamber_plain (χ.compAddMonoidHom F.map.deg) j)

theorem chamber_gal (l : j ≤ F.len) : G.chamber w (F.gal m) j = .map (Loop.map F.frob) (G.chamber w m j) :=
  .trans (G.chamber_congr fun _ k => ⟨rfl, ite_eq_left (k.trans_le l)⟩) (G.map_chamber ..).symm

variable {F}

theorem mem_proUnipotentIwahori (h : F.tower.Same j m m') (l : j ≤ F.len) : (G.chamber w m j)⁻¹ * G.chamber w m' j ∈ G.ProUnipotentIwahori (loop R) :=
  G.mem_proUnipotentIwahori_of_agree fun i k => by simpa [Twist.Rational.tower, Twist.coef, k.trans_le l] using! h i k

theorem gal_mem_proUnipotentIwahori (h : F.tower.Same j m m') : (G.chamber w (F.gal m) j)⁻¹ * G.chamber w (F.gal m') j ∈ G.ProUnipotentIwahori (loop R) :=
  G.mem_proUnipotentIwahori_of_agree ((G.rational_tower w F.toTwist).same h)

theorem exists_rescale (p : G.SameChambers w m m' F.len) (q : G.SameChambers w (F.gal m) (F.gal m') w.length) :
    ∃ χ, F.tower.Same w.length (rescale F χ m) m' := exists_same F.tower (l := le_rfl) fun j l χ h => by
  rw [show F.tower.coef j (rescale F χ m) m' = if j < F.len then G.coef w j (rescale F χ m) m' else G.coef w j (F.gal (rescale F χ m)) (F.gal m') from rfl]
  simp only [Chevalley.coef, List.getElem?_eq_getElem l, Option.elim]
  split_ifs with c
  · have : (G.chamber w (rescale F χ m) (j + 1))⁻¹ * G.chamber w m' (j + 1) ∈ G.I (loop R) := by
      rw [chamber_rescale F χ c, _root_.mul_inv_rev, mul_assoc]; exact mul_mem (inv_mem (G.loopTorus_mem _)) (p _ c)
    exact (G.step_mem w[j] (mem_proUnipotentIwahori h c.le) _ _).1.1 (by simpa [G.chamber_succ w _ l, mul_assoc] using this)
  · have : (G.chamber w (F.gal (rescale F χ m)) (j + 1))⁻¹ * G.chamber w (F.gal m') (j + 1) ∈ G.I (loop R) := by
      rw [chamber_gal_rescale, _root_.mul_inv_rev, mul_assoc]; exact mul_mem (inv_mem (G.loopTorus_mem _)) (q _ l)
    exact (G.step_mem w[j] (gal_mem_proUnipotentIwahori h) _ _).1.1 (by simpa [G.chamber_succ w _ l, mul_assoc, show ∀ m : Gal R, F.gal m j = m j from fun _ => ite_eq_right c] using this)

end Twisted
end ArthurParameters.Carrier
