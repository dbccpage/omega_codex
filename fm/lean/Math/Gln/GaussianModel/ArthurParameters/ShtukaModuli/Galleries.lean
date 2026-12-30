import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RationalLattice
import Gln.GaussianModel.ArthurParameters.BottSamelson.Gallery

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan Word
open scoped MatrixGroups
variable {ι n R Δ L Δ' L' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] {C : Cartan ι} (G : Chevalley C n)
  [CommRing Δ] [CommRing L] [Algebra Δ L] [CommRing Δ'] [CommRing L'] [Algebra Δ' L'] (D : Disc Δ L) {D' : Disc Δ' L'}
  (w : List C.Node) (μ : Gal Δ) {j c c' : ℕ} {g h : GL n L}

def link (j : ℕ) : SL(2, Δ) →* GL n L := w[j]?.elim 1 fun s => G.affineRootSL2 D s.aff

def chain : ℕ → GL n L
  | 0 => 1
  | j + 1 => chain j * G.link D w j (μ j)

@[simp] theorem chain_zero : G.chain D w μ 0 = 1 := rfl
theorem chain_succ (l : j < w.length) : G.chain D w μ (j + 1) = G.chain D w μ j * G.affineRootSL2 D w[j].aff (μ j) := by simp [chain, link, l]

theorem chain_mem (j) : G.chain D w μ j ∈ G.scheme L := by
  induction j with
  | zero => exact one_mem _
  | succ j ih => rw [chain, mul_mem_cancel_left ih, link]; cases w[j]? <;> simp [affineRootSL2_mem_scheme]

variable {w μ} in
theorem chain_congr {w' : List C.Node} {μ'} (h : ∀ i < j, w[i]? = w'[i]? ∧ μ i = μ' i) : G.chain D w μ j = G.chain D w' μ' j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.forall_lt_succ_right] at h; simp only [chain, link, ih h.1, h.2]

theorem chain_append_left (w') (l : j ≤ w.length) : G.chain D (w ++ w') μ j = G.chain D w μ j :=
  G.chain_congr D fun _ p => ⟨List.getElem?_append_left (p.trans_le l), rfl⟩

theorem chain_append (w' j) : G.chain D (w ++ w') μ (w.length + j) = G.chain D w μ w.length * G.chain D w' (fun i => μ (w.length + i)) j := by
  induction j with
  | zero => simp [chain_append_left]
  | succ j ih => simp [← add_assoc, chain, ih, link, List.getElem?_append_right, mul_assoc]

theorem chamber_eq_chain (m : Gal R) (j) : G.chamber w m j = G.chain (loop R) w (m.map PowerSeries.C) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [chamber, chain, ih, step, link]; cases w[j]? <;> rfl

structure Disc.Hom (D' : Disc Δ' L') (f : Δ →+* Δ') (φ : L →+* L') : Prop where
  map_t : f D.t = D'.t
  comm (c : Δ) : φ (algebraMap Δ L c) = algebraMap Δ' L' (f c)

namespace Disc.Hom
variable {D} {f : Δ →+* Δ'} {φ : L →+* L'} (M : D.Hom D' f φ)
include M

theorem maps : D.Maps D' φ := ⟨Units.ext (by simpa [D.map_t, M.map_t, D'.map_t] using M.comm D.t), fun c => ⟨_, M.comm c⟩⟩

theorem generalLinearGroup_map_affineRootSL2 (a m) : GeneralLinearGroup.map φ (G.affineRootSL2 D a m) = G.affineRootSL2 D' a (m.map f) := by
  simp only [Chevalley.affineRootSL2, MonoidHom.comp_apply, map_sl, SL2.map_twist, map_zpow, M.maps.map_τ]
  congr 2; ext; simp [M.comm]

theorem integral (g : GL n Δ) : GeneralLinearGroup.map φ (.map (algebraMap Δ L) g) = .map (algebraMap Δ' L') (.map f g) := by ext; simp [M.comm]

theorem affTorus (z) : GeneralLinearGroup.map φ (G.affTorus D z) = G.affTorus D' fun i => Units.map f (z i) := by
  simp only [Chevalley.affTorus, MonoidHom.comp_apply]; rw [M.integral, G.map_torus f]

theorem chain (j) : GeneralLinearGroup.map φ (G.chain D w μ j) = G.chain D' w (μ.map f) j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Chevalley.chain, map_mul, ih, link]; cases w[j]? <;> simp [M.generalLinearGroup_map_affineRootSL2, Gal.map]

end Disc.Hom

def Disc.Within (c : ℕ) (g : GL n L) : Prop := D.Bounded c g ∧ D.Bounded c g⁻¹

namespace Disc.Within
variable {D} (p : D.Within c g)
include p

theorem mono (l : c ≤ c') : D.Within c' g := p.imp (fun h a b => D.pow_anti (by omega) (h a b)) fun h a b => D.pow_anti (by omega) (h a b)
theorem inv : D.Within c g⁻¹ := p.symm
theorem mul (q : D.Within c' h) : D.Within (c + c') (g * h) := ⟨p.1.mul q.1, add_comm c c' ▸ q.2.mul p.2⟩

end Disc.Within

variable {G D} in
theorem within_of_mem (m : g ∈ G.I D) : D.Within 0 g := ⟨((G.mem_hyper D).1 (G.I_le_hyper D m)).2, ((G.mem_hyper D).1 (G.I_le_hyper D (inv_mem m))).2⟩

theorem exists_stride : ∃ c : ℕ, 0 < c ∧ ∀ (s : C.Node) a b, -c ≤ ⌈s.point (G.wt a - G.wt b)⌉ := by
  obtain ⟨c, h⟩ := Finite.exists_le fun p : C.Node × n × n => (-⌈p.1.point (G.wt p.2.1 - G.wt p.2.2)⌉).toNat
  exact ⟨c + 1, c.succ_pos, fun s a b => by have := h (s, a, b); dsimp only at this; omega⟩

@[irreducible] def stride : ℕ := G.exists_stride.choose

theorem stride_pos : 0 < G.stride := by rw [stride]; exact G.exists_stride.choose_spec.1

theorem within_affineRootSL2 (s : C.Node) (m) : D.Within G.stride (G.affineRootSL2 D s.aff m) := by
  have this (m) : D.Bounded G.stride (G.affineRootSL2 D s.aff m) := fun a b => D.pow_anti (by rw [stride]; exact G.exists_stride.choose_spec.2 s a b)
    (((G.mem_group (by simpa [Disc.ge, Disc.gauge] using D.one_mem)).1 (G.affineRootSL2_mem_parahoric D s m)).2 a b)
  exact ⟨this m, by rw [← map_inv]; exact this _⟩

theorem within_link (j m) : D.Within G.stride (G.link D w j m) := by
  rw [link]; cases w[j]?
  exacts [(within_of_mem (one_mem (G.I D))).mono (Nat.zero_le _), G.within_affineRootSL2 D _ m]

theorem within_chain (j) : D.Within (G.stride * j) (G.chain D w μ j) := by
  induction j with
  | zero => exact within_of_mem (one_mem (G.I D))
  | succ j ih => exact ih.mul (G.within_link ..)

def Joined (N : ℕ) (g h : GL n L) : Prop := ∃ (u : List C.Node) (μ : Gal Δ), u.length ≤ N ∧ (g * G.chain D u μ u.length)⁻¹ * h ∈ G.I D

def HasTorus (ρ : Δ →+* R) (g : GL n L) (z : ι → Rˣ) : Prop := ∃ u ∈ G.ProUnipotentIwahori D, ∃ y, g = u * G.affTorus D y ∧ ∀ i, Units.map ρ (y i) = z i

variable {G D} {ρ : Δ →+* R} {z z' : ι → Rˣ}

variable (ρ) in
theorem exists_hasTorus (m : g ∈ G.I D) : ∃ z, G.HasTorus D ρ g z := have ⟨u, p, y, e⟩ := (G.mem_I D).1 m; ⟨_, u, p, y, e, fun _ => rfl⟩

theorem hasTorus_one (m : g ∈ G.ProUnipotentIwahori D) : G.HasTorus D ρ g 1 := ⟨g, m, 1, by simp⟩

theorem hasTorus_affTorus (y) : G.HasTorus D ρ (G.affTorus D y) fun i => Units.map ρ (y i) := ⟨1, one_mem _, y, by simp⟩

namespace HasTorus
variable (p : G.HasTorus D ρ g z)
include p

theorem mem : g ∈ G.I D := have ⟨u, m, y, e, _⟩ := p; (G.mem_I D).2 ⟨u, m, y, e⟩

theorem mul (q : G.HasTorus D ρ h z') : G.HasTorus D ρ (g * h) (z * z') := by
  obtain ⟨⟨u, m, y, rfl, e⟩, u', m', y', rfl, e'⟩ := And.intro p q
  exact ⟨_, mul_mem m (G.conj_mem_proUnipotentIwahori D (G.affTorus_mem D y) m'), y * y', by simp [mul_assoc], by simp [e, e']⟩

theorem unique (t : ρ D.t = 0) (q : G.HasTorus D ρ g z') : z = z' := by
  have ⟨⟨u, m, y, f, e⟩, u', m', y', f', e'⟩ := And.intro p q
  ext i
  obtain ⟨c, k⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1
    ((G.toTorus_eq D (g := ⟨g, p.mem⟩) m f i).symm.trans (G.toTorus_eq D m' f' i)))
  simpa [t, sub_eq_zero, ← e, ← e'] using congr(ρ $k)

theorem inv : G.HasTorus D ρ g⁻¹ z⁻¹ := by
  obtain ⟨u, m, y, rfl, e⟩ := p
  convert (hasTorus_affTorus (ρ := ρ) y⁻¹).mul (hasTorus_one (inv_mem m)) using 1
  · simp
  · ext1; simp [← e]

theorem step (t : ρ D.t = 0) {s : C.Node} {m m' : SL(2, Δ)} (k : (G.affineRootSL2 D s.aff m)⁻¹ * g * G.affineRootSL2 D s.aff m' ∈ G.I D) :
    ∃ (u : Rˣ) (c : R), G.HasTorus D ρ ((G.affineRootSL2 D s.aff m)⁻¹ * g * G.affineRootSL2 D s.aff m') (z * fun i => u ^ s.aff.root.co i) ∧
      ρ (m' 1 0) = char s.aff.root.wt z * u * ρ (m 1 0) ∧ ρ (m' 0 0) + c * ρ (m' 1 0) = u * ρ (m 0 0) := by
  obtain ⟨v, hv, y, rfl, e⟩ := p
  obtain rfl := funext e
  obtain ⟨c, r⟩ := G.iwahori_mul_affineRootSL2 D s hv
  obtain ⟨v', hv', r⟩ := r y m'
  have tail := (hasTorus_one (ρ := ρ) (G.radical_le D s hv')).mul (hasTorus_affTorus y)
  rw [mul_assoc, r, ← mul_assoc, ← map_inv, ← map_mul] at k ⊢
  obtain ⟨b, eb⟩ : ∃ b, m * b = SL2.upper c * SL2.twist (char s.aff.root.wt y) m' := ⟨_, mul_inv_cancel_left ..⟩
  rw [← eb, inv_mul_cancel_left] at k ⊢
  obtain ⟨a, low⟩ := (G.affineRootSL2_mem_iwahori_iff D s).1 ((mul_mem_cancel_right tail.mem).1 k)
  obtain ⟨u, eu⟩ : IsUnit (b 0 0) := isUnit_of_mul_isUnit_left (y := b 1 1) (by
    convert D.isUnit (a * b 0 1); linear_combination SL2.det_eq b + b 0 1 * low)
  have head : G.affineRootSL2 D s.aff (b * SL2.diag u⁻¹) ∈ G.ProUnipotentIwahori D := (G.affineRootSL2_mem_proUnipotentIwahori D s).2 (by
    simp only [SL2.mul_apply]; simp [low, ← eu, mul_assoc])
  have p := congr(ρ ($eb 1 0)); have q := congr(ρ ($eb 0 0))
  simp only [SL2.mul_apply] at p q
  simp [low, t, ← eu] at p q
  refine ⟨Units.map ρ u, ρ c * ρ ((char s.aff.root.wt y)⁻¹ : Δˣ), ?_, ?_, by simp; linear_combination -q⟩
  · convert ((hasTorus_one (ρ := ρ) head).mul (hasTorus_affTorus fun i => u ^ s.aff.root.co i)).mul tail using 1
    · rw [← affineRootSL2_diag, ← map_mul, mul_assoc b, show SL2.diag u⁻¹ * SL2.diag u = 1 by apply SL2.ext <;> simp, mul_one]
    · ext1; simp [mul_comm]
  · have := congr(ρ $((char s.aff.root.wt y).mul_inv))
    rw [map_mul, map_one] at this
    rw [← map_char]; simp only [Units.coe_map, MonoidHom.coe_coe]
    linear_combination -ρ (char s.aff.root.wt y) * p - ρ (m' 1 0) * this

end HasTorus
end ArthurParameters.Chevalley
