import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Transfer

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

theorem incl_injective : Function.Injective (𝔊.incl : GL n (𝔊.Δ R) → _) := map_injective' (𝔊.disc R).injective

theorem exists_incl {g} (m : g ∈ G.I (𝔊.disc R)) : ∃ h, 𝔊.incl h = g := (G.hyper_eq (𝔊.disc R) ▸ G.I_le_hyper _ m).imp fun _ => And.right

theorem const_mem {γ} (m : γ ∈ G.points 𝔊.F.K) : 𝔊.const R γ ∈ G.scheme _ := G.map_mem_scheme _ (G.points_le_scheme m)

theorem Shtuka.ext {x y : Shtuka R 𝔖} (a : 𝔊.incl x.h = 𝔊.incl y.h) (b : x.μ = y.μ) (c : x.frame = y.frame) : x = y := by
  have := incl_injective a
  cases x; cases y; congr

theorem Path.ext {x y : Path R 𝔖} (b : x.μ = y.μ) (c : x.frame = y.frame) : x = y := by
  have := Shtuka.ext (by simpa [Shtuka.ch, Shtuka.rel, b, c] using x.frob.trans (c.trans y.frob.symm)) b c
  cases x; cases y; congr

theorem Setup.lt (𝔖 : Setup G 𝔊 w) {j} (l : j ≤ 50 * 𝔖.radius) : G.stride * j < 𝔊.r := by
  have := 𝔖.roomy; have := 𝔖.ramified; have := G.stride_pos; nlinarith

theorem Shtuka.ch_eq (x : Shtuka R 𝔖) (j) : x.ch j = x.ch 0 * G.chain (𝔊.disc R) w x.μ j := by simp [ch, rel, mul_assoc]

def Path.iso {x y : Path R 𝔖} {δ} (m : δ ∈ 𝔖.Γ) (z : ℕ → ι → Rˣ) (u : Fin w.length → Rˣ)
    (torus : ∀ j ≤ w.length, G.HasTorus (𝔊.disc R) Δ.res (𝔊.σ ((𝔊.const R δ * x.ch j)⁻¹ * y.ch j)) (z j))
    (succ : ∀ j : Fin w.length, z (j + 1) = z j * fun i => u j ^ w[j].aff.root.co i) (J) : x.Iso y.toShtuka J where
  κ := (𝔊.const R δ * x.frame)⁻¹ * y.frame
  last := by rw [eq_inv_mul_of_mul_eq x.frob, eq_inv_mul_of_mul_eq y.frob]; simp [mul_assoc]
  z := z
  torus j l := by convert torus j l using 2; simp [Shtuka.ch, mul_assoc]
  u := u
  succ := succ
  agree := ⟨δ, m, by rw [mul_inv_cancel_left]⟩

variable (G 𝔊) in
def Over {R : Type} [CommRing R] [Algebra 𝔊.k R] (u w : List C.Node) (m : Gal R) : Prop :=
  (GeneralLinearGroup.map (Loop.map (frob 𝔊)) (G.chamber (u ++ w) m (u.length + w.length)))⁻¹ * G.chamber (u ++ w) m u.length ∈ G.I (loop R)

theorem map_frob {R S : Type} [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] (m : Gal R) (a : R →+* S) :
    (m.map (frob 𝔊)).map a = (m.map a).map (frob 𝔊) := by ext; simp

theorem Over.map {R S : Type} [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] {u} {m : Gal R} (h : Over G 𝔊 u w m) (a : R →+* S) :
    Over G 𝔊 u w (m.map a) := by
  have := (Loop.maps a).mem_group G h
  simpa only [Over, map_mul, map_inv, map_chamber, map_frob] using! this

variable (𝔖) in
structure Ball where
  γ : GL n 𝔊.F.K
  mem : γ ∈ G.points _
  u : List C.Node
  le : u.length ≤ 2 * 𝔖.radius

namespace Ball
variable (b : Ball 𝔖) {m m' : Gal R} (h : Over G 𝔊 b.u w m) (h' : Over G 𝔊 b.u w m')

def ch (m : Gal R) (j : ℕ) : GL n (𝔊.L R) := 𝔊.const R b.γ * G.chain (𝔊.disc R) (b.u ++ w) (teich 𝔊 m) (b.u.length + j)

theorem frobenius_property (m : Gal R) (j) : 𝔊.σ (b.ch m j) = b.ch (m.map (frob 𝔊)) j := by simp [ch, σ_chain]
theorem map_ball_chamber (a : R →ₐ[𝔊.k] S) (m : Gal R) (j) : 𝔊.map a (b.ch m j) = b.ch (m.map a) j := by simp [ch, map_chain]

theorem within (m : Gal R) {j} (l : j ≤ w.length) : (𝔊.disc R).Within (3 * (G.stride * 𝔖.radius)) ((𝔊.const R b.γ)⁻¹ * b.ch m j) := by
  rw [ch, inv_mul_cancel_left, mul_left_comm]
  exact (G.within_chain ..).mono (Nat.mul_le_mul_left _ (by have := b.le; have := 𝔖.roomy; omega))

include h in
theorem exists_path : ∃ x : Path R 𝔖, (x.μ = fun j => teich 𝔊 (m.map (frob 𝔊)) (b.u.length + j)) ∧ x.ch = b.ch (m.map (frob 𝔊)) := by
  have mem := (((close_chamber m _).σ.inv.mul (close_chamber m _)).σ_mem_iff (by
    rw [← mul_add]; exact 𝔖.lt (by have := b.le; have := 𝔖.roomy; omega))).2 h
  obtain ⟨i, e⟩ := exists_incl mem
  let x : Shtuka R 𝔖 := ⟨i, e ▸ mem, fun j => teich 𝔊 (m.map (frob 𝔊)) (b.u.length + j), b.ch (m.map (frob 𝔊)) w.length,
    mul_mem (const_mem b.mem) (G.chain_mem _ _ _ _), _, b.mem, (b.within _ le_rfl).mono (by omega)⟩
  have this (j) : x.ch j = b.ch (m.map (frob 𝔊)) j := by
    rw [ch, G.chain_append]
    simp [Shtuka.ch, Shtuka.rel, x, e, ch, σ_chain, mul_assoc, chain_append_left]
  exact ⟨⟨x, this _⟩, rfl, funext this⟩

@[irreducible] def path : Path R 𝔖 := (b.exists_path h).choose

@[simp] theorem path_μ : (b.path h).μ = fun j => teich 𝔊 (m.map (frob 𝔊)) (b.u.length + j) := by rw [path]; exact (b.exists_path h).choose_spec.1
@[simp] theorem path_chamber : (b.path h).ch = b.ch (m.map (frob 𝔊)) := by rw [path]; exact (b.exists_path h).choose_spec.2
@[simp] theorem path_frame : (b.path h).frame = b.ch (m.map (frob 𝔊)) w.length := by rw [← (b.path h).frob, path_chamber]
@[simp] theorem path_moves (j) : (b.path h).moves j = m (b.u.length + j) 1 0 ^ 𝔊.q := by simp [Shtuka.moves]

theorem map_path (a : R →ₐ[𝔊.k] S) : (b.path h).map a = b.path (h.map (a : R →+* S)) :=
  Path.ext (by rw [path_μ, ← map_frob, ← teich_map]; exact congrArg (Gal.map _) (b.path_μ h)) (by simp [map_ball_chamber, map_frob])

end Ball
end ArthurParameters.Carrier
