import Gln.GaussianModel.ArthurParameters.ShtukaModuli.ShtukaFamilies

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan Word
open scoped MatrixGroups
variable {ι n Δ L : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [CommRing Δ] [CommRing L]
  [Algebra Δ L] {D : Disc Δ L} {u w : List C.Node} {f g h : GL n L} {a b : ℕ}

theorem chain_first (s μ j) : G.chain D (s :: u) μ (j + 1) = G.affineRootSL2 D s.aff (μ 0) * G.chain D u (fun i => μ (i + 1)) j := by
  induction j with
  | zero => simp [chain, link]
  | succ j h => rw [chain, h, mul_assoc]; rfl

variable (G D) in
def Walk : List C.Node → GL n L → GL n L → Prop
  | [], g, h => g⁻¹ * h ∈ G.I D
  | s :: u, g, h => ∃ m, Walk u (g * G.affineRootSL2 D s.aff m) h

theorem walk_iff : G.Walk D u g h ↔ ∃ μ, (g * G.chain D u μ u.length)⁻¹ * h ∈ G.I D := by
  induction u generalizing g with
  | nil => simp [Walk]
  | cons s u ih =>
    simp only [Walk, ih, List.length_cons, chain_first, mul_assoc]
    exact ⟨fun ⟨m, μ, h⟩ => ⟨fun j => if j = 0 then m else μ (j - 1), by simpa using h⟩, fun ⟨_, h⟩ => ⟨_, _, h⟩⟩

theorem joined_iff : G.Joined D a g h ↔ ∃ u : List _, u.length ≤ a ∧ G.Walk D u g h := by simp only [Joined, walk_iff, exists_and_left]

namespace Walk

theorem left (m : f⁻¹ * g ∈ G.I D) (p : G.Walk D u g h) : G.Walk D u f h := by
  induction u generalizing f g with
  | nil => simpa [Walk, mul_assoc] using mul_mem m p
  | cons s u ih =>
    obtain ⟨c, p⟩ := p
    obtain ⟨d, j, m, e⟩ := G.exists_affineRootSL2_mul_iwahori D s m c
    exact ⟨d, ih (by rwa [_root_.mul_inv_rev, mul_assoc, ← mul_assoc f⁻¹, e, inv_mul_cancel_left]) p⟩

theorem trans (p : G.Walk D u f g) (q : G.Walk D w g h) : G.Walk D (u ++ w) f h := by
  induction u generalizing f with
  | nil => exact q.left p
  | cons s u ih => exact Exists.imp (fun _ => ih) p

theorem symm (p : G.Walk D u g h) : G.Walk D u.reverse h g := by
  induction u generalizing g with
  | nil => simpa [Walk] using (G.I D).inv_mem p
  | cons s u ih => obtain ⟨m, p⟩ := p; rw [List.reverse_cons]; exact (ih p).trans ⟨m⁻¹, by simp [Walk]⟩

theorem joined (p : G.Walk D u g h) (l : u.length ≤ a := by omega) : G.Joined D a g h := joined_iff.2 ⟨u, l, p⟩

end Walk

namespace Joined

theorem of_mem (m : g⁻¹ * h ∈ G.I D) : G.Joined D 0 g h := Walk.joined (u := []) m le_rfl

variable (p : G.Joined D a f g)
include p

theorem mono (l : a ≤ b) : G.Joined D b f g := have ⟨u, μ, h, m⟩ := p; ⟨u, μ, h.trans l, m⟩
theorem mul (h) : G.Joined D a (h * f) (h * g) := by simpa [Joined, mul_assoc] using p
theorem symm : G.Joined D a g f := have ⟨_, l, p⟩ := joined_iff.1 p; p.symm.joined (by simpa)

theorem trans (q : G.Joined D b g h) : G.Joined D (a + b) f h :=
  have ⟨_, _, p⟩ := joined_iff.1 p; have ⟨_, _, q⟩ := joined_iff.1 q; (p.trans q).joined (by simp; omega)

theorem within : D.Within (G.stride * a) (f⁻¹ * g) := by
  obtain ⟨u, μ, l, m⟩ := p
  simpa [mul_assoc] using ((G.within_chain D u μ u.length).mono (Nat.mul_le_mul_left _ l)).mul (within_of_mem m)

end Joined

variable (G D w) in
theorem exists_steps {J : Type} (r : J → SL(2, Δ)) (all : ∀ m : SL(2, Δ), ∃ j, D.t ∣ r j 0 0 * m 1 0 - r j 1 0 * m 0 0) (μ : Gal Δ) :
    ∀ i ∈ G.I D, ∃ c : ℕ → J, ∀ j ≤ w.length, (G.chain D w (fun i => r (c i)) j)⁻¹ * (i * G.chain D w μ j) ∈ G.I D := by
  induction w generalizing μ with intro i m
  | nil => exact ⟨fun _ => (all 1).choose, by simpa⟩
  | cons s w ih =>
    obtain ⟨d, i', m', e⟩ := G.exists_affineRootSL2_mul_iwahori D s m (μ 0)
    obtain ⟨j, h⟩ := all d
    obtain ⟨c, h⟩ := ih (fun i => μ (i + 1)) _ (mul_mem ((G.affineRootSL2_mem_iwahori_iff D s (m := (r j)⁻¹ * d)).2
      (by rw [SL2.mul_apply]; simpa [adjugate_fin_two, neg_add_eq_sub])) m')
    refine ⟨(Nat.casesOn · j c), ?_⟩
    rintro (_ | j) l
    · simpa
    rw [chain_first, chain_first, ← mul_assoc i, e]
    simpa [mul_assoc] using h j (by simpa using l)

theorem walk_affLift (u : List C.Node) : G.Walk D u 1 (G.affLift D (u.map Node.refl).prod) := by
  induction u using List.reverseRec with
  | nil => simpa [Walk] using G.affLift_one D
  | append_singleton u s ih =>
    obtain ⟨z, e⟩ := G.affLift_mul_weyl D s.aff (u.map Node.refl).prod
    exact ih.trans ⟨SL2.weyl, by simpa [Walk, e] using G.affTorus_mem D z⟩

variable (G) in
theorem exists_joined (c : ℕ) : ∃ N, ∀ (Δ L : Type) [CommRing Δ] [CommRing L] [Algebra Δ L] (D : Disc Δ L) [D.IsField],
    ∀ g ∈ G.scheme L, D.Within c g → G.Joined D N 1 g := by
  have inj : Function.Injective fun w : C.AffWeyl => (fun a => G.wt a ⬝ᵥ w.shift, w.lin) := fun v w e => AffWeyl.ext (funext fun i => by
    simpa using congr($(LinearMap.ext_on_range (f := (dotProductBilin ℤ ℤ).flip v.shift) (g := (dotProductBilin ℤ ℤ).flip w.shift) G.span_wt
      (congrFun congr($e.1))) (Pi.single i 1))) congr($e.2)
  obtain ⟨N, le⟩ := ((((Set.Finite.pi' fun _ : n => Set.finite_Icc (-c : ℤ) c).prod Set.finite_univ).preimage inj.injOn).image AffWeyl.length).bddAbove
  refine ⟨N, fun Δ L _ _ _ D _ g m p => ?_⟩
  obtain ⟨w, i, hi, j, hj, rfl⟩ : ∃ w, G.InCell D (G.I D) w g := ⟨_, G.inCell_pos D m⟩
  have lift := G.lift_mem_hyper D w.lin
  have q : D.Within c (G.cochar w.shift D.τ) := by
    simpa [mul_assoc, affLift] using (((within_of_mem hi).inv.mul p).mul (within_of_mem hj).inv).mul
      (Disc.Within.inv ⟨((G.mem_hyper D).1 lift).2, ((G.mem_hyper D).1 (inv_mem lift)).2⟩)
  obtain ⟨u, e, l⟩ := w.exists_reduced
  refine (((e ▸ walk_affLift u).joined (l.trans_le (le ⟨w, ⟨fun a => ⟨?_, ?_⟩, trivial⟩, rfl⟩))).mul i |> (Joined.of_mem (by simpa)).trans).trans
    (.of_mem (by simpa [mul_assoc])) |>.mono (by omega)
  · exact D.zpow_mem_iff.1 (by simpa [cochar] using q.1 a a)
  · exact neg_le_neg_iff.1 (D.zpow_mem_iff.1 (by simpa [cochar, ← map_inv, -coe_units_inv] using q.2 a a))

variable (G) in
theorem _root_.ArthurParameters.Carrier.exists_small (c : ℕ) : ∃ N, ∀ 𝔊 : Ground, ∀ g ∈ G.scheme (𝔊.L 𝔊.k), (𝔊.disc 𝔊.k).Within c (g⁻¹ * 𝔊.σ g) →
    ∃ γ ∈ G.points 𝔊.F.K, G.Joined (𝔊.disc 𝔊.k) N (𝔊.const _ γ) g := (G.exists_joined (c * G.spread)).imp fun N h 𝔊 g m p => by
  obtain ⟨γ, mem, g, rfl, q⟩ := (𝔊.isFrobenius 𝔊.k).exists_near G m p.1
  exact ⟨γ, mem, by simpa using! (h _ _ _ g ((mul_mem_cancel_left (G.map_mem_scheme _ (G.points_le_scheme mem))).1 m) q).mul (𝔊.const _ γ)⟩

end ArthurParameters.Chevalley
