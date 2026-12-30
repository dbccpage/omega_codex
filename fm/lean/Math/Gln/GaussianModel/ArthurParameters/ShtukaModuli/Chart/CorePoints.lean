import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.ConeShtuka
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.UniversalGerm

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open Twisted

namespace Side
variable (S : Side G 𝔊 w) {γ : G.points 𝔊.F.K} {m m' : Gal 𝔊.k} {z z' : Path 𝔊.k 𝔖}

variable (γ m z) in
structure Lies : Prop where
  core : G.last S.word (S.F.gal m) ∈ G.I (loop 𝔊.k)
  close : ∀ j ≤ w.length, ∃ g, Close G 𝔊 (G.stride * (4 * 𝔖.radius)) ((𝔊.const _ γ)⁻¹ * z.ch j) g ∧ (S.ch m 1 j)⁻¹ * g ∈ G.I (loop 𝔊.k)

theorem lies_path (b : Ball 𝔖) (e : b.γ = γ) {l} (h : Over G 𝔊 b.u w l) (core : G.last S.word (S.F.gal m) ∈ G.I (loop 𝔊.k))
    (same : ∀ j ≤ w.length, (S.ch m 1 j)⁻¹ * G.chamber (b.u ++ w) (l.map (frob 𝔊)) (b.u.length + j) ∈ G.I (loop 𝔊.k)) : S.Lies γ m (b.path h) :=
  ⟨core, fun j l => ⟨_, by
    rw [b.path_chamber, Ball.ch, e, inv_mul_cancel_left]
    exact (close_chamber ..).mono (Nat.mul_le_mul_left _ (by have := b.le; have := 𝔖.roomy; omega)), same j l⟩⟩

theorem exists_lies (h : (𝔊.const _ γ)⁻¹ * z.ch S.front.length ∈ G.I (𝔊.disc 𝔊.k)) : ∃ m, S.Lies γ m z := by
  have := S.lengths
  have short := 𝔖.short le_rfl
  obtain ⟨ν, p⟩ := exists_close_chain_bend G w z.μ
  replace p (j) (l : j ≤ w.length) : Close G 𝔊 (G.stride * w.length) (G.chain (𝔊.disc 𝔊.k) w z.μ j) (G.chain (loop 𝔊.k) w ν j) := by
    simpa using (p 0 j).mono (Nat.mul_le_mul_left _ l)
  obtain ⟨g, close⟩ : ∃ g, ∀ j ≤ w.length, Close G 𝔊 (G.stride * w.length + G.stride * w.length) ((𝔊.const _ γ)⁻¹ * z.ch j) (g * G.chain (loop 𝔊.k) w ν j) :=
    have ⟨g, q⟩ := exists_close h
    ⟨g * (G.chain (loop 𝔊.k) w ν S.front.length)⁻¹, fun j l => by
      simpa [z.ch_eq j, z.ch_eq S.front.length, mul_assoc] using (q.mul (p S.front.length (by omega)).inv).mul (p j l)⟩
  obtain ⟨a, back⟩ := G.exists_gallery (w := S.back) (fun j => g * G.chain (loop 𝔊.k) w ν (S.front.length + j)) ((close _ (by omega)).mem_loop (by omega) h)
    fun j l => ⟨ν (S.front.length + j), 1, one_mem _, by simp [← add_assoc, chain, link, ← S.eq, l, mul_assoc]⟩
  obtain ⟨b, front⟩ := G.exists_gallery (w := S.front) (fun j => (G.last S.back (a.map (frob 𝔊)))⁻¹ * g * G.chain (loop 𝔊.k) w ν j) (by
      have m := ((close _ le_rfl).σ.inv.mul (close 0 (by omega))).mem_loop (by omega) (by rw [z.frob]; simpa [Shtuka.ch, Shtuka.rel, mul_assoc] using z.mem)
      simpa [← this.1, map_chamber, mul_assoc] using (G.I _).mul_mem ((Loop.maps (frob 𝔊)).mem_group G (back _ le_rfl)) m)
    fun j l => ⟨ν j, 1, one_mem _, by simp [chain, link, ← S.eq, List.getElem?_append_left l, l, mul_assoc]⟩
  let m : Gal 𝔊.k := fun j => if j < S.back.length then a j else b (j - S.back.length)
  have first {j} (l : j ≤ S.back.length) : G.chamber S.word m j = G.chamber S.back a j :=
    G.chamber_congr fun i k => by simp [← S.word_eq, m, List.getElem?_append_left (k.trans_le l), k.trans_le l]
  have second (j) : G.chamber S.word (S.F.gal m) (S.back.length + j) = G.last S.back (a.map (frob 𝔊)) * G.chamber S.front b j := by
    refine (congrArg (G.chamber · _ _) S.word_eq).symm.trans ((G.chamber_append ..).trans (congrArg₂ _ (G.chamber_congr fun i k => ⟨rfl, ?_⟩)
      (G.chamber_congr fun i k => ⟨rfl, ?_⟩))) <;> obtain e | e := S.twist
    · simp [e] at k
    · ext; simp [Twist.gal, ← e.1, e.2, k, m]
    · simp [S.F.gal_eq e.2, m]
    · simp [Twist.gal, ← e.1, m]
  have core : G.last S.word (S.F.gal m) ∈ G.I (loop 𝔊.k) := by
    rw [last, this.2.1, second]; simpa [mul_assoc] using mul_mem (back 0 (by omega)) (inv_mem (front _ le_rfl))
  refine ⟨m, core, fun j l => ⟨_, (close j l).mono (by rw [mul_left_comm]; omega), ?_⟩⟩
  obtain k | k := le_total j S.front.length
  · simpa [S.rotated_chamber_eq_of_le_front_length k, second, mul_assoc] using front j k
  · rw [S.rotation_chamber_back k, first (by omega)]; simpa [k, mul_assoc] using mul_mem (inv_mem core) (back (j - S.front.length) (by omega))

namespace Lies
variable {S} (h : S.Lies γ m z) (h' : S.Lies γ m' z')
include h

theorem front : (𝔊.const _ γ)⁻¹ * z.ch S.front.length ∈ G.I (𝔊.disc 𝔊.k) :=
  have ⟨_, close, m⟩ := h.close S.front.length (by have := S.lengths; omega)
  (close.mem_iff (𝔖.lt (by omega))).2 (by simpa [S.rotated_chamber_eq_of_le_front_length le_rfl, ← S.lengths.2.1] using mul_mem h.core m)

include h'

theorem moves_iff {δ} (mem : δ ∈ 𝔖.Γ) : z.Moves δ z' ↔ δ = 1 ∧ ∀ j ≤ w.length, (S.ch m 1 j)⁻¹ * S.ch m' 1 j ∈ G.I (loop 𝔊.k) := by
  refine (and_iff_right_of_imp (a := δ = 1) fun p => 𝔖.deep δ mem γ γ.2 ((within_of_mem (G := G) ?_).mono (Nat.zero_le _))).symm.trans
    (and_congr_right fun e => forall₂_congr fun j l => ?_)
  · simpa [mul_assoc] using mul_mem (mul_mem h'.front (inv_mem (p S.front.length (by have := S.lengths; omega)))) (inv_mem h.front)
  obtain ⟨⟨g, a, p⟩, g', b, q⟩ := And.intro (h.close j l) (h'.close j l)
  have := (a.inv.mul b).mem_iff (by rw [← mul_add]; exact 𝔖.lt (by omega))
  rw [← mul_mem_cancel_left p, ← mul_mem_cancel_right (inv_mem q)] at this
  simpa [e, mul_assoc] using this

end Lies

def point (h : G.last S.word (S.F.gal m) ∈ G.I (loop 𝔊.k)) : S.Near 𝔊.k := ⟨m, ⊥, Ideal.isRadical_bot, S.core_iff.2 ((Loop.maps _).mem_group G h)⟩

namespace Near
variable {S} [𝔖.Wide] (𝔖 γ)

def path (x : S.Near 𝔊.k) : Path 𝔊.k 𝔖 := (x.family 𝔖 γ).at (.id _ _) (Family.le_ker ..)

theorem lies (x : S.Near 𝔊.k) : S.Lies γ x.m (x.path 𝔖 γ) := by
  have core := S.F.core_iff.1 fun l => (x.family 𝔖 γ).le_ker (.id _ _) (x.core (Ideal.subset_span ⟨l, rfl⟩))
  have p : x.p = 1 := x.birkhoff.unique ⟨one_mem _, by simpa using core⟩
  have β : (x.lift 𝔖).β = 1 := by simpa using! (x.cong_β 𝔖 (.id _ _) (by rw [p, map_one])).map_eq
  refine ⟨core, fun j l => ⟨S.ch x.m x.p 0 * G.chamber w x.bases.l j, ?_, p ▸ x.bases.scaled.mem l⟩⟩
  simpa [path, Bases.family_chamber, β] using (x.bases.close_chamber₂ l).mono (c' := G.stride * (4 * 𝔖.radius)) (by have := 𝔖.short le_rfl; rw [mul_left_comm]; omega)

end Near
end Side
end ArthurParameters.Carrier
