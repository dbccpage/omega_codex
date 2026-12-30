import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Defs
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.GalleryScaling

attribute [-simp] zsmul_eq_mul nsmul_eq_mul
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
variable (S : Side G 𝔊 w) {m m' : Gal T} {p p' : GL n T⸨X⸩} {j : ℕ}

theorem lengths : w.length = S.front.length + S.back.length ∧ S.word.length = S.back.length + S.front.length ∧ S.back.length ≤ S.F.len :=
  ⟨by rw [← List.length_append, S.eq], by rw [← List.length_append, S.word_eq], by obtain h | h := S.twist <;> simp [h]⟩

def rotate : Fin w.length ≃ Fin S.word.length where
  toFun j := ⟨if j < S.front.length then S.back.length + j else j - S.front.length, by have := S.lengths; split <;> omega⟩
  invFun j := ⟨if j < S.back.length then S.front.length + j else j - S.back.length, by have := S.lengths; split <;> omega⟩
  left_inv j := by ext; have := S.lengths; dsimp only; split_ifs <;> omega
  right_inv j := by ext; have := S.lengths; dsimp only; split_ifs <;> omega

def turn : (Fin w.length → ℤ) →+ Fin S.word.length → ℤ := .mk' (· ∘ S.rotate.symm) fun _ _ => rfl

theorem getElem_word_back_length_add (l : j < S.front.length) {a b} : S.word[S.back.length + j]'a = w[j]'b := by
  obtain ⟨_, _, _, rfl, rfl, _, _⟩ := S; simp [List.getElem_append_left l]

theorem getElem_back (l : S.front.length ≤ j) {a b} : S.word[j - S.front.length]'a = w[j]'b := by
  obtain ⟨_, _, _, rfl, rfl, _, _⟩ := S
  exact (List.getElem_append_left (by simp at b l ⊢; omega)).trans (List.getElem_append_right l).symm

theorem map_rotation_chamber {U : Type} [CommRing U] [Algebra 𝔊.k U] (f : T →+* U) : .map (Loop.map f) (S.ch m p j) = S.ch (m.map f) (.map (Loop.map f) p) j := by
  simp [ch, map_chamber, Twist.map_gal]

theorem rotated_chamber_eq_of_le_front_length (l : j ≤ S.front.length) : S.ch m p j = G.chamber S.word (S.F.gal m) (S.back.length + j) := by simp [ch, l]

theorem rotation_chamber_back (l : S.front.length ≤ j) : S.ch m p j = p * G.chamber S.word m (j - S.front.length) * (p⁻¹ * G.last S.word (S.F.gal m)) := by
  rw [ch, ← chamber_min (_ + j), min_eq_right (by have := S.lengths; omega), mul_assoc]

theorem rotation_chamber_zero : S.ch m p 0 = .map (Loop.map (frob 𝔊)) (G.chamber S.word m S.back.length) := by
  rw [S.rotated_chamber_eq_of_le_front_length (Nat.zero_le _), add_zero, chamber_gal _ S.lengths.2.2]
  obtain h | h := S.twist
  · simp [h]
  · ext; simp [h.2]

variable (h : G.Birkhoff (G.last S.word (S.F.gal m)) p) (h' : G.Birkhoff (G.last S.word (S.F.gal m')) p')

include h in
theorem exists_gallery : ∃ l, Scaled G w (S.ch m p) (S.ch m p 0 * G.chamber w l ·) 1 := by
  refine (exists_gallery_plus (fun j l => ?_) le_rfl).imp fun _ => scaled_one
  have := S.lengths
  obtain k | k := lt_or_ge j S.front.length
  · exact ⟨S.F.gal m (S.back.length + j), 1, one_mem _, by
      rw [S.rotated_chamber_eq_of_le_front_length k, S.rotated_chamber_eq_of_le_front_length k.le, Nat.add_succ, G.chamber_succ _ _ (by omega), S.getElem_word_back_length_add k (b := l)]; simp⟩
  · exact ⟨m (j - S.front.length), _, inv_mem h.plus, by
      rw [S.rotation_chamber_back k, S.rotation_chamber_back (k.trans j.le_succ), Nat.succ_sub k, G.chamber_succ _ _ (by omega), S.getElem_back k (b := l)]; group⟩

include h in
theorem scaled {χ} (same : S.F.tower.Same S.word.length (rescale S.F χ m) m') :
    Scaled G w (S.ch m p) (S.ch m' p) (fun j => (χ.val_isUnit (Pi.single (S.rotate j) 1)).unit) := by
  have := S.lengths
  have first {j} (l : j ≤ S.back.length) : Torus G ((G.chamber S.word m j)⁻¹ * G.chamber S.word m' j) (shiftAt S.word (χ.compAddMonoidHom (plain _ _)) j) := by
    simpa [chamber_rescale S.F χ (l.trans this.2.2), mul_assoc] using (torus_loopTorus (shiftAt S.word (χ.compAddMonoidHom (plain _ _)) j)).mul
      (hasTorus_one (mem_proUnipotentIwahori (same.mono (j := j) (by omega)) (by omega)))
  let y := shiftAt S.word ((χ.compAddMonoidHom (plain _ _)).compAddMonoidHom S.F.deg)
  have second {j} (l : j ≤ S.word.length) : Torus G ((G.chamber S.word (S.F.gal m) j)⁻¹ * G.chamber S.word (S.F.gal m') j) (y j) := by
    simpa [chamber_gal_rescale, mul_assoc, y] using (torus_loopTorus (y j)).mul (hasTorus_one (gal_mem_proUnipotentIwahori (same.mono l)))
  have single (j : Fin S.word.length) : plain ((ι → ℤ) × ℤ) _ (Pi.single j.1 1, 0) = Pi.single j 1 := by ext; simp [plain, Pi.single_apply, Fin.ext_iff]
  refine ⟨fun j => shiftAt S.word (χ.compAddMonoidHom (plain _ _)) (j - S.front.length) * y (S.back.length + min j S.front.length), fun j l => ?_, fun j => ?_⟩
  · obtain k | k := le_total j S.front.length
    · simpa [S.rotated_chamber_eq_of_le_front_length k, k, show shiftAt S.word (χ.compAddMonoidHom (plain _ _)) 0 = 1 by ext; simp [shiftAt, charDeg, plain, ← Pi.zero_def]]
        using second (j := S.back.length + j) (by omega)
    · obtain ⟨z, t⟩ := exists_hasTorus PowerSeries.constantCoeff h.plus
      have r := ((t.inv.mul (first (j := j - S.front.length) (by omega))).mul t).mul (second le_rfl)
      rw [inv_mul_cancel_comm] at r
      simpa [S.rotation_chamber_back k, k, ← this.2.1, mul_assoc] using r
  dsimp only
  obtain k | k := lt_or_ge j.1 S.front.length
  · rw [Nat.sub_eq_zero_of_le k, Nat.sub_eq_zero_of_le k.le, min_eq_left k, min_eq_left k.le, mul_assoc]
    refine congrArg _ ((shiftAt_succ _ (j := S.back.length + j) (by omega)).trans ?_)
    rw [S.getElem_word_back_length_add k (b := j.2)]; congr! 4
    rw [← single]; simp only [AddChar.compAddMonoidHom_apply]; congr 2
    ext i <;> obtain e | e := S.twist <;> simp +contextual [rotate, k, Twist.deg, e, Pi.single_apply]
    intro; simp [show i ≠ S.F.len + j by omega]
  · rw [min_eq_right k, min_eq_right (k.trans (Nat.le_succ _)), Nat.succ_sub k, shiftAt_succ _ (by omega), S.getElem_back k (b := j.2), mul_right_comm]
    congr! 4
    simp [← single, rotate, k.not_gt]

include h in
theorem birkhoff {χ} (same : S.F.tower.Same S.word.length (rescale S.F χ m) m') : G.Birkhoff (G.last S.word (S.F.gal m')) p :=
  ⟨h.minus, by
    simpa [S.rotated_chamber_eq_of_le_front_length le_rfl, ← S.lengths.2.1, mul_assoc] using mul_mem h.plus ((S.scaled h same).mem (j := S.front.length) (by have := S.lengths; omega))⟩

include h h' in
theorem exists_rescale (same : ∀ j ≤ w.length, (S.ch m p j)⁻¹ * S.ch m' p' j ∈ G.I (loop T)) : ∃ χ, S.F.tower.Same S.word.length (rescale S.F χ m) m' := by
  have := S.lengths
  obtain rfl : p = p' := Birkhoff.unique ⟨h.minus, by
    simpa [S.rotated_chamber_eq_of_le_front_length le_rfl, ← this.2.1, mul_assoc] using mul_mem h.plus (same S.front.length (by omega))⟩ h'
  have back : G.SameChambers S.word m m' S.back.length := fun j l => by
    simpa [S.rotation_chamber_back (Nat.le_add_right ..), mul_assoc] using mul_mem (mul_mem h.plus (same (S.front.length + j) (by omega))) (inv_mem h'.plus)
  have all : G.SameChambers S.word (S.F.gal m) (S.F.gal m') S.word.length := fun j l => by
    obtain k | k := le_total j S.back.length
    · simpa [chamber_gal _ (k.trans this.2.2)] using! (Loop.maps S.F.frob).mem_group G (back j k)
    · obtain ⟨j, rfl⟩ := Nat.le.dest k
      simpa [S.rotated_chamber_eq_of_le_front_length (j := j) (by omega)] using same j (by omega)
  refine Twisted.exists_rescale ?_ all
  obtain e | e := S.twist
  exacts [fun j l => by simpa [S.F.gal_eq e.2] using all j (l.trans S.F.len_le), e.1 ▸ back]

theorem prod_rotate (χ : AddChar _ T) (e) : (∏ j, (χ.val_isUnit (Pi.single (S.rotate j) 1)).unit ^ e j).1 = χ (S.turn e) := by
  rw [← Finset.univ_sum_single (S.turn e), ← S.rotate.sum_comp, Units.coe_prod]
  exact .trans (Finset.prod_congr rfl fun j _ => (unit_zpow ..).trans (congrArg χ (by simp [turn, ← Pi.single_smul]; rfl))) (map_prod χ.toMonoidHom
    (fun i => .ofAdd (Pi.single (S.rotate i) (S.turn e (S.rotate i)))) _).symm

end Side
end ArthurParameters.Carrier
