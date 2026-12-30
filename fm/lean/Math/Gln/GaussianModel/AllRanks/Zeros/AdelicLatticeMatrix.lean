import Gln.GaussianModel.AllRanks.Zeros.NearbyLabels
import Gln.GaussianModel.AllRanks.Chain.AdelicBalls

noncomputable section
namespace Grand.Zero
open Matrix MeasureTheory Filter Topology 𝔸
open scoped SchwartzMap
variable {n k r M : ℕ} {N : Window} {g : Mat n}

theorem exists_liftGL (u : GL (Fin n) (ZMod N.size)) : ∃ l : GL (Fin n) Zhat, GeneralLinearGroup.map N.residue l = u := by
  have : CompactSpace Zhat := isCompact_iff_compactSpace.1 isCompact_Zhat
  choose s hs using ZMod.ringHom_surjective N.residue
  obtain ⟨a, ha⟩ : ∃ a, N.residue.mapMatrix a = u.1 := ⟨u.1.map s, by ext; simp [hs]⟩
  have c : IsClosed {x : Zhat | N.residue x = 1} := by
    convert (AddSubgroup.isClosed_of_isOpen _ ((multiples N.size).isOpen_of_mem_nhds (hasBasis_multiples.mem_of_mem N.size_ne_zero))).preimage
      (f := fun x : Zhat => (x - 1).1) (by fun_prop) using 1
    ext x
    exact Iff.trans (by simp [sub_eq_zero]) N.residue_eq_zero
  obtain ⟨e, ⟨o, b, m⟩, i⟩ := exists_idempotent_in_compact_subsemigroup (fun _ => by fun_prop) ({x | N.residue x = 1} ∩ Set.range (a.det * ·))
    ⟨a.det * s u⁻¹.1.det, (map_mul ..).trans (by rw [RingHom.map_det, hs, ha, ← det_mul, u.mul_inv, det_one]), s u⁻¹.1.det, rfl⟩ ((isCompact_range (by fun_prop)).inter_left c)
    fun x ⟨p, b, m⟩ y ⟨q, _⟩ => ⟨(map_mul ..).trans (by rw [p.out, q.out, mul_one]), b * y, m ▸ (mul_assoc ..).symm⟩
  have : (e • a + (1 - e) • 1) * ((e * b) • a.adjugate + (1 - e) • 1) = 1 := by
    simp only [add_mul, mul_add, smul_mul_smul, mul_adjugate, mul_one, one_mul]
    match_scalars <;> grind
  refine ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, ?_⟩
  ext
  simp [o.out, ← ha]

def liftGL (u : GL (Fin n) (ZMod N.size)) : GL (Fin n) Zhat := (exists_liftGL u).choose

@[simp] theorem map_liftGL (u : GL (Fin n) (ZMod N.size)) : GeneralLinearGroup.map N.residue (liftGL u) = u := (exists_liftGL u).choose_spec

def adelic (g : Mat n) (l : GL (Fin n) Zhat) : Matrix (Fin n) (Fin n) 𝔸 := of fun i j => (g i j, (l.1 i j).1)

theorem adelic_mul_apply (g : Mat n) (l) (X : Matrix (Fin n) (Fin k) 𝔸) (i c) :
    (adelic g l * X) i c = (∑ j, g i j * (X j c).1, ∑ j, (l.1 i j).1 * (X j c).2) := by
  ext <;> simp [mul_apply, adelic, Prod.fst_sum, Prod.snd_sum]

end Grand.Zero
