import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

namespace PadicSections
namespace G

variable {G : Type} [Group G] [TopologicalSpace G]

def freeT8DegHom {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) (n : ℕ+) : G →* Multiplicative (ZMod n) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd ((deg g).1 n)) (fun g h => by
    simp only [(hd n).1 g h, ofAdd_add])

theorem freeT8DegHom_apply {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) (n : ℕ+) (g : G) :
    freeT8DegHom hd n g = Multiplicative.ofAdd ((deg g).1 n) := rfl

theorem freeT8_deg_pow {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) (n : ℕ+) (g : G) (k : ℕ) :
    (deg (g ^ k)).1 n = (k : ZMod n) * (deg g).1 n := by
  have h := map_pow (freeT8DegHom hd n) g k
  rw [freeT8DegHom_apply, freeT8DegHom_apply, ← ofAdd_nsmul] at h
  rw [← nsmul_eq_mul]; exact Multiplicative.ofAdd.injective h

theorem freeT8_deg_inv {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) (n : ℕ+) (g : G) :
    (deg g⁻¹).1 n = - (deg g).1 n := by
  have h := map_inv (freeT8DegHom hd n) g
  rw [freeT8DegHom_apply, freeT8DegHom_apply, ← ofAdd_neg] at h
  exact Multiplicative.ofAdd.injective h

theorem freeT8_deg_one {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) (n : ℕ+) :
    (deg (1 : G)).1 n = 0 := by
  have h := map_one (freeT8DegHom hd n)
  rw [freeT8DegHom_apply] at h
  exact Multiplicative.ofAdd.injective h

theorem freeT8_mem_ker {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) (n : ℕ+) (g : G) :
    g ∈ (freeT8DegHom hd n).ker ↔ (deg g).1 n = 0 := by
  rw [MonoidHom.mem_ker, freeT8DegHom_apply]
  exact ⟨fun h => Multiplicative.ofAdd.injective h, fun h => by rw [h]; rfl⟩

theorem freeT8_zmod_kill {m n : ℕ} [NeZero n] (hmn : m ∣ n) (z d : ZMod n)
    (hz : ZMod.castHom hmn (ZMod m) z = 0) (hd : (m : ZMod n) * d = 0) : z * d = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨t, ht⟩ := hz
  have hz' : z = ((m * t : ℕ) : ZMod n) := by rw [← ht, ZMod.natCast_zmod_val]
  rw [hz', Nat.cast_mul, mul_comm (m : ZMod n), mul_assoc, hd, mul_zero]

theorem freeT8_deg_epow {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) {x y : G} {a : ProfiniteInteger}
    (h : IsProfinitePow x a y) (n : ℕ+) : (deg y).1 n = a.1 n * (deg x).1 n := by
  set f := freeT8DegHom hd n with hf
  have hO : IsOpen ((f.ker : Subgroup G) : Set G) := by
    have e : ((f.ker : Subgroup G) : Set G) = {g | (deg g).1 n = 0} := by
      ext g; exact freeT8_mem_ker hd n g
    rw [e]; exact (hd n).2
  have hpos : 0 < f.ker.index := by
    rw [Subgroup.index_ker]; exact Nat.card_pos
  have hdvd : f.ker.index ∣ (n : ℕ) := by
    rw [Subgroup.index_ker]
    have h1 := Subgroup.card_subgroup_dvd_card f.range
    have h2 : Nat.card (Multiplicative (ZMod (n : ℕ))) = n := Nat.card_zmod n
    rwa [h2] at h1
  obtain ⟨k, hk, hmem⟩ := h f.ker ⟨hO, inferInstance⟩ hpos
  rw [freeT8_mem_ker, (hd n).1, freeT8_deg_inv hd, freeT8_deg_pow hd] at hmem
  have hm : ((f.ker.index : ℕ) : ZMod n) * (deg x).1 n = 0 := by
    have h3 := Subgroup.pow_index_mem f.ker x
    rwa [freeT8_mem_ker, freeT8_deg_pow hd] at h3
  have hc := a.2 ⟨f.ker.index, hpos⟩ n hdvd
  have hz : ZMod.castHom hdvd (ZMod f.ker.index) ((k : ZMod n) - a.1 n) = 0 := by
    rw [map_sub, map_natCast]; erw [hc]; exact sub_eq_zero.mpr hk
  have h4 := freeT8_zmod_kill hdvd _ _ hz hm
  linear_combination h4 - hmem

theorem compatibleFamily_eq_zero_of_natCast_mul_eq_zero (m : ℕ) (hm : 0 < m) (s : ∀ n : ℕ+, ZMod n)
    (hs : ∀ (p q : ℕ+) (h : (p : ℕ) ∣ q), ZMod.castHom h (ZMod p) (s q) = s p)
    (h : ∀ n : ℕ+, (m : ZMod n) * s n = 0) (n : ℕ+) : s n = 0 := by
  set q : ℕ+ := ⟨m * n, Nat.mul_pos hm n.pos⟩ with hqd
  have hq : (n : ℕ) ∣ (q : ℕ) := Dvd.intro_left m rfl
  rw [← hs n q hq]
  have h1 := h q
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  rw [← ZMod.natCast_zmod_val (s q), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h1
  have h2 : m * (n : ℕ) ∣ m * (s q).val := h1
  exact Nat.dvd_of_mul_dvd_mul_left hm h2

theorem freeT8_cancel {u v t t' : ProfiniteInteger} {m : ℕ} (hm : 0 < m) (huv : ∀ n, u.1 n * v.1 n = m)
    (h : ∀ n, t.1 n * v.1 n = t'.1 n * v.1 n) : t = t' := by
  have key := compatibleFamily_eq_zero_of_natCast_mul_eq_zero m hm (fun n => t.1 n - t'.1 n) (fun p q hpq => by
      simp only [map_sub, t.2 p q hpq, t'.2 p q hpq]) (fun n => by
      rw [← huv n]; linear_combination (u.1 n) * h n)
  exact Subtype.ext (funext fun n => sub_eq_zero.mp (key n))

end G
end PadicSections
