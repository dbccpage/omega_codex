import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CharacterTransfer.InvariantCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative PadicInt
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d : Cusp₂ S} {n : ℕ} {y z : P}
theorem cuspGenerator_smul_eq_conj (m : y ∈ O) (c : Cusp₂ S) : gn O (y • c) = y * gn O c * y⁻¹ := by
  have e : O.map (MulAut.conj y).toMonoidHom = O := le_antisymm (by rintro _ ⟨x, u, rfl⟩; exact mul_mem (mul_mem m u) (inv_mem m))
    fun x u => ⟨y⁻¹ * x * y, mul_mem (mul_mem (inv_mem m) u) m, by simp [mul_assoc]⟩
  have := Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj y).toMonoidHom) O (Subgroup.zpowers (c.1 1)) (MulAut.conj y).injective
  rw [e, MonoidHom.map_zpowers] at this
  rw [gn, gn, ← this, ← conj_pow]; rfl
variable (k : LayerProperties S O)
include k
theorem conj_mem_coveringSubgroup (m : y ∈ O) (u : z ∈ sb O a b n) : y * z * y⁻¹ ∈ sb O a b n :=
  (k.mem _ _ _ _).2 ⟨mul_mem (mul_mem m (coveringSubgroup_le n u)) (inv_mem m), by rw [additive_map_conj_eq₄ (k.ps a b).2.1 m (coveringSubgroup_le n u)]; exact ((k.mem _ _ _ _).1 u).2⟩
theorem pow_prime_pow_mem_coveringSubgroup (m : y ∈ O) : y ^ p ^ n ∈ sb O a b n := (k.mem _ _ _ _).2 ⟨pow_mem m _, by rw [l2_pow (k.ps a b).2.1 m]; simp⟩
variable (t : ¬ SameCuspClass O a b)
include t
theorem l2_a (j : ℕ) : ps O a b (gn O a ^ j) = j := by simp [l2_pow (k.ps a b).2.1 (k.gm a), (k.ps a b).2.2, dv, t, SameCuspClass.rfl]
theorem l2_b (j : ℕ) : ps O a b (gn O b ^ j) = -j := by simp [l2_pow (k.ps a b).2.1 (k.gm b), (k.ps a b).2.2, dv, mt SameCuspClass.symm t, SameCuspClass.rfl]
theorem l2_d (m : y ∈ O) (j : ℕ) : ps O a b (y * (gn O a ^ j)⁻¹) = ps O a b y - j := by
  rw [(k.ps a b).2.1 _ m _ (inv_mem (pow_mem (k.gm a) _)), (k.ps a b).inv (pow_mem (k.gm a) _), l2_a k t, sub_eq_add_neg]
theorem l2_s (m : y ∈ O) : ∃ j < p ^ n, y * (gn O a ^ j)⁻¹ ∈ sb O a b n :=
  ⟨_, appr_lt (ps O a b y) n, (k.mem _ _ _ _).2 ⟨mul_mem m (inv_mem (pow_mem (k.gm a) _)), by rw [l2_d k t m]; exact Ideal.mem_span_singleton.1 (appr_spec n _)⟩⟩
omit t in
theorem l2_inj (s : ThreeDistinctCuspClasses O a b c) {i j : Fin (p ^ n)} (h : SameCuspClass (sb O a b n) (gn O a ^ i.1 • c) (gn O a ^ j.1 • c)) : i = j := by
  have g := fun j : ℕ => pow_mem (k.gm a) j
  rw [show gn O a ^ i.1 • c = (gn O a ^ i.1 * (gn O a ^ j.1)⁻¹) • gn O a ^ j.1 • c by rw [mul_smul, inv_smul_smul], k.sameCuspClass_smul_iff_pow_dvd (s.cl ⟨_, g _, rfl⟩) n (mul_mem (g _) (inv_mem (g _))),
    l2_d k s.1 (g _), l2_a k s.1, show ((i.1 : ℤ_[p]) - j.1) = ((i.1 - j.1 : ℤ) : ℤ_[p]) by simp, pow_p_dvd_int_iff] at h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (by simpa using h)) j.2 i.2).symm
theorem l2_tr [IsTopologicalGroup P] {e : Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]} (h : IsCuspCharacter (sb O a b n) e ψ) : ∃ (e' : Cusp₂ S → ℤ_[p]) (Ψ : P → ℤ_[p]), IsCuspCharacter O e' Ψ ∧ e' a = p ^ n * e a ∧ e' b = p ^ n * e b ∧
    ∀ c, ThreeDistinctCuspClasses O a b c → e' c = p ^ n * ∑ j : Fin (p ^ n), e (gn O a ^ j.1 • c) := by
  have g := fun j : ℕ => pow_mem (k.gm a) j
  let τ : P → ℤ_[p] := fun z => ∑ j ∈ Finset.range (p ^ n), ψ (gn O a ^ j * z * (gn O a ^ j)⁻¹)
  have A : ∀ x ∈ sb O a b n, ∀ y ∈ sb O a b n, τ (x * y) = τ x + τ y := fun x u y v => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← h.2.1 _ (conj_mem_coveringSubgroup k (g j) u) _ (conj_mem_coveringSubgroup k (g j) v)]; congr 1; group
  refine ⟨fun c => τ (gn O c ^ p ^ n), fun y => τ (y ^ p ^ n), ⟨?_, l2_add A (pow_prime_pow_mem_coveringSubgroup k (k.gm a)) (fun m _ u => conj_mem_coveringSubgroup k (g m) u)
    (l2_inv h.2.1 (pow_prime_pow_mem_coveringSubgroup k (k.gm a)) (fun _ u => conj_mem_coveringSubgroup k (k.gm a) u) fun _ => rfl) fun y m => (l2_s k t m).imp fun _ => And.right, fun _ => rfl⟩, ?_, ?_, fun c s => ?_⟩
  · exact continuousOn_finsetSum _ fun j _ => h.1.comp (f := fun y => gn O a ^ j * y ^ p ^ n * (gn O a ^ j)⁻¹) (by fun_prop) fun y m => conj_mem_coveringSubgroup k (g j) (pow_prime_pow_mem_coveringSubgroup k m)
  · rw [← h.2.2, ((k.ram a b n t a).2 fun x => x.2.1 .rfl).1]
    refine (Finset.sum_congr rfl (g := fun _ => ψ (gn O a ^ p ^ n)) fun j _ => ?_).trans (by simp)
    congr 1; group
  · rw [← h.2.2, ((k.ram a b n t b).2 fun x => x.2.2 .rfl).1]
    refine (Finset.sum_congr rfl (g := fun _ => ψ (gn O b ^ p ^ n)) fun j _ => ?_).trans (by simp)
    rw [← additive_map_conj_eq₄ h.2.1 (x := gn O a ^ j * gn O b ^ j) ((k.mem _ _ _ _).2 ⟨mul_mem (g j) (pow_mem (k.gm b) j), by
      rw [(k.ps a b).2.1 _ (g j) _ (pow_mem (k.gm b) j), l2_a k t, l2_b k t]; simp⟩) (pow_prime_pow_mem_coveringSubgroup k (k.gm b))]
    congr 1; group
  · have m : gn O c ∈ sb O a b n := (k.mem _ _ _ _).2 ⟨k.gm c, by rw [(k.ps a b).2.2, s.dv]; simp⟩
    show τ _ = _
    rw [l2_pow A m, nsmul_eq_mul, Nat.cast_pow, Fin.sum_univ_eq_sum_range (fun j => e (gn O a ^ j • c))]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← h.2.2, (k.ram a b n t _).1 (s.cl ⟨_, g j, rfl⟩), cuspGenerator_smul_eq_conj (g j)]
end ProPGrothendieck.AbsoluteGenusZero
