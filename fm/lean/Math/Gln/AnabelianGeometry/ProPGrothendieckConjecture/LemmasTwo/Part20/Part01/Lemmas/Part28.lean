import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.PullbackAlongGroupMap

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Module Function LinearMap ProPGrothendieck.AbsoluteGenusZero.N Polynomial
variable {p : ℕ} [Fact p.Prime] {G E X : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup X] [Module ℚ_[p] X] [FiniteDimensional ℚ_[p] X] {C : Cy p G E} {U : Submodule ℚ_[p] X} {ρ : G → End ℚ_[p] X} {D Z : End ℚ_[p] X}
  {t : (End ℚ_[p] E)ˣ} {L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)} {m r : ℕ} {S : Set ℕ} {d z : End ℚ_[p] U} {K : Fin r → Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)} (s5 : S5) (dn : (D ^ p ^ m) ^ p = 1) (zd : Commute Z D) (id : IndependenceExtendsToPadics L)
  (hH : ∀ σ ∈ C.H, Injective (ρ σ) ∧ Commute (ρ σ) D ∧ ∃ g : End ℚ_[p] U, (∀ v, (g v).1 = ρ σ v) ∧ ∀ j ∈ L, j ∘ₗ g = C.t σ ∘ₗ j) (d1 : ∀ v, (d v).1 = D v) (d2 : ∀ j ∈ L, j ∘ₗ d ∈ L) (z1 : ∀ v, (z v).1 = Z v) (tq : ∀ q, Commute t.1 (C.q q))
  (ki : iSupIndep K) (hK : ∀ i, K i ≤ L ∧ (∀ j ∈ K i, (∀ q, C.q q ∘ₗ j ∈ K i) ∧ j ∘ₗ d ∈ K i) ∧ ∃ x ∈ S, ∃ j ∈ K i, j ≠ 0 ∧ (∀ v : U, (D ^ p ^ m) v = v → j v = 0) ∧ j ∘ₗ z = t.1 ∘ₗ j ∘ₗ d ^ x)
include s5 dn zd id hH d1 d2 z1 tq ki hK
theorem s7_key {W : Submodule ℚ_[p] X} (le : W ≤ U) (hr : W = U ⊓ (D ^ p ^ m - 1).range) (g : G → End ℚ_[p] W) (δ ς : End ℚ_[p] W) (hg : ∀ σ ∈ C.H, ∀ v, (g σ v).1 = ρ σ v) (hδ : ∀ v, (δ v).1 = D v) (hς : ∀ v, (ς v).1 = Z v) :
    aeval δ (cyclotomic (p ^ (m + 1)) ℤ) = 0 ∧ ∃ N : Fin r → Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E), (∀ i, ∀ j ∈ N i, ∃ j' ∈ L, j = j' ∘ₗ Submodule.inclusion le) ∧ iSupIndep N ∧ IndependenceExtendsToPadics (⨆ i, N i) ∧
      ∀ i, N i ≠ ⊥ ∧ ∃ x ∈ S, ∀ j ∈ N i, j ∈ C.EquivariantMaps₂ g ∧ j ∘ₗ δ ∈ N i ∧ (∀ k, C.q k ∘ₗ j ∈ N i) ∧ j ∘ₗ ς = t.1 ∘ₗ j ∘ₗ δ ^ x := by
  let i := Submodule.inclusion le
  have dp (n : ℕ) : (∀ v, ((d ^ n) v).1 = (D ^ n) v) ∧ (∀ v, ((δ ^ n) v).1 = (D ^ n) v) ∧ ∀ j ∈ L, j ∘ₗ d ^ n ∈ L := n.rec ⟨fun _ => rfl, fun _ => rfl, fun _ => _root_.id⟩ fun n o =>
    ⟨by simp [pow_succ, o.1, d1], by simp [pow_succ, o.2.1, hδ], fun j a => pow_succ d n ▸ d2 _ (o.2.2 j a)⟩
  have zi : Injective ⇑(δ ^ p ^ m - 1) := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (lq_inj dn (hr.le v.2).2 (((dp _).2.1 v).symm.trans (congrArg _ (sub_eq_zero.1 e))))
  let e : U →ₗ[ℚ_[p]] W := ((D ^ p ^ m - 1) ∘ₗ U.subtype).codRestrict W fun u => hr.ge ⟨sub_mem ((dp _).1 u ▸ ((d ^ p ^ m) u).2) u.2, u, rfl⟩
  have es (w) : ∃ v, e (i v) = w := (injective_iff_surjective.1 zi w).imp fun v o => (Subtype.ext (congrArg (· - v.1) ((dp _).2.1 v).symm) : e (i v) = (δ ^ p ^ m - 1) v).trans o
  choose kl ks x xs j jk j0 j1 j2 using hK
  let A : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E) := ⟨⟨⟨{j | ∀ v, e v = 0 → j v = 0}, fun a b v o => by simp [a v o, b v o]⟩, fun _ _ => rfl⟩, fun c _ a v o => by simp [a v o]⟩
  let B (n) : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E) := K n ⊓ (A ⊓ (eqLocus (lcomp ℚ_[p] E z) (llcomp ℚ_[p] _ _ _ t.1 ∘ₗ lcomp ℚ_[p] E (d ^ x n))).restrictScalars _)
  let R := (lcomp ℚ_[p] E i).restrictScalars (RationalSubfieldOfPadics p)
  have ri : ∀ j ∈ A, R j = 0 → j = 0 := fun j a o => LinearMap.ext fun u => (es (e u)).elim fun v b => by simpa [show j (i v) = 0 from LinearMap.congr_fun o v] using a (u - i v) (by rw [map_sub, b, sub_self])
  have cd : Commute z d := LinearMap.ext fun v => Subtype.ext (by simpa [z1, d1] using LinearMap.congr_fun zd.eq v.1)
  refine ⟨LinearMap.ext fun v => zi ?_, fun n => (B n).map R, by rintro n _ ⟨j, a, rfl⟩; exact ⟨j, kl n a.1, rfl⟩, fun n => Submodule.disjoint_def.2 ?_, fun n y a => s5 p 1 E U W L (fun _ => i) (fun _ => e) id
    (eq_top_iff.2 fun w _ => let ⟨v, o⟩ := es w; Submodule.mem_iSup_of_mem 0 ⟨_, o⟩) (fun j a _ _ => ?_) n y fun k => (iSup_le (by rintro n _ ⟨j, a, rfl⟩; exact Submodule.subset_span ⟨j, kl n a.1, 0, rfl⟩) : _ ≤ Submodule.span _ _) (a k),
    fun n => have a : j n ∈ B n := ⟨jk n, fun v o => j1 n v (sub_eq_zero.1 (congrArg Subtype.val o)), j2 n⟩; ⟨fun o => j0 n (ri _ a.2.1 (o.le ⟨_, a, rfl⟩)), x n, xs n, ?_⟩⟩
  · rw [cyclotomic_prime_pow_eq_geom_sum Fact.out, ← End.mul_apply]
    simp only [map_sum, map_pow, aeval_X, mul_geom_sum, LinearMap.zero_apply, map_zero]
    exact sub_eq_zero.2 (Subtype.ext (by rw [← pow_mul, (dp _).2.1, pow_mul, dn]; rfl))
  · rintro _ ⟨j, a, rfl⟩ b
    obtain ⟨j', c, o⟩ := (iSup₂_le fun n' u => Submodule.map_mono (le_inf (inf_le_left.trans (le_iSup₂_of_le n' u le_rfl)) (inf_le_right.trans inf_le_left)) : _ ≤ ((⨆ n' ≠ n, K n') ⊓ A).map R) b
    obtain rfl := sub_eq_zero.1 (ri _ (sub_mem c.2 a.2.1) (by rw [map_sub, o, sub_self]))
    rw [Submodule.disjoint_def.1 (ki n) _ a.1 c.1, map_zero]
  · convert sub_mem ((dp (p ^ m)).2.2 j a) a using 1
    exact LinearMap.ext fun u => (congrArg j (Subtype.ext (congrArg (· - u.1) ((dp _).1 u).symm))).trans (map_sub j ((d ^ p ^ m) u) u)
  rintro _ ⟨j, ⟨a, b, c⟩, rfl⟩
  replace c (v) : j (z v) = t.1 (j ((d ^ x n) v)) := LinearMap.congr_fun c v
  refine ⟨fun σ o => (hH σ o).2.2.elim fun f u => LinearMap.ext fun v => (congrArg j (Subtype.ext ((hg σ o v).trans (u.1 (i v)).symm))).trans (LinearMap.congr_fun (u.2 j (kl n a)) _), ⟨j ∘ₗ d, ⟨(ks n j a).2, fun v o => b _ (Subtype.ext ?_), LinearMap.ext fun v =>
    (congrArg j (LinearMap.congr_fun cd.eq v).symm).trans ((c _).trans (congrArg (t.1 <| j ·) (LinearMap.congr_fun ((Commute.refl d).pow_left _).eq v)))⟩, LinearMap.ext fun v => congrArg j (Subtype.ext ((d1 _).trans (hδ v).symm))⟩,
    fun k => ⟨C.q k ∘ₗ j, ⟨(ks n j a).1 k, fun v o => by simp [b v o], LinearMap.ext fun v => (congrArg (C.q k) (c v)).trans (LinearMap.congr_fun (tq k).eq _).symm⟩, rfl⟩, LinearMap.ext fun v =>
      (congrArg j (Subtype.ext ((hς v).trans (z1 (i v)).symm))).trans ((c _).trans (congrArg (t.1 <| j ·) (Subtype.ext (((dp _).1 _).trans ((dp _).2.1 v).symm))))⟩
  exact (congrArg (D ^ p ^ m - 1 : End ℚ_[p] X) (d1 v)).trans ((LinearMap.congr_fun (((Commute.refl D).pow_left _).sub_left (.one_left D)).eq v.1).trans ((congrArg D (congrArg Subtype.val o)).trans D.map_zero))
theorem range_pow_sub_one_le_formal_part (t4 : T4) (p2 : p ≠ 2) (rk : finrank ℚ_[p] (D ^ p ^ m - 1).range ≤ r * (p ^ m * (p - 1))) : (D ^ p ^ m - 1).range ≤ U := by
  have k (A : End ℚ_[p] X) (c : Commute A D) (f : End ℚ_[p] U) (e : ∀ v, (f v).1 = A v) : ∃ g : End ℚ_[p] ↥(U ⊓ (D ^ p ^ m - 1).range), ∀ v, (g v).1 = A v :=
    ⟨A.restrict fun v n => ⟨e ⟨v, n.1⟩ ▸ (f _).2, n.2.elim fun y o => ⟨A y, o ▸ (LinearMap.congr_fun ((c.pow_right _).sub_right (.one_right A)).eq y).symm⟩⟩, fun _ => rfl⟩
  choose! g hg using fun σ o => (hH σ o).2.2.elim fun f u => k _ (hH σ o).2.1 f u.1
  obtain ⟨δ, hδ⟩ := k D (.refl D) d d1
  obtain ⟨ς, hς⟩ := k Z zd z z1
  obtain ⟨a, N, -, b, c, e⟩ := s7_key s5 dn zd id hH d1 d2 z1 tq ki hK inf_le_left rfl g δ ς hg hδ hς
  refine inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (rk.trans (not_lt.1 fun o => (t4 p G E _ C 0 m 0 (fun _ => _) (fun _ => g) (fun _ => δ) (fun _ => ς) (fun _ => .id) g δ ς 1 t (fun _ => S) p2 (fun v h => h 0)
    (fun a n => (n (Subsingleton.elim (α := Fin 1) _ _)).elim) fun x => ⟨fun σ u => ⟨?_, rfl⟩, rfl, rfl, (if_pos (Subsingleton.elim (α := Fin 1) _ _)).symm, a, r, N, o.le, b, c, e⟩).1 0 r o N c
      (fun i => ⟨(e i).1, (e i).2.elim fun _ u j v => ⟨(u.2 j v).1, (u.2 j v).2.1, (u.2 j v).2.2.1⟩⟩) b)))
  have : Injective (g σ) := fun v w o => Subtype.ext ((hH σ u).1 (by rw [← hg σ u, ← hg σ u, o]))
  exact ⟨this, injective_iff_surjective.1 this⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
