import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part49
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CurveTowers.T.B Subgroup MulAction
open ProPGrothendieck.CurveTowers.A.P (Su)
theorem exists_prime_dvd_conj_sub_sub {p : ℕ} [Fact p.Prime] {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (r + 1) Y.Q) (U B : OpenSubgroup Y.Q) (h : B.toSubgroup ≤ U.toSubgroup) (τ s : U.toSubgroup →* Multiplicative ℤ_[p]) (cs : Continuous s)
    (sk : ∀ d : U.toSubgroup, d.1 ∈ Kf S U.toSubgroup ∅ 0 → s d = 1) (τ' : B.toSubgroup →* Multiplicative ℤ_[p]) (σ' : B.toSubgroup) (hσ : s (Subgroup.inclusion h σ') = ofAdd 1) (nm : NormCongruentModulo τ τ' p) (a' : Y.Q → ℤ_[p])
    (gl : CurveTowers.T.B.IsClassKillingSubgroup (Kf S B.toSubgroup ∅ 0) (CurveTowers.T.B.CharacterLevelSubgroup₂ (s.comp (Subgroup.inclusion h)) 1) a')
    (rel : ∀ d : B.toSubgroup, d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ (s.comp (Subgroup.inclusion h)) 1 → (p : ℤ_[p]) ∣ a' (σ'.1⁻¹ * d * σ') - a' d - (τ' d).toAdd) :
    ∃ a, CurveTowers.T.B.IsClassKillingSubgroup (Kf S U.toSubgroup ∅ 0) (CurveTowers.T.B.CharacterLevelSubgroup₂ s 1) a ∧ ∀ d : U.toSubgroup, d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1 → (p : ℤ_[p]) ∣ a (σ'.1⁻¹ * d * σ') - a d - (τ d).toAdd := by
  classical
  have oV := isOpen_Lk cs 1
  have oO := isOpen_Lk (τ := s.comp (inclusion h)) (cs.comp (continuous_subtype_val.subtype_mk _)) 1
  have mO : ∀ x, x ∈ T.B.CharacterLevelSubgroup₂ (s.comp (inclusion h)) 1 ↔ x ∈ B ∧ x ∈ T.B.CharacterLevelSubgroup₂ s 1 := fun x => by rw [mem_Lk_iff, mem_Lk_iff]; exact ⟨fun ⟨a, b⟩ => ⟨a, h a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  have cj : ∀ u ∈ U, ∀ x ∈ T.B.CharacterLevelSubgroup₂ s 1, u⁻¹ * x * u ∈ T.B.CharacterLevelSubgroup₂ s 1 := fun u m _ ⟨x, a, b⟩ => b ▸ ⟨_, Normal.conj_mem' inferInstance x a ⟨u, m⟩, rfl⟩
  have su : ∀ u ∈ U, ∃ b ∈ B, u * b⁻¹ ∈ T.B.CharacterLevelSubgroup₂ s 1 := fun u m => ⟨_, (σ' ^ (s ⟨u, m⟩).toAdd.appr 1).2, (mem_Lk_iff _ _ _).2 ⟨(⟨u, m⟩ * (inclusion h σ' ^ _)⁻¹ : U.toSubgroup).2,
    show _ ∣ (s (⟨u, m⟩ * (inclusion h σ' ^ _)⁻¹)).toAdd by simpa [hσ, sub_eq_add_neg] using F.g2_as (s ⟨u, m⟩).toAdd 1⟩⟩
  have kU : Kf S U.toSubgroup ∅ 0 ≤ U.toSubgroup := topologicalClosure_minimal _ ((closure_le _).2 fun _ m => m.1) U.isClosed
  have kV : Kf S U.toSubgroup ∅ 0 ≤ T.B.CharacterLevelSubgroup₂ s 1 := fun d m => (mem_Lk_iff _ _ _).2 ⟨kU m, by simp [sk ⟨d, kU m⟩ m]⟩
  have VU : T.B.CharacterLevelSubgroup₂ s 1 ≤ U.toSubgroup := map_subtype_le _
  generalize T.B.CharacterLevelSubgroup₂ (s.comp (inclusion h)) 1 = O, T.B.CharacterLevelSubgroup₂ s 1 = V at *
  have le : O ≤ V := fun x m => ((mO x).1 m).2
  have := O.quotient_finite_of_isOpen oO
  have := O.finiteIndex_of_finite_quotient
  obtain ⟨l, e⟩ : ∃ l : O →* Multiplicative ℤ_[p], ∀ x, (l x).toAdd = a' x := ⟨.mk' (fun x => ofAdd (a' x)) fun x y => gl.2.1.2 _ x.2 _ y.2, fun _ => rfl⟩
  have ct : Continuous (nT le l) := part19_lemma3 (oO.preimage continuous_subtype_val) ((gl.2.1.1.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2).congr fun x => (e ⟨_, x.2⟩).symm)
  obtain ⟨a, q⟩ : ∃ a : Y.Q → ℤ_[p], ∀ x : V, a x = (nT le l x).toAdd := ⟨fun x => if m : x ∈ V then (nT le l ⟨x, m⟩).toAdd else 0, fun x => dif_pos x.2⟩
  refine ⟨a, ⟨kV, ⟨continuousOn_iff_continuous_restrict.2 (ct.congr fun x => (q x).symm), fun x m y n => (q (⟨x, m⟩ * ⟨y, n⟩)).trans (by rw [map_mul, toAdd_mul, ← q, ← q])⟩, fun d m => (q ⟨d, kV m⟩).trans
    ((mem_map_iff_mem (K := (nT le l).ker) Subtype.val_injective).1 (topologicalClosure_minimal _ (t := (nT le l).ker.map V.subtype) ((closure_le _).2 fun x m => ⟨⟨x, kV (le_topologicalClosure _ (Subgroup.subset_closure m))⟩, ?_, rfl⟩)
      ((V.isClosed_of_isOpen oV).isClosedMap_subtype_val _ (isClosed_singleton.preimage ct)) m))⟩, fun d m => ?_⟩
  · generalize hy : (⟨x, _⟩ : V) = y
    obtain ⟨-, i, z, t, -, o⟩ := id m
    have := Fintype.ofFinite (Quotient (orbitRel (zpowers y) (V ⧸ O.subgroupOf V)))
    refine (MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot _ y).trans (Finset.prod_eq_one fun w _ => (e _).trans (gl.2.2 _ (le_topologicalClosure _ (Subgroup.subset_closure
      ⟨((mO _).1 (QuotientGroup.out_conj_pow_minimalPeriod_mem _ y w.out)).1, i, w.out.out.1⁻¹ * z, t ^ Function.minimalPeriod (y • ·) w.out, by simp [CuspIsIndexedIn], show w.out.out.1⁻¹ * y.1 ^ _ * w.out.out.1 = _ from ?_⟩))))
    rw [show y.1 = _ from (congrArg Subtype.val hy).symm.trans o, pow_zero, ite_self, pow_one, pow_one, conj_pow, map_pow]
    simp only [mul_assoc, mul_inv_rev, inv_inv]
  obtain ⟨_, _, nm⟩ := nm
  have := Fintype.ofFinite (V ⧸ O.subgroupOf V)
  have v := isTransversal_quotient_out (O := O) (B := V)
  generalize (fun q : V ⧸ O.subgroupOf V => q.out.1) = t at v
  obtain ⟨π, c, -, o⟩ := exists_injective_mul_eq_of_Tv v ⟨d, m⟩
  have cO : ∀ b ∈ B, ∀ x ∈ O, b⁻¹ * x * b ∈ O := fun b i x j => (mO _).2 ⟨mul_mem (mul_mem (inv_mem i) ((mO x).1 j).1) i, cj b (h i) x (le j)⟩
  have A := transferNorm_eq_prod_of_isTransversal le v l _ o
  have A' := transferNorm_eq_prod_of_isTransversal le (t := fun i => σ'.1⁻¹ * t i * σ') ⟨fun i => cj _ (h σ'.2) _ (v.1 i), fun b n => (existsUnique_congr fun i =>
    ⟨fun k => by simpa [mul_assoc] using cO _ σ'.2 _ k, fun k => by simpa [mul_assoc] using cO _ (inv_mem σ'.2) _ k⟩).1 (v.2 _ (cj _ (h (inv_mem σ'.2)) b n))⟩ l ⟨_, cj _ (h σ'.2) _ m⟩
    (π := π) (c := fun i => ⟨_, cO _ σ'.2 _ (c i).2⟩) fun i => by simpa [mul_assoc] using congrArg (· * σ'.1) (o i)
  have C := transferNorm_eq_prod_of_isTransversal h ⟨fun i => VU (v.1 i), fun u n => (su u n).elim fun b k => (existsUnique_congr fun i => (mO _).trans ((and_iff_left (mul_mem (inv_mem (v.1 i)) k.2)).trans
    (by rw [← mul_assoc]; exact mul_mem_cancel_right (inv_mem k.1)))).1 (v.2 _ k.2)⟩ τ' d (c := fun i => ⟨c i, ((mO _).1 (c i).2).1⟩) o
  have := dvd_add (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => rel ⟨c i, ((mO _).1 (c i).2).1⟩ (c i).2) (nm d)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← toAdd_prod, ← C, sub_add_sub_cancel] at this
  rw [q ⟨d, m⟩, q ⟨_, cj _ (h σ'.2) _ m⟩, A, A', toAdd_prod, toAdd_prod]
  simpa only [e] using this
end ProPGrothendieck.CurveTowers.W
