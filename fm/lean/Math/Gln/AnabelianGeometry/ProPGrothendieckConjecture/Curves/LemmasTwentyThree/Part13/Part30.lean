import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part27

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.A.P ProPGrothendieck.CurveTowers.T.B
variable {p : ℕ} [hp : Fact p.Prime] {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D]
theorem exists_layer_index_formula_cusp_conj {r g : ℕ} {a : Fin (r + 1) → ℕ} {A : Finset (Fin (r + 1))} (a0 : 0 ∈ A) {S : CuspidalExtension.ProPSurfaceGroup p (g + 2) (r + 1) P} {φ : P →ₜ* D} (p2 : p ≠ 2) (h : OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ (fun i => if i ∈ A then 0 else p ^ a i)) (U : Subgroup D) (hU : IsOpen (U : Set D))
    (mk : ∀ i ∉ A, ∀ x t, φ (x * S.c i (ofAdd t) * x⁻¹) ∈ U → (p : ℤ_[p]) ^ a i ∣ t) (l : P →* Multiplicative (ZMod p)) (ls : Function.Surjective l) (lU : ∀ x, φ x ∈ U → l x = 1) (l0 : ∀ t, l (S.c 0 t) = 1) :
    ∃ (γ m : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (m + 3) U), g ≤ γ ∧ (∃ κ : Fin (r + 1) → ℕ, (∀ i ∉ A, κ i * p ^ a i = U.index) ∧ 2 * γ + m + 5 + ∑ i ∈ Aᶜ, κ i = r * U.index + U.index * (2 * g + 3)) ∧
      ∀ i x t (d : U), d = φ (x * S.c i (ofAdd t) * x⁻¹) → ∃ b v s, d = v * T.c b (ofAdd s) * v⁻¹ := by
  classical
  have := profinite_of_isOpen_subgroup_torsion U hU
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨V, _, γ, k, T, ψ, a', j, q, ε, hT, f0, f4, f1, f2, f3, q₀, e, cs, hγ⟩ := openSubgroup_surfaceGroup_genus_formula h (by omega) (by omega) U hU
  obtain ⟨m, s, hs⟩ := exists_fin_embedding_mem_range_iff fun b => j b ∈ A
  have kl : ∀ i ∉ A, φ (S.c i (ofAdd (p ^ a i))) = 1 := fun i o => by simpa only [if_neg o] using to_kill h i
  obtain ⟨T', -, -, hc⟩ := orbifoldQuotientLemma1_holds p γ k V U T ψ a' _ s hT (fun b => (mul_eq_zero.1 ((f0 _).trans (if_pos ((hs _).1 ⟨b, rfl⟩)))).resolve_left (f4 _)) fun b hb => Subtype.ext (by
    have hi := mt (hs b).2 hb
    obtain ⟨x, hx⟩ := h.1 (q b)
    have := (ψ (T.c b (ofAdd 1))).2
    rw [f1, ← hx] at this ⊢
    rw [to_one _ _ (kl _ hi) (mk _ hi x _ (by simpa using this))]; simp)
  have ix := U.index_comap_of_surjective (f := φ.toMonoidHom) h.1
  have c0 : m = ∑ i ∈ A, Fintype.card {b // j b = i} := by
    simp only [Fintype.card_subtype]
    rw [Finset.sum_card_fiberwise_eq_card_filter, ← Fintype.card_subtype, ← Fintype.card_congr (Equiv.subtypeEquivRight hs), Fintype.card_range, Fintype.card_fin]
  have c1 : ∀ i ∉ A, Fintype.card {b // j b = i} * p ^ a i = U.index := fun i n => by
    rw [← ix, ← sum_cusp_degrees_eq_index cs i, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b _ => congrArg _ (le_antisymm ((pow_dvd_pow_iff p0 PadicInt.prime_p.not_isUnit).1 (mk i n (q₀ b) _ ((congrArg (fun c => φ (q₀ b * S.c c (ofAdd (p ^ e b)) * (q₀ b)⁻¹) ∈ U) b.2).mp ((cs.1 b _).2 dvd_rfl))))
      ((pow_dvd_pow_iff p0 PadicInt.prime_p.not_isUnit).1 ((cs.1 b _).1 (show φ _ ∈ U from ?_))))
    rw [b.2, map_mul, map_mul, kl i n]; simp
  have c2 : k = ∑ i, Fintype.card {b // j b = i} := by rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv j), Fintype.card_fin]
  have c3 : k ≤ r * U.index + U.index := by
    rw [c2, ← add_one_mul]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => show Fintype.card {b // j b = i} ≤ U.index by
      rw [← ix, ← sum_cusp_degrees_eq_index cs i, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun _ _ => Nat.one_le_pow _ _ hp.out.pos
  rw [← Finset.sum_add_sum_compl A, ← c0] at c2
  have c4 : p ≤ m := by
    have := Fintype.card_le_of_surjective (fun b : {b // j b = 0} => l (q₀ b)) (ls.forall.2 fun x => by
      obtain ⟨b, ⟨y, v, o, t, rfl⟩, -⟩ := cs.2 0 x
      exact ⟨⟨b, y⟩, by simp [lU v o, l0]⟩)
    exact c0 ▸ le_trans (by simpa using this) (Finset.single_le_sum (f := fun i => Fintype.card {b // j b = i}) (fun _ _ => Nat.zero_le _) a0)
  have := hp.out.two_le
  rw [ix, show 2 * (g + 2) + (r + 1) - 2 = r + (2 * g + 3) by omega, mul_add, mul_comm _ r] at hγ
  have := Nat.le_mul_of_pos_left (2 * g + 2) (Nat.pos_of_ne_zero (@Subgroup.index_ne_zero_of_finite _ _ U (U.quotient_finite_of_isOpen hU)))
  have := Nat.mul_succ U.index (2 * g + 2)
  simp only [Nat.succ_eq_add_one, add_assoc, Nat.reduceAdd] at this
  obtain ⟨γ, rfl⟩ : ∃ x, γ = x + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ x, m = x + 3 := ⟨m - 3, by omega⟩
  choose w hw using fun b => isConj_iff.1 (hc b)
  refine ⟨γ, m, T', by omega, ⟨_, c1, by omega⟩, fun i x t d o => (em (i ∈ A)).elim (fun n => ?_) fun n => ⟨0, 1, 0, Subtype.ext ?_⟩⟩
  swap
  · have := to_one _ _ (kl i n) (mk i n x t (o ▸ d.2))
    rw [o, map_mul, map_mul, this]; simp
  obtain ⟨b, y, v, z, u, o'⟩ := f3 i (φ x)
  have k1 : q b * φ (S.c (j b) (ofAdd t)) * (q b)⁻¹ = v⁻¹ * d * v := by
    rw [o, y, map_mul, map_mul, map_inv, o', show v * q b * φ (S.c i u) * φ (S.c i (ofAdd t)) * (v * q b * φ (S.c i u))⁻¹ = v * q b * φ (S.c i (ofAdd t)) * (v * q b)⁻¹ from conj_mul_padicHom_eq_conj (φ.comp (S.c i)) _ _ _]; group
  obtain ⟨c, rfl⟩ := f2 b t (k1 ▸ mul_mem (mul_mem (inv_mem z) d.2) z)
  obtain ⟨b, rfl⟩ := (hs b).2 (y ▸ n)
  have k2 := congrArg Subtype.val (map_apply_ofAdd_eq_conj_of_one (T.c (s b)) (T'.c b) ψ.toMonoidHom ψ.continuous 1 _ (hw b).symm c)
  refine ⟨b, ⟨v, z⟩ * w b, c, Subtype.ext ?_⟩
  have k3 := k1.symm.trans ((f1 _ _).symm.trans k2)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, one_mul] at k3 ⊢
  rw [mul_inv_rev, ← mul_assoc, mul_assoc v, mul_assoc v, ← k3]; group
end ProPGrothendieck.CurveTowers.W
