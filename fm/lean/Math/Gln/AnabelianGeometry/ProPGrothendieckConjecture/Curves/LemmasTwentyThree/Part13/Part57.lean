import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part30
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (Su sum_cusp_degrees_eq_index)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (r + 1) Y.Q) (B : OpenSubgroup Y.Q)
theorem gr_nm (J : Finset Y.Q) (a : ℕ) : Kf S B J a ≤ B ∧ ((Kf S B J a).subgroupOf B).Normal := by
  refine ⟨Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun _ o => o.1) B.isClosed, ⟨fun d m u => Subgroup.topologicalClosure_minimal (t := (Kf S B J a).comap (MulAut.conj u.1).toMonoidHom) _ ((Subgroup.closure_le _).2 ?_)
    ((Subgroup.isClosed_topologicalClosure _).preimage ((continuous_const_mul _).mul_const _)) m⟩⟩
  rintro _ ⟨m, i, q, x, n, rfl⟩
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨mul_mem (mul_mem u.2 m) (inv_mem u.2), i, u * q, x, fun ⟨e, z, b, v, c, y, o⟩ => n ⟨e, z, b, u.1⁻¹ * v, mul_mem (inv_mem u.2) c, y, by rw [mul_assoc, mul_assoc, ← mul_assoc v, ← o, inv_mul_cancel_left]⟩,
    (map_pow _ _ _).trans (by simp [mul_assoc])⟩)
theorem gr_cs (o : Y.Q) : ∃ (g k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p (g + 2) (k + 1) B.toSubgroup) (i : _) (q : _) (e : _) (u : Fin (k + 1) → ℤ_[p]ˣ) (v : Fin (k + 1) → B.toSubgroup), IsOpenSubgroupCusps S B.toSubgroup i q e ∧ γ ≤ g ∧ 2 * g + k + 3 = B.toSubgroup.index * (2 * γ + r + 3) ∧
    (i 0 = 0 ∧ ∃ w ∈ B, ∃ t, o = w * q 0 * S.c 0 t) ∧ ∀ b t, q b * S.c (i b) (ofAdd (p ^ e b * t)) * (q b)⁻¹ = (v b * T.c b (ofAdd (u b * t)) * (v b)⁻¹ : B.toSubgroup) := by
  have : Pf Y.Q := {}
  obtain ⟨⟨k, i, q, e, cs⟩, H⟩ := wt_SH p _ _ _ S B.toSubgroup (by omega) r.succ_pos B.isOpen
  obtain ⟨b, hb⟩ := (cs.2 0 o).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.pos.ne'
  have cs' : IsOpenSubgroupCusps S B.toSubgroup (i ∘ Equiv.swap 0 b) (q ∘ Equiv.swap 0 b) (e ∘ Equiv.swap 0 b) := ⟨fun c => cs.1 _, fun c x => ((Equiv.swap 0 b).existsUnique_congr fun _ => .rfl).2 (cs.2 c x)⟩
  obtain ⟨⟨h, T, n, c⟩, -⟩ := H _ _ _ _ cs'
  choose u v c using c
  have c3 : k + 1 ≤ B.toSubgroup.index * (r + 1) := by
    rw [← Fintype.card_fin (k + 1), ← Fintype.card_congr (Equiv.sigmaFiberEquiv i), Fintype.card_sigma, mul_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => show Fintype.card {b // i b = j} ≤ B.toSubgroup.index by
      rw [← sum_cusp_degrees_eq_index cs j, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun _ _ => Nat.one_le_pow _ _ hp.out.pos
  have := Nat.le_mul_of_pos_left (2 * γ + 2) (Nat.pos_of_ne_zero (@Subgroup.index_ne_zero_of_finite _ _ _ (B.toSubgroup.quotient_finite_of_isOpen B.isOpen)))
  rw [show 2 * (γ + 2) + (r + 1) - 2 = 2 * γ + 2 + (r + 1) by omega, mul_add] at n
  obtain ⟨h, rfl⟩ : ∃ x, h = x + 2 := ⟨h - 2, by omega⟩
  exact ⟨h, k, T, _, _, _, u, v, cs', by omega, by rw [show 2 * γ + r + 3 = 2 * γ + 2 + (r + 1) by omega, mul_add]; omega, by simpa using hb, fun b => map_apply_ofAdd_eq_conj_of_one ((S.c _).comp (padicScalingHom _)) (ContinuousMonoidHom.comp ⟨B.toSubgroup.subtype, continuous_subtype_val⟩ (T.c b))
    (MulAut.conj _).toMonoidHom ((continuous_const_mul _).mul_const _) (u b) (v b) (Eq.trans (congrArg (fun x => _ * S.c _ (ofAdd x) * _) (mul_one _)) (c b).symm)⟩
section
variable {S B}
theorem part13_lemma1 {J j x y w t} : w ∈ B → y = w * x * S.c j t → CuspIsIndexedIn S B J j x → CuspIsIndexedIn S B J j y := by
  rintro m rfl ⟨rfl, z, b, v, c, y, rfl⟩
  exact ⟨rfl, z, b, w * v, mul_mem m c, y * t, by simp [mul_assoc]⟩
theorem part13_lemma2 {J j x y w t} (m : w ∈ B) (o : y = w * x * S.c j t) : CuspIsIndexedIn S B J j y → CuspIsIndexedIn S B J j x := part13_lemma1 (t := t⁻¹) (inv_mem m) (by simp [o, mul_assoc])
theorem gr_dn (J) {g k} {T : CuspidalExtension.ProPSurfaceGroup p g k B.toSubgroup} {i q e} {u : Fin k → ℤ_[p]ˣ} {v : Fin k → B.toSubgroup} (cs : IsOpenSubgroupCusps S B.toSubgroup i q e) (key : ∀ b t, q b * S.c (i b) (ofAdd (p ^ e b * t)) * (q b)⁻¹ = (v b * T.c b (ofAdd (u b * t)) * (v b)⁻¹ : B.toSubgroup))
    (d : B.toSubgroup) (j x s) (o : d.1 = x * S.c j (ofAdd s) * x⁻¹) : ∃ b w y, i b = j ∧ (CuspIsIndexedIn S B J j (q b) → CuspIsIndexedIn S B J j x) ∧ s = p ^ e b * y ∧ d = w * T.c b (ofAdd (u b * y)) * w⁻¹ := by
  obtain ⟨b, rfl, w, m, t, rfl⟩ := (cs.2 j x).exists
  have : Pf Y.Q := {}
  rw [conj_mul_padicHom_eq_conj] at o
  obtain ⟨y, rfl⟩ := (cs.1 b s).1 (by simpa [o, mul_assoc] using mul_mem (mul_mem (inv_mem m) d.2) m)
  exact ⟨b, ⟨w, m⟩ * v b, y, rfl, part13_lemma1 m rfl, rfl, Subtype.ext (by simpa [o, mul_assoc] using congrArg (· * w⁻¹) (key b y))⟩
end
theorem gr_mk {J : Finset Y.Q} (a : ℕ) (ba : ∀ (i : Fin r) q, cu S i.succ q ∈ B) (ne : J.Nonempty) (di : CuspidalDiscAuxiliaryCondition S B J) : ∃ (g k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p (g + 2) (k + 1) B.toSubgroup) (A : Finset (Fin (k + 1))) (ε : Fin (k + 1) → ℕ), 0 ∈ A ∧ γ ≤ g ∧
    2 * g + k + 3 = B.toSubgroup.index * (2 * γ + r + 3) ∧ (Kf S B J a).subgroupOf B = (Subgroup.normalClosure (Set.range fun b => T.c b (ofAdd (if b ∈ A then 0 else p ^ ε b)))).topologicalClosure ∧
    (∀ (d : B.toSubgroup) i o s, d.1 = o * S.c i s * o⁻¹ → ∃ b v s, d = v * T.c b (ofAdd s) * v⁻¹) ∧ (∀ b s, ∃ i o x, (T.c b (ofAdd s)).1 = o * S.c i (ofAdd x) * o⁻¹) ∧ (∀ b, ε b ≤ a) ∧
    ∑ b ∈ Aᶜ, p ^ (a - ε b) + J.card * p ^ a = nb S B * p ^ a + B.toSubgroup.index * r := by
  have : Pf Y.Q := {}
  have := profinite_of_isOpen_subgroup_torsion _ B.isOpen
  obtain ⟨z, hz⟩ := ne
  obtain ⟨g, k, T, i, q, e, u, v, cs, l, n, ⟨i0, w, w1, t, w2⟩, key⟩ := gr_cs S B z
  have e0 : ∀ b, i b ≠ 0 → e b = 0 := fun b o => by_contra fun n => PadicInt.prime_p.not_dvd_one ((dvd_pow_self _ n).trans ((cs.1 b 1).1 (by obtain ⟨j, o⟩ := Fin.exists_succ_eq.2 o; exact o ▸ ba j _)))
  have kp := @part13_lemma1 p _ Y γ r S B
  have kp' := @part13_lemma2 p _ Y γ r S B
  have dn := gr_dn J cs key
  obtain ⟨k1, k2⟩ := gr_nm S B J a
  refine ⟨g, k, T, Finset.univ.filter fun b => CuspIsIndexedIn S B J (i b) (q b), fun b => if i b = 0 then 0 else a, by simpa [i0] using kp' w1 w2 ⟨rfl, z, hz, 1, one_mem _, 1, by simp⟩, l, n, le_antisymm ?_ ?_,
    fun d j o s x => let ⟨b, w, _, h⟩ := dn d j o s.toAdd x; ⟨b, w, _, h.2.2.2⟩, fun b s => ⟨i b, (v b).1⁻¹ * q b, p ^ e b * ((u b)⁻¹.1 * s), by simpa [mul_assoc, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul] using congrArg (· * (v b).1) (key b ((u b)⁻¹.1 * s)).symm⟩,
    fun b => by beta_reduce; split_ifs <;> simp, ?_⟩
  · refine fun d m => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (Subgroup.topologicalClosure_minimal (t := Subgroup.map B.toSubgroup.subtype _) _ ((Subgroup.closure_le _).2 ?_) (B.isClosed.isClosedMap_subtype_val _ (Subgroup.isClosed_topologicalClosure _)) m)
    rintro d ⟨m, j, x, s, n, o⟩
    rw [conj_pow, ← map_pow] at o
    obtain ⟨b, w, y, rfl, h, c, f⟩ := dn ⟨d, m⟩ j x _ o
    refine ⟨_, (Subgroup.is_normal_topologicalClosure _).conj_mem _ (padicHom_mem_closed_subgroup_of_dvd _ _ (Subgroup.isClosed_topologicalClosure _) (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_range_self b))) ?_) w, congrArg Subtype.val f.symm⟩
    rw [if_neg (by simpa using mt h n)]
    beta_reduce
    split_ifs at c ⊢ with o
    · simp
    rw [e0 b o, pow_zero, one_mul] at c
    exact Dvd.dvd.mul_left ⟨s.toAdd, c.symm.trans (by simpa using toAdd_pow s (p ^ a))⟩ _
  · have c : IsClosed ((Kf S B J a).subgroupOf B : Set B.toSubgroup) := (Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 fun b => ?_)) c
    by_cases o : CuspIsIndexedIn S B J (i b) (q b)
    · simp [o]
    rw [if_neg (by simpa using o)]
    have := k2.conj_mem' (v b * T.c b _ * (v b)⁻¹) (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨Subgroup.map_subtype_le ⊤ (Subgroup.mem_map_of_mem _ (Subgroup.mem_top _)), i b, q b, ofAdd (p ^ e b), o,
      (key b (p ^ if i b = 0 then 0 else a)).symm.trans (by rw [conj_pow, ← map_pow]; split_ifs <;> simp [← ofAdd_nsmul, mul_comm])⟩)) (v b)
    rw [mul_assoc (v b), inv_mul_cancel_left, inv_mul_cancel_right] at this
    exact padicHom_mem_closed_subgroup_of_dvd _ _ c this (Units.mul_left_dvd.2 dvd_rfl)
  have c1 : nb S B = (Finset.univ.filter fun b => i b = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine (Nat.card_eq_of_bijective (fun b : {b // i b = 0} => DoubleCoset.mk B.toSubgroup (S.c 0).toMonoidHom.range (q b)) ⟨fun b b' o => ?_, Quotient.ind fun x => ?_⟩).symm
    · obtain ⟨w, m, _, ⟨t, rfl⟩, o⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 o
      exact Subtype.ext ((cs.2 0 (q b')).unique ⟨b.2, w, m, t, o⟩ ⟨b'.2, 1, one_mem _, 1, by simp⟩)
    obtain ⟨b, o, w, m, t, f⟩ := (cs.2 0 x).exists
    exact ⟨⟨b, o⟩, (CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨w, m, _, ⟨t, rfl⟩, f⟩⟩
  choose β b1 b2 using cs.2 0
  have c2 : J.card = (Finset.univ.filter fun b => CuspIsIndexedIn S B J (i b) (q b)).card := Finset.card_bij (fun z _ => β z) (fun z m => let ⟨o, _, a, _, f⟩ := b1 z; by simpa [o] using kp' a f ⟨rfl, z, m, 1, one_mem _, 1, by simp⟩)
    (fun z m y n o => let ⟨_, _, a, _, f⟩ := b1 z; let ⟨_, _, c, _, h⟩ := b1 y; di y n z m (kp a f (o ▸ kp' c h ⟨rfl, y, by simp, 1, one_mem _, 1, by simp⟩))) fun b m => by
      obtain ⟨o, z, m, w, n, t, f⟩ := (Finset.mem_filter.1 m).2
      exact ⟨z, m, (b2 z b ⟨o, w⁻¹, inv_mem n, t⁻¹, by simp [f, mul_assoc]⟩).symm⟩
  have c3 : (Finset.univ.filter fun b => ¬ i b = 0).card = B.toSubgroup.index * r := by
    rw [Finset.card_eq_sum_card_fiberwise (f := i) (t := {0}ᶜ) (fun b m => by simpa using m), Finset.sum_congr rfl (g := fun _ => B.toSubgroup.index) fun j m => by
      rw [← sum_cusp_degrees_eq_index cs j, Finset.sum_congr rfl (g := fun _ => 1) fun b _ => by rw [e0 b (by simpa [b.2] using m), pow_zero], ← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_subtype]
      exact congrArg _ (Finset.ext fun b => by simpa using fun o : i b = j => by simpa [o] using m)]
    simp [Finset.card_compl, mul_comm]
  rw [c1, c2, ← c3, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl (f := fun _ => p ^ a) (g := fun b => p ^ (a - if i b = 0 then 0 else a)) fun b m => by rw [if_pos (Finset.mem_filter.1 m).2.1]; rfl, Finset.sum_compl_add_sum]
  simp [apply_ite (a - ·), apply_ite (p ^ ·), Finset.sum_ite]
end ProPGrothendieck.CurveTowers.W
