import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module Polynomial
theorem exists_mem_center_of_normal_ne_bot {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] (h : IsPGroup p G) (D : Subgroup G) [D.Normal] (d : D ≠ ⊥) : ∃ c ∈ D, c ≠ 1 ∧ c ∈ Subgroup.center G := by
  let _ : MulAction G D := MulAction.compHom D (MulAut.conjNormal (H := D))
  have := (Subgroup.nontrivial_iff_ne_bot D).2 d
  obtain ⟨n, n0, hn⟩ := (h.to_subgroup D).nontrivial_iff_card.1 this
  obtain ⟨c, c1, c2⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point D (hn ▸ dvd_pow_self p n0.ne') (a := 1) fun g => map_one (MulAut.conjNormal g)
  exact ⟨c, c.2, fun e => c2 (Subtype.ext e.symm), Subgroup.mem_center_iff.2 fun g => mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (c1 g))⟩
theorem exists_normal_self_centralizing {p e : ℕ} [Fact p.Prime] {N H : Type} [Group N] [Group H] (σ : N →* H) (Z : Subgroup N) (n : Z.Normal) (i : Z.index = p ^ e) (h : ∀ a ∈ Z, ∀ b ∈ Z, Commute (σ a) (σ b)) :
    ∃ A : Subgroup N, A.Normal ∧ ∀ u, u ∈ A ↔ ∀ a ∈ A, Commute (σ u) (σ a) := by
  classical
  have ex : ∃ k, ∃ A : Subgroup N, (A.Normal ∧ Z ≤ A ∧ ∀ a ∈ A, ∀ b ∈ A, Commute (σ a) (σ b)) ∧ A.index = k := ⟨_, Z, ⟨n, le_rfl, h⟩, rfl⟩
  obtain ⟨A, ⟨a1, a2, a3⟩, a4⟩ := Nat.find_spec ex
  refine ⟨A, a1, fun u => ⟨a3 u, fun hu => by_contra fun m => ?_⟩⟩
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 (i ▸ Subgroup.index_dvd_of_le a2)
  have k0 : A.index ≠ 0 := hk ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : A.FiniteIndex := ⟨k0⟩
  let D : Subgroup N :=
    { carrier := {u | ∀ a ∈ A, Commute (σ u) (σ a)}
      one_mem' := fun a _ => by simp
      mul_mem' := fun s t a m => by simpa using (s a m).mul_left (t a m)
      inv_mem' := fun s a m => by simpa using s a m }
  have : D.Normal := ⟨fun u s g a m => by simpa [mul_assoc] using (s _ (a1.conj_mem' a m g)).conj (σ g)⟩
  have := this.map _ (QuotientGroup.mk'_surjective A)
  obtain ⟨_, ⟨d, d1, rfl⟩, d2, d3⟩ := exists_mem_center_of_normal_ne_bot (IsPGroup.of_card (G := N ⧸ A) hk) (D.map (QuotientGroup.mk' A)) fun e => m (by simpa using (Subgroup.map_eq_bot_iff _).1 e (show u ∈ D from hu))
  let B := (Subgroup.zpowers (QuotientGroup.mk' A d)).comap (QuotientGroup.mk' A)
  have b : ∀ x ∈ B, ∃ k : ℤ, ∃ a ∈ A, x = d ^ k * a := fun x ⟨k, hk⟩ => ⟨k, (d ^ k)⁻¹ * x, QuotientGroup.eq.1 ((map_zpow (QuotientGroup.mk' A) d k).trans hk), by simp⟩
  have l : A < B := lt_of_le_of_ne (fun a m => by simp [B, (QuotientGroup.eq_one_iff a).2 m]) fun e => d2 ((QuotientGroup.eq_one_iff d).2 (e ▸ Subgroup.mem_zpowers _))
  refine Nat.find_min ex (a4 ▸ Subgroup.index_strictAnti l) ⟨B, ⟨.comap ⟨fun x m g => ?_⟩ _, a2.trans l.le, fun x s y t => ?_⟩, rfl⟩
  · rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 d3 m) g, mul_inv_cancel_right]
  · obtain ⟨k, a, m, rfl⟩ := b x s
    obtain ⟨k', a', m', rfl⟩ := b y t
    simp only [map_mul, map_zpow]
    exact ((Commute.zpow_zpow_self _ _ _).mul_right ((d1 a' m').zpow_left _)).mul_left (((d1 a m).zpow_left _).symm.mul_right (a3 a m a' m'))
theorem commute_pow_factorial_finrank {C V N : Type} [Field C] [IsAlgClosed C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [Group N] (ρ : N →* End C V) (A : Subgroup N) [A.Normal]
    (s : ∀ u, (ρ u).IsSemisimple) (h : ∀ a ∈ A, ∀ b ∈ A, Commute (ρ a) (ρ b)) (u : N) : ∀ a ∈ A, Commute (ρ (u ^ (finrank C V).factorial)) (ρ a) := by
  intro a m
  have k := fun (i j : A) => End.mapsTo_maxGenEigenspace_of_comm (h j j.2 i i.2)
  have i := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => ρ a) k
  have t := End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo (fun a : A => ρ a) k fun _ => End.iSup_maxGenEigenspace_eq_top _
  simp only [(s _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at i t
  let _ : MulAction N (A → C) := { smul g χ a := χ (MulAut.conjNormal g⁻¹ a), one_smul χ := funext fun a => congrArg χ (by simp), mul_smul g g' χ := funext fun a => congrArg χ (by simp) }
  have w : ∀ g (χ : A → C), ∀ x ∈ ⨅ a : A, (ρ a).eigenspace (χ a), ρ g x ∈ ⨅ a : A, (ρ a).eigenspace ((g • χ) a) := fun g χ x n => by
    simp only [Submodule.mem_iInf, End.mem_eigenspace_iff] at n ⊢
    intro b
    rw [← map_smul, show (g • χ) b • x = _ from (n _).symm, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]
    simp [mul_assoc]
  ext x
  refine Submodule.iSup_induction _ (motive := fun x => (_ * _ : End C V) x = (_ * _ : End C V) x) (t ▸ Submodule.mem_top (x := x)) (fun χ x n => ?_) (by simp) fun x y a b => by rw [map_add, map_add, a, b]
  by_cases x0 : x = 0
  · simp [x0]
  have := i.fintypeNeBotOfFiniteDimensional
  have o : MulAction.orbit N χ ⊆ {χ | ⨅ a : A, (ρ a).eigenspace (χ a) ≠ ⊥} := by
    rintro _ ⟨g, rfl⟩ e
    have := congrArg (ρ g⁻¹) ((Submodule.eq_bot_iff _).1 e _ (w g χ x n))
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
    exact x0 this
  have f : Set.Finite {χ : A → C | ⨅ a : A, (ρ a).eigenspace (χ a) ≠ ⊥} := @Finite.of_fintype _ this
  have e : u ^ (finrank C V).factorial • χ = χ := Subgroup.pow_mem_of_index_ne_zero_of_dvd (H := MulAction.stabilizer N χ)
    (by rw [MulAction.index_stabilizer]; exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self χ) (f.subset o)) u fun j j0 hj => Nat.dvd_factorial j0 (hj.trans (by
      rw [MulAction.index_stabilizer]; exact (Set.ncard_le_ncard o f).trans ((@Nat.card_eq_fintype_card _ this).trans_le i.subtype_ne_bot_le_finrank)))
  have := w (u ^ (finrank C V).factorial) χ x n
  rw [e] at this
  simp only [Submodule.mem_iInf, End.mem_eigenspace_iff] at n this
  rw [End.mul_apply, End.mul_apply, n ⟨a, m⟩, this ⟨a, m⟩, map_smul]
theorem projectivePGroupCommutingPowers_holds : ProjectivePGroupCommutingPowers := by
  refine fun p r _ => ⟨r.factorial, r.factorial_ne_zero, fun C N _ _ _ _ ρ Z e n i h u v => ?_⟩
  rcases r with _ | r
  · exact Subsingleton.elim _ _
  let τ : N →* End C (Fin (r + 1) → C) := (toLinAlgEquiv' (R := C)).toMonoidHom.comp ρ
  have c : ∀ a b, Commute (τ a) (τ b) ↔ Commute (ρ.toHomUnits a) (ρ.toHomUnits b) := fun a b =>
    ⟨fun k => Units.ext (k.of_map (toLinAlgEquiv' (R := C)).injective), fun k => k.units_val.map (toLinAlgEquiv' (R := C))⟩
  obtain ⟨A, a, hA⟩ := exists_normal_self_centralizing ρ.toHomUnits Z n i fun a m b _ => Units.ext (by
    obtain ⟨s, hs⟩ := h a m
    exact show Commute (ρ a) (ρ b) from hs ▸ Algebra.commutes s _)
  have s : ∀ u, (τ u).IsSemisimple := fun u => by
    obtain ⟨s, hs⟩ := h _ (Z.pow_index_mem u)
    have s0 : s ≠ 0 := by
      rintro rfl
      exact (ρ.toHomUnits _).ne_zero (hs.trans (map_zero _))
    refine End.isSemisimple_of_squarefree_aeval_eq_zero (separable_X_pow_sub_C s (n := Z.index) (by simp [i, (Fact.out : p.Prime).ne_zero]) s0).squarefree ?_
    rw [map_sub, aeval_X_pow, aeval_C, ← map_pow, sub_eq_zero]
    exact (congrArg _ hs).trans ((toLinAlgEquiv' (R := C)).commutes s)
  have k : ∀ u, u ^ (r + 1).factorial ∈ A := fun u => (hA _).2 fun b m => (c _ _).1 (by simpa using commute_pow_factorial_finrank τ A s (fun x m y n => (c _ _).2 ((hA x).1 m y n)) u b m)
  rw [← map_pow, ← map_pow]
  exact ((hA _).1 (k u) _ (k v)).units_val
end ProPGrothendieck.IR
