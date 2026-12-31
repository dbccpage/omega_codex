import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Torsion.CuspSeparation

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D]

def padicScalingHom (s : ℤ_[p]) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
  ⟨⟨⟨fun t => ofAdd (s * toAdd t), by simp⟩, fun a b => by simp [mul_add]⟩, by
    change Continuous fun t : Multiplicative ℤ_[p] => ofAdd (s * toAdd t)
    fun_prop⟩

theorem profinite_of_isOpen_subgroup_torsion (H : Subgroup D) (h : IsOpen (H : Set D)) : Pf H :=
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen h).isCompact
  {}

theorem to_op {t : ℤ_[p]} (h : t ≠ 0) : IsCompact {s : ℤ_[p] | ¬ t ∣ s} := by
  have : {s : ℤ_[p] | ¬ t ∣ s} = (Metric.closedBall 0 ‖t‖)ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_closedBall_zero_iff]
    refine not_congr ⟨fun ⟨r, e⟩ => by rw [e, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) r.norm_le_one, fun k => ?_⟩
    obtain ⟨r, e | e⟩ := ValuationRing.cond t s
    · exact ⟨r, e.symm⟩
    · have hr : IsUnit r := by
        rw [PadicInt.isUnit_iff]
        refine le_antisymm r.norm_le_one ?_
        have hs : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; exact h (by rw [← e, zero_mul]))
        rw [← e, norm_mul] at k
        exact le_of_mul_le_mul_left (by rwa [mul_one]) hs
      rw [← e]; exact (hr.mul_right_dvd).2 dvd_rfl
  rw [this]
  exact (IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 h)).isClosed_compl.isCompact

theorem openSubgroup_same_shape (hS : ProPSurfaceSubgroupLemma) {S : CuspidalExtension.ProPSurfaceGroup p g n P} {φ : P →ₜ* D} {a : Fin n → ℤ_[p]} (h : IsCuspPowerQuotient S φ a) (hy : 2 < 2 * g + n) (hn : 0 < n) (U : Subgroup D) (hU : IsOpen (U : Set D)) :
    ∃ (V : Subgroup P) (_ : Pf V) (γ k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p γ k V) (ψ : V →ₜ* U) (a' : Fin k → ℤ_[p]) (i : Fin k → Fin n) (q : Fin k → D) (e : Fin k → ℤ_[p]),
      IsCuspPowerQuotient T ψ a' ∧ (∀ b, e b * a' b = a (i b)) ∧ (∀ b, e b ≠ 0) ∧ (∀ b t, (ψ (T.c b (ofAdd t)) : D) = q b * φ (S.c (i b) (ofAdd (e b * t))) * (q b)⁻¹) ∧
      (∀ b t, q b * φ (S.c (i b) (ofAdd t)) * (q b)⁻¹ ∈ U → e b ∣ t) ∧ ∀ c x, ∃ b, i b = c ∧ ∃ v ∈ U, ∃ t, x = v * q b * φ (S.c c t) := by
  let V := U.comap φ.toMonoidHom
  have hV : IsOpen (V : Set P) := hU.preimage φ.continuous
  obtain ⟨⟨k, i, q, e, hc⟩, H⟩ := hS p g n P S V hy hn hV
  obtain ⟨⟨γ, T, -, hT⟩, hN⟩ := H k i q e hc
  choose u v hT using hT
  have hd : ∀ b, (p : ℤ_[p]) ^ e b ∣ a (i b) := fun b => (hc.1 b _).1 (by
    change φ _ ∈ U
    simp only [map_mul, to_kill h, map_inv, mul_one, mul_inv_cancel, one_mem])
  have hd' := hd
  choose r hr using hd'
  have key : ∀ b t, (T.c b (ofAdd t) : P) = (v b)⁻¹ * q b * S.c (i b) (ofAdd (p ^ e b * (u b)⁻¹.1 * t)) * ((v b)⁻¹ * q b)⁻¹ := fun b t => by
    have := map_apply_ofAdd_eq_conj_of_one ((T.c b).comp (padicScalingHom (u b))) (S.c (i b)) V.subtype continuous_subtype_val (p ^ e b) ((v b)⁻¹ * q b) (by
      change (T.c b (ofAdd (u b * 1)) : P) = _
      have := hT b
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
      rw [mul_one, Subgroup.coe_inv, mul_inv_rev, ← mul_assoc, mul_assoc _ (q b), mul_assoc _ _ (q b)⁻¹, ← this]; group) ((u b)⁻¹.1 * t)
    rw [mul_assoc (_ ^ _), ← this]
    change _ = (T.c b (ofAdd (u b * ((u b)⁻¹.1 * t))) : P)
    simp
  have ea : ∀ b, (p : ℤ_[p]) ^ e b * (u b)⁻¹.1 * (u b * r b) = a (i b) := fun b => by rw [hr b, mul_assoc]; simp
  let ψ : V →ₜ* U := ⟨φ.toMonoidHom.subgroupComap U, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hψ : ∀ x, (ψ x : D) = φ x := fun _ => rfl
  refine ⟨V, profinite_of_isOpen_subgroup_torsion V hV, γ, k, T, ψ, fun b => u b * r b, i, fun b => φ ((v b)⁻¹ * q b), fun b => p ^ e b * (u b)⁻¹.1, ⟨?_, ?_⟩, ea,
    fun b => mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) (Units.ne_zero _), fun b t => ?_, fun b t k => ?_, fun c x => ?_⟩
  · exact φ.toMonoidHom.subgroupComap_surjective_of_surjective U h.1
  · refine Set.Subset.antisymm (fun x hx => ?_) (closure_minimal (Subgroup.normalClosure_le_normal ?_) (isClosed_singleton.preimage ψ.continuous))
    · have : x.1 ∈ (φ.toMonoidHom.ker : Set P) := congrArg Subtype.val hx
      rw [h.2] at this
      rw [closure_subtype]
      refine closure_mono (fun y hy => ?_) this
      obtain ⟨z, hz, rfl⟩ := hN a hd y hy
      refine ⟨z, Subgroup.normalClosure_le_normal ?_ hz, rfl⟩
      rintro w ⟨b, hb⟩
      have : w = v b * T.c b (ofAdd (u b * r b)) * (v b)⁻¹ := Subtype.ext (by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hb, key, ea]; group)
      rw [this]
      exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self b)) _
    · rintro _ ⟨b, rfl⟩
      refine Subtype.ext (show φ _ = 1 from ?_)
      change φ (T.c b (ofAdd (u b * r b)) : P) = 1
      rw [key, ea, map_mul, map_mul, to_kill h, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rw [hψ, key, map_mul, map_mul φ _ (S.c _ _), map_inv]
  · refine (Units.mul_right_dvd).2 ((hc.1 b t).1 ?_)
    have := U.mul_mem (U.mul_mem (v b).2 k) (U.inv_mem (v b).2)
    change φ _ ∈ U
    simpa [mul_assoc] using this
  · obtain ⟨x, rfl⟩ := h.1 x
    obtain ⟨b, ⟨hb, w, hw, t, rfl⟩, -⟩ := hc.2 c x
    exact ⟨b, hb, φ (w * v b), V.mul_mem hw (v b).2, t, by simp [mul_assoc]⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
