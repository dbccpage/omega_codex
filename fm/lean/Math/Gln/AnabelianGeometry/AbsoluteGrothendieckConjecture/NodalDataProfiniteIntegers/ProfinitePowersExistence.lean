import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfiniteIntegers

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def isLevelwisePow (y : F) (u : ProfiniteInt₂) (w : F) : Prop := ∀ (N : Subgroup F) (m : ℕ+), N.Normal → IsOpen (N : Set F) →
  y ^ (m : ℕ) ∈ N → w * (y ^ ex u m)⁻¹ ∈ N

theorem pow_mul_inv_pow_mem_of_modEq {y : F} {N : Subgroup F} (hN : N.Normal) {m a b : ℕ} (hm : y ^ m ∈ N) (h : a ≡ b [MOD m]) :
    y ^ a * (y ^ b)⁻¹ ∈ N := by
  rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_pow, QuotientGroup.mk_pow]
  exact pow_eq_pow_of_pow_eq_one_of_modEq (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hm) h

theorem isClosed_isLevelwisePow (y : F) : IsClosed {a : ProfiniteInt₂ × F | isLevelwisePow y a.1 a.2} := by
  simp only [isLevelwisePow, Set.setOf_forall]
  refine isClosed_iInter fun N => isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun hN =>
    isClosed_iInter fun _ => (N.isClosed_of_isOpen hN).preimage (f := fun a : ProfiniteInt₂ × F => a.2 * (y ^ ex a.1 m)⁻¹) ?_
  exact continuous_snd.mul ((((isLocallyConstant_profiniteInt_residue m).comp fun c => (y ^ c)⁻¹).continuous).comp continuous_fst)

theorem isLevelwisePow_natCast (y : F) (c : ℕ) : isLevelwisePow y c (y ^ c) := fun _ m hN _ hm => pow_mul_inv_pow_mem_of_modEq hN hm (profiniteInt_residue_natCast_modEq c m).symm

theorem isLevelwisePow_add {y w w' : F} {u u' : ProfiniteInt₂} (h : isLevelwisePow y u w) (h' : isLevelwisePow y u' w') : isLevelwisePow y (u + u') (w * w') := by
  intro N m hN ho hm
  have := mul_mem (mul_mem (hN.conj_mem _ (h' N m hN ho hm) w) (h N m hN ho hm |> fun a => a))
    (hN.conj_mem _ (one_mem N) 1)
  have e1 := pow_mul_inv_pow_mem_of_modEq hN hm (profiniteInt_residue_add_modEq u u' m).symm
  have e2 := hN.conj_mem _ (h' N m hN ho hm) w
  have e3 := h N m hN ho hm
  have e4 := mul_mem (mul_mem e2 e3) (hN.conj_mem _ (one_mem N) 1)
  have : w * w' * (y ^ ex (u + u') m)⁻¹ = (w * (w' * (y ^ ex u' m)⁻¹) * w⁻¹) * (w * (y ^ ex u m)⁻¹) *
      (y ^ (ex u m + ex u' m) * (y ^ ex (u + u') m)⁻¹) * ((y ^ ex (u + u') m) * ((y ^ (ex u m + ex u' m))⁻¹ *
        y ^ ex u m * y ^ ex u' m) * (y ^ ex (u + u') m)⁻¹) := by
    rw [pow_add]; group
  rw [this, pow_add y (ex u m) (ex u' m)]
  rw [pow_add] at e1
  refine mul_mem (mul_mem (mul_mem e2 e3) e1) ?_
  rw [mul_assoc _ (y ^ ex u m), inv_mul_cancel, mul_one, mul_inv_cancel]
  exact one_mem N

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
theorem eq_one_of_mem_all_openNormal {a : F} (h : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → a ∈ N) : a = 1 := by
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := a)) (Set.mem_compl_singleton_iff.2 (Ne.symm hne))
  exact hN (h N.toSubgroup N.isNormal' N.isOpen') rfl

theorem exists_pnat_pow_mem_openNormal (y : F) (N : Subgroup F) (hN : N.Normal) (ho : IsOpen (N : Set F)) : ∃ m : ℕ+, y ^ (m : ℕ) ∈ N := by
  have := N.quotient_finite_of_isOpen ho
  exact ⟨⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩, N.pow_index_mem y⟩

theorem profinitePowerRel_unique {y w w' : F} {u : ProfiniteInt₂} (h : isLevelwisePow y u w) (h' : isLevelwisePow y u w') : w = w' := by
  rw [← mul_inv_eq_one]
  refine eq_one_of_mem_all_openNormal fun N hN ho => ?_
  obtain ⟨m, hm⟩ := exists_pnat_pow_mem_openNormal y N hN ho
  have := mul_mem (h N m hN ho hm) (inv_mem (h' N m hN ho hm))
  rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this

theorem exists_isLevelwisePow (y : F) (u : ProfiniteInt₂) : ∃ w : F, isLevelwisePow y u w :=
  denseRange_natCast_profiniteInt.induction_on (p := fun u => ∃ w : F, isLevelwisePow y u w) u (by
    have := ((isClosed_isLevelwisePow y).isCompact.image continuous_fst).isClosed
    convert this using 1
    ext a
    exact ⟨fun ⟨w, h⟩ => ⟨(a, w), h, rfl⟩, fun ⟨b, h, e⟩ => ⟨b.2, e ▸ h⟩⟩) fun c => ⟨_, isLevelwisePow_natCast y c⟩

theorem exists_profiniteIntHom_isLevelwisePow (y : F) : ∃ e : Multiplicative ProfiniteInt₂ →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
    ∀ u : ProfiniteInt₂, isLevelwisePow y u (e (Multiplicative.ofAdd u)) := by
  choose f hf using exists_isLevelwisePow y
  refine ⟨MonoidHom.mk' (fun u => f u.toAdd) fun a b => profinitePowerRel_unique (hf _) (isLevelwisePow_add (hf _) (hf _)), ?_, ?_, hf⟩
  · have : Continuous f := by
      rw [continuous_iff_isClosed]
      intro s hs
      have := (((isClosed_isLevelwisePow y).inter (hs.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
      convert this using 1
      ext a
      exact ⟨fun h => ⟨(a, f a), ⟨hf a, h⟩, rfl⟩, fun ⟨b, ⟨h, h2⟩, e⟩ => by
        subst e
        show f b.1 ∈ s
        rw [profinitePowerRel_unique (hf b.1) h]; exact h2⟩
    exact this.comp continuous_toAdd
  · have := isLevelwisePow_natCast y 1
    rw [Nat.cast_one, pow_one] at this
    exact profinitePowerRel_unique (hf 1) this

theorem exists_profiniteIntHom_range_eq_procyclic (y : F) : ∃ e : Multiplicative ProfiniteInt₂ →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
    ∀ x : F, x ∈ Cyc y ↔ ∃ u : Multiplicative ProfiniteInt₂, e u = x := by
  obtain ⟨e, he, h1, -⟩ := exists_profiniteIntHom_isLevelwisePow y
  refine ⟨e, he, h1, fun x => ⟨fun h => ?_, fun ⟨u, hu⟩ => hu ▸ h1 ▸ profiniteIntHom_mem_procyclic e he u⟩⟩
  exact Subgroup.topologicalClosure_minimal (s := Subgroup.zpowers y) (t := e.range)
    (Subgroup.zpowers_le.2 ⟨_, h1⟩) (isCompact_range he).isClosed h

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
