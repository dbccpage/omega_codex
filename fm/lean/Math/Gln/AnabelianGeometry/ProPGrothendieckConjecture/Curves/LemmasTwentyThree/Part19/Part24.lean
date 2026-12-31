import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem m3_j {w : ℤ_[p]} (hw : IsUnit w) (x : ℤ_[p]) (n : ℕ) : ∃ j : ℕ, (p : ℤ_[p]) ^ n ∣ x - j * w := by
  obtain ⟨w', rfl⟩ := hw
  refine ⟨(x * ((w'⁻¹ : ℤ_[p]ˣ) : ℤ_[p])).appr n, ?_⟩
  have h := (Ideal.mem_span_singleton.1 (PadicInt.appr_spec n (x * ((w'⁻¹ : ℤ_[p]ˣ) : ℤ_[p])))).mul_right (w' : ℤ_[p])
  rwa [sub_mul, mul_assoc, Units.inv_mul, mul_one] at h
theorem m3_nu {x : ℤ_[p]} : ¬ IsUnit x ↔ (p : ℤ_[p]) ∣ x := by
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.mem_nonunits]
  rfl
variable {Y : Su p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
theorem cusp_totally_ramified_of_isUnit {O : Subgroup Y.Q} (ε : O →* Multiplicative ℤ_[p]) (n : ℕ) {i : Fin (r + 1)} {q : Y.Q} (h : cu S i q ∈ O) (u : IsUnit (ε ⟨_, h⟩).toAdd) : SubgroupPairCondition₂ {d | ∃ x, d = q * S.c i x * q⁻¹} (CurveTowers.T.B.CharacterLevelSubgroup₂ ε n) O := fun a ha => by
  obtain ⟨j, hj⟩ := m3_j u (ε ⟨a, ha⟩).toAdd n
  refine ⟨cu S i q ^ j, ⟨_, cuspGenerator_pow_eq_conj i q j⟩, (mem_mapsIntoFinitePadicExtension_iff_dvd (⟨a, ha⟩ * (⟨_, h⟩ ^ j)⁻¹ : O)).2 ?_⟩
  rw [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul, ← sub_eq_add_neg]
  exact hj
theorem mapsIntoFinitePadicExtension_subgroupOf_normal {O : Subgroup Y.Q} (ε : O →* Multiplicative ℤ_[p]) (n : ℕ) : ((CurveTowers.T.B.CharacterLevelSubgroup₂ ε n).subgroupOf O).Normal :=
  ⟨fun d m g => (mem_mapsIntoFinitePadicExtension_iff_dvd (g * d * g⁻¹)).2 (by rw [ε.map_mul, ε.map_mul, ε.map_inv, mul_inv_cancel_comm]; exact (mem_mapsIntoFinitePadicExtension_iff_dvd d).1 m)⟩
theorem cusp_pow_mem_cuspidalMarkPowerSubgroup (i : Fin r) (q : Y.Q) (a : ℕ) : cu S i.succ q ^ p ^ a ∈ CuspidalMarkPowerSubgroup S a := subset_closure (by
  rw [cu, conj_pow]
  exact Subgroup.Normal.conj_mem inferInstance _ (Subgroup.subset_normalClosure (Set.mem_range_self i)) q)
theorem finiteIndex_subgroupOf_openSubgroup {U B : OpenSubgroup Y.Q} : (B.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex :=
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have := (B.toSubgroup.subgroupOf U.toSubgroup).quotient_finite_of_isOpen (B.isOpen.preimage continuous_subtype_val)
  Subgroup.finiteIndex_of_finite_quotient
theorem exists_continuousHom_norm_lift {N : Subgroup Y.Q} (fk : EveryKillingClassIsNorm p N ⊤) {U B : OpenSubgroup Y.Q} (h : B.toSubgroup ≤ U.toSubgroup) (nB : N ≤ B.toSubgroup) {e : U.toSubgroup →* Multiplicative ℤ_[p]} (k : ClassKillsSubgroup N e) :
    ∃ l : B.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ (∀ d : B.toSubgroup, d.1 ∈ N → l d = 1) ∧ NormCongruentModulo e l 0 := by
  have := finiteIndex_subgroupOf_openSubgroup (U := U) (B := B)
  obtain ⟨l, c, a, b⟩ := fk U.toSubgroup le_top (B.toSubgroup.subgroupOf U.toSubgroup) e U.isOpen (B.isOpen.preimage continuous_subtype_val) (fun d m => nB m) k
  refine ⟨l.comp (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom, c.comp (((continuous_subtype_val.subtype_mk _).subtype_mk _ : Continuous fun d : B.toSubgroup => (⟨⟨d.1, h d.2⟩, d.2⟩ : B.toSubgroup.subgroupOf U.toSubgroup))),
    fun d m => a _ m, h, this, fun d => ?_⟩
  rw [show (l.comp (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom).comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom = l from MonoidHom.ext fun x => congrArg l ((Subgroup.subgroupOfEquivOfLe h).symm_apply_apply x), b, sub_self]
theorem exists_conj_isUnit_of_isUnit_norm {U B : Subgroup Y.Q} {e : U →* Multiplicative ℤ_[p]} {l : B →* Multiplicative ℤ_[p]} (nm : NormCongruentModulo e l p) (nB : (B.subgroupOf U).Normal) {c : Y.Q} (cB : c ∈ B)
    (cU : c ∈ U) (u : IsUnit (e ⟨c, cU⟩).toAdd) : ∃ g ∈ U, ∃ h : g * c * g⁻¹ ∈ B, IsUnit (l ⟨_, h⟩).toAdd := by
  obtain ⟨h, fi, nm⟩ := nm
  let _ := (B.subgroupOf U).fintypeQuotientOfFiniteIndex
  obtain ⟨τ, hτ⟩ := exists_transfer_eq_prod_conjNormal (A := Multiplicative ℤ_[p]) (B.subgroupOf U)
  by_contra no
  refine m3_nu.2 ?_ u
  have k := nm ⟨c, cU⟩
  rw [show (⟨c, cU⟩ : U) = ((⟨⟨c, cU⟩, cB⟩ : B.subgroupOf U) : U) from rfl, hτ, toAdd_prod] at k
  exact (dvd_sub_right (Finset.dvd_sum fun q _ => m3_nu.1 fun w => no ⟨τ q, (τ q).2, nB.conj_mem ⟨c, cU⟩ cB (τ q), w⟩)).1 k
end ProPGrothendieck.CurveTowers.W
