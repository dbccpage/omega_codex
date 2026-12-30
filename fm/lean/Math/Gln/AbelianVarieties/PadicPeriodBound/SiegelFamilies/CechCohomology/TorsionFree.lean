import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.ReductionModPrime
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.FunctionRings

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw
namespace P
variable {K₀ K : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {S : Set (Fin n → ℂ)}

lemma baseRing_le_subringLocalizationNat {O : Set ℂ} {O₁ : Subring ℂ} {T : Submonoid ℕ} (h : ∀ c ∈ O, c ∈ subringLocalizationNat O₁ T) : LL Φ S O ≤ subringLocalizationNat (LL Φ S O₁) T := by
  refine Subring.closure_le.2 ?_
  rintro _ (⟨c, hc, rfl⟩ | ⟨h, k, rfl⟩)
  · obtain ⟨m, a, b⟩ := mem_subringLocalizationNat.1 (h c hc)
    exact mem_subringLocalizationNat.2 ⟨m, a, cst_mem b⟩
  · exact le_subringLocalizationNat _ _ (reg_mem k)
lemma integersAway_le_subringLocalizationNat {M : ℕ} (hM : M ≠ 0) {T : Submonoid ℕ} (h : M ∈ T) : IntegersAwayFrom₂ K M ≤ subringLocalizationNat (IntegersAwayFrom₂ K 1) T := by
  refine Subring.closure_le.2 ?_
  rintro _ (rfl | h)
  · exact mem_subringLocalizationNat.2 ⟨M, h, by rw [mul_inv_cancel₀ (by exact_mod_cast hM)]; exact one_mem _⟩
  · exact le_subringLocalizationNat _ _ (Subring.subset_closure (.inr h))
lemma integerRing_one_le (M : ℕ) : IntegersAwayFrom₂ K 1 ≤ IntegersAwayFrom₂ K M := fun _ h => Subring.subset_closure (.inr (mem_localizedIntegers_one_iff.1 h))
lemma mem_natUnits_baseRing_of_dvd {M m : ℕ} (hM : M ≠ 0) (h : m ∣ M) : m ∈ invertibleNaturals (LL Φ S (IntegersAwayFrom₂ K M)) := by
  obtain ⟨t, e⟩ := h
  refine ⟨fun c => hM (by rw [e, c, zero_mul]), _, cst_mem (mul_mem (natCast_mem (IntegersAwayFrom₂ K M) t) (Subring.subset_closure (.inl rfl))), funext fun w => ?_⟩
  show (t : ℂ) * (M : ℂ)⁻¹ * m = 1
  rw [mul_right_comm, ← Nat.cast_mul, mul_comm t, ← e, mul_inv_cancel₀ (by exact_mod_cast hM)]
lemma noeth_one [FiniteDimensional ℚ K] (hle : K₀ ≤ K) : IsNoetherianRing (LL Φ S (IntegersAwayFrom₂ K 1)) := by
  haveI : NumberField K := {}
  obtain ⟨f, ft, -⟩ := fin_type (Φ := Φ) (S := S) (O := IntegersAwayFrom₂ K 1) ((algebraMap K ℂ).comp (algebraMap (NumberField.RingOfIntegers K) K)) (by
    ext x
    refine mem_localizedIntegers_one_iff.trans ⟨fun h => ⟨⟨⟨x, h.1⟩, ?_⟩, rfl⟩, ?_⟩
    · exact (isIntegral_algHom_iff (algebraMap K ℂ).toIntAlgHom (algebraMap K ℂ).injective).1 h.2
    · rintro ⟨y, rfl⟩
      exact ⟨y.1.2, (isIntegral_algHom_iff (algebraMap K ℂ).toIntAlgHom (algebraMap K ℂ).injective).2 y.2⟩) fun x h k => mem_localizedIntegers_one_iff.2 ⟨hle h, k⟩
  exact noeth ft

theorem torsionFree_of_model (hF : FieldRow) (hK : FiniteDimensional ℚ K) (hle : K₀ ≤ K) (hC : CohA Φ S K) : ∃ M ≠ 0, ∀ M' ≠ 0, M ∣ M' →
    ∀ {n' : ℕ} {r : Fin n' → Fin n} (A : Subring (Tot Φ S → ℂ)) (X : Dat A n' g Φ.ι), Model Φ S (IntegersAwayFrom₂ K M') r A X → X.Rules → ∀ q : ℕ, q ≠ 0 → X.Tf q := by
  letI : LinearOrder Φ.ι := LinearOrder.lift' _ (Fintype.equivFin Φ.ι).injective
  haveI : Nonempty Φ.ι := ⟨Φ.o⟩
  haveI := noeth_one (Φ := Φ) (S := S) hle
  obtain ⟨m, hm, sb⟩ := sat_B (L := LL Φ S (IntegersAwayFrom₂ K 1)) (x := xx Φ S)
  obtain ⟨m0, hm0, s0⟩ := sat_lo (L := LL Φ S (IntegersAwayFrom₂ K 1)) (xx Φ S) 0 fun (_ : Unit) _ => 1
  obtain ⟨m1, hm1, s1⟩ := sat_lo (L := LL Φ S (IntegersAwayFrom₂ K 1)) (xx Φ S) 1 fun k => c1 fun i => TotalSpaceChartFunction Φ S i k
  obtain ⟨m2, hm2, s2⟩ := sat_lo (L := LL Φ S (IntegersAwayFrom₂ K 1)) (xx Φ S) 2 fun p => c2 (et (TotalSpaceChartFunction Φ S) p)
  refine ⟨2 * m * m0 * m1 * m2, by positivity, fun M hM hd _ _ A X h hR q hq => ?_⟩
  have l1 : LL Φ S (IntegersAwayFrom₂ K 1) ≤ LL Φ S (IntegersAwayFrom₂ K M) := baseRing_mono (integerRing_one_le M)
  have l2 : LL Φ S (IntegersAwayFrom₂ K M) ≤ LL Φ S K := baseRing_mono fun _ => mem_field_of_mem_localizedIntegers₂
  have l3 : LL Φ S (IntegersAwayFrom₂ K M) ≤ subringLocalizationNat (LL Φ S (IntegersAwayFrom₂ K 1)) (invertibleNaturals (LL Φ S (IntegersAwayFrom₂ K M))) := baseRing_le_subringLocalizationNat (integersAway_le_subringLocalizationNat hM (mem_natUnits_baseRing_of_dvd hM dvd_rfl))
  have l4 : LL Φ S K ≤ subringLocalizationNat (LL Φ S (IntegersAwayFrom₂ K 1)) (nonZeroDivisors ℕ) := baseRing_le_subringLocalizationNat fun c hc => by
    obtain ⟨b, h1, h2⟩ := hF.2.2.2 K hK c hc
    exact integersAway_le_subringLocalizationNat h1 (mem_nonZeroDivisors_of_ne_zero h1) (h2 b h1 dvd_rfl)
  have un : ∀ a b, 2 * m * m0 * m1 * m2 = a * b → a ∈ invertibleNaturals (LL Φ S (IntegersAwayFrom₂ K M)) := fun a b e => mem_natUnits_baseRing_of_dvd hM (Dvd.dvd.trans ⟨b, e⟩ hd)
  have c2 : Coh X.L X.B X.ph := (coh_iff h).2 ⟨
    sp0.1 fun F k => s0 _ _ l1 l3 l4 (un _ (2 * m * m1 * m2) (by ring)) F k (sp0.2 hC.1 F fun s c => mem_chartSubmodule_of_le l2 (k s c)),
    (sp1 _).1 fun F k => s1 _ _ l1 l3 l4 (un _ (2 * m * m0 * m2) (by ring)) F k ((sp1 _).2 hC.2.1 F fun s c => mem_chartSubmodule_of_le l2 (k s c)),
    ind_pull (T := Unit) (fun _ => RingHom.id _) (fun _ => LL Φ S K) (fun _ => BB Φ S K) (fun _ => l2) (fun _ s => chB_mono l2 _ le_rfl)
      (fun x h => h ()) fun _ => hC.2.2⟩
  have t2 : T2 X.L X.B X.ph q := reduction_condition_of_map_injective A.subtype_injective Φ.o (by
    rw [B_eq h, subtype_chartFunction_eq h, h.L_eq]
    refine t2_of l2 (cst_mem (inv_mem (natCast_mem K (2 * q)))) (funext fun w => ?_) (zt h hR)
      (s2 _ _ l1 l3 l4 (un _ (2 * m * m0 * m1) (by ring)))
    show ((2 * q : ℕ) : ℂ)⁻¹ * (2 * q) = 1
    push_cast
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (by exact_mod_cast hq)))
  have h0 : ∀ k : ℕ, k ≠ 0 → ∀ x : A, k * x = 0 → x = 0 := fun k hk x e => Subtype.ext (funext fun w =>
    (mul_eq_zero.1 (show (k : ℂ) * x.1 w = 0 from congrFun (congrArg Subtype.val e) w)).resolve_left (by exact_mod_cast hk))
  have hs : ∀ s (x : A), s.Nonempty → q * x ∈ X.B s → x ∈ X.B s := fun s x a b =>
    (mem_B h).2 (sb _ l1 l3 (un _ (2 * m0 * m1 * m2) (by ring)) s a _
      ((mem_B h).1 (sat_univ h.gen hR h0 hq (LevelRing.M.chartRing_mono₂ h.gen (Set.subset_univ s) b))) q hq ((mem_B h).1 b))
  obtain ⟨-, u, u1, u2⟩ := un 2 (m * m0 * m1 * m2) (by ring)
  rw [LL, ← h.L_eq] at u1
  obtain ⟨u, u1, rfl⟩ := u1
  exact ⟨h0 q hq, fun x k => c2.1 x fun i => hs _ x ⟨i, rfl⟩ (LevelRing.M.baseRing_le_chartRing_of_gen h.gen _ k), hs, coh_q (fun _ _ => LevelRing.M.chartRing_mono₂ h.gen) (LevelRing.M.baseRing_le_chartRing_of_gen h.gen) hs
    (zeta_mem h.gen hR) (u := ⟨u, u1⟩) (Subtype.ext u2) c2 t2⟩
end P

theorem tfRow_of (hF : FieldRow) (hD : DerRow) (hQ : SiegelFamiliesDef3) : TfRow := by
  intro K₀ n g Φ Z c l _ hS hΦ K hle hK
  obtain ⟨⟨M, hM, a⟩, b⟩ := hQ K₀ n g Φ Z c l hS hΦ K hle hK
  have hd := hD K₀ n g Φ Z c l hS hΦ
  refine ⟨?_, fun z hz hf => ?_⟩
  · obtain ⟨A, X, h⟩ := (hd K).1
    obtain ⟨m, hm, k⟩ := P.torsionFree_of_model hF hK hle ((P.coh_iff h).1 (a M hM dvd_rfl A X h))
    exact ⟨m, hm, fun M' h1 h2 A X h q hq _ => k M' h1 h2 A X h ((hd _).2.1 A X h) q hq.ne_zero⟩
  · obtain ⟨A, X, h⟩ := ((hd K).2.2 z hz).1
    obtain ⟨M, hM, a⟩ := b z hz hf
    obtain ⟨m, hm, k⟩ := P.torsionFree_of_model hF hK hle ((P.coh_iff h).1 (a M hM dvd_rfl A X h))
    exact ⟨m, hm, fun M' h1 h2 A X h q hq _ => k M' h1 h2 A X h (((hd _).2.2 z hz).2 A X h) q hq.ne_zero⟩

end MumfordTateTateForms.LG.LevelRing
