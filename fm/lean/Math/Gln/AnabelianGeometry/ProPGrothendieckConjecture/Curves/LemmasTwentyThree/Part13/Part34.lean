import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part36

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition PlacesInDistinctOrbits)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
set_option maxHeartbeats 400000 in
theorem leadingTermsAtGenericPoint_of (bf : CuspidalFrameLemma) (xa : LeadingTermsFormGroups) (p0 : P0) (xi : X.CuspidalLeadsInCharP) (gn : MeansOfUnequalSizes) (m2 : M2) (rc : ClassesWithTwoPoles₂) : LeadingTermsAtGenericPoint := by
  intro p hp Y T v D x fl na cv xm dx ζ γ r S V hζ mk t re tk L W s hL dk sz e he
  obtain ⟨R, ρ, C, G, F⟩ := exists_residueMapGraph bf p0 p Y T v D x fl na cv xm dx ζ γ r S V hζ mk
  obtain ⟨iv, -, -, -⟩ := bf p Y T v D x fl na cv xm dx ζ γ r S V hζ mk
  obtain ⟨cG, cG1, gn⟩ := gn p
  have ⟨yg, _, _, gd, _, _, _, ξ₀, rg, hz⟩ := mk
  have it : ∀ d, t d = 1 ↔ d ∈ DistinguishedElements T v := fun d => Set.ext_iff.1 tk d
  have vp := g2_v1 cv (hζ 1).1
  obtain ⟨W', P', gw', z'⟩ := F.pt (C 0) (F.gv.1 0).1
  have sz' := z'.2 ⟨1, by simp⟩
  subst hL
  have gw : ∀ b y, (b, y) ∈ G → b ∈ fx (Qb p) T.af ⊤ → (b ∈ W.W ↔ y ∈ C 0) := fun b y h m => by
    rw [← gw' b y h]
    exact ⟨A.P.place_lies_in_unique_disc cv gd dk.1 P' sz sz' b m, A.P.place_lies_in_unique_disc cv gd P' dk.1 sz' sz b m⟩
  obtain ⟨y, hs, pa⟩ := F.pa dk.1 gw rfl dk.2.1 (F.gv.1 0).1
  obtain ⟨ω, fω, hω⟩ := F.om rg hz
  have kr : ρ.ker = t.ker := Subgroup.ext fun d => (F.rk d).trans (it d).symm
  obtain ⟨U', fr⟩ := xi p R ⊤ hp.out F.ok r C Y.odd F.gv γ ω (by rw [card_locallyConstantHom_eq_card_continuousHom F.rc F.rs p, kr]; exact re.2.2.2) fω hω
  let U : OpenNormalSubgroup Y.Q := { toOpenSubgroup := U'.toOpenSubgroup.comap ρ F.rc, isNormal' := U'.isNormal'.comap ρ }
  have hU : U.toSubgroup.map ρ = U'.toSubgroup := Subgroup.map_comap_eq_self_of_surjective F.rs _
  have iU : DistinguishedElements T v ⊆ U := fun d h => show ρ d ∈ U'.toSubgroup from (F.rk d).2 h ▸ one_mem _
  have tU : t.ker ≤ U.toSubgroup := fun d h => iU ((it d).1 h)
  have fk := (rc p Y γ r S ⊤ (by have := re.1; omega)).1
  have rt : IsRetractionOfRank Y.g t := yg ▸ re.2.1
  have oH : IsOpen (U.toSubgroup.subgroupOf t.range : Set t.range) := U.isOpen'.preimage continuous_subtype_val
  have : CompactSpace t.range := isCompact_iff_compactSpace.1 (isCompact_range rt.1)
  have := Subgroup.quotient_finite_of_isOpen _ oH
  have sL := dk.2.1.1
  have dL := (gd.1.2.2.2.2 s sL).1
  refine (fr e he).mono fun a ⟨ha, h⟩ => ⟨ha, fun n n0 c c1 => ?_⟩
  have nK : (CuspidalMarkPowerSubgroup S a).Normal := Subgroup.is_normal_topologicalClosure _
  have kK : CuspidalMarkPowerSubgroup S a ≤ t.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨i, rfl⟩
    have := re.2.2.1 i.succ 1
    simp only [cu, one_mul, inv_one, mul_one] at this
    show t (_ ^ _) = 1
    rw [map_pow, this, one_pow])) (isClosed_singleton.preimage rt.1)
  have xa' := xa p Y T v D ζ t x na cv hζ rt iv it gd.1 dx (CuspidalMarkPowerSubgroup S a) U nK kK (fk a) tU
  have gn' := gn p Y T v D ζ t x na cv hζ rt iv it gd.1 dx (CuspidalMarkPowerSubgroup S a) U nK kK (fk a) tU rfl
  obtain ⟨𝓧, h𝓧⟩ : ∃ 𝓧, 𝓧 = LeadsOfSize T v D ζ (CuspidalMarkPowerSubgroup S a ⊔ t.range ⊓ U.toSubgroup) := ⟨_, rfl⟩
  have x0 : ∀ ρ > 0, 0 ∈ 𝓧 ρ ∧ ∀ ξ, (ξ ∈ 𝓧 ρ ↔ (p : T.KK) * ξ ∈ 𝓧 (ρ / p)) ∧ (ξ ∈ 𝓧 ρ → (∀ ξ' ∈ 𝓧 ρ, ξ - ξ' ∈ 𝓧 ρ) ∧
      ∑ᶠ q : t.range ⧸ U.toSubgroup.subgroupOf t.range, T.af q.out ξ ∈ LeadsOfSize T v D ζ (CuspidalMarkPowerSubgroup S a ⊔ t.range) ρ) := by
    subst h𝓧
    exact fun ρ h => ⟨(xa' ρ h).1, fun ξ => ⟨((xa' ρ h).2.2 ξ).1, fun m => (((xa' ρ h).2.2 ξ).2 m).2⟩⟩
  have gn'' : ∀ (a b : ℕ) (ρ ρ' : ℝ) (ξ : Fin (p ^ (b + a) - p ^ b) → T.KK), 1 ≤ ρ' → ρ' ^ p ^ a = ρ → ρ ≤ cG → (∀ i, ξ i ∈ 𝓧 1) → ∀ y ∈ 𝓧 ρ, ∃ μ ∈ 𝓧 ρ', v (μ ^ p ^ (b + a) - y ^ p ^ b * ∏ i, ξ i) < ρ ^ p ^ b := by
    subst h𝓧
    exact gn'
  have m2' := fun m m' m'' Q Q' Q'' b hb l l' l'' q => m2 p Y T v D x fl na cv xm dx ζ γ r S V hζ mk t re tk U m m' m'' Q Q' Q'' a 𝓧 b hb l l' l'' q h𝓧
  have hGa := F.ga hU iU m2'
  have key : ∀ (Gs : Set R.E) (k c' A : ℕ) (n : ℤ) (κ κ' : Qb p), (∀ z ∈ Gs, (∀ γ ∈ U'.toSubgroup, γ • z = z) ∧ ∃ ξ, κ • ξ ∈ 𝓧 ‖κ‖ ∧ (ξ ^ p ^ (a + k), z) ∈ G) → 1 ≤ ‖κ'‖ → κ' ^ p ^ (A - (k + c')) = κ → ‖κ‖ ≤ cG →
      X.Tr R U'.toSubgroup C 0 a Gs k c' A n → ∃ ξ ∈ LeadsOfSize T v D ζ (CuspidalMarkPowerSubgroup S a ⊔ t.range) ‖κ'‖, v ξ = ‖κ'‖ ∧ HasPowerOrderAt T v D (fx (Qb p) T.af ⊤) W s ξ (a + A) n := by
    rintro Gs k c' A n κ κ' hGs k1 k2 k3 ⟨le, P, hP, od⟩
    obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left] at k2
    obtain ⟨iP, μ, m1, m3⟩ := F.cl na cv Y.odd vp (fun ρ h => ⟨(x0 ρ h).1, fun ξ m => (((x0 ρ h).2 ξ).2 m).1⟩) gn'' hGa hGs k1 k2 k3 hP
    have r0 := zero_lt_one.trans_le k1
    have q := F.ts na Y.odd vp rt.2.1 it (H := U.toSubgroup.subgroupOf t.range) rfl (fun d => (tower_mem_fixedField_top_iff T _).1 (IntermediateField.algebraMap_mem _ κ') d) iP m3
    obtain ⟨e1, e2⟩ := F.mo cv rfl dk.1 gw hs pa sL dL (norm_pos_iff.1 r0) q (fun γ _ => smul_finsum_quotient_out_smul _ P iP γ) (od y pa)
    exact ⟨_, (((x0 _ r0).2 μ).2 m1).2, e1, e2⟩
  obtain ⟨i, J, κ, J1, J0, hκ, κ1, κc, κe⟩ := exists_scalar_norm_slightly_above_one Y.odd hζ n0 (lt_min c1 cG1)
  obtain ⟨c', A, h⟩ := h (i + 2) (by omega)
  obtain ⟨t0, t1, t2⟩ := h _ rfl
  obtain ⟨κ', hκ'⟩ := IsAlgClosed.exists_pow_nat_eq κ (pow_pos hp.out.pos (A - (i + 2 + c')))
  have k1 : 1 ≤ ‖κ'‖ := by
    by_contra h
    exact (pow_lt_one₀ (norm_nonneg _) (not_le.1 h) (pow_ne_zero (A - (i + 2 + c')) hp.out.ne_zero)).not_ge (by rw [← norm_pow, hκ']; exact κ1)
  have one : ∀ z ∈ X.PowersOfMeans R U'.toSubgroup C 0 a, (∀ γ ∈ U'.toSubgroup, γ • z = z) ∧ ∃ ξ, (1 : Qb p) • ξ ∈ 𝓧 ‖(1 : Qb p)‖ ∧ (ξ ^ p ^ (a + 0), z) ∈ G :=
    fun z hz => ⟨(hGa z hz).1, (hGa z hz).2.imp fun ξ h => ⟨by simpa using h.1, h.2⟩⟩
  have p0' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hGb : ∀ z ∈ X.GluedLevelSet R U'.toSubgroup C 0 a (i + 2), (∀ γ ∈ U'.toSubgroup, γ • z = z) ∧ ∃ ξ, κ • ξ ∈ 𝓧 ‖κ‖ ∧ (ξ ^ p ^ (a + (i + 2)), z) ∈ G := fun z hz => by
    obtain ⟨z1, ξ, z2, z3⟩ := F.gb hU iU m2' (by omega) J1 J0 z hz
    refine ⟨z1, ξ, ?_, z3⟩
    rw [hκ, mul_smul, norm_mul, norm_pow, norm_pow, norm_inv, ProPGrothendieck.CurveTowers.C.norm_natCast_prime_eq_inv₂, inv_inv]
    exact inv_prime_pow_smul_mem_scaled (fun ρ h ξ => ((x0 ρ h).2 ξ).1) n (pow_pos ((inv_pos.2 p0').trans (ProPGrothendieck.CurveTowers.U.norm_primitiveRoot_sub_one_bounds Y.odd hζ (i + 1)).1) J) z2
  obtain ⟨ξ0, a0, b0, d0⟩ := key _ 0 0 A _ 1 1 one (by simp) (one_pow _) (by simpa using cG1.le) t0
  obtain ⟨ξ2, a2, b2, d2⟩ := key _ 0 0 A _ 1 1 one (by simp) (one_pow _) (by simpa using cG1.le) t2
  obtain ⟨ξ1, a1, b1, d1⟩ := key _ (i + 2) c' A _ κ κ' hGb k1 hκ' (κc.trans (min_le_right _ _)) t1
  refine ⟨![ξ0, ξ1, ξ2], A, i + 1 + (A - (i + 2 + c')), fun j => ?_, b0.trans norm_one, b2.trans norm_one, ?_, ?_⟩
  · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
    · rw [if_neg (by decide), show v (![ξ0, ξ1, ξ2] 0) = ‖(1 : Qb p)‖ from b0]
      exact ⟨a0, d0⟩
    · rw [if_neg (by decide), show v (![ξ0, ξ1, ξ2] 1) = ‖κ'‖ from b1]
      exact ⟨a1, d1⟩
    · rw [if_pos rfl, show v (![ξ0, ξ1, ξ2] 2) = ‖(1 : Qb p)‖ from b2]
      exact ⟨a2, d2⟩
  · show v ξ1 ≤ c
    rw [b1]
    exact (le_self_pow₀ k1 (pow_ne_zero (A - (i + 2 + c')) hp.out.ne_zero)).trans (by rw [← norm_pow, hκ']; exact κc.trans (min_le_left _ _))
  · show v ξ1 ^ _ = _
    rw [b1, pow_add, ← mul_assoc, mul_comm _ (p ^ (A - (i + 2 + c'))), pow_mul, ← norm_pow, hκ', κe]
end ProPGrothendieck.CurveTowers.W
