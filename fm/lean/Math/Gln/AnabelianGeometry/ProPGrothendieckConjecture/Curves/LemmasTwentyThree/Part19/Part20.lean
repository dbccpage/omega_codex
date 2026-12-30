import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition PlacesInDistinctOrbits)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
  {V : Fin (r + 1) → ValuationSubring T.KK} {R : CurveTowers.S.CharPTower p} {ρ : Y.Q →* R.F} {C : Fin (r + 1) → ValuationSubring R.E} {G : Subring (T.KK × R.E)} (F : ResidueMapGraph T v D x ζ S V R ρ C G)
  {U : OpenNormalSubgroup Y.Q} {U' : Subgroup R.F} (hU : U.toSubgroup = U'.comap ρ)
include F
omit F hp in
private theorem mul_div_div_mul_mul_cancel {E : Type} [Field E] {c t A B : E} (c0 : c ≠ 0) (A0 : A ≠ 0) (B0 : B ≠ 0) : c * (t / (A * B) / c * A * B) = t := by
  field_simp
include hU in
theorem trace_lead_pow_mem_graph (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {g' : ℕ} {t : Y.Q →* Y.Q} (rt : IsRetractionOfRank g' t) (kt : (t.ker : Set Y.Q) = DistinguishedElements T v) (oU : IsOpen (U' : Set R.F)) {c1 : Qb p} {μ : T.KK} {P : R.E} {N : ℕ}
    (g : ((c1⁻¹ • μ) ^ p ^ N, P) ∈ G) (fP : P ∈ levelSubfield₂ R U') :
    ((c1⁻¹ • ∑ᶠ q : t.range ⧸ U.toSubgroup.subgroupOf t.range, T.af q.out μ) ^ p ^ N, ∑ᶠ q : R.F ⧸ U', q.out • P) ∈ G ∧ ∑ᶠ q : R.F ⧸ U', q.out • P ∈ levelSubfield₂ R ⊤ := by
  rw [hU]
  let f := ρ.comp t.range.subtype
  have fs : Function.Surjective f := fun γ => by
    obtain ⟨d, rfl⟩ := F.rs γ
    have := (F.rk _).2 ((Set.ext_iff.1 kt (d⁻¹ * t d)).1 (by simp [rt.2.1]))
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact ⟨t.rangeRestrict d, this.symm⟩
  have oH : IsOpen (U'.comap f : Set t.range) := (oU.preimage F.rc).preimage continuous_subtype_val
  have : CompactSpace t.range := isCompact_iff_compactSpace.1 (isCompact_range rt.1)
  have := Subgroup.quotient_finite_of_isOpen _ oH
  have := Fintype.ofFinite (t.range ⧸ U'.comap f)
  have := Subgroup.quotient_finite_of_isOpen _ oU
  have := Fintype.ofFinite (R.F ⧸ U')
  constructor
  · rw [← CurveTowers.S.finsum_quotient_comap_smul_eq f fs U' P fP]
    change ((c1⁻¹ • ∑ᶠ q : t.range ⧸ U'.comap f, T.af q.out μ) ^ p ^ N, ∑ᶠ q : t.range ⧸ U'.comap f, f q.out • P) ∈ G
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.smul_sum]
    have each : ∀ q : t.range ⧸ U'.comap f, ((c1⁻¹ • T.af q.out μ) ^ p ^ N, f q.out • P) ∈ G := fun q => by
      have := F.ac _ _ q.out.1 g
      rwa [map_pow, Algebra.smul_def, map_mul, T.lin.1, ← Algebra.smul_def] at this
    have v1 : ∀ q : t.range ⧸ U'.comap f, v (c1⁻¹ • T.af q.out μ) ≤ 1 := fun q => by
      have := (F.le _ _ (each q)).1
      rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero _ hp.out.ne_zero)] at this
    exact mem_graph_of_abv_sub_lt_one F (sum_pair_mem Finset.univ each) (abv_sum_pow_prime_pow_sub_sum_lt_one na ((CurveTowers.T.K.absoluteValue_prime_pos_le_half cv).2.trans_lt (by norm_num)) Finset.univ _ v1 N).2
  · rw [finsum_eq_sum_of_fintype]
    exact fun γ _ => CurveTowers.S.smul_sum_quotient_out_smul fP γ
theorem Mo_disc_of_order_first_cusp (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {L : IntermediateField (Qb p) T.KK} (hL : L = fx (Qb p) T.af ⊤) {W : CurveTowers.T.L.ResidueDisc₂ T.KK} {s : T.KK} (P : IsSpecialFibrePoint₂ p v W.W) (u : IsParameterAt L W.W s)
    (gw : ∀ b y, (b, y) ∈ G → b ∈ L → (b ∈ W.W ↔ y ∈ C 0)) {c1 : Qb p} (c0 : c1 ≠ 0) {μ : T.KK} {τ : R.E} {N : ℕ} {n : ℤ} (g : ((c1⁻¹ • μ) ^ p ^ N, τ) ∈ G) (fτ : τ ∈ levelSubfield₂ R ⊤)
    (od : ∀ y, R.IsParameterAtPlace (C 0) y → HasOrderAt₂ R (C 0) (τ / R.d y ^ p ^ N) n) (e : ℕ) : v μ = ‖c1‖ ∧ HasPowerOrderAt T v D L W s μ (N + e) (p ^ e * n) := by
  have pl := (F.gv.1 0).1
  obtain ⟨y, gy, pa⟩ := F.pa P gw hL u pl
  obtain ⟨dy0, y0⟩ := deriv_ne_zero_and_ne_zero_of_Pa F.ok pa
  have o := od y pa y pa
  have vy : (C 0).valuation y ≠ 0 := (map_ne_zero _).2 y0
  have τ0 : τ ≠ 0 := fun h => zpow_ne_zero n vy (by rw [← o, h, zero_div, map_zero])
  have v1 : v (c1⁻¹ • μ) = 1 := by
    have := ((F.le _ _ g).2.1 τ0).1
    rwa [map_pow, pow_eq_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero N hp.out.ne_zero)] at this
  refine ⟨by rwa [Algebra.smul_def, map_mul, cv, norm_inv, inv_mul_eq_one₀ (norm_ne_zero_iff.2 c0), eq_comm] at v1, ?_⟩
  have gd : (D s, R.d y) ∈ G := (F.dr _ _ gy fun d _ => (tower_mem_fixedField_top_iff T _).1 (hL ▸ u.1) d).1
  have yz : y ^ ((p : ℤ) ^ e * n) ≠ 0 := zpow_ne_zero _ y0
  have dz : R.d y ^ p ^ (N + e) ≠ 0 := pow_ne_zero _ dy0
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = τ ^ p ^ e / (y ^ ((p : ℤ) ^ e * n) * R.d y ^ p ^ (N + e)) := ⟨_, rfl⟩
  have k0 : g0 ∈ levelSubfield₂ R ⊤ := hg0 ▸ div_mem (pow_mem fτ _) (mul_mem (zpow_mem (show y ∈ levelSubfield₂ R ⊤ from pa.2.1) _) (pow_mem (deriv_mem_levelSubfield F.ok pa.2.1) _))
  have u0 : (C 0).valuation g0 = 1 := by
    have e1 : g0 = (τ / R.d y ^ p ^ N) ^ p ^ e / y ^ ((p : ℤ) ^ e * n) := by
      rw [hg0, div_pow, ← pow_mul, ← pow_add, div_div, mul_comm]
    have e2 : ((C 0).valuation y ^ n) ^ p ^ e = (C 0).valuation y ^ ((p : ℤ) ^ e * n) := by
      rw [← zpow_natCast ((C 0).valuation y ^ n) (p ^ e), ← zpow_mul, mul_comm n]
      push_cast
      rfl
    rw [e1, map_div₀, map_pow, o, map_zpow₀, e2]
    exact div_self (zpow_ne_zero _ vy)
  obtain ⟨cc, hc⟩ := ((CurveTowers.S.p1_holds p R ⊤ hp.out F.ok).1 (C 0) pl).2.1 g0 ((A.P.valuation_eq_one_iff_mem_inv_mem₃ _ _).1 u0).2.1
  have cc0 : cc ≠ 0 := fun h => by
    rw [CurveTowers.S.CharPTower.HasValueAtPlace₈, h, map_zero, sub_zero, u0] at hc
    exact lt_irrefl _ hc
  obtain ⟨c', gc⟩ := F.ct cc
  have a0 : algebraMap R.k R.E cc ≠ 0 := (map_ne_zero _).2 cc0
  have nc : ‖c'‖ = 1 := by
    rw [← cv]
    exact ((F.le _ _ gc).2.1 a0).1
  obtain ⟨h, hm, gh⟩ := F.up (g0 / algebraMap _ _ cc) (div_mem k0 (algebraMap_mem_levelSubfield₂ R ⊤ cc))
  rw [← hL] at hm
  have h1 : W.valuation (h - 1) < 1 := by
    refine (F.lt P gw (A.P.pair_sub_mem gh (one_mem G : ((1 : T.KK), (1 : R.E)) ∈ G)) (sub_mem hm (one_mem L))).2 ?_
    rw [div_sub_one a0, map_div₀, valuation_const_eq_one_of_Pl pl cc0, div_one]
    exact hc
  have gX : (algebraMap _ _ c' * (h * s ^ ((p : ℤ) ^ e * n) * D s ^ p ^ (N + e)), τ ^ p ^ e) ∈ G := by
    have := A.P.mul_mem_graph gc (A.P.mul_mem_graph (A.P.mul_mem_graph gh (F.zp gy y0 ((p : ℤ) ^ e * n))) (A.P.pair_pow_mem₂ gd (p ^ (N + e))))
    rwa [hg0, mul_div_div_mul_mul_cancel a0 yz dz] at this
  have gY : ((c1⁻¹ • μ) ^ p ^ (N + e), τ ^ p ^ e) ∈ G := by
    have := A.P.pair_pow_mem₂ g (p ^ e)
    rwa [← pow_mul, ← pow_add] at this
  have lt := ((F.le _ _ gX).2.2 _).1 gY
  refine ⟨c1 ^ p ^ (N + e) * c', h, hm, h1, ?_⟩
  rw [show μ ^ p ^ (N + e) - (c1 ^ p ^ (N + e) * c') • (h * s ^ ((p : ℤ) ^ e * n) * D s ^ p ^ (N + e)) = c1 ^ p ^ (N + e) • ((c1⁻¹ • μ) ^ p ^ (N + e) - algebraMap _ _ c' * (h * s ^ ((p : ℤ) ^ e * n) * D s ^ p ^ (N + e))) by
    rw [smul_sub, smul_pow, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ c0), one_smul, mul_smul, Algebra.smul_def c'], Algebra.smul_def, map_mul, cv, norm_mul, nc, mul_one]
  exact mul_lt_of_lt_one_right (norm_pos_iff.2 (pow_ne_zero _ c0)) lt
omit F hp
theorem leadsAtGenericPoint_of_nodalCurveReduction (bf : CuspidalFrameLemma) (_ : FT) (_ : NormFormsOnRadicialLayer) (_ : ClosedNormsLemma) (_ : UnramifiedClassesPairing) (p0 : P0) (gr : FreeLayersOverBase) (xb : LeadsFormGroups) (xj : X.ResidueFreeLeads) (gp : MeansOfNearSizes) (m3 : M3) : LeadsAtGenericPoint := by
  intro p hp Y T v D x fl na cv xm dx ζ γ r S V hζ mk t re kt W s τ dk sz sz0 _ e he
  obtain ⟨R, ρ, C, G, F⟩ := exists_residueMapGraph bf p0 p Y T v D x fl na cv xm dx ζ γ r S V hζ mk
  obtain ⟨iv, -, -, -⟩ := bf p Y T v D x fl na cv xm dx ζ γ r S V hζ mk
  obtain ⟨ξ0, rg, hz⟩ := mk.2.2.2.2.2.2.2
  obtain ⟨ω, fω, hω⟩ := F.om rg hz
  have ek : ρ.ker = t.ker := SetLike.ext fun d => (F.rk d).trans (Set.ext_iff.1 kt d).symm
  have card : Nat.card {l : R.F →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ γ := (card_locallyConstantHom_eq_card_continuousHom F.rc F.rs p).trans (ek ▸ re.2.2.2)
  obtain ⟨U', hX⟩ := xj p R ⊤ hp.out F.ok r C Y.odd F.gv γ ω card fω hω
  obtain ⟨c, c1, hgp⟩ := gp p
  obtain ⟨k', k0, kc⟩ := exists_inv_le_norm_primitiveRoot_sub_one Y.odd hζ c1
  obtain ⟨W', P', gw', z'⟩ := F.pt (C 0) (F.gv.1 0).1
  have zW' := z'.2 ⟨1, by simp⟩
  have zW := (sz _).1 sz0
  have gw : ∀ b y, (b, y) ∈ G → b ∈ fx (Qb p) T.af ⊤ → (b ∈ W.W ↔ y ∈ C 0) := fun b y h m =>
    ⟨fun i => (gw' b y h).1 (A.P.place_lies_in_unique_disc cv mk.2.2.2.1 dk.1 P' zW zW' b m i), fun i => A.P.place_lies_in_unique_disc cv mk.2.2.2.1 P' dk.1 zW' zW b m ((gw' b y h).2 i)⟩
  obtain ⟨U, hU⟩ : ∃ U : OpenNormalSubgroup Y.Q, U.toSubgroup = U'.toSubgroup.comap ρ := ⟨⟨U'.toOpenSubgroup.comap ρ F.rc, Subgroup.Normal.comap U'.isNormal' ρ⟩, rfl⟩
  have tU : t.ker ≤ U.toSubgroup := fun d h => by
    rw [hU, Subgroup.mem_comap, MonoidHom.mem_ker.1 (ek ▸ h : d ∈ ρ.ker)]
    exact one_mem _
  refine (hX e he).mono fun a ⟨ha, hj⟩ => ⟨ha, fun j => ?_⟩
  obtain ⟨cc, hcc⟩ := hj j k' k0
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hcc
  filter_upwards [eventually_ge_atTop (n0 + 1)] with k hk B J ba jn di hB
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  filter_upwards [eventually_ge_atTop (κ + cc + 1)] with Cc hC i hi
  obtain ⟨ee, rfl⟩ : ∃ ee, Cc = κ + cc + 1 + ee := ⟨_, (Nat.add_sub_cancel' hC).symm⟩
  obtain ⟨le, P, hP, od⟩ := hn0 (κ + cc) (by omega) (i * p ^ cc) (by rcases hi with rfl | rfl; exacts [.inl (zero_mul _), .inr rfl])
  have kf := filledKernel_le_normal_and_le_ker S re B J a
  have fk := (gr p Y γ r S t re B J a _ ba jn di rfl).1
  have hxb := xb p Y T v D ζ t x na cv hζ (mk.1 ▸ re.2.1) iv (fun d => Set.ext_iff.1 kt d) mk.2.2.2.1.1 dx B _ U (sup_le kf.1 ba.1) kf.2.1 kf.2.2 fk tU
  have hg := hgp p Y T v D ζ t x na cv hζ (mk.1 ▸ re.2.1) iv (fun d => Set.ext_iff.1 kt d) mk.2.2.2.1.1 dx B _ U (sup_le kf.1 ba.1) kf.2.1 kf.2.2 fk tU rfl
  have E : ValuationRadiusFamily T v D ζ S U a c (LeadsOfSize T v D ζ (Kf S B J a ⊔ t.range ⊓ U.toSubgroup)) :=
    { m3 := fun m m' η η' Rr Rr' b hb l1 l2 l3 l4 h1 h2 => by
        obtain ⟨A1, A2⟩ := m3 p Y T v D x fl na cv xm dx ζ γ r S V hζ mk t re kt U m m' η η' Rr Rr' a _ b hb l1 l2 l3 l4 h1 h2 rfl
        have mono := Xs_antitone (T := T) (v := v) (D := D) (ζ := ζ) (sup_le_sup_right (filledKernel_le_markPower_sup_closure S B J a hB) (t.range ⊓ U.toSubgroup))
        exact ⟨fun h => (A1 h).imp fun ξ o => ⟨mono _ o.1, o.2⟩, fun k hk => (A2 k hk).imp fun ξ o => ⟨mono _ o.1, o.2⟩⟩
      gp := hg
      zr := fun ρ h => (hxb ρ h).1
      sb := fun ρ h ξ m => (((hxb ρ h).2.2 ξ).2 m).2.1 }
  obtain ⟨c1', hc1⟩ := IsAlgClosed.exists_pow_nat_eq ((ζ (k' + 1) - 1) ^ (i * p ^ cc * p ^ k')) (pow_pos hp.out.pos (κ + cc))
  have zz := CurveTowers.U.norm_primitiveRoot_sub_one_bounds Y.odd hζ k'
  have z0 : ζ (k' + 1) - 1 ≠ 0 := norm_pos_iff.1 (lt_trans (by have := hp.out.pos; positivity) zz.1)
  have c10 : c1' ≠ 0 := fun o => pow_ne_zero (i * p ^ cc * p ^ k') z0 (by rw [← hc1, o, zero_pow (pow_ne_zero _ hp.out.ne_zero)])
  have nc : ‖c1'‖ = ‖ζ (κ + 1) - 1‖ ^ i := (pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero (κ + cc) hp.out.ne_zero)).1 (by rw [← norm_pow, hc1, norm_pow, norm_root_sub_one_pow_pow_eq Y.odd hζ])
  obtain ⟨μ, hμ, g⟩ := exists_lead_pow_mem_graph_of_mem_closure F hU E na cv k0 le hc1 z0 kc (zz.2.1.le.trans c1.le) (inv_le_one_of_one_le₀ c1.le) c1.le hP
  obtain ⟨g2, f2⟩ := trace_lead_pow_mem_graph F hU na cv re.2.1 kt U'.isOpen g (mem_levelSubfield_of_mem_closure_products F hP)
  obtain ⟨e1, e2⟩ := Mo_disc_of_order_first_cusp F cv rfl dk.1 dk.2.1 gw c10 g2 f2 od ee
  refine ⟨_, nc ▸ (((hxb _ (norm_pos_iff.2 c10)).2.2 μ).2 hμ).2.2, nc ▸ e1, ?_⟩
  convert e2 using 1
  · omega
  · ring
end ProPGrothendieck.CurveTowers.W
