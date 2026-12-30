import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.TransversalIntegralBorel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43

variable {x : LocalCorrespondence.LF} {n i : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)}

abbrev μN (x : LocalCorrespondence.LF) (n i : ℕ) : Measure (RamanujanSelberg.Blk n i → x.K) := Measure.pi fun _ => SymplecticTransfer.localFieldHaar x.v

theorem ball_compact (m : ℤ) : IsCompact (Ball (x := x) (ι := RamanujanSelberg.Blk n i) m) := by
  have e : Ball (x := x) (ι := RamanujanSelberg.Blk n i) m = {u | ‖u‖ ≤ SymplecticTransfer.qv x.v ^ m} := by
    ext u; exact (pi_norm_le_iff_of_nonneg (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le m)).symm
  rw [e]; exact SymplecticTransfer.vec_ball_compact _

theorem ball_add {m : ℤ} {u u' : RamanujanSelberg.Blk n i → x.K} (h : u ∈ Ball m) (h' : u' ∈ Ball m) : u + u' ∈ Ball m :=
  fun p => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h p) (h' p))

theorem ball_neg {m : ℤ} {u : RamanujanSelberg.Blk n i → x.K} (h : u ∈ Ball m) : -u ∈ Ball m :=
  fun p => by rw [Pi.neg_apply, norm_neg]; exact h p

theorem ball_trans {m : ℤ} {u0 : RamanujanSelberg.Blk n i → x.K} (h0 : u0 ∈ Ball m) (φ : (RamanujanSelberg.Blk n i → x.K) → ℂ) :
    ∫ u in Ball m, φ (u0 + u) ∂μN x n i = ∫ u in Ball m, φ u ∂μN x n i := by
  have := (measurePreserving_add_left (μN x n i) u0).setIntegral_preimage_emb
    (Homeomorph.addLeft u0).measurableEmbedding φ (Ball m)
  rwa [show (u0 + ·) ⁻¹' Ball m = Ball m from Set.ext fun u => ⟨fun h => by
    simpa using ball_add (ball_neg h0) h, ball_add h0⟩] at this

theorem ball_ev (u : RamanujanSelberg.Blk n i → x.K) : ∀ᶠ m : ℤ in atTop, u ∈ Ball m := by
  simp only [Ball, Set.mem_ofPred_eq, eventually_all]; exact fun p => ball_mem _

theorem integ {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (g : GL (Fin n) x.K) (m : ℤ) :
    IntegrableOn (fun u => f (g * RamanujanSelberg.uni u)) (Ball m) (μN x n i) :=
  (loc_const hf g).continuousOn.integrableOn_compact (ball_compact m)

theorem cyclotomicLogKernel_int (h : Stab (PS C)) {z : PS C} (hz : z ∈ UnipotentCoinvariantKernel (restrictedRightTranslation (PS C) h) i) :
    ∀ g, ∀ᶠ m : ℤ in atTop, ∫ u in Ball m, z.1 (g * RamanujanSelberg.uni u) ∂μN x n i = 0 := by
  unfold UnipotentCoinvariantKernel at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u0, a, rfl⟩ := hy
    intro g
    filter_upwards [ball_ev u0] with m hm
    have e : ∀ u, (restrictedRightTranslation (PS C) h (RamanujanSelberg.uni u0) a - a).1 (g * RamanujanSelberg.uni u) = a.1 (g * RamanujanSelberg.uni (u0 + u)) - a.1 (g * RamanujanSelberg.uni u) :=
      fun u => by
        show a.1 (g * RamanujanSelberg.uni u * RamanujanSelberg.uni u0) - _ = _
        rw [mul_assoc, ← uni_add, add_comm u u0]
    simp only [e]
    rw [integral_sub ?_ (integ a.2 g m), ball_trans hm fun u => a.1 (g * RamanujanSelberg.uni u), sub_self]
    simp only [uni_add, ← mul_assoc]
    exact integ a.2 (g * RamanujanSelberg.uni u0) m
  | zero => exact fun g => Eventually.of_forall fun m => by simp
  | add a b _ _ ha hb =>
    intro g
    filter_upwards [ha g, hb g] with m hma hmb
    show ∫ u in Ball m, (a.1 (g * RamanujanSelberg.uni u) + b.1 (g * RamanujanSelberg.uni u)) ∂μN x n i = 0
    rw [integral_add (integ a.2 g m) (integ b.2 g m), hma, hmb, add_zero]
  | smul c a _ ha =>
    intro g
    filter_upwards [ha g] with m hm
    show ∫ u in Ball m, c • a.1 (g * RamanujanSelberg.uni u) ∂μN x n i = 0
    rw [integral_smul, hm, smul_zero]

theorem transversalIntegral_eq_zero_of_mem_NKerG (h : Stab (PS C)) {z : PS C} (hz : z ∈ UnipotentCoinvariantKernel (restrictedRightTranslation (PS C) h) i) (w : Shuffle₂ n i)
    (hv : Van i (wt w) z.1) : TransversalIntegral w z.1 = 0 := by
  obtain ⟨m, h1, h2⟩ := ((ballIntegral_eq_volume_mul_transversalIntegral z.2 w hv).and (cyclotomicLogKernel_int h hz (P0 w.1))).exists
  rw [h2] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (Complex.ofReal_ne_zero.2 (ball_pos _ m).ne')

def IntegralLeviEigenspace (C : Fin n → (x.Kˣ →* ℂˣ)) (i : ℕ) (χ : x.K →*₀ ℂ) : Submodule ℂ (PS C) where
  carrier := {f | ∀ l ∈ IntegralLeviSubgroup (x := x) (n := n) i, ∀ g, f.1 (g * l) = χ (secondBlockDet i l) * f.1 g}
  add_mem' := fun {a b} ha hb l hl g => by
    show a.1 _ + b.1 _ = _ * (a.1 _ + b.1 _)
    rw [ha l hl g, hb l hl g, mul_add]
  zero_mem' := fun l _ g => by simp
  smul_mem' := fun c a ha l hl g => by
    show c * a.1 _ = _ * (c * a.1 _)
    rw [ha l hl g]; ring

theorem van_of {χ : x.K →*₀ ℂ} {f : PS C} (hf : f ∈ IntegralLeviEigenspace C i χ) (w : Shuffle₂ n i)
    (h0 : ∀ u : RamanujanSelberg.Blk n i → x.K, f.1 (P0 w.1 * RamanujanSelberg.uni u) = 0) {l : GL (Fin n) x.K} (hl : IsLev i l) (u : RamanujanSelberg.Blk n i → x.K) :
    f.1 (P0 w.1 * l * RamanujanSelberg.uni u) = 0 := by
  obtain ⟨b, hb, hk⟩ := ArtinGaloisProofs.JacquetEigenFiniteDim.iwasawa l
  have hk' : b⁻¹ * l ∈ RamanujanSelberg.KO x.v n := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk
  have bb : BU i b := fun a c ha hc => hb (show c < a from Fin.lt_def.2 (by omega))
  obtain ⟨bl, z, hbl, eb, hent, -⟩ := lev_split bb
  have hub : bl.val.BlockTriangular id := fun a c hac => by
    by_cases hh : a.val < i ↔ c.val < i
    · rw [hent a c hh]; exact hb hac
    · exact hbl a c (by tauto)
  have hbu : BU i (b⁻¹ * l) := fun a c ha hc => by
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : d.val < i
    · rw [blockUpper_inv bb a d ha hd, zero_mul]
    · rw [hl d c (by simp [hd, hc]), mul_zero]
  obtain ⟨k, z', hk1, ek, -, hkO⟩ := lev_split hbu
  have hO := hkO hk'
  have el : l = bl * k * RamanujanSelberg.uni (cj k⁻¹ z + z') := by
    calc l = b * (b⁻¹ * l) := by group
      _ = bl * (RamanujanSelberg.uni z * k) * RamanujanSelberg.uni z' := by rw [ek, eb]; group
      _ = _ := by rw [blockUnipotent_mul_levi hk1, uni_add]; group
  rw [el, show P0 w.1 * (bl * k * RamanujanSelberg.uni (cj k⁻¹ z + z')) * RamanujanSelberg.uni u =
    P0 w.1 * bl * (RamanujanSelberg.uni (cj k (cj k⁻¹ z + z' + u)) * k) by
      simp only [← conj_uni hk1, uni_add]; group,
    principalSeries_apply_shuffle_mul f.2 (isShuffleUpperTriangular_of_levi hbl hub), ← mul_assoc, hf k hO, h0, mul_zero, mul_zero]

theorem van_all {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) {r : ℕ} (hr : ∀ w : Shuffle₂ n i, wt w < r) (hv : Van i r f) :
    f = 0 := funext fun g => by
  obtain ⟨w, b, k, u, hb, hk, rfl⟩ := cover i g
  exact supp_orbit hf hv w hb (mem_integralLevi_iff.1 hk).1 u (hr w)

theorem avg (h : Stab (PS C)) {χ : x.K →*₀ ℂ} {f : PS C} (hf : f ∈ IntegralLeviEigenspace C i χ) {r : ℕ} (hv : Van i r f.1)
    (h0 : ∀ w : Shuffle₂ n i, wt w = r → TransversalIntegral w f.1 = 0) :
    ∃ f' : PS C, f' ∈ IntegralLeviEigenspace C i χ ∧ Van i (r + 1) f'.1 ∧ f' - f ∈ UnipotentCoinvariantKernel (restrictedRightTranslation (PS C) h) i := by
  have ev : ∀ᶠ m : ℤ in atTop, ∀ w : Shuffle₂ n i, wt w = r →
      (∀ u : RamanujanSelberg.Blk n i → x.K, f.1 (P0 w.1 * RamanujanSelberg.uni u) ≠ 0 → ∀ p ∈ TransversalCoordinates w, ‖u p‖ ≤ SymplecticTransfer.qv x.v ^ m) ∧
      ∫ u in Ball m, f.1 (P0 w.1 * RamanujanSelberg.uni u) ∂μN x n i = 0 := eventually_all.2 fun w => by
    by_cases hw : wt w = r
    · filter_upwards [supp_bd f.2 w (hw ▸ hv), ballIntegral_eq_volume_mul_transversalIntegral f.2 w (hw ▸ hv)] with m h1 h2 _
      exact ⟨h1, by rw [h2, h0 w hw, mul_zero]⟩
    · exact Eventually.of_forall fun m e => absurd e hw
  obtain ⟨m, hm⟩ := ev.exists
  let B : AddSubgroup (RamanujanSelberg.Blk n i → x.K) :=
    { carrier := Ball m, zero_mem' := fun p => by simpa using zpow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le m,
      add_mem' := ball_add, neg_mem' := ball_neg }
  let G := Multiplicative B
  have : CompactSpace G := (isCompact_iff_compactSpace.1 (ball_compact m) : CompactSpace (Ball m))
  let ι : G →* GL (Fin n) x.K :=
    { toFun := fun u => RamanujanSelberg.uni (Multiplicative.toAdd u).1, map_one' := uni_zero, map_mul' := fun a b => uni_add _ _ }
  let ρ : G →* Module.End ℂ (PS C) := (restrictedRightTranslation (PS C) h).comp ι
  let H : Subgroup G := (ArtinGaloisProofs.JacquetEigenFiniteDim.vectorStabilizer₈ (rr (x := x) (n := n)) f.1).comap ι
  have hH : IsOpen (H : Set G) := (ArtinGaloisProofs.JacquetEigenFiniteDim.isOpen_stabilizer_rr_of_mem_principalSeries C f.2).preimage
    (RamanujanSelberg.UnipotentHeckeOperator.uni_cont.comp (continuous_subtype_val.comp continuous_toAdd))
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  obtain ⟨e, h1, h2⟩ := ArtinGaloisProofs.GenEigenPartAdditive.avg_fix ρ H f fun u hu => Subtype.ext hu
  refine ⟨e, ?_⟩
  have inv : ∀ (g : GL (Fin n) x.K), ∀ u ∈ Ball m, e.1 (g * RamanujanSelberg.uni u) = e.1 g := fun g u hu =>
    congrFun (congrArg Subtype.val (h1 (Multiplicative.ofAdd ⟨u, hu⟩))) g
  let J : GL (Fin n) x.K → PS C →ₗ[ℂ] ℂ := fun g =>
    { toFun := fun a => ∫ u in Ball m, a.1 (g * RamanujanSelberg.uni u) ∂μN x n i
      map_add' := fun a b => integral_add (integ a.2 g m) (integ b.2 g m)
      map_smul' := fun c a => integral_smul c _ }
  have key : ∀ g, ((μN x n i).real (Ball m) : ℂ) * e.1 g = ∫ u in Ball m, f.1 (g * RamanujanSelberg.uni u) ∂μN x n i := fun g => by
    have e1 : J g e = ((μN x n i).real (Ball m) : ℂ) * e.1 g := by
      show ∫ u in Ball m, e.1 (g * RamanujanSelberg.uni u) ∂μN x n i = _
      rw [setIntegral_congr_fun (ball_measurable _ m) (inv g), setIntegral_const, Complex.real_smul]
    rw [← e1]
    refine h2 (J g) fun u0 => ?_
    show ∫ u in Ball m, f.1 (g * RamanujanSelberg.uni u * RamanujanSelberg.uni (Multiplicative.toAdd u0).1) ∂μN x n i = _
    simp only [mul_assoc, ← uni_add, add_comm _ (Multiplicative.toAdd u0).1]
    exact ball_trans (Multiplicative.toAdd u0).2 fun u => f.1 (g * RamanujanSelberg.uni u)
  have hpos := Complex.ofReal_ne_zero.2 (ball_pos (x := x) (RamanujanSelberg.Blk n i) m).ne'
  have hchi : e ∈ IntegralLeviEigenspace C i χ := fun l hl g => by
    obtain ⟨hL, hK⟩ := mem_integralLevi_iff.1 hl
    refine mul_left_cancel₀ hpos ?_
    rw [key, mul_left_comm, key, ← integral_const_mul]
    have eu : ∀ u, f.1 (g * l * RamanujanSelberg.uni u) = χ (secondBlockDet i l) * f.1 (g * RamanujanSelberg.uni (cj l u)) := fun u => by
      rw [← hf l hl (g * RamanujanSelberg.uni (cj l u))]
      refine congrArg f.1 ?_
      rw [← conj_uni hL]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    simp only [eu]
    exact integral_ball_blockConj hL hK m fun u => χ (secondBlockDet i l) * f.1 (g * RamanujanSelberg.uni u)
  refine ⟨hchi, fun w hw l u hl => van_of hchi w (fun u => ?_) hl u, ?_⟩
  · refine (mul_eq_zero.1 (?_ : ((μN x n i).real (Ball m) : ℂ) * e.1 (P0 w.1 * RamanujanSelberg.uni u) = 0)).resolve_left hpos
    rw [key]
    simp only [mul_assoc, ← uni_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
    · refine setIntegral_eq_zero_of_forall_eq_zero fun u' _ => ?_
      have := hv w hw 1 (u + u') (TwoBlockLeviSubgroup i).one_mem
      rwa [mul_one] at this
    obtain ⟨hs, hI⟩ := hm w hw
    by_cases hu : ∀ p ∈ TransversalCoordinates w, ‖u p‖ ≤ SymplecticTransfer.qv x.v ^ m
    · have e : ∀ u', f.1 (P0 w.1 * RamanujanSelberg.uni (u + u')) =
          f.1 (P0 w.1 * RamanujanSelberg.uni (ext w (fun p => u p.1) + u')) := fun u' => by
        rw [rest f.2 w (u + u'), rest f.2 w (ext w (fun p => u p.1) + u')]
        refine congrArg f.1 (congrArg (fun z => P0 w.1 * RamanujanSelberg.uni (ext w z)) (funext fun p => ?_))
        simp [ext, p.2]
      simp only [e]
      refine (ball_trans (fun p => ?_) fun u => f.1 (P0 w.1 * RamanujanSelberg.uni u)).trans hI
      rw [ext]; split_ifs with hp
      · exact hu p hp
      · rw [norm_zero]; exact zpow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le m
    · refine setIntegral_eq_zero_of_forall_eq_zero fun u' hu' => by_contra fun hne => hu fun p hp => ?_
      have := ball_add (n := n) (i := i) (m := m) (u := fun q => if q ∈ TransversalCoordinates w then u q + u' q else 0)
        (fun q => ?_) (ball_neg hu') p
      · simpa [hp] using this
      · dsimp only
        split_ifs with hq
        · exact hs _ hne q hq
        · rw [norm_zero]; exact zpow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le m
  · rw [← (Submodule.Quotient.eq _)]
    exact h2 (UnipotentCoinvariantKernel (restrictedRightTranslation (PS C) h) i).mkQ fun u =>
      (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨_, f, rfl⟩)

theorem exists_lift_jacquetEigenspace (h : Stab (PS C)) {χ : x.K →*₀ ℂ} {a : PS C}
    (hy : (Submodule.Quotient.mk a : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) ∈ JacquetEigenspaceOfRep (restrictedRightTranslation (PS C) h) i χ) :
    ∃ f ∈ IntegralLeviEigenspace C i χ, (Submodule.Quotient.mk f : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) = Submodule.Quotient.mk a ∧
      ∀ r, Van i r a.1 → Van i r f.1 := by
  by_cases h0 : (Submodule.Quotient.mk a : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) = 0
  · exact ⟨0, zero_mem _, by rw [h0]; rfl, fun _ _ _ _ _ _ _ => rfl⟩
  let L := IntegralLeviSubgroup (x := x) (n := n) i
  have : CompactSpace L := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GenEigenPartAdditive.isCompact_integralLevi i)
  let ρ : L →* Module.End ℂ (PS C) :=
    { toFun := fun k => (χ (secondBlockDet i k.1))⁻¹ • restrictedRightTranslation (PS C) h k.1
      map_one' := by simp [secondBlockDet_one]
      map_mul' := fun k k' => by
        rw [Subgroup.coe_mul, secondBlockDet_levi_mul (mem_integralLevi_iff.1 k.2).1, map_mul, mul_inv, map_mul, smul_mul_smul_comm] }
  let S : Subgroup L := (ArtinGaloisProofs.JacquetEigenFiniteDim.vectorStabilizer₈ (rr (x := x) (n := n)) a.1).comap L.subtype
  have : Finite (L ⧸ S) := Subgroup.quotient_finite_of_isOpen S ((ArtinGaloisProofs.JacquetEigenFiniteDim.isOpen_stabilizer_rr_of_mem_principalSeries C a.2).preimage continuous_subtype_val)
  have tau : ∀ k : L, (χ (secondBlockDet i k.1))⁻¹ •
      (Submodule.Quotient.mk (restrictedRightTranslation (PS C) h k.1 a) : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) = Submodule.Quotient.mk a := fun k => by
    have hk : k.1 ∈ RamanujanSelberg.KO x.v n ⊓ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i := ArtinGaloisProofs.JacquetOperatorsCommute.lo_eq (x := x) (n := n) i ▸ k.2
    exact ArtinGaloisProofs.GenEigenPartAdditive.mem_jacquetEigenspaceOfRep.1 hy ⟨k.1, hk.2⟩ hk.1
  have hfix : ∀ k ∈ S, ρ k a = a := fun k hk => by
    have e : restrictedRightTranslation (PS C) h k.1 a = a := Subtype.ext hk
    have := tau k
    rw [e] at this
    show ((χ (secondBlockDet i k.1))⁻¹ • restrictedRightTranslation (PS C) h k.1) a = a
    rw [LinearMap.smul_apply]
    rw [e, smul_left_injective ℂ h0 (this.trans (one_smul ℂ _).symm), one_smul]
  obtain ⟨e, h1, h2⟩ := ArtinGaloisProofs.GenEigenPartAdditive.avg_fix ρ S a hfix
  refine ⟨e, fun l hl g => ?_, h2 (UnipotentCoinvariantKernel (restrictedRightTranslation (PS C) h) i).mkQ fun k => ?_, fun r hr w hw l u hl => ?_⟩
  rotate_left
  rotate_left
  · let p : PS C →ₗ[ℂ] ℂ := (LinearMap.proj (P0 w.1 * l * RamanujanSelberg.uni u)).comp (PS C).subtype
    refine (h2 p fun k => ?_).trans (hr w hw l u hl)
    show (χ (secondBlockDet i k.1))⁻¹ * (rr k.1 a.1) (P0 w.1 * l * RamanujanSelberg.uni u) = a.1 (P0 w.1 * l * RamanujanSelberg.uni u)
    rw [van_lev hr (mem_integralLevi_iff.1 k.2).1 w hw l u hl, hr w hw l u hl, mul_zero]
  swap
  · show Submodule.Quotient.mk ((χ (secondBlockDet i k.1))⁻¹ • restrictedRightTranslation (PS C) h k.1 a) = Submodule.Quotient.mk a
    rw [Submodule.Quotient.mk_smul]
    exact tau k
  have := congrFun (congrArg Subtype.val (h1 ⟨l, hl⟩)) g
  rw [← this]
  show _ = _ * ((χ (secondBlockDet i l))⁻¹ * e.1 (g * l))
  rw [mul_inv_cancel_left₀ ?_]
  refine chi_ne fun e0 => ?_
  have hd := secondBlockDet_levi_mul (mem_integralLevi_iff.1 hl).1 l⁻¹
  rw [mul_inv_cancel, secondBlockDet_one, e0, zero_mul] at hd
  exact one_ne_zero hd

end ArtinGaloisProofs.ShuffleOrbitFiltration
