import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.OrbitCover
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.JacquetExactness
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.ContractingOperator
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43

variable {x : LocalCorrespondence.LF} {n i : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)}

def Van (i r : ℕ) (f : GL (Fin n) x.K → ℂ) : Prop :=
  ∀ w : Shuffle₂ n i, wt w < r → ∀ (l : GL (Fin n) x.K) (u : RamanujanSelberg.Blk n i → x.K), IsLev i l → f (P0 w.1 * l * RamanujanSelberg.uni u) = 0

theorem uni_inj {u u' : RamanujanSelberg.Blk n i → x.K} (h : RamanujanSelberg.uni u = RamanujanSelberg.uni u') : u = u' :=
  funext fun p => by rw [← uni_ent u p, h, uni_ent]

theorem vanishesBelow_rightTranslate {r : ℕ} {f : GL (Fin n) x.K → ℂ} (h : Van i r f) {l : GL (Fin n) x.K} (hl : IsLev i l)
    (z : RamanujanSelberg.Blk n i → x.K) : Van i r (rr (l * RamanujanSelberg.uni z) f) := fun w hw m u hm => by
  show f (_ * _) = 0
  rw [show P0 w.1 * m * RamanujanSelberg.uni u * (l * RamanujanSelberg.uni z) = P0 w.1 * (m * l) * RamanujanSelberg.uni (cj l⁻¹ u + z) by
    rw [uni_add, ← mul_assoc, mul_assoc (P0 w.1 * m), blockUnipotent_mul_levi hl u]; group]
  exact h w hw _ _ ((TwoBlockLeviSubgroup i).mul_mem hm hl)

theorem supp_orbit {r : ℕ} {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (hv : Van i r f) (w : Shuffle₂ n i)
    {b k : GL (Fin n) x.K} (hb : b.val.BlockTriangular id) (hk : IsLev i k) (u : RamanujanSelberg.Blk n i → x.K) (hw : wt w < r) :
    f (b * P0 w.1 * k * RamanujanSelberg.uni u) = 0 := by
  rw [mul_assoc, mul_assoc, ArtinGaloisProofs.JacquetEigenFiniteDim.law C hf b _ hb, ← mul_assoc, hv w hw k u hk, mul_zero]

def Ball {ι : Type} (m : ℤ) : Set (ι → x.K) := {u | ∀ p, ‖u p‖ ≤ SymplecticTransfer.qv x.v ^ m}

def ext (w : Shuffle₂ n i) (z : TransversalCoordinates w → x.K) : RamanujanSelberg.Blk n i → x.K := fun p => if h : p ∈ TransversalCoordinates w then z ⟨p, h⟩ else 0

def TransversalIntegral (w : Shuffle₂ n i) (f : GL (Fin n) x.K → ℂ) : ℂ :=
  ∫ z : TransversalCoordinates w → x.K, f (P0 w.1 * RamanujanSelberg.uni (ext w z)) ∂Measure.pi fun _ => SymplecticTransfer.localFieldHaar x.v

theorem fac_one (k : Fin n) : fac C k 1 = 1 := by
  simp [fac, cK, show Units.mk0 (1 : x.K) one_ne_zero = 1 from Units.ext rfl]

theorem rest {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (w : Shuffle₂ n i) (u : RamanujanSelberg.Blk n i → x.K) :
    f (P0 w.1 * RamanujanSelberg.uni u) = f (P0 w.1 * RamanujanSelberg.uni (ext w fun p => u p.1)) := by
  have e : u = (u - ext w fun p => u p.1) + ext w fun p => u p.1 := by simp
  conv_lhs => rw [e, uni_add, ← mul_assoc]
  have hq : IsShuffleUpperTriangular w (RamanujanSelberg.uni (u - ext w fun p => u p.1)) := fun a c hac => by
    have hne : a ≠ c := fun e => by subst e; exact lt_irrefl _ hac
    by_cases h : a.val < i ∧ i ≤ c.val
    · rw [uni_ent _ ⟨(a, c), h⟩, Pi.sub_apply, ext, dif_pos (show (⟨(a, c), h⟩ : RamanujanSelberg.Blk n i) ∈ TransversalCoordinates w from hac), sub_self]
    · simp [uni_val, RamanujanSelberg.blk, h, hne]
  rw [principalSeries_apply_shuffle_mul hf hq, Finset.prod_eq_one fun a _ => ?_, one_mul]
  rw [show (RamanujanSelberg.uni (u - ext w fun p => u p.1)).val a a = 1 by
    have : ¬ (a.val < i ∧ i ≤ a.val) := by omega
    simp [uni_val, RamanujanSelberg.blk, this], fac_one]

theorem mu_pos (w : Shuffle₂ n i) {b l : GL (Fin n) x.K} (hb : b.val.BlockTriangular id) (hl : IsLev i l)
    (u : RamanujanSelberg.Blk n i → x.K) : mu w (b * P0 w.1 * l * RamanujanSelberg.uni u) ≠ 0 := by
  have e : (b * P0 w.1 * l * RamanujanSelberg.uni u).val.submatrix (fun a : {a : Fin n // a.val < i} => w.1 a.1) (fun a => a.1) =
      b.val.submatrix (fun a : {a : Fin n // a.val < i} => w.1 a.1) (fun a : {a : Fin n // a.val < i} => w.1 a.1) *
        l.val.submatrix (fun a : {a : Fin n // a.val < i} => a.1) (fun a : {a : Fin n // a.val < i} => a.1) := Matrix.ext fun a c => by
    rw [Matrix.submatrix_apply, lev_col _ hl u _ _ c.2, Matrix.mul_apply]
    simp [mul_P0]
  rw [mu, e, Matrix.det_mul, Matrix.det_of_isUpperTriangular]
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => ?_) ?_
    · have := b.det_ne_zero
      rw [Matrix.det_of_isUpperTriangular hb] at this
      exact Finset.prod_ne_zero_iff.1 this _ (Finset.mem_univ _)
    · have := l.det_ne_zero
      rw [Matrix.twoBlockTriangular_det l.val (fun a : Fin n => a.val < i) (fun a ha c hc => hl a c (by simp [ha, hc]))] at this
      exact left_ne_zero_of_mul this
  · exact fun a c hac => hb (w.2 c.1 a.1 (iff_of_true c.2 a.2) hac)

theorem ball_mem (R : ℝ) : ∀ᶠ m : ℤ in atTop, R ≤ SymplecticTransfer.qv x.v ^ m := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (SymplecticTransfer.one_lt_residueCard₇ (v := x.v))
  refine eventually_atTop.2 ⟨(N : ℤ), fun m hm => hN.le.trans ?_⟩
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ (v := x.v)).le hm

theorem supp_bd {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (w : Shuffle₂ n i) (hv : Van i (wt w) f) :
    ∀ᶠ m : ℤ in atTop, ∀ u : RamanujanSelberg.Blk n i → x.K, f (P0 w.1 * RamanujanSelberg.uni u) ≠ 0 → ∀ p ∈ TransversalCoordinates w, ‖u p‖ ≤ SymplecticTransfer.qv x.v ^ m := by
  have hs : IsOpen {g : GL (Fin n) x.K | f g = 0} := by
    rw [isOpen_iff_forall_mem_open]
    refine fun g hg => ⟨(fun k => g * k) '' (ArtinGaloisProofs.JacquetEigenFiniteDim.vectorStabilizer₈ (rr (x := x) (n := n)) f : Set _), ?_,
      (Homeomorph.mulLeft g).isOpenMap _ (ArtinGaloisProofs.JacquetEigenFiniteDim.isOpen_stabilizer_rr_of_mem_principalSeries C hf), ⟨1, one_mem _, mul_one g⟩⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (congrFun hk g).trans hg
  have hc : ∀ w' : Shuffle₂ n i, Continuous fun g : GL (Fin n) x.K => mu w' g := fun w' =>
    (Units.continuous_val.matrix_submatrix _ _).matrix_det
  let S : Set (GL (Fin n) x.K) := {g | f g ≠ 0 ∧ ∀ w' : Shuffle₂ n i, w' ≠ w → wt w ≤ wt w' → mu w' g = 0}
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    exact hs.isClosed_compl.inter (isClosed_iInter fun w' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (hc w') continuous_const)
  have hK : IsCompact (RamanujanSelberg.KO x.v n : Set (GL (Fin n) x.K)) := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
  obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ S, g ∈ RamanujanSelberg.KO x.v n → ε ≤ ‖mu w g‖ := by
    rcases ((RamanujanSelberg.KO x.v n : Set (GL (Fin n) x.K)) ∩ S).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun g h1 h2 => absurd (Set.mem_inter (show g ∈ (RamanujanSelberg.KO x.v n : Set _) from h2) h1) (by simp [h])⟩
    obtain ⟨g, ⟨hgK, hgS⟩, hmin⟩ := (hK.inter_right hS).exists_isMinOn h (hc w).norm.continuousOn
    refine ⟨_, norm_pos_iff.2 ?_, fun y h1 h2 => hmin ⟨h2, h1⟩⟩
    obtain ⟨w', b, k, u, hb, hk, rfl⟩ := cover i g
    have hp := mu_pos w' hb (mem_integralLevi_iff.1 hk).1 u
    have hle : wt w ≤ wt w' := not_lt.1 fun l => hgS.1 (supp_orbit hf hv w' hb (mem_integralLevi_iff.1 hk).1 u l)
    by_cases e : w' = w
    · rw [e] at hp ⊢; exact hp
    · exact absurd (hgS.2 w' e hle) hp
  filter_upwards [ball_mem (x := x) ((max 1 ε⁻¹) ^ n)] with m hm u hu q hq
  refine (?_ : ‖u q‖ ≤ _).trans hm
  obtain ⟨b, hb, hk⟩ := ArtinGaloisProofs.JacquetEigenFiniteDim.iwasawa (P0 w.1 * RamanujanSelberg.uni u)
  have hk' : b⁻¹ * (P0 w.1 * RamanujanSelberg.uni u) ∈ RamanujanSelberg.KO x.v n := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk
  have hbi : (b⁻¹).val.BlockTriangular id := by
    have : Invertible b.val := b.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb
  have hS' : b⁻¹ * (P0 w.1 * RamanujanSelberg.uni u) ∈ S := by
    refine ⟨fun h0 => hu ?_, fun w' hne hwt => by_contra fun hne' => ?_⟩
    · conv_lhs => rw [← mul_inv_cancel_left b (P0 w.1 * RamanujanSelberg.uni u)]
      rw [ArtinGaloisProofs.JacquetEigenFiniteDim.law C hf b _ hb, h0, mul_zero]
    · rw [show b⁻¹ * (P0 w.1 * RamanujanSelberg.uni u) = b⁻¹ * P0 w.1 * 1 * RamanujanSelberg.uni u by group] at hne'
      obtain ⟨h1, h2⟩ := mu_ne hbi ((TwoBlockLeviSubgroup i).one_mem) u hne'
      exact hne (h2 (le_antisymm h1 hwt))
  refine bound (k := (P0 w.1)⁻¹ * (b⁻¹ * (P0 w.1 * RamanujanSelberg.uni u))) ((isShuffleUpperTriangular_conj_iff (b := b⁻¹)).2 hbi) (fun a c => ?_)
    (by group) hε ?_ q hq
  · rw [P0_inv]; exact (Valued.toNormedField.norm_le_one_iff).2 ((mem_integralGL_iff_hasIntegralEntries.1 hk').1 _ _)
  · refine (hle _ hS' hk').trans (le_of_eq ?_)
    unfold mu
    congr 2
    exact Matrix.ext fun a c => by rw [Matrix.submatrix_apply, Matrix.submatrix_apply, P0_inv]

theorem loc_const {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (g : GL (Fin n) x.K) :
    Continuous fun u : RamanujanSelberg.Blk n i → x.K => f (g * RamanujanSelberg.uni u) := by
  have hl : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open f).2 fun y =>
    ⟨(fun k => y * k) '' (ArtinGaloisProofs.JacquetEigenFiniteDim.vectorStabilizer₈ (rr (x := x) (n := n)) f : Set _),
      (Homeomorph.mulLeft y).isOpenMap _ (ArtinGaloisProofs.JacquetEigenFiniteDim.isOpen_stabilizer_rr_of_mem_principalSeries C hf), ⟨1, one_mem _, mul_one y⟩,
      by rintro _ ⟨k, hk, rfl⟩; exact congrFun hk y⟩
  exact hl.continuous.comp (continuous_const.mul RamanujanSelberg.UnipotentHeckeOperator.uni_cont)

theorem ballIntegral_eq_volume_mul_transversalIntegral {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (w : Shuffle₂ n i) (hv : Van i (wt w) f) :
    ∀ᶠ m : ℤ in atTop, ∫ u in Ball m, f (P0 w.1 * RamanujanSelberg.uni u) ∂Measure.pi (fun _ : RamanujanSelberg.Blk n i => SymplecticTransfer.localFieldHaar x.v) =
      (((Measure.pi fun _ : {p : RamanujanSelberg.Blk n i // p ∉ TransversalCoordinates w} => SymplecticTransfer.localFieldHaar x.v).real (Ball m) : ℝ) : ℂ) * TransversalIntegral w f := by
  filter_upwards [supp_bd hf w hv] with m hm
  have hb : ∀ (ι : Type) [Fintype ι], MeasurableSet (Ball (x := x) (ι := ι) m) := fun ι _ => by
    rw [Ball, Set.ofPred_forall]
    exact MeasurableSet.iInter fun p => measurableSet_le (measurable_norm.comp (measurable_pi_apply p)) measurable_const
  rw [← integral_indicator (hb _)]
  rw [← (measurePreserving_piEquivPiSubtypeProd (fun _ : RamanujanSelberg.Blk n i => SymplecticTransfer.localFieldHaar x.v) (· ∈ TransversalCoordinates w)).symm.integral_comp']
  rw [show (fun z => (Ball m).indicator (fun u : RamanujanSelberg.Blk n i → x.K => f (P0 w.1 * RamanujanSelberg.uni u))
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ => x.K) (· ∈ TransversalCoordinates w)).symm z)) = fun z =>
      (Ball m).indicator (fun a : TransversalCoordinates w → x.K => f (P0 w.1 * RamanujanSelberg.uni (ext w a))) z.1 *
        (Ball m).indicator (fun _ : {p // p ∉ TransversalCoordinates w} → x.K => (1 : ℂ)) z.2 from funext fun z => ?_, integral_prod_mul,
    integral_indicator (hb _), integral_indicator (hb _), setIntegral_const, mul_comm, Complex.real_smul, mul_one]
  · congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => by_contra fun hne => ha fun p => ?_
    have := hm _ hne p.1 p.2
    simpa [ext, p.2] using this
  · set u := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => x.K) (· ∈ TransversalCoordinates w)).symm z with hu
    have e1 : ∀ p : TransversalCoordinates w, u p.1 = z.1 p := fun p => by simp [hu, MeasurableEquiv.piEquivPiSubtypeProd, p.2]
    have e2 : ∀ p : {p // p ∉ TransversalCoordinates w}, u p.1 = z.2 p := fun p => by simp [hu, MeasurableEquiv.piEquivPiSubtypeProd, p.2]
    have key : u ∈ Ball m ↔ z.1 ∈ Ball m ∧ z.2 ∈ Ball m := by
      refine ⟨fun h => ⟨fun p => e1 p ▸ h _, fun p => e2 p ▸ h _⟩, fun h p => ?_⟩
      by_cases hp : p ∈ TransversalCoordinates w
      · exact (e1 ⟨p, hp⟩).symm ▸ h.1 ⟨p, hp⟩
      · exact (e2 ⟨p, hp⟩).symm ▸ h.2 ⟨p, hp⟩
    simp only [Set.indicator_apply, key, rest hf w u, e1]
    split_ifs <;> simp_all

end ArtinGaloisProofs.ShuffleOrbitFiltration
