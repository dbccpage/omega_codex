import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
open Matrix LocalCorrespondence
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFixedDimension
variable {x : LocalCorrespondence.LF} {n : ℕ}

def BorelSubgroup₃ : Subgroup (x.G n) where
  carrier := {b | b.val.BlockTriangular id}
  mul_mem' := fun ha hb => by
    show Matrix.BlockTriangular _ _
    rw [Units.val_mul]; exact ha.mul hb
  one_mem' := Matrix.blockTriangular_one
  inv_mem' := fun {b} hb => by
    show Matrix.BlockTriangular _ _
    rw [Matrix.coe_units_inv]
    haveI := b.val.invertibleOfIsUnitDet ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit)
    exact Matrix.blockTriangular_inv_of_blockTriangular hb

theorem diag_ne {b : x.G n} (hb : b ∈ BorelSubgroup₃) (k : Fin n) : b.val k k ≠ 0 := by
  intro h
  exact ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
    (by rw [Matrix.det_of_upperTriangular hb]; exact Finset.prod_eq_zero (Finset.mem_univ k) h)

theorem diag_mul {a b : x.G n} (ha : a ∈ BorelSubgroup₃) (hb : b ∈ BorelSubgroup₃) (k : Fin n) :
    (a * b).val k k = a.val k k * b.val k k := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [ha (show id j < id k from h), zero_mul]
    · rw [hb (show id k < id j from h), mul_zero]
  · simp

def fac (C : Fin n → (x.Kˣ →* ℂˣ)) (b : x.G n) : ℂ :=
  ∏ k : Fin n, ArtinGalois.PrincipalSeriesJacquet.cK (C k) (b.val k k) * (‖b.val k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)

theorem fac_one (C : Fin n → (x.Kˣ →* ℂˣ)) : fac C 1 = 1 := by
  simp [fac, ArtinGalois.PrincipalSeriesJacquet.cK]

theorem fac_mul (C : Fin n → (x.Kˣ →* ℂˣ)) {a b : x.G n} (ha : a ∈ BorelSubgroup₃) (hb : b ∈ BorelSubgroup₃) :
    fac C (a * b) = fac C a * fac C b := by
  unfold fac
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [diag_mul ha hb, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  have hc : ArtinGalois.PrincipalSeriesJacquet.cK (C k) (a.val k k * b.val k k) = ArtinGalois.PrincipalSeriesJacquet.cK (C k) (a.val k k) * ArtinGalois.PrincipalSeriesJacquet.cK (C k) (b.val k k) := by
    have ha' := diag_ne ha k
    have hb' := diag_ne hb k
    simp only [ArtinGalois.PrincipalSeriesJacquet.cK, dif_pos ha', dif_pos hb', dif_pos (mul_ne_zero ha' hb')]
    rw [← Units.val_mul, ← map_mul, Units.mk0_mul]
  rw [hc]; ring

def RightStabilizer₃ (f : x.G n → ℂ) : Subgroup (x.G n) where
  carrier := {k | ∀ g, f (g * k) = f g}
  mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, hb, ha]
  one_mem' := fun g => by rw [mul_one]
  inv_mem' := fun {a} ha g => by
    have := ha (g * a⁻¹); rw [inv_mul_cancel_right] at this; exact this.symm

def PSs (C : Fin n → (x.Kˣ →* ℂˣ)) : Submodule ℂ (x.G n → ℂ) where
  carrier := {f | IsOpen {k : x.G n | ∀ g, f (g * k) = f g} ∧
    ∀ b g : x.G n, b.val.BlockTriangular id → f (b * g) = fac C b * f g}
  zero_mem' := ⟨by simp, fun b g _ => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨by
    show IsOpen ((RightStabilizer₃ (a + b) : Subgroup (x.G n)) : Set (x.G n))
    refine Subgroup.isOpen_mono (H₁ := RightStabilizer₃ a ⊓ RightStabilizer₃ b) (fun k hk g => ?_) ?_
    · simp [hk.1 g, hk.2 g]
    · exact ha.1.inter hb.1, fun c g hc => by simp [ha.2 c g hc, hb.2 c g hc, mul_add]⟩
  smul_mem' := fun z {a} ha => ⟨by
    show IsOpen ((RightStabilizer₃ (z • a) : Subgroup (x.G n)) : Set (x.G n))
    refine Subgroup.isOpen_mono (H₁ := RightStabilizer₃ a) (fun k hk g => ?_) ha.1
    simp [hk g], fun c g hc => by simp [ha.2 c g hc]; ring⟩

theorem principalSeries_eq (C : Fin n → (x.Kˣ →* ℂˣ)) : ArtinGalois.PrincipalSeriesJacquet.PS C = PSs C := by
  unfold ArtinGalois.PrincipalSeriesJacquet.PS
  exact Submodule.span_eq (PSs C)

theorem stab (C : Fin n → (x.Kˣ →* ℂˣ)) : ArtinGalois.PrincipalSeriesJacquet.Stab (ArtinGalois.PrincipalSeriesJacquet.PS C) := by
  intro h f hf
  rw [principalSeries_eq] at hf ⊢
  refine ⟨?_, fun b g hb => ?_⟩
  · show IsOpen ((RightStabilizer₃ (ArtinGalois.PrincipalSeriesJacquet.rr h f) : Subgroup (x.G n)) : Set (x.G n))
    have : IsOpen ((fun k => h⁻¹ * k * h) ⁻¹' ((RightStabilizer₃ f : Subgroup (x.G n)) : Set (x.G n))) :=
      hf.1.preimage (by fun_prop)
    convert this using 1
    ext k
    show (∀ g, f (g * k * h) = f (g * h)) ↔ ∀ g, f (g * (h⁻¹ * k * h)) = f g
    constructor
    · intro e g; have := e (g * h⁻¹); simpa [mul_assoc] using this
    · intro e g; have := e (g * h); simpa [mul_assoc] using this
  · show f (b * g * h) = fac C b * f (g * h)
    rw [mul_assoc]; exact hf.2 b (g * h) hb

theorem iwasawa_decomposition₆ (g : x.G n) : ∃ b ∈ BorelSubgroup₃, ∃ k ∈ RamanujanSelberg.KO x.v n, g = b * k := by
  obtain ⟨k, hk, H⟩ := SymplecticTransfer.exists_upper g n
  refine ⟨g * k, fun i j h => H i j h (by omega), k⁻¹, ?_, (mul_inv_cancel_right g k).symm⟩
  exact inv_mem (by rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq]; exact hk)

structure Lvl (C : Fin n → (x.Kˣ →* ℂˣ)) (K : Subgroup (x.G n)) : Prop where
  opn : IsOpen (K : Set (x.G n))
  le : K ≤ RamanujanSelberg.KO x.v n
  conjugation₂ : ∀ g ∈ RamanujanSelberg.KO x.v n, ∀ k ∈ K, g * k * g⁻¹ ∈ K
  one : ∀ k ∈ K, k ∈ BorelSubgroup₃ → fac C k = 1

abbrev BorelDoubleCosets (K : Subgroup (x.G n)) : Type := DoubleCoset.Quotient ((BorelSubgroup₃ : Subgroup (x.G n)) : Set (x.G n)) (K : Set (x.G n))

theorem finite_maximalCompact_quotient {K : Subgroup (x.G n)} (hK : IsOpen (K : Set (x.G n))) :
    Finite (↥(RamanujanSelberg.KO x.v n) ⧸ K.subgroupOf (RamanujanSelberg.KO x.v n)) := by
  haveI : CompactSpace ↥(RamanujanSelberg.KO x.v n) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ n)
  exact Subgroup.quotient_finite_of_isOpen _ (hK.preimage continuous_subtype_val)

theorem finite_borelDoubleCosets {K : Subgroup (x.G n)} (hK : IsOpen (K : Set (x.G n))) : Finite (BorelDoubleCosets K) := by
  haveI := finite_maximalCompact_quotient hK
  refine Finite.of_surjective (fun q : ↥(RamanujanSelberg.KO x.v n) ⧸ K.subgroupOf (RamanujanSelberg.KO x.v n) =>
    (DoubleCoset.mk _ _ (q.out : x.G n) : BorelDoubleCosets K)) fun d => ?_
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective d
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa_decomposition₆ g
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf (RamanujanSelberg.KO x.v n)) ⟨k, hk⟩
  refine ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩
  refine (CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨b, hb, ((h.1 : x.G n))⁻¹, inv_mem h.2, ?_⟩
  have := congrArg Subtype.val hh
  simp only [Subgroup.coe_mul] at this
  rw [this]; group

theorem dec (K : Subgroup (x.G n)) (g : x.G n) :
    ∃ b ∈ BorelSubgroup₃, ∃ k ∈ K, g = b * (DoubleCoset.mk _ _ g : BorelDoubleCosets K).out * k :=
  (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 (Quotient.out_eq _)

def bc (K : Subgroup (x.G n)) (g : x.G n) : x.G n := (dec K g).choose

theorem bc_mem_and_exists_doubleCoset_decomp (K : Subgroup (x.G n)) (g : x.G n) :
    bc K g ∈ BorelSubgroup₃ ∧ ∃ k ∈ K, g = bc K g * (DoubleCoset.mk _ _ g : BorelDoubleCosets K).out * k :=
  (dec K g).choose_spec

theorem borelDoubleCosets_mk_mul_mul (K : Subgroup (x.G n)) {b k : x.G n} (hb : b ∈ BorelSubgroup₃) (hk : k ∈ K) (g : x.G n) :
    (DoubleCoset.mk _ _ (b * g * k) : BorelDoubleCosets K) = DoubleCoset.mk _ _ g :=
  ((CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨b, hb, k, hk, rfl⟩).symm

theorem fac_uniq {C : Fin n → (x.Kˣ →* ℂˣ)} {K : Subgroup (x.G n)} (L : Lvl C K) (r : x.G n) {b b' k k' : x.G n}
    (hb : b ∈ BorelSubgroup₃) (hb' : b' ∈ BorelSubgroup₃) (hk : k ∈ K) (hk' : k' ∈ K) (e : b * r * k = b' * r * k') : fac C b = fac C b' := by
  obtain ⟨b0, hb0, g0, hg0, rfl⟩ := iwasawa_decomposition₆ r
  have hc : b⁻¹ * b' ∈ BorelSubgroup₃ := mul_mem (inv_mem hb) hb'
  have h2 : b0⁻¹ * (b⁻¹ * b') * b0 ∈ BorelSubgroup₃ := mul_mem (mul_mem (inv_mem hb0) hc) hb0
  have h3 : b0⁻¹ * (b⁻¹ * b') * b0 = g0 * (k * k'⁻¹) * g0⁻¹ := by
    have : b⁻¹ * b' = (b0 * g0) * (k * k'⁻¹) * (b0 * g0)⁻¹ := by
      have e' : b' = b * (b0 * g0) * k * k'⁻¹ * (b0 * g0)⁻¹ := by rw [e]; group
      rw [e']; group
    rw [this]; group
  have h4 : fac C (b0⁻¹ * (b⁻¹ * b') * b0) = 1 :=
    L.one _ (h3 ▸ L.conjugation₂ g0 hg0 _ (mul_mem hk (inv_mem hk'))) h2
  rw [fac_mul C (mul_mem (inv_mem hb0) hc) hb0, fac_mul C (inv_mem hb0) hc] at h4
  have h5 : fac C b0⁻¹ * fac C b0 = 1 := by rw [← fac_mul C (inv_mem hb0) hb0, inv_mul_cancel, fac_one]
  have h6 : fac C (b⁻¹ * b') = 1 := by linear_combination h4 - fac C (b⁻¹ * b') * h5
  calc fac C b = fac C b * fac C (b⁻¹ * b') := by rw [h6, mul_one]
    _ = fac C b' := by rw [← fac_mul C hb hc, mul_inv_cancel_left]

def PrincipalSeriesFixedVectors₂ (C : Fin n → (x.Kˣ →* ℂˣ)) (K : Subgroup (x.G n)) : Submodule ℂ (x.G n → ℂ) where
  carrier := {f | f ∈ ArtinGalois.PrincipalSeriesJacquet.PS C ∧ ∀ k ∈ K, ArtinGalois.PrincipalSeriesJacquet.rr k f = f}
  zero_mem' := ⟨zero_mem _, fun k _ => map_zero _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun k hk => by rw [map_add, ha.2 k hk, hb.2 k hk]⟩
  smul_mem' := fun z _ ha => ⟨Submodule.smul_mem _ z ha.1, fun k hk => by rw [map_smul, ha.2 k hk]⟩

def fixedEquivDoubleCosetFun {C : Fin n → (x.Kˣ →* ℂˣ)} {K : Subgroup (x.G n)} (L : Lvl C K) : PrincipalSeriesFixedVectors₂ C K ≃ₗ[ℂ] (BorelDoubleCosets K → ℂ) where
  toFun f q := f.1 q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun g => fac C (bc K g) * v (DoubleCoset.mk _ _ g), by
    have key : ∀ (b k g : x.G n), b ∈ BorelSubgroup₃ → k ∈ K →
        fac C (bc K (b * g * k)) = fac C b * fac C (bc K g) := by
      intro b k g hb hk
      obtain ⟨h1, k1, hk1, e1⟩ := bc_mem_and_exists_doubleCoset_decomp K (b * g * k)
      obtain ⟨h0, k0, hk0, e0⟩ := bc_mem_and_exists_doubleCoset_decomp K g
      rw [borelDoubleCosets_mk_mul_mul K hb hk] at e1
      rw [← fac_mul C hb h0]
      refine fac_uniq L (DoubleCoset.mk _ _ g : BorelDoubleCosets K).out h1 (mul_mem hb h0) hk1 (mul_mem hk0 hk) ?_
      rw [← e1]
      conv_lhs => rw [e0]
      group
    refine ⟨?_, fun k hk => funext fun g => ?_⟩
    · rw [principalSeries_eq]
      refine ⟨Subgroup.isOpen_mono (H₂ := RightStabilizer₃ (fun g => fac C (bc K g) * v (DoubleCoset.mk _ _ g)))
        (fun k hk g => ?_) L.opn, fun b g hb => ?_⟩
      · have := key 1 k g (one_mem _) hk
        rw [one_mul, fac_one, one_mul] at this
        have e := borelDoubleCosets_mk_mul_mul K (one_mem _) hk g
        rw [one_mul] at e
        simp only [this, e]
      · have := key b 1 g hb (one_mem _)
        rw [mul_one] at this
        have e := borelDoubleCosets_mk_mul_mul K (b := b) hb (one_mem _) g
        rw [mul_one] at e
        simp only [this, e, mul_assoc]
    · have := key 1 k g (one_mem _) hk
      rw [one_mul, fac_one, one_mul] at this
      have e := borelDoubleCosets_mk_mul_mul K (one_mem _) hk g
      rw [one_mul] at e
      show fac C (bc K (g * k)) * _ = _
      rw [this, e]⟩
  left_inv f := by
    ext g
    obtain ⟨h0, k0, hk0, e0⟩ := bc_mem_and_exists_doubleCoset_decomp K g
    show fac C _ * f.1 _ = f.1 g
    have hf : f.1 ∈ PSs C := principalSeries_eq C ▸ f.2.1
    conv_rhs => rw [e0, show f.1 (_ * k0) = f.1 _ from congrFun (f.2.2 k0 hk0) _, hf.2 _ _ h0]
  right_inv v := by
    funext q
    obtain ⟨h0, k0, hk0, e0⟩ := bc_mem_and_exists_doubleCoset_decomp K q.out
    have e : (DoubleCoset.mk _ _ q.out : BorelDoubleCosets K) = q := Quotient.out_eq q
    rw [e] at e0
    show fac C _ * v _ = v q
    rw [e, fac_uniq L q.out h0 (one_mem _) hk0 (one_mem _) (by rw [← e0]; group), fac_one, one_mul]

theorem finrank_fixed_eq_card_borelDoubleCosets {C : Fin n → (x.Kˣ →* ℂˣ)} {K : Subgroup (x.G n)} (L : Lvl C K) :
    FiniteDimensional ℂ (PrincipalSeriesFixedVectors₂ C K) ∧ Module.finrank ℂ (PrincipalSeriesFixedVectors₂ C K) = Nat.card (BorelDoubleCosets K) := by
  haveI := finite_borelDoubleCosets L.opn
  letI := Fintype.ofFinite (BorelDoubleCosets K)
  exact ⟨(fixedEquivDoubleCosetFun L).symm.finiteDimensional, by rw [(fixedEquivDoubleCosetFun L).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]⟩

theorem avg {C : Fin n → (x.Kˣ →* ℂˣ)} {K : Subgroup (x.G n)} (L : Lvl C K) {f : x.G n → ℂ} (hf : f ∈ ArtinGalois.PrincipalSeriesJacquet.PS C) :
    ∃ a ∈ PrincipalSeriesFixedVectors₂ C K, ∃ (s : Finset (x.G n)) (w : x.G n → ℂ), (∀ g ∈ s, g ∈ K) ∧ ∑ g ∈ s, w g = 1 ∧
      a = ∑ g ∈ s, w g • ArtinGalois.PrincipalSeriesJacquet.rr g f := by
  have hf' : f ∈ PSs C := principalSeries_eq C ▸ hf
  haveI : CompactSpace ↥(RamanujanSelberg.KO x.v n) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ n)
  have hKc : IsCompact (K : Set (x.G n)) :=
    (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ n).of_isClosed_subset (Subgroup.isClosed_of_isOpen K L.opn) L.le
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.1 hKc
  haveI : Finite (↥K ⧸ (RightStabilizer₃ f).subgroupOf K) :=
    Subgroup.quotient_finite_of_isOpen _ (hf'.1.preimage continuous_subtype_val)
  letI := Fintype.ofFinite (↥K ⧸ (RightStabilizer₃ f).subgroupOf K)
  let o : ↥K ⧸ (RightStabilizer₃ f).subgroupOf K → x.G n := fun q => (q.out : ↥K)
  have oinj : Function.Injective o := fun p q h => by
    rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q, Subtype.ext h]
  have hm : (Fintype.card (↥K ⧸ (RightStabilizer₃ f).subgroupOf K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨∑ q, (Fintype.card (↥K ⧸ (RightStabilizer₃ f).subgroupOf K) : ℂ)⁻¹ • ArtinGalois.PrincipalSeriesJacquet.rr (o q) f,
    ⟨Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (stab C _ f hf), fun k hk => ?_⟩,
    Finset.univ.image o, fun _ => (Fintype.card (↥K ⧸ (RightStabilizer₃ f).subgroupOf K) : ℂ)⁻¹, ?_, ?_, ?_⟩
  · rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : ↥K)) _ _ fun q => ?_
    rw [map_smul]
    congr 1
    rw [← Module.End.mul_apply, ← map_mul]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((RightStabilizer₃ f).subgroupOf K) ((⟨k, hk⟩ : ↥K) * q.out)
    have eq1 : MulAction.toPerm (⟨k, hk⟩ : ↥K) q = QuotientGroup.mk ((⟨k, hk⟩ : ↥K) * q.out) := by
      show (⟨k, hk⟩ : ↥K) • q = _
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have eq2 : o (MulAction.toPerm (⟨k, hk⟩ : ↥K) q) = k * o q * (h.1 : x.G n) := by
      show ((Quotient.out _ : ↥K) : x.G n) = _
      rw [eq1, hh]; rfl
    rw [eq2, map_mul _ (k * o q) _, Module.End.mul_apply]
    congr 1
    funext g
    exact ((h.2 : _) g).symm
  · intro g hg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hg
    exact q.out.2
  · rw [Finset.sum_image fun p _ q _ h => oinj h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm]
  · rw [Finset.sum_image fun p _ q _ h => oinj h]

end ArtinGaloisProofs.PrincipalSeriesFixedDimension
