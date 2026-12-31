import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.Shuffles
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.FiniteDimensional
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.HeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.BorelEisenstein.BruhatDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43

variable {x : LocalCorrespondence.LF} {n i : ℕ}

def BU (i : ℕ) (g : GL (Fin n) x.K) : Prop := ∀ a c : Fin n, i ≤ a.val → c.val < i → g.val a c = 0

theorem blockUpper_inv {g : GL (Fin n) x.K} (h : BU i g) : BU i g⁻¹ := fun a c ha hc => by
  have : Invertible g.val := g.invertible
  have hT : g.val.BlockTriangular (fun a : Fin n => if a.val < i then (0 : ℕ) else 1) := fun p q hpq => by
    dsimp only at hpq
    split_ifs at hpq with h1 h2 <;> first | omega | exact h p q (not_lt.1 h2) h1
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hT (i := a) (j := c) (by simp [hc, not_lt.2 ha])

theorem proj_mul_mul_proj_eq_zero_of_blockUpper {g : GL (Fin n) x.K} (h : BU i g) : SecondBlockProjection i * (g.val * FirstBlockProjection i) = 0 := by
  ext a c
  rw [secondBlockProjection_mul_apply, Matrix.zero_apply]
  split_ifs with ha
  · rfl
  · rw [mul_firstBlockProjection_apply]; split_ifs with hc
    · rw [h a c (not_lt.1 ha) hc]
    · rfl

theorem lev_split {g : GL (Fin n) x.K} (h : BU i g) : ∃ (m : GL (Fin n) x.K) (z : RamanujanSelberg.Blk n i → x.K),
    IsLev i m ∧ g = m * RamanujanSelberg.uni z ∧ (∀ a c : Fin n, (a.val < i ↔ c.val < i) → m.val a c = g.val a c) ∧
      (g ∈ RamanujanSelberg.KO x.v n → m ∈ IntegralLeviSubgroup i) := by
  set P : Matrix (Fin n) (Fin n) x.K := FirstBlockProjection i with hP
  set Q : Matrix (Fin n) (Fin n) x.K := SecondBlockProjection i with hQ
  let L : Matrix (Fin n) (Fin n) x.K → Matrix (Fin n) (Fin n) x.K := fun M => P * M * P + Q * M * Q
  have mul : ∀ g g' : GL (Fin n) x.K, BU i g → BU i g' → L g.val * L g'.val = L (g * g').val := fun g g' hg hg' => by
    have e1 : P * g.val * P * g'.val * P = P * (g.val * g'.val) * P := by
      have : g'.val * P = P * (g'.val * P) := by
        conv_lhs => rw [← one_mul (g'.val * P), ← firstBlockProjection_add_secondBlockProjection i, add_mul, proj_mul_mul_proj_eq_zero_of_blockUpper hg', add_zero]
      simp only [mul_assoc] at this ⊢
      rw [← this]
    have e2 : Q * g.val * Q * g'.val * Q = Q * (g.val * g'.val) * Q := by
      have : Q * g.val = Q * g.val * Q := by
        conv_lhs => rw [← mul_one (Q * g.val), ← firstBlockProjection_add_secondBlockProjection i, mul_add, mul_assoc, proj_mul_mul_proj_eq_zero_of_blockUpper hg, zero_add]
      conv_rhs => rw [← mul_assoc Q, this]
    simp only [L, mul_add, add_mul, Units.val_mul]
    rw [show P * g.val * P * (Q * g'.val * Q) = 0 by simp only [mul_assoc, hP, hQ, PQ', mul_zero],
      show Q * g.val * Q * (P * g'.val * P) = 0 by simp only [mul_assoc, hP, hQ, QP', mul_zero], add_zero, zero_add,
      ← e1, ← e2]
    congr 1 <;> simp only [mul_assoc, hP, hQ, PP', QQ']
  have l1 : L (1 : GL (Fin n) x.K).val = 1 := by simp [L, hP, hQ, PP, secondBlockProjection_mul_self, firstBlockProjection_add_secondBlockProjection]
  let m : GL (Fin n) x.K := ⟨L g.val, L g⁻¹.val, by rw [mul _ _ h (blockUpper_inv h), mul_inv_cancel, l1],
    by rw [mul _ _ (blockUpper_inv h) h, inv_mul_cancel, l1]⟩
  have ap : ∀ (M : Matrix (Fin n) (Fin n) x.K) a c, L M a c = if (a.val < i ↔ c.val < i) then M a c else 0 := by
    intro M a c
    simp only [L, hP, hQ, Matrix.add_apply, mul_firstBlockProjection_apply, firstBlockProjection_mul_apply, mul_secondBlockProjection_apply, secondBlockProjection_mul_apply]
    by_cases ha : a.val < i <;> by_cases hc : c.val < i <;> simp [ha, hc]
  have hm : IsLev i m := fun a c hac => by
    show L g.val a c = 0
    rw [ap, if_neg (by tauto)]
  have hlow : ∀ a c, (¬ (a.val < i ∧ i ≤ c.val)) → (m⁻¹ * g).val a c = (1 : Matrix (Fin n) (Fin n) x.K) a c := by
    intro a c hac
    rw [show (1 : Matrix (Fin n) (Fin n) x.K) = (m⁻¹ * m).val by rw [inv_mul_cancel]; rfl, Units.val_mul, Units.val_mul,
      Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    show L g⁻¹.val a d * g.val d c = L g⁻¹.val a d * L g.val d c
    rw [ap g.val d c]
    split_ifs with hdc
    · rfl
    · rw [mul_zero, ap]
      split_ifs with had
      · rw [h d c (by omega) (by omega), mul_zero]
      · rw [zero_mul]
  refine ⟨m, fun p => (m⁻¹ * g).val p.1.1 p.1.2, hm, ?_, fun a c hac => (ap g.val a c).trans (if_pos hac),
    fun hg => mem_integralLevi_iff.2 ⟨hm, mem_integralGL_iff_hasIntegralEntries.2 ⟨fun a c => ?_, fun a c => ?_⟩⟩⟩
  · rw [eq_comm, ← eq_inv_mul_iff_mul_eq]
    refine Units.ext (Matrix.ext fun a c => ?_)
    rw [uni_val, Matrix.add_apply]
    by_cases hp : a.val < i ∧ i ≤ c.val
    · have : a ≠ c := by rintro rfl; omega
      simp [RamanujanSelberg.blk, hp, this]
    · rw [hlow a c hp]; simp [RamanujanSelberg.blk, hp]
  · show Valued.v (L g.val a c) ≤ 1
    rw [ap]; split_ifs
    · exact (mem_integralGL_iff_hasIntegralEntries.1 hg).1 a c
    · simp
  · show Valued.v (L g⁻¹.val a c) ≤ 1
    rw [ap]; split_ifs
    · exact (mem_integralGL_iff_hasIntegralEntries.1 hg).2 a c
    · simp

def IsShuffleUpperTriangular (w : Shuffle₂ n i) (q : GL (Fin n) x.K) : Prop := ∀ a c, w.1 c < w.1 a → q.val a c = 0

theorem isShuffleUpperTriangular_conj_iff {w : Shuffle₂ n i} {b : GL (Fin n) x.K} :
    IsShuffleUpperTriangular w ((P0 w.1)⁻¹ * b * P0 w.1) ↔ b.val.BlockTriangular id :=
  ⟨fun h a c hac => by
    have := h (w.1.symm a) (w.1.symm c) (by simpa using hac)
    simpa [conj_permMatrix_apply] using this,
   fun h a c hac => by rw [conj_permMatrix_apply]; exact h hac⟩

theorem isShuffleUpperTriangular_of_levi {w : Shuffle₂ n i} {g : GL (Fin n) x.K} (hl : IsLev i g) (hu : g.val.BlockTriangular id) : IsShuffleUpperTriangular w g :=
  fun a c hac => by
    by_cases hb : a.val < i ↔ c.val < i
    · refine hu (lt_of_not_ge fun l => ?_)
      rcases l.lt_or_eq with l | rfl
      · exact absurd (w.2 a c hb l) hac.asymm
      · exact absurd hac (lt_irrefl _)
    · exact hl a c (by tauto)

theorem blockUnipotent_mul_levi {k : GL (Fin n) x.K} (hk : IsLev i k) (z : RamanujanSelberg.Blk n i → x.K) :
    RamanujanSelberg.uni z * k = k * RamanujanSelberg.uni (cj k⁻¹ z) := by
  rw [← conj_uni (g := k⁻¹) (lev_iff.2 (lev_iff.1 hk).units_inv_right) z]; group

theorem cover (i : ℕ) (g : GL (Fin n) x.K) : ∃ (w : Shuffle₂ n i) (b k : GL (Fin n) x.K) (u : RamanujanSelberg.Blk n i → x.K),
    b.val.BlockTriangular id ∧ k ∈ IntegralLeviSubgroup i ∧ g = b * P0 w.1 * k * RamanujanSelberg.uni u := by
  obtain ⟨u0, s0, u', σ, h1, h2, ⟨h3, h3'⟩, h4⟩ := UnitaryWhittaker.B1.BruhatDecompositionGL.bruhat (Matrix.isUnits_det_units g)
  obtain ⟨w, s, hs, hσ⟩ := sh_split i σ⁻¹
  let uG : ∀ {M : Matrix (Fin n) (Fin n) x.K}, UnitaryWhittaker.B1.BruhatDecompositionGL.Uni M → GL (Fin n) x.K := fun {M} h =>
    Matrix.GeneralLinearGroup.mk'' M (UnitaryWhittaker.B1.BruhatDecompositionGL.Uni.det h)
  let D : GL (Fin n) x.K := diagonalGL₂ fun a => Units.mk0 (s0 a (σ a)) (h3' a)
  have eg : g = uG h1 * D * P0 σ⁻¹ * uG h2 := by
    have e : (D * P0 σ⁻¹).val = s0 := Matrix.ext fun a c => by
      rw [mul_P0]
      show Matrix.diagonal _ _ _ = _
      rw [Matrix.diagonal_apply]
      split_ifs with e
      · rw [show c = σ a by rw [e]; simp]; rfl
      · exact (h3 a c fun e' => e (by rw [e']; simp)).symm
    refine Units.ext ?_
    rw [mul_assoc (uG h1) D, Units.val_mul, Units.val_mul, e]
    exact h4
  have up1 : ((uG h1 * D).val).BlockTriangular id := by
    rw [Units.val_mul]
    exact (UnitaryWhittaker.B1.BruhatDecompositionGL.Uni.up h1).mul (Matrix.blockTriangular_diagonal _)
  have hb2 : BU i (uG h2) := fun a c ha hc => UnitaryWhittaker.B1.BruhatDecompositionGL.Uni.up h2 (show c < a by exact Fin.lt_def.2 (by omega))
  obtain ⟨m, z, hm, e2, -, -⟩ := lev_split hb2
  have hl : IsLev i (P0 s * m) := by
    intro a c hac
    rw [show P0 s = ((P0 s⁻¹ : GL (Fin n) x.K))⁻¹ by
      refine eq_inv_of_mul_eq_one_left (Units.ext (Matrix.ext fun a c => ?_)); rw [mul_P0]; simp [P0, SymplecticTransfer.permGL, Matrix.one_apply],
      P0_inv]
    exact hm _ _ (by rw [← hs (s⁻¹ a)]; simpa using hac)
  obtain ⟨b, hbu, hk⟩ := ArtinGaloisProofs.JacquetEigenFiniteDim.iwasawa (P0 s * m)
  have hk' : b⁻¹ * (P0 s * m) ∈ RamanujanSelberg.KO x.v n := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk
  have hl' : BU i (b⁻¹ * (P0 s * m)) := fun a c ha hc => by
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : d.val < i
    · rw [(blockUpper_inv (g := b) fun a c ha hc => hbu (show c < a from Fin.lt_def.2 (by omega))) a d ha hd, zero_mul]
    · rw [hl d c (by simp [hd, hc]), mul_zero]
  obtain ⟨k, z', hkl, e3, -, hkO⟩ := lev_split hl'
  obtain ⟨bl, z'', hbl, e4, hent, -⟩ := lev_split (g := b) fun a c ha hc => hbu (show c < a from Fin.lt_def.2 (by omega))
  have hub : bl.val.BlockTriangular id := fun a c hac => by
    by_cases hb : a.val < i ↔ c.val < i
    · rw [hent a c hb]; exact hbu hac
    · exact hbl a c (by tauto)
  obtain ⟨v1, hv1⟩ : ∃ v, RamanujanSelberg.uni z'' * k = k * RamanujanSelberg.uni v := ⟨_, blockUnipotent_mul_levi hkl z''⟩
  refine ⟨w, uG h1 * D * (P0 w.1 * bl * (P0 w.1)⁻¹), k, v1 + z' + z, ?_, hkO hk', ?_⟩
  · rw [Units.val_mul (uG h1 * D)]
    refine up1.mul ((isShuffleUpperTriangular_conj_iff (w := w)).1 ?_)
    simpa [mul_assoc] using isShuffleUpperTriangular_of_levi (w := w) hbl hub
  · have hP : P0 (σ⁻¹) = (P0 w.1 * P0 s : GL (Fin n) x.K) := Units.ext (Matrix.ext fun a c => by
      rw [mul_P0, hσ]; simp [P0, SymplecticTransfer.permGL, Matrix.one_apply])
    calc g = uG h1 * D * P0 w.1 * (b * (b⁻¹ * (P0 s * m))) * RamanujanSelberg.uni z := by
          rw [eg, hP, e2]; group
      _ = uG h1 * D * P0 w.1 * bl * (RamanujanSelberg.uni z'' * k) * (RamanujanSelberg.uni z' * RamanujanSelberg.uni z) := by rw [e3, e4]; group
      _ = _ := by rw [hv1, uni_add, uni_add]; group

def fac (C : Fin n → (x.Kˣ →* ℂˣ)) (k : Fin n) (t : x.K) : ℂ :=
  cK (C k) t * (‖t‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)

theorem principalSeries_apply_shuffle_mul {C : Fin n → (x.Kˣ →* ℂˣ)} {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) {w : Shuffle₂ n i} {q : GL (Fin n) x.K}
    (hq : IsShuffleUpperTriangular w q) (g : GL (Fin n) x.K) : f (P0 w.1 * q * g) = (∏ a, fac C (w.1 a) (q.val a a)) * f (P0 w.1 * g) := by
  set b : GL (Fin n) x.K := P0 w.1 * q * (P0 w.1)⁻¹ with hb
  have e : (P0 w.1)⁻¹ * b * P0 w.1 = q := by rw [hb]; group
  have e' : P0 w.1 * q * g = b * (P0 w.1 * g) := by rw [hb]; group
  rw [e', ArtinGaloisProofs.JacquetEigenFiniteDim.law C hf b _ ((isShuffleUpperTriangular_conj_iff (w := w)).1 (e.symm ▸ hq))]
  congr 1
  refine (Equiv.prod_comp w.1 fun k => fac C k (b.val k k)).symm.trans ?_
  exact Finset.prod_congr rfl fun a _ => by rw [← conj_permMatrix_apply, e]

end ArtinGaloisProofs.ShuffleOrbitFiltration
