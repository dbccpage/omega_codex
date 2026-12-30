import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InvariantPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Intertwining
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.IsotypicProjector
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InvariantFunctionalFiniteCosets
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem gap (v : Fin n → ℤ) {M : ℕ} (hM : 1 ≤ M) {i₀ j₀ : Fin n}
    (hmin : ∀ i, v i₀ ≤ v i) (hfar : v i₀ + ((n + 1) * M : ℕ) ≤ v j₀) :
    ∃ S : Fin n → Prop, S i₀ ∧ ¬ S j₀ ∧ ∀ a b, S a → ¬ S b → (M : ℤ) ≤ v b - v a := by
  let f : Fin n → ℕ := fun i => (v i - v i₀).toNat / M
  have hf0 : f i₀ = 0 := by simp [f]
  obtain ⟨k, hk, hkn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.image f) (t := Finset.range (n + 1))
    (lt_of_le_of_lt Finset.card_image_le (by simp))
  rw [Finset.mem_range] at hk
  have hk' : ∀ i, f i ≠ k := fun i hi => hkn (hi ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
  refine ⟨fun i => f i < k, ?_, ?_, fun a b ha hb => ?_⟩
  · have := hk' i₀; show f i₀ < k; omega
  · have : n + 1 ≤ f j₀ := (Nat.le_div_iff_mul_le hM).2 (by omega)
    show ¬ f j₀ < k; omega
  · have hb' : f a + 2 ≤ f b := by have := hk' b; omega
    have h1 : (f a + 2) * M ≤ (v b - v i₀).toNat :=
      le_trans (Nat.mul_le_mul_right M hb') (Nat.div_mul_le_self _ _)
    have h2 : (v a - v i₀).toNat < (f a + 1) * M := by
      have h3 := Nat.div_add_mod (v a - v i₀).toNat M
      have h4 := Nat.mod_lt (v a - v i₀).toNat hM
      show (v a - v i₀).toNat < ((v a - v i₀).toNat / M + 1) * M
      rw [add_mul, one_mul, mul_comm]; omega
    have h3 := hmin a
    have h4 := hmin b
    simp only [add_mul, one_mul] at h1 h2
    omega

def dpow (ϖ : x.Kˣ) (v : Fin n → ℤ) : x.G n := SymplecticTransfer.dg fun i => ϖ ^ v i

theorem diagonalUnits_mul₂ (s t : Fin n → x.Kˣ) : (SymplecticTransfer.dg s : x.G n) * SymplecticTransfer.dg t = SymplecticTransfer.dg fun i => s i * t i := by
  refine Units.ext ?_
  change diagonal (fun i => (s i : x.K)) * diagonal (fun i => (t i : x.K)) = diagonal fun i => ((s i * t i : x.Kˣ) : x.K)
  rw [diagonal_mul_diagonal]; rfl

theorem cartan {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (g : x.G n) : ∃ (P Q : GL (Fin n) (O x)) (v : Fin n → ℤ),
    g = GeneralLinearGroup.map (ιO x) P * dpow ϖ v * GeneralLinearGroup.map (ιO x) Q := by
  obtain ⟨k, hk, t, k', hk', e⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk hk'
  obtain ⟨P, rfl⟩ := hk
  obtain ⟨Q, rfl⟩ := hk'
  let v : Fin n → ℤ := fun i => -WithZero.log (Valued.v (t i : x.K))
  let u : Fin n → x.Kˣ := fun i => (ϖ ^ v i)⁻¹ * t i
  have hu : ∀ i, Valued.v (u i : x.K) = 1 := fun i => by
    have ht : Valued.v (t i : x.K) ≠ 0 := by simp
    simp only [u, v, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_mul, map_inv₀,
      map_zpow₀, unif_v h]
    conv_lhs => arg 2; rw [← WithZero.exp_log ht]
    rw [← WithZero.exp_zsmul, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero]
    simp
  have hn : ∀ i, ‖(u i : x.K)‖ = 1 := fun i => by
    have h1 : ‖(u i : x.K)‖ ≤ 1 := (RamanujanSelberg.HeckeCosetSatake.nle _).2 (hu i).le
    have h2 : ‖(u i : x.K)⁻¹‖ ≤ 1 := (RamanujanSelberg.HeckeCosetSatake.nle _).2 (by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hu i, inv_one])
    rw [norm_inv] at h2
    exact le_antisymm h1 ((inv_le_one₀ (norm_pos_iff.2 (u i).ne_zero)).1 h2)
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.a5_e1a.exists_map_eq_diagonal_of_norm_eq_one hn
  refine ⟨P, U * Q, v, ?_⟩
  have hd : dpow ϖ v * GeneralLinearGroup.map (ιO x) U = SymplecticTransfer.dg t := by
    rw [show GeneralLinearGroup.map (ιO x) U = SymplecticTransfer.dg u from hU, dpow, diagonalUnits_mul₂]
    congr 1; funext i; simp [u]
  rw [map_mul, ← mul_assoc, mul_assoc _ (dpow ϖ v), hd]
  exact e

theorem dpow_shift (ϖ : x.Kˣ) (v : Fin n → ℤ) (c : ℤ) :
    dpow ϖ v = RamanujanSelberg.blockScalarDiagonal n (ϖ ^ c) * dpow ϖ fun i => v i - c := by
  refine Units.ext ?_
  rw [Units.val_mul, scalarMatrix_val_eq_smul, smul_mul_assoc, one_mul]
  refine Matrix.ext fun a b => ?_
  by_cases hab : a = b
  · subst hab
    simp [dpow, SymplecticTransfer.dg, Units.val_zpow_eq_zpow_val, ← zpow_add₀ ϖ.ne_zero]
  · simp [dpow, SymplecticTransfer.dg, hab]

theorem far {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e m : ℕ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} (hψ : ψ₀ ≠ 1)
    {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hβ : Irreducible β.charpoly)
    (P Q : GL (Fin n) (O x)) (v : Fin n → ℤ) (S : Fin n → Prop) {i₀ j₀ : Fin n} (hi : S i₀) (hj : ¬ S j₀)
    (hgap : ∀ a b, S a → ¬ S b → (m : ℤ) ≤ v b - v a) :
    ∃ (X Y : IntegralLocalMatrix x n) (u : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X u ∧
      InCongruenceSubgroup₂ ϖ m Y ((GeneralLinearGroup.map (ιO x) P * dpow ϖ v * GeneralLinearGroup.map (ιO x) Q)⁻¹ * u *
        (GeneralLinearGroup.map (ιO x) P * dpow ϖ v * GeneralLinearGroup.map (ιO x) Q)) ∧ thetaV ψ₀ β X ≠ 1 := by
  let r : O x →+* ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x := IsLocalRing.residue _
  let Pb : GL (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := GeneralLinearGroup.map r P
  have hM : Irreducible ((Pb⁻¹).val * β * Pb.val).charpoly := by
    rwa [Matrix.coe_units_inv, charpoly_units_conj' Pb β]
  obtain ⟨a, b, ha, hb, hne⟩ := ArtinGaloisProofs.a5_e1a.entry hM S hi hj
  have hab : a ≠ b := fun h' => hb (h' ▸ ha)
  obtain ⟨s, hs⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (R := O x) ((((Pb⁻¹).val * β * Pb.val) b a)⁻¹ * s)
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, v b - v a = m + d := ⟨(v b - v a - m).toNat, by have := hgap a b ha hb; omega⟩
  let w : O x := y * pO h ^ (e - 1 + d)
  let c : x.K := (ϖ : x.K) ^ (e - 1)
  let h0 : x.G n := ArtinGaloisProofs.a5_e1a.tv a b hab (c * y)
  have e0 : ∀ (c : x.K) (z : O x), c • (Matrix.single a b z).map (ιO x) = Matrix.single a b (c * z) := fun c z => by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp [ιO]
  have hh0 : h0.val = 1 + c • (Matrix.single a b y).map (ιO x) := by rw [e0]; rfl
  have hs' : (ϖ : x.K) ^ m * (w : x.K) = ((ϖ : x.K) ^ v a)⁻¹ * (c * y) * (ϖ : x.K) ^ v b := by
    have hw : (w : x.K) = y * (ϖ : x.K) ^ (e - 1 + d) := by simp [w, pO]
    rw [hw, show v b = v a + ((m + d : ℕ) : ℤ) by omega, zpow_add₀ ϖ.ne_zero, zpow_natCast, pow_add, pow_add]
    have hne' : (ϖ : x.K) ^ v a ≠ 0 := zpow_ne_zero _ ϖ.ne_zero
    simp only [c]
    field_simp
  have hd : ((dpow ϖ v)⁻¹ * h0 * dpow ϖ v).val = 1 + ((ϖ : x.K) ^ m) • (Matrix.single a b w).map (ιO x) := by
    rw [e0, hs', Units.val_mul, Units.val_mul]
    change diagonal (fun i => ((ϖ ^ v i)⁻¹ : x.Kˣ).val) * transvection a b (c * (y : x.K)) *
      diagonal (fun i => (ϖ ^ v i).val) = _
    ext i j
    rw [mul_diagonal, diagonal_mul, transvection, Matrix.add_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    by_cases hi' : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hi'
      simp [Matrix.one_apply_ne hab, Units.val_zpow_eq_zpow_val]
    · rw [if_neg hi', if_neg hi', add_zero]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, mul_one]; rw [Units.inv_mul]
      · simp [Matrix.one_apply_ne hij]
  refine ⟨P.val * Matrix.single a b y * (P⁻¹).val, (Q⁻¹).val * Matrix.single a b w * Q.val,
    GeneralLinearGroup.map (ιO x) P * h0 * (GeneralLinearGroup.map (ιO x) P)⁻¹, ?_, ?_, ?_⟩
  · rw [InCongruenceSubgroup₂, Units.val_mul, Units.val_mul, ← map_inv, hh0]
    exact ArtinGaloisProofs.a5_e1a.conj_map P c _
  · rw [InCongruenceSubgroup₂, show (GeneralLinearGroup.map (ιO x) P * dpow ϖ v * GeneralLinearGroup.map (ιO x) Q)⁻¹ *
      (GeneralLinearGroup.map (ιO x) P * h0 * (GeneralLinearGroup.map (ιO x) P)⁻¹) *
      (GeneralLinearGroup.map (ιO x) P * dpow ϖ v * GeneralLinearGroup.map (ιO x) Q) =
      GeneralLinearGroup.map (ιO x) Q⁻¹ * ((dpow ϖ v)⁻¹ * h0 * dpow ϖ v) * GeneralLinearGroup.map (ιO x) Q from by
        rw [map_inv]; group, Units.val_mul, Units.val_mul _ ((dpow ϖ v)⁻¹ * h0 * dpow ϖ v), hd]
    have := ArtinGaloisProofs.a5_e1a.conj_map Q⁻¹ ((ϖ : x.K) ^ m) (Matrix.single a b w)
    rw [inv_inv] at this
    exact this
  · have hX : thetaV ψ₀ β (P.val * Matrix.single a b y * (P⁻¹).val) = ψ₀ s := by
      change ψ₀ (Matrix.trace (β * (P.val * Matrix.single a b y * (P⁻¹).val).map r)) = ψ₀ s
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_single _ _ _ r]
      change ψ₀ (Matrix.trace (β * (Pb.val * Matrix.single a b (r y) * (Pb⁻¹).val))) = ψ₀ s
      rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_single, show r y = _ from hy]
      rw [op_smul_eq_mul, mul_inv_cancel_left₀ hne]
    rw [hX]
    exact hs

theorem fin_cosets {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (d : x.G n) :
    ∃ C : Finset (x.G n), ∀ (Q : GL (Fin n) (O x)),
      ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, d * GeneralLinearGroup.map (ιO x) Q = k * c := by
  obtain ⟨M, hM1, hM⟩ := conj_level h d⁻¹ 1
  have := QuotientGroup.discreteTopology (N := Kg (n := n) h M hM1) (isOpen_levelSubgroup (n := n) M)
  have hc := ((isCompact_integralGL₄ (x := x) (n := n)).image (f := (QuotientGroup.mk : x.G n → x.G n ⧸ Kg h M hM1))
    continuous_quotient_mk').finite_of_discrete
  refine ⟨hc.toFinset.image fun q => d * q.out⁻¹, fun Q => ?_⟩
  let g : x.G n := GeneralLinearGroup.map (ιO x) Q⁻¹
  obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul (Kg (n := n) h M hM1) g
  have hg : QuotientGroup.mk g ∈ hc.toFinset := hc.mem_toFinset.2 ⟨g, ⟨Q⁻¹, rfl⟩, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ hg, d * (r : x.G n) * d⁻¹, ?_, ?_⟩
  · obtain ⟨X, hX⟩ := r.2
    obtain ⟨Y, hY⟩ := hM X _ hX
    rw [inv_inv] at hY
    exact mem_ZK_of_inKm h le_rfl hY
  · rw [hr, show GeneralLinearGroup.map (ιO x) Q = g⁻¹ by simp [g]]
    group

theorem near {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (B : ℕ) : ∃ C : Finset (x.G n), ∀ (P Q : GL (Fin n) (O x))
    (v : Fin n → ℤ) (c₀ : ℤ), (∀ i, c₀ ≤ v i ∧ v i < c₀ + B) →
      ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, GeneralLinearGroup.map (ιO x) P * dpow ϖ v * GeneralLinearGroup.map (ιO x) Q = k * c := by
  choose C hC using fun w : Fin n → Fin B => fin_cosets (n := n) h (dpow ϖ fun i => ((w i).val : ℤ))
  refine ⟨Finset.univ.biUnion C, fun P Q v c₀ hv => ?_⟩
  let w : Fin n → Fin B := fun i => ⟨(v i - c₀).toNat, by have := hv i; omega⟩
  obtain ⟨c, hc, k, hk, e⟩ := hC w Q
  refine ⟨c, Finset.mem_biUnion.2 ⟨w, Finset.mem_univ w, hc⟩,
    GeneralLinearGroup.map (ιO x) P * RamanujanSelberg.blockScalarDiagonal n (ϖ ^ c₀) * k, ?_, ?_⟩
  · refine centreCompact_mul_mem ?_ hk
    refine ⟨ϖ ^ c₀, _, ArtinGaloisProofs.a5_e1a.map_mem_maximalCompact₂ P, ?_⟩
    exact (scalarMatrix_mul_eq_mul _ _).symm
  · rw [dpow_shift ϖ v c₀, show (fun i => v i - c₀) = fun i => ((w i).val : ℤ) from funext fun i => by
      have := hv i; simp [w]; omega]
    rw [mul_assoc _ k c, ← e]
    group

end ArtinGaloisProofs.InvariantFunctionalFiniteCosets
