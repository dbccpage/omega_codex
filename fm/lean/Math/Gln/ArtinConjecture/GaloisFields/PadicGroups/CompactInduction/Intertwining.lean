import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1a
open ArtinGalois.EllipticWhittakerLocal

abbrev O (x : LocalCorrespondence.LF) : Type := x.v.adicCompletionIntegers x.F
abbrev inc (x : LocalCorrespondence.LF) : O x →+* x.K := (x.v.adicCompletionIntegers x.F).subtype

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem nrm_le (a : O x) : ‖(a : x.K)‖ ≤ 1 := (RamanujanSelberg.HeckeCosetSatake.nle (a : x.K)).2 a.2

theorem nrm_unit (u : (O x)ˣ) : ‖((u : O x) : x.K)‖ = 1 := by
  refine le_antisymm (nrm_le _) ?_
  have h : ((u : O x) : x.K) * (((u⁻¹ : (O x)ˣ) : O x) : x.K) = 1 :=
    congrArg (fun a : O x => (a : x.K)) u.mul_inv
  calc (1 : ℝ) = ‖((u : O x) : x.K)‖ * ‖(((u⁻¹ : (O x)ˣ) : O x) : x.K)‖ := by rw [← norm_mul, h, norm_one]
    _ ≤ ‖((u : O x) : x.K)‖ * 1 := mul_le_mul_of_nonneg_left (nrm_le _) (norm_nonneg _)
    _ = _ := mul_one _

theorem res_zero {a : O x} (h : ‖(a : x.K)‖ < 1) : IsLocalRing.residue (O x) a = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  exact (nrm_unit u).not_lt h

theorem intU_map (k : GL (Fin n) (O x)) : IsIntegralUnitDet (GeneralLinearGroup.map (inc x) k).val := by
  refine ⟨fun i j => nrm_le (k.val i j), ?_⟩
  change ‖((inc x).mapMatrix k.val).det‖ = 1
  rw [← RingHom.map_det]
  exact nrm_unit (GeneralLinearGroup.det k)

theorem map_mem_maximalCompact₂ (k : GL (Fin n) (O x)) : GeneralLinearGroup.map (inc x) k ∈ IntegralPointsGL x n :=
  ⟨intU_map k, by rw [← map_inv]; exact intU_map k⁻¹⟩

theorem exists_map_eq_diagonal_of_norm_eq_one {t : Fin n → x.Kˣ} (h : ∀ i, ‖(t i : x.K)‖ = 1) :
    ∃ k : GL (Fin n) (O x), GeneralLinearGroup.map (inc x) k = SymplecticTransfer.dg t := by
  refine ⟨SymplecticTransfer.dg fun i => ⟨⟨t i, (RamanujanSelberg.HeckeCosetSatake.nle _).1 (h i).le⟩, ⟨(t i : x.K)⁻¹, (RamanujanSelberg.HeckeCosetSatake.nle _).1 (by rw [norm_inv, h i, inv_one])⟩,
    Subtype.ext (mul_inv_cancel₀ (t i).ne_zero), Subtype.ext (inv_mul_cancel₀ (t i).ne_zero)⟩, ?_⟩
  refine Units.ext (Matrix.ext fun i j => ?_)
  change inc x (diagonal _ i j) = diagonal _ i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem cartan {g : x.G n} (hg : g ∉ CenterMulIntegralPoints x n) : ∃ (P Q : GL (Fin n) (O x)) (t : Fin n → x.Kˣ),
    g = GeneralLinearGroup.map (inc x) P * SymplecticTransfer.dg t * GeneralLinearGroup.map (inc x) Q ∧
      ∃ i j, ‖(t i : x.K)‖ ≠ ‖(t j : x.K)‖ := by
  obtain ⟨k, hk, t, k', hk', e⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk hk'
  obtain ⟨P, rfl⟩ := hk
  obtain ⟨Q, rfl⟩ := hk'
  refine ⟨P, Q, t, e, ?_⟩
  by_contra hc
  push Not at hc
  apply hg
  obtain ⟨z, hz⟩ : ∃ z : x.Kˣ, ∀ i, ‖(t i : x.K)‖ = ‖(z : x.K)‖ := by
    by_cases hn : Nonempty (Fin n)
    · exact ⟨t hn.some, fun i => hc i _⟩
    · exact ⟨1, fun i => absurd ⟨i⟩ hn⟩
  obtain ⟨U, hU⟩ := exists_map_eq_diagonal_of_norm_eq_one (t := fun i => z⁻¹ * t i)
    (fun i => by rw [Units.val_mul, norm_mul, hz, Units.val_inv_eq_inv_val, norm_inv]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 z.ne_zero))
  refine ⟨z, _, map_mem_maximalCompact₂ (P * U * Q), ?_⟩
  rw [map_mul, map_mul, hU, e]
  refine Units.ext ?_
  have hd : (RamanujanSelberg.blockScalarDiagonal n z : x.G n).val = (z : x.K) • 1 := by
    refine Matrix.ext fun a b => ?_
    by_cases hab : a = b
    · subst hab; simp [RamanujanSelberg.blockScalarDiagonal]
    · simp [RamanujanSelberg.blockScalarDiagonal, hab]
  have ht : (SymplecticTransfer.dg t).val = (z : x.K) • (SymplecticTransfer.dg fun i => z⁻¹ * t i).val := by
    refine Matrix.ext fun a b => ?_
    by_cases hab : a = b
    · subst hab; simp [SymplecticTransfer.dg, z.ne_zero]
    · simp [SymplecticTransfer.dg, hab]
  simp only [Units.val_mul, hd, ht, smul_mul_assoc, mul_smul_comm, one_mul]

theorem entry {k : Type} [Field k] {M : Matrix (Fin n) (Fin n) k} (hM : Irreducible M.charpoly)
    (S : Fin n → Prop) {a₀ b₀ : Fin n} (ha : S a₀) (hb : ¬ S b₀) : ∃ a b, S a ∧ ¬ S b ∧ M b a ≠ 0 := by
  by_contra hc
  push Not at hc
  let c : Fin n → ℕ := fun i => if S i then 0 else 1
  have hbt : M.BlockTriangular c := by
    intro i j h
    by_cases hi : S i
    · simp [c, hi] at h
    · by_cases hj : S j
      · exact hc j i hj hi
      · simp [c, hi, hj] at h
  have him : Finset.image c Finset.univ = {0, 1} := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : S i <;> simp [c, hi]
    · rintro (rfl | rfl)
      · exact ⟨a₀, by simp [c, ha]⟩
      · exact ⟨b₀, by simp [c, hb]⟩
  have hnu : ∀ (m : ℕ) (i : Fin n), c i = m → ¬ IsUnit (M.toSquareBlock c m).charpoly := by
    intro m i hi hu
    have : Nonempty {j // c j = m} := ⟨⟨i, hi⟩⟩
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [charpoly_natDegree_eq_dim] at this
    exact Fintype.card_ne_zero this
  have hp := hbt.charpoly
  rw [him, Finset.prod_pair zero_ne_one] at hp
  rcases hM.isUnit_or_isUnit hp with h | h
  · exact hnu 0 a₀ (by simp [c, ha]) h
  · exact hnu 1 b₀ (by simp [c, hb]) h

def tv (a b : Fin n) (hab : a ≠ b) (c : x.K) : x.G n :=
  ⟨transvection a b c, transvection a b (-c),
    by simp [transvection_mul_transvection_same, hab],
    by simp [transvection_mul_transvection_same, hab]⟩

theorem conj_map (P : GL (Fin n) (O x)) (c : x.K) (M : Matrix (Fin n) (Fin n) (O x)) :
    (GeneralLinearGroup.map (inc x) P).val * (1 + c • M.map (inc x)) * (GeneralLinearGroup.map (inc x) P⁻¹).val
      = 1 + c • (P.val * M * (P⁻¹).val).map (inc x) := by
  have h1 : (GeneralLinearGroup.map (inc x) P).val * (GeneralLinearGroup.map (inc x) P⁻¹).val = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  rw [mul_add, add_mul, mul_one, h1, mul_smul_comm, smul_mul_assoc, Matrix.map_mul, Matrix.map_mul]
  rfl

theorem main {e : ℕ} {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    (hψ : ψ₀ ≠ 1) (hβ : Irreducible β.charpoly) {g : x.G n} (hg : g ∉ CenterMulIntegralPoints x n) :
    ∃ (X Y : IntegralLocalMatrix x n) (h : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X h ∧ InCongruenceSubgroup₂ ϖ (e - 1) Y (g⁻¹ * h * g) ∧
      thetaV ψ₀ β X ≠ thetaV ψ₀ β' Y := by
  obtain ⟨P, Q, t, rfl, i₀, j₀, hij⟩ := cartan hg
  let r : O x →+* ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x := IsLocalRing.residue _
  let Pb : GL (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := GeneralLinearGroup.map r P
  have hM : Irreducible ((Pb⁻¹).val * β * Pb.val).charpoly := by
    rwa [Matrix.coe_units_inv, charpoly_units_conj' Pb β]
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨im, -, him⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(t i : x.K)‖) Finset.univ_nonempty
  obtain ⟨b₀, hb₀⟩ : ∃ b, ¬ ‖(t im : x.K)‖ ≤ ‖(t b : x.K)‖ := by
    by_contra hc
    push Not at hc
    exact hij (by linarith [hc i₀, hc j₀, him i₀ (Finset.mem_univ _), him j₀ (Finset.mem_univ _)])
  obtain ⟨a, b, ha, hb, hne⟩ := entry hM (fun i => ‖(t im : x.K)‖ ≤ ‖(t i : x.K)‖) (a₀ := im) le_rfl hb₀
  have hlt : ‖(t b : x.K)‖ < ‖(t a : x.K)‖ := lt_of_lt_of_le (lt_of_not_ge hb) ha
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  obtain ⟨s, hs⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (R := O x) ((((Pb⁻¹).val * β * Pb.val) b a)⁻¹ * s)
  have hwn : ‖(t a : x.K)⁻¹ * (y : x.K) * (t b : x.K)‖ < 1 := by
    rw [norm_mul, norm_mul, norm_inv]
    have h0 : 0 < ‖(t a : x.K)‖ := norm_pos_iff.2 (t a).ne_zero
    calc ‖(t a : x.K)‖⁻¹ * ‖(y : x.K)‖ * ‖(t b : x.K)‖ ≤ ‖(t a : x.K)‖⁻¹ * 1 * ‖(t b : x.K)‖ := by
          have := nrm_le y; gcongr
      _ < ‖(t a : x.K)‖⁻¹ * 1 * ‖(t a : x.K)‖ := by gcongr
      _ = 1 := by field_simp
  let w : O x := ⟨_, (RamanujanSelberg.HeckeCosetSatake.nle _).1 hwn.le⟩
  let c : x.K := (ϖ : x.K) ^ (e - 1)
  let h0 : x.G n := tv a b hab (c * y)
  have e0 : ∀ z : O x, c • (Matrix.single a b z).map (inc x) = Matrix.single a b (c * z) := fun z => by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  have hh0 : h0.val = 1 + c • (Matrix.single a b y).map (inc x) := by rw [e0]; rfl
  have hd : ((SymplecticTransfer.dg t)⁻¹ * h0 * SymplecticTransfer.dg t).val = 1 + c • (Matrix.single a b w).map (inc x) := by
    rw [e0, Units.val_mul, Units.val_mul]
    change diagonal (fun i => ((t i)⁻¹ : x.Kˣ).val) * transvection a b (c * (y : x.K)) * diagonal (fun i => (t i).val) = _
    ext i j
    rw [mul_diagonal, diagonal_mul, transvection, Matrix.add_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    by_cases hi : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hi
      simp [Matrix.one_apply_ne hab, w]
      ring
    · rw [if_neg hi, if_neg hi, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
  refine ⟨P.val * Matrix.single a b y * (P⁻¹).val, (Q⁻¹).val * Matrix.single a b w * Q.val,
    GeneralLinearGroup.map (inc x) P * h0 * (GeneralLinearGroup.map (inc x) P)⁻¹, ?_, ?_, ?_⟩
  · rw [InCongruenceSubgroup₂, Units.val_mul, Units.val_mul, ← map_inv, hh0]
    exact conj_map P c _
  · rw [InCongruenceSubgroup₂, show (GeneralLinearGroup.map (inc x) P * SymplecticTransfer.dg t * GeneralLinearGroup.map (inc x) Q)⁻¹ *
      (GeneralLinearGroup.map (inc x) P * h0 * (GeneralLinearGroup.map (inc x) P)⁻¹) *
      (GeneralLinearGroup.map (inc x) P * SymplecticTransfer.dg t * GeneralLinearGroup.map (inc x) Q) =
      GeneralLinearGroup.map (inc x) Q⁻¹ * ((SymplecticTransfer.dg t)⁻¹ * h0 * SymplecticTransfer.dg t) * GeneralLinearGroup.map (inc x) Q from by
        rw [map_inv]; group, Units.val_mul, Units.val_mul _ ((SymplecticTransfer.dg t)⁻¹ * h0 * SymplecticTransfer.dg t), hd]
    have := conj_map Q⁻¹ c (Matrix.single a b w)
    rw [inv_inv] at this
    exact this
  · have hX : thetaV ψ₀ β (P.val * Matrix.single a b y * (P⁻¹).val) = ψ₀ s := by
      change ψ₀ (Matrix.trace (β * (P.val * Matrix.single a b y * (P⁻¹).val).map r)) = ψ₀ s
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_single _ _ _ r]
      change ψ₀ (Matrix.trace (β * (Pb.val * Matrix.single a b (r y) * (Pb⁻¹).val))) = ψ₀ s
      rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_single, show r y = _ from hy]
      rw [op_smul_eq_mul, mul_inv_cancel_left₀ hne]
    have hY : thetaV ψ₀ β' ((Q⁻¹).val * Matrix.single a b w * Q.val) = 1 := by
      change ψ₀ (Matrix.trace (β' * ((Q⁻¹).val * Matrix.single a b w * Q.val).map r)) = 1
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_single _ _ _ r, show r w = 0 from res_zero hwn]
      simp
    rw [hX, hY]
    exact hs

end ArtinGaloisProofs.a5_e1a

theorem ArtinGalois.EllipticWhittakerLocal.intertwining_centreCompact_holds : ArtinGalois.EllipticWhittakerLocal.E1a := by
  unfold ArtinGalois.EllipticWhittakerLocal.E1a ArtinGalois.EllipticWhittakerLocal.OnlyCenterCompactIntertwines
  intro x n e ϖ ψ₀ β β' _ _ hψ hβ _ g hg
  exact ArtinGaloisProofs.a5_e1a.main hψ hβ hg
