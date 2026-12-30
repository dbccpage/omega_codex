import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.NormTwistWeilDeligne
open LocalCorrespondence LocalCorrespondence.LF

theorem act (x : LF) : ∀ g, g ∈ x.W → ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → ∀ k : ℕ,
    (k : ℤ) ≡ g.2.toAdd [ZMOD (m : ℤ)] → g.1 ζ = ζ ^ x.q ^ k := by
  have per : ∀ (ζ : x.Kb) (m : ℕ), ζ ^ x.q ^ m = ζ → ∀ t : ℕ, ζ ^ x.q ^ (m * t) = ζ := by
    intro ζ m h t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
  have cong : ∀ (ζ : x.Kb) (m : ℕ), ζ ^ x.q ^ m = ζ → ∀ a b : ℕ,
      (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] → ζ ^ x.q ^ a = ζ ^ x.q ^ b := by
    intro ζ m h a b hab
    have e : ∀ a : ℕ, ζ ^ x.q ^ a = ζ ^ x.q ^ (a % m) := by
      intro a
      conv_lhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, per ζ m h (a / m)]
    rw [e a, e b, Int.natCast_modEq_iff.1 hab]
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    intro ζ m hm h k hk
    obtain ⟨h1, h2⟩ := hg
    rw [h2 ζ m hm h, cong ζ m h k 1 (by simpa [h1] using hk)]
    simp
  | one =>
    intro ζ m hm h k hk
    rw [cong ζ m h k 0 (by simpa using hk)]
    simp
  | mul a b _ _ ha hb =>
    intro ζ m hm h k hk
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    obtain ⟨ka, hka⟩ : ∃ ka : ℕ, (ka : ℤ) ≡ a.2.toAdd [ZMOD (m : ℤ)] :=
      ⟨(a.2.toAdd % m).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ m0)]; exact Int.mod_modEq _ _⟩
    obtain ⟨kb, hkb⟩ : ∃ kb : ℕ, (kb : ℤ) ≡ b.2.toAdd [ZMOD (m : ℤ)] :=
      ⟨(b.2.toAdd % m).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ m0)]; exact Int.mod_modEq _ _⟩
    have e : (k : ℤ) ≡ ((ka + kb : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
      refine hk.trans ?_
      simp only [Prod.snd_mul, toAdd_mul, Nat.cast_add]
      exact (hka.add hkb).symm
    have hh : (ζ ^ x.q ^ kb) ^ x.q ^ m = ζ ^ x.q ^ kb := by
      rw [← pow_mul, mul_comm, pow_mul, h]
    show a.1 (b.1 ζ) = _
    rw [hb ζ m hm h kb hkb, ha _ m hm hh ka hka, cong ζ m h k _ e, ← pow_mul, ← pow_add, add_comm]
  | inv a _ ha =>
    intro ζ m hm h k hk
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    obtain ⟨ka, hka⟩ : ∃ ka : ℕ, (ka : ℤ) ≡ a.2.toAdd [ZMOD (m : ℤ)] :=
      ⟨(a.2.toAdd % m).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ m0)]; exact Int.mod_modEq _ _⟩
    have hh : (ζ ^ x.q ^ k) ^ x.q ^ m = ζ ^ x.q ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, h]
    apply a.1.injective
    rw [ha _ m hm hh ka hka, ← pow_mul, ← pow_add]
    show a.1 (a.1.symm ζ) = _
    rw [AlgEquiv.apply_symm_apply, cong ζ m h (k + ka) 0 ?_]
    · simp
    · have := hk.add hka
      simpa using this

theorem two_le_q (x : LF) : 2 ≤ x.q := by
  have h0 : x.q ≠ 0 := fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : x.q ≠ 1 := fun e => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega

theorem q_ne (x : LF) : (x.q : ℂ) ≠ 0 := by
  have := two_le_q x
  exact_mod_cast (show x.q ≠ 0 by omega)

theorem nrm_ne {x : LF} (s : ℂ) (w : x.W) : nrm s w ≠ 0 := fun e =>
  q_ne x ((Complex.cpow_eq_zero_iff _ _).1 e).1

theorem nrm_mul {x : LF} (s : ℂ) (a b : x.W) : nrm s (a * b) = nrm s a * nrm s b := by
  unfold nrm
  rw [show deg (a * b) = deg a + deg b from rfl, ← Complex.cpow_add _ _ (q_ne x)]
  congr 1
  push_cast
  ring

theorem nrm_one {x : LF} (s : ℂ) : nrm s (1 : x.W) = 1 := by
  simp [nrm, show deg (1 : x.W) = 0 from rfl]

def twH {x : LF} {n : ℕ} (ρ : x.W →* Mat n) (s : ℂ) : x.W →* Mat n where
  toFun w := nrm s w • ρ w
  map_one' := by simp [nrm_one]
  map_mul' a b := by rw [map_mul, nrm_mul, smul_mul_smul_comm]

def weilDegreeHom₁₀ (x : LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem open_tw {x : LF} {n : ℕ} (ρ : x.W →* Mat n) (s : ℂ) (h : IsOpen {w | ρ w = 1}) :
    IsOpen {w | twH ρ s w = 1} := by
  have hd : IsOpen (((weilDegreeHom₁₀ x).ker : Subgroup x.W) : Set x.W) := by
    have : Continuous (weilDegreeHom₁₀ x) := continuous_snd.comp continuous_subtype_val
    have h := (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage this
    convert h using 1
    ext w
    exact MonoidHom.mem_ker
  have h0 : IsOpen ((ρ.ker ⊓ (weilDegreeHom₁₀ x).ker : Subgroup x.W) : Set x.W) := by
    rw [Subgroup.coe_inf]
    exact IsOpen.inter h hd
  have h1 : (ρ.ker ⊓ (weilDegreeHom₁₀ x).ker : Subgroup x.W) ≤ (twH ρ s).ker := by
    intro w hw
    have a : ρ w = 1 := hw.1
    have b : deg w = 0 := congrArg Multiplicative.toAdd hw.2
    show nrm s w • ρ w = 1
    simp [a, nrm, b]
  exact Subgroup.isOpen_mono h1 h0

def twistWeilDeligne₄ {x : LF} {n : ℕ} (V : WD x n) (s : ℂ) : WD x n where
  ρ := twH V.ρ s
  N := V.N
  smooth := open_tw _ _ V.smooth
  nil := V.nil
  rel w := by
    show (nrm s w • V.ρ w) * V.N = nrm 1 w • (V.N * (nrm s w • V.ρ w))
    rw [smul_mul_assoc, V.rel w, mul_smul_comm, smul_comm]
  ss w := by
    show Module.End.IsSemisimple (nrm s w • V.ρ w).mulVecLin
    have : (nrm s w • V.ρ w).mulVecLin = nrm s w • (V.ρ w).mulVecLin := by
      ext1; simp
    rw [this]
    exact Module.End.IsSemisimple_smul _ (V.ss w)

theorem deg_im {x y : LF} (j : Ext x y) (n : ℕ) (hn : 1 ≤ n) (hq : y.q = x.q ^ n) (w' : y.W) (w : x.W)
    (h : j.Im w' w) : deg w = (n : ℤ) * deg w' := by
  set M : ℕ := (deg w - (n : ℤ) * deg w').natAbs + 1 with hM
  have hMn : 0 < n * M := Nat.mul_pos hn (by omega)
  have M0 : (M : ℤ) ≠ 0 := by omega
  have L0 : ((n * M : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hMn.ne'
  have h2 := two_le_q x
  have hN : 2 ≤ x.q ^ (n * M) := le_trans h2 (Nat.le_self_pow hMn.ne' _)
  have : CharZero x.Kb := charZero_of_injective_algebraMap (algebraMap x.K x.Kb).injective
  have : NeZero ((x.q ^ (n * M) - 1 : ℕ) : x.Kb) := ⟨by exact_mod_cast (show x.q ^ (n * M) - 1 ≠ 0 by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot x.Kb (x.q ^ (n * M) - 1)
  have z1 : ζ ^ x.q ^ (n * M) = ζ := by
    conv_lhs => rw [show x.q ^ (n * M) = (x.q ^ (n * M) - 1) + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
  have z2 : (j.b ζ) ^ y.q ^ M = j.b ζ := by rw [hq, ← pow_mul, ← map_pow, z1]
  set k := (deg w % ((n * M : ℕ) : ℤ)).toNat with hk
  set k' := (deg w' % (M : ℤ)).toNat with hk'
  have ek : (k : ℤ) = deg w % ((n * M : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ L0)
  have ek' : (k' : ℤ) = deg w' % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ M0)
  have a1 := act x w.1 w.2 ζ (n * M) hMn z1 k (by rw [ek]; exact Int.mod_modEq _ _)
  have a2 := act y w'.1 w'.2 (j.b ζ) M (by omega) z2 k' (by rw [ek']; exact Int.mod_modEq _ _)
  have e : ζ ^ x.q ^ k = ζ ^ x.q ^ (n * k') := by
    apply j.b.injective
    rw [← a1, h ζ, a2, hq, ← pow_mul, map_pow]
  have kl : k < n * M := by
    have := Int.emod_lt_of_pos (deg w) (show (0 : ℤ) < ((n * M : ℕ) : ℤ) by exact_mod_cast hMn)
    omega
  have kl' : n * k' < n * M := by
    have := Int.emod_lt_of_pos (deg w') (show (0 : ℤ) < (M : ℤ) by omega)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hn
  have lt : ∀ i, i < n * M → x.q ^ i < x.q ^ (n * M) - 1 ∨ x.q ^ i = x.q ^ (n * M) - 1 := fun i hi => by
    have := Nat.pow_lt_pow_right h2 hi
    omega
  have kk : k = n * k' := by
    have hmod : x.q ^ k ≡ x.q ^ (n * k') [MOD x.q ^ (n * M) - 1] := by
      rw [hζ.eq_orderOf]
      have u := hζ.isUnit (by omega)
      have eu : u.unit ^ x.q ^ k = u.unit ^ x.q ^ (n * k') := Units.ext (by simpa using e)
      rw [show orderOf ζ = orderOf u.unit from (orderOf_units (y := u.unit))]
      exact pow_eq_pow_iff_modEq.1 eu
    have p1 := Nat.one_le_pow k x.q (by omega)
    have p2 := Nat.one_le_pow (n * k') x.q (by omega)
    rcases lt k kl with a | a <;> rcases lt _ kl' with b | b
    · exact Nat.pow_right_injective h2 (hmod.eq_of_lt_of_lt a b)
    · rw [Nat.ModEq, b, Nat.mod_self, Nat.mod_eq_of_lt a] at hmod; omega
    · rw [Nat.ModEq, a, Nat.mod_self, Nat.mod_eq_of_lt b] at hmod; omega
    · exact Nat.pow_right_injective h2 (a.trans b.symm)
  have d : ((n * M : ℕ) : ℤ) ∣ deg w - (n : ℤ) * deg w' := by
    refine ⟨deg w / ((n * M : ℕ) : ℤ) - deg w' / (M : ℤ), ?_⟩
    have f1 := Int.mul_ediv_add_emod (deg w) ((n * M : ℕ) : ℤ)
    have f2 := Int.mul_ediv_add_emod (deg w') (M : ℤ)
    rw [← ek] at f1
    rw [← ek'] at f2
    rw [kk] at f1
    push_cast at f1 ⊢
    linear_combination -f1 + (n : ℤ) * f2
  by_contra hne
  have := Int.natAbs_dvd_natAbs.2 d
  have := Nat.le_of_dvd (by omega) this
  rw [Int.natAbs_natCast] at this
  have : M ≤ n * M := Nat.le_mul_of_pos_left _ hn
  omega

end ArtinGaloisProofs.NormTwistWeilDeligne
