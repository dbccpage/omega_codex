import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.CuspForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_tw
open ArtinGalois.Aut ArtinGalois.Pair

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F}

theorem det_jFin (g : GL (Fin n) (v.adicCompletion F)) :
    GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g) =
      GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) v (RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det g))) := by
  apply Units.ext
  simp only [RamanujanSelberg.finitePlaceEmbedding, det_emb, det_diagonal_embedding]

theorem exists_unif (v : RamanujanSelberg.Pl F) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h : Valued.v ((π : F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  refine ⟨Units.mk0 ((π : F) : v.adicCompletion F) ?_, h⟩
  intro e; rw [e, map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem sqrt_q_ne (v : RamanujanSelberg.Pl F) : (√(RamanujanSelberg.q v) : ℂ) ≠ 0 := by
  have h : 0 < RamanujanSelberg.q v := by
    simp only [RamanujanSelberg.q, Nat.cast_pos]
    exact Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne'

theorem sat_unique {φ : RamanujanSelberg.G F n → ℂ} (hφ : φ ≠ 0) {a b : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a)
    (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  have he : ∀ i ≤ n, a.esymm i = b.esymm i := fun i hi => by
    have h := (ha.2.2 ϖ hϖ i hi g).symm.trans (hb.2.2 ϖ hϖ i hi g)
    exact mul_left_cancel₀ (pow_ne_zero _ (sqrt_q_ne v)) (mul_right_cancel₀ hg h)
  have hp : (a.map fun x => Polynomial.X - Polynomial.C x).prod =
      (b.map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha.1, hb.1]
    exact Finset.sum_congr rfl fun i hi => by rw [he i (by simpa [Nat.lt_succ_iff] using hi)]
  simpa using congrArg Polynomial.roots hp

theorem sat_eq {φ : RamanujanSelberg.G F n → ℂ} (hφ : φ ≠ 0) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) : sat φ v = a := by
  have h : ∃ b, RamanujanSelberg.Sat v φ b := ⟨a, ha⟩
  rw [sat, dif_pos h]
  exact sat_unique hφ h.choose_spec ha

theorem orbit_one (t : GL (Fin 1) (v.adicCompletion F)) :
    MulAction.orbit (RamanujanSelberg.KO v 1) (t : _ ⧸ RamanujanSelberg.KO v 1) = {(t : _ ⧸ RamanujanSelberg.KO v 1)} := by
  ext x
  simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine (QuotientGroup.eq).2 ?_
    have h : (k : GL (Fin 1) (v.adicCompletion F)) * t = t * k := by
      apply Units.ext; ext a b
      fin_cases a; fin_cases b
      simp [Matrix.mul_apply, mul_comm]
    show ((k : GL (Fin 1) (v.adicCompletion F)) * t)⁻¹ * t ∈ RamanujanSelberg.KO v 1
    rw [h]; simp
  · rintro rfl; exact ⟨1, one_smul _ _⟩

theorem hecke_one {χ : RamanujanSelberg.G F 1 → ℂ} (hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, χ (g * RamanujanSelberg.finitePlaceEmbedding v k) = χ g)
    (t : GL (Fin 1) (v.adicCompletion F)) (g : RamanujanSelberg.G F 1) : RamanujanSelberg.hecke v t χ g = χ (g * RamanujanSelberg.finitePlaceEmbedding v t) := by
  unfold RamanujanSelberg.hecke
  rw [orbit_one, finsum_mem_singleton]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v 1) t
  rw [hk, map_mul, ← mul_assoc, hK _ k.2]

theorem diagonal_embedding_mem {k : GL (Fin n) (v.adicCompletion F)} (hk : k ∈ RamanujanSelberg.KO v n) :
    RamanujanSelberg.blockScalarDiagonal (n := 1) 1 (GeneralLinearGroup.det k) ∈ RamanujanSelberg.KO v 1 := by
  obtain ⟨k0, rfl⟩ := hk
  exact ⟨RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det k0), by rw [det_map', diagonal_embedding_map]⟩

section char
variable {χ : RamanujanSelberg.G F 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ)
include hχ

theorem chr_jFin_eq (g : GL (Fin n) (v.adicCompletion F)) :
    chr hχ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g)) =
      χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det g))) / χ 1 := by
  rw [det_jFin, chr_det]

theorem character_det_maximal_compact_eq_one (hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, χ (g * RamanujanSelberg.finitePlaceEmbedding v k) = χ g) {k : GL (Fin n) (v.adicCompletion F)}
    (hk : k ∈ RamanujanSelberg.KO v n) : chr hχ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v k)) = 1 := by
  have h := hK _ (diagonal_embedding_mem hk) 1
  rw [one_mul] at h
  rw [chr_jFin_eq, h, div_self (chi_one hχ)]

theorem sat_twist {φ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} {z : ℂ} (hφ : RamanujanSelberg.Sat v φ a) (hz : RamanujanSelberg.Sat v χ {z}) :
    RamanujanSelberg.Sat v (twist hχ φ) (a.map fun x => z * x) := by
  refine ⟨by simp [hφ.1], fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [twist, hφ.2.1 k hk, map_mul, character_det_maximal_compact_eq_one hχ hz.2.1 hk, mul_one]
  have h1 : chr hχ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) v (RamanujanSelberg.blockScalarDiagonal 1 ϖ))) = z := by
    have h := hz.2.2 ϖ hϖ 1 le_rfl 1
    rw [hecke_one hz.2.1, one_mul] at h
    rw [chr_jFin_eq, det_diagonal_embedding, h]
    simp [Multiset.esymm, Multiset.powersetCard_one, chi_one hχ]
  have h2 : chr hχ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := n) v (RamanujanSelberg.blockScalarDiagonal i ϖ))) = z ^ i := by
    rw [det_jFin, det_diagonal_dia_eq_pow hi, ← h1, ← map_pow, ← map_pow, ← map_pow]
    congr 3
    have := diagonal_det_fin_one (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 ϖ ^ i)
    rw [map_pow, det_diagonal_embedding] at this
    exact this
  set T : GL (Fin n) (v.adicCompletion F) := RamanujanSelberg.blockScalarDiagonal i ϖ
  have hout : ∀ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) (T : _ ⧸ RamanujanSelberg.KO v n),
      chr hχ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v h.out)) = z ^ i := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) ((k : GL (Fin n) (v.adicCompletion F)) * T)
    show chr hχ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v
      (QuotientGroup.mk ((k : GL (Fin n) (v.adicCompletion F)) * T) : _ ⧸ RamanujanSelberg.KO v n).out)) = z ^ i
    rw [hk']
    simp only [map_mul, character_det_maximal_compact_eq_one hχ hz.2.1 k.2, character_det_maximal_compact_eq_one hχ hz.2.1 k'.2, h2, one_mul, mul_one]
  have e : RamanujanSelberg.hecke v T (twist hχ φ) g =
      RamanujanSelberg.hecke v T φ g * (chr hχ (GeneralLinearGroup.det g) * z ^ i) := by
    unfold RamanujanSelberg.hecke
    rw [finsum_mem_mul]
    refine finsum_mem_congr rfl fun h hh => ?_
    simp only [twist, map_mul, hout h hh, mul_assoc]
  rw [e, hφ.2.2 ϖ hϖ i hi g]
  have he : (a.map fun x => z * x).esymm i = z ^ i * a.esymm i := by
    have h := Multiset.pow_smul_esymm z i a
    simp only [smul_eq_mul] at h
    exact h.symm
  rw [he]; simp only [twist]; ring

end char

theorem esymm_star (a : Multiset ℂ) (i : ℕ) : (a.map star).esymm i = star (a.esymm i) := by
  change _ = starRingEnd ℂ _
  simp only [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun s _ => ?_
  simp [map_multiset_prod]

theorem sat_star {φ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (hφ : RamanujanSelberg.Sat v φ a) : RamanujanSelberg.Sat v (star φ) (a.map star) := by
  refine ⟨by simp [hφ.1], fun k hk g => by simp [hφ.2.1 k hk], fun ϖ hϖ i hi g => ?_⟩
  have e : RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ) (star φ) g = star (RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ) φ g) := by
    have hm : ∀ {α : Type} (f : α → ℂ), (∑ᶠ x, star (f x)) = star (∑ᶠ x, f x) := fun f =>
      ((starAddEquiv (R := ℂ)).map_finsum f).symm
    unfold RamanujanSelberg.hecke
    rw [finsum_mem_def, finsum_mem_def, ← hm]
    refine finsum_congr fun x => ?_
    simp only [Set.indicator_apply]; split_ifs <;> simp
  rw [e, hφ.2.2 ϖ hϖ i hi g, esymm_star]
  simp [Complex.conj_ofReal]

theorem sat_one (v : RamanujanSelberg.Pl F) : RamanujanSelberg.Sat v (fun _ : RamanujanSelberg.G F 1 => (1 : ℂ)) {1} := by
  refine ⟨by simp, fun _ _ _ => rfl, fun ϖ hϖ i hi g => ?_⟩
  rw [hecke_one fun _ _ _ => rfl]
  interval_cases i <;> simp [Multiset.esymm, Multiset.powersetCard_one]

theorem ps_mul (z : ℂ) (a : Multiset ℂ) (m : ℕ) : ps (a.map fun x => z * x) m = ps a m * ps {z} m := by
  simp [ps, Multiset.map_map, mul_pow, Multiset.sum_map_mul_left, mul_comm]

theorem ps_star (a : Multiset ℂ) (m : ℕ) : ps (a.map star) m = star (ps a m) := by
  change _ = starRingEnd ℂ _
  simp [ps, map_multiset_sum, Multiset.map_map]

end ArtinGaloisProofs.e_tw
