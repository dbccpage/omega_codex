import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Torus.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SectionAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
namespace ArtinAllFieldsProofs.TorusCharacters
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology
open ArtinSoluble.L.Vec (CoefficientExtension₂.U)
open ArtinSoluble.L.Blk (weilToGalois recip weil deg mono)
open ArtinAllFields.EF
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯 : Companions₂.Torus K}

theorem mono_smul (n : ℕ) (m : Emb p K → ℤ) (u : Kˣ) : mono (n • m) u = mono m u ^ n := by
  rw [mono, mono, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun σ _ => by rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem mono_mul (m : Emb p K → ℤ) (u v : Kˣ) : mono m (u * v) = mono m u * mono m v := by
  simp [mono, mul_zpow, Finset.prod_mul_distrib]

theorem mono_zero_sum {m : Emb p K → ℤ} (h : ∑ σ, m σ = 0) (u : Kˣ) : ‖mono m u‖ = 1 := by
  have e (s : Finset (Emb p K)) : ‖∏ σ ∈ s, σ (u : K) ^ m σ‖ = ‖(u : K)‖ ^ (∑ σ ∈ s, m σ) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, norm_mul, ih, norm_zpow, LocalCharacterWeights.norm_emb,
        zpow_add₀ (norm_ne_zero_iff.2 u.ne_zero)]
  rw [mono, e, h, zpow_zero]

theorem mono_one (m : Emb p K → ℤ) : mono m (1 : Kˣ) = 1 := by simp [mono]

theorem mono_pow (m : Emb p K → ℤ) (u : Kˣ) (d : ℕ) : mono m (u ^ d) = mono m u ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, mono_one]
  | succ d ih => rw [pow_succ, pow_succ, mono_mul, ih]

theorem exists_images : ∃ (L : PField p), FiniteDimensional ℚ_[p] L ∧ ∀ (σ : Emb p K) (x : K), σ x ∈ L := by
  have (σ : Emb p K) : FiniteDimensional ℚ_[p] σ.fieldRange := Module.Finite.range σ.toLinearMap
  exact ⟨⨆ σ : Emb p K, σ.fieldRange, IntermediateField.finiteDimensional_iSup_of_finite,
    fun σ x => le_iSup (fun σ : Emb p K => σ.fieldRange) σ ⟨x, rfl⟩⟩

theorem mono_mem {L : PField p} (hL : ∀ (σ : Emb p K) (x : K), σ x ∈ L) (m : Emb p K → ℤ) (u : Kˣ) : mono m u ∈ L :=
  prod_mem fun σ _ => zpow_mem (hL σ _) _

theorem exists_exponent (L : PField p) [FiniteDimensional ℚ_[p] L] : ∃ n : ℕ, 0 < n ∧
    ∀ x : L, ‖x‖ = 1 → ‖x ^ n - 1‖ < 1 ∧ ((∃ d, 0 < d ∧ x ^ d = 1) → x ^ n = 1) := by
  have := FiniteDimensional.proper ℚ_[p] L
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : L) 1).elim_finite_subcover (fun a : L => Metric.ball a 1)
    (fun _ => Metric.isOpen_ball) (fun a _ => Set.mem_iUnion.2 ⟨a, Metric.mem_ball_self one_pos⟩)
  obtain ⟨k, hk⟩ := Vec.CoefficientExtension₂.exists_pow p L (ε := (p : ℝ)⁻¹ / 2) (by have := Pow.inv_p_pos p; linarith)
  have key (x : L) (h : ‖x‖ = 1) : ‖x ^ t.card.factorial - 1‖ < 1 := by
    have c (i : Fin (t.card + 1)) : ∃ a ∈ t, ‖x ^ (i : ℕ) - a‖ < 1 := by
      obtain ⟨a, ha, h'⟩ := Set.mem_iUnion₂.1 (ht (show x ^ (i : ℕ) ∈ Metric.closedBall 0 1 by simp [h]))
      exact ⟨a, ha, mem_ball_iff_norm.1 h'⟩
    choose a ha e using c
    obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (⟨a i, ha i⟩ : t)) (by simp)
    wlog l : (i : ℕ) < j generalizing i j
    · exact this j i ne.symm eq.symm (lt_of_le_of_ne (not_lt.1 l) fun h => ne (Fin.ext h.symm))
    have close : ‖x ^ (j : ℕ) - x ^ (i : ℕ)‖ < 1 := by
      rw [show x ^ (j : ℕ) - x ^ (i : ℕ) = (x ^ (j : ℕ) - a j) + (a j - x ^ (i : ℕ)) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (e j) ?_)
      rw [norm_sub_rev, show a j = a i from (congrArg Subtype.val eq).symm]; exact e i
    have d : ‖x ^ ((j : ℕ) - i) - 1‖ < 1 := by
      have : x ^ (j : ℕ) - x ^ (i : ℕ) = x ^ (i : ℕ) * (x ^ ((j : ℕ) - i) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' l.le]
      rwa [this, norm_mul, norm_pow, h, one_pow, one_mul] at close
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Nat.lt_succ_iff.1 j.2))
    rw [hr, pow_mul]
    exact (Pow.pow_sub_one_le d.le le_rfl r).trans_lt d
  refine ⟨t.card.factorial * p ^ k, Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Fact.out : p.Prime).pos _), fun x h => ?_⟩
  have h0 := key x h
  refine ⟨?_, fun ⟨d, d0, hd⟩ => ?_⟩
  · rw [pow_mul]; exact (Pow.pow_sub_one_le h0.le le_rfl _).trans_lt h0
  · rw [pow_mul]
    refine Pow.eq_one_of_pow p d0.ne' ((hk _ h0).trans_lt (by have := Pow.inv_p_pos p; linarith)) ?_
    rw [pow_right_comm _ _ d, pow_right_comm x _ d, hd, one_pow, one_pow]

theorem exists_mono_hom (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (m : Emb p K → ℤ)
    (pr : ∀ u : Kˣ, ‖mono m u - 1‖ < 1) : ∃ δ : K.fixingSubgroup →ₜ* Cˣ, (∀ s, ‖(δ s : C) - 1‖ < 1) ∧
      ∀ u s, artin K u = QuotientGroup.mk s → (δ s : C) = algebraMap _ C (mono m u) := by
  obtain ⟨L, hd, hL⟩ := exists_images (K := K)
  have := Vec.CoefficientExtension₂.zpFinite p L
  let f₀ : Kˣ →* L := { toFun := fun u => ⟨mono m u, mono_mem hL m u⟩, map_one' := Subtype.ext (mono_one m), map_mul' := fun u v => Subtype.ext (mono_mul m u v) }
  let f₁ : Kˣ →* CoefficientExtension₂.U L := MonoidHom.mk' (fun u => ⟨f₀.toHomUnits u, pr u⟩) fun u v => Subtype.ext (map_mul f₀.toHomUnits u v)
  have cm : Continuous fun u : Kˣ => mono m u := by
    refine continuous_finsetProd _ fun σ _ => ?_
    exact (σ.toLinearMap.continuous_of_finiteDimensional.comp Units.continuous_val).zpow₀ _ fun u => .inl (by simp)
  let f : Kˣ →ₜ* CoefficientExtension₂.U L := ⟨f₁, (Vec.CoefficientExtension₂.emb L).continuous_iff.2 (Continuous.subtype_mk cm _)⟩
  obtain ⟨φ, hφ⟩ := ArtinSoluble.L.ClassFieldTheory₃.exists_hom f
  let a : L →+* C := (algebraMap (PadicAlgCl p) C).comp L.val.toRingHom
  let j : Lˣ →ₜ* Cˣ := ⟨Units.map a.toMonoidHom, Continuous.units_map _ ((continuous_algebraMap (PadicAlgCl p) C).comp continuous_subtype_val)⟩
  refine ⟨j.comp ((Vec.CoefficientExtension₂.incl L).comp φ), fun s => ?_, fun u s e => ?_⟩
  · show ‖algebraMap (PadicAlgCl p) C ((φ s).1 : L) - 1‖ < 1
    rw [← map_one (algebraMap (PadicAlgCl p) C), ← map_sub, norm_algebraMap']
    exact (φ s).2
  · show algebraMap (PadicAlgCl p) C ((φ s).1 : L) = _
    rw [hφ u s e]; rfl

theorem exists_mono_chr (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] (m : Emb p K → ℤ)
    (pr : ∀ u : Kˣ, ‖mono m u - 1‖ < 1) (tors : ∀ u : Kˣ, IsOfFinOrder u → mono m u = 1) :
    ∃ χ : Chars 𝒯.G C, (∀ g, ‖(χ g : C) - 1‖ < 1) ∧ (∀ z, (χ (𝒯.S.π z) : C) = algebraMap _ C (mono m z)) ∧
      ∀ u s, artin K u = QuotientGroup.mk s → (χ (𝒯.π s) : C) = algebraMap _ C (mono m u) := by
  let _ : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨δ, h1, h2⟩ := exists_mono_hom C m pr
  obtain ⟨χ, hχ⟩ := exists_chr (𝒯 := 𝒯) δ h1 fun u _ f => Units.ext (by rw [h2 u _ (artin_eq_mk_art u), tors u f, map_one, Units.val_one])
  refine ⟨χ, fun g => ?_, fun z => ?_, fun u s e => by rw [hχ]; exact h2 u s e⟩
  · obtain ⟨s, rfl⟩ := 𝒯.onto g
    rw [hχ]; exact h1 s
  · rw [pi_unit, hχ]; exact h2 z _ (artin_eq_mk_art z)

theorem exists_mono (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] :
    ∃ n : ℕ, 0 < n ∧ ∀ k : Emb p K → ℤ, ∑ σ, k σ = 0 → ∃ χ : Chars 𝒯.G C, ∀ z, (χ (𝒯.S.π z) : C) = algebraMap _ C (mono (n • k) z) := by
  obtain ⟨L, hd, hL⟩ := exists_images (K := K)
  obtain ⟨n, hn, h⟩ := exists_exponent L
  refine ⟨n, hn, fun k hk => ?_⟩
  obtain ⟨χ, -, hχ, -⟩ := exists_mono_chr (𝒯 := 𝒯) C (n • k)
    (fun u => by rw [mono_smul]; exact (h ⟨_, mono_mem hL k u⟩ (mono_zero_sum hk u)).1)
    (fun u f => by
      rw [mono_smul]
      obtain ⟨d, d0, hd⟩ := f.exists_pow_eq_one
      refine congrArg Subtype.val ((h ⟨_, mono_mem hL k u⟩ (mono_zero_sum hk u)).2 ⟨d, d0, Subtype.ext ?_⟩)
      show mono k u ^ d = 1
      rw [← mono_pow, hd, mono_one])
  exact ⟨χ, hχ⟩

end ArtinAllFieldsProofs.TorusCharacters
