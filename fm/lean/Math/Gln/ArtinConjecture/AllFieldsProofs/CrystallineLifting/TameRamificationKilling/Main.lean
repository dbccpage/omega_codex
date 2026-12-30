import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TameRamificationKilling.DegreeBound
noncomputable section
namespace ArtinAllFieldsProofs.TameRamificationKillingField
open Polynomial ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
open scoped IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]


structure Dat (m₀ : ℕ) where
  e : ℕ
  M : ℕ
  π : (PadicAlgCl p)
  ζ : (PadicAlgCl p)
  he : e = m₀.factorial / p ^ (m₀.factorial).factorization p
  he0 : 0 < e
  hpe : p.Coprime e
  hπ : π ^ e = (p : (PadicAlgCl p))
  hM : ∀ k, 1 ≤ k → k ≤ m₀ * e → k ∣ M
  hM0 : 0 < M
  hN0 : 0 < p ^ M - 1
  hpN : p.Coprime (p ^ M - 1)
  hζ : IsPrimitiveRoot ζ (p ^ M - 1)
  heN : e ∣ p ^ M - 1

theorem dat_exists (m₀ : ℕ) : Nonempty (Dat (p := p) m₀) := by
  have hpp := hp.out
  have he0 : 0 < m₀.factorial / p ^ (m₀.factorial).factorization p :=
    Nat.ordCompl_pos p (Nat.factorial_ne_zero m₀)
  set e := m₀.factorial / p ^ (m₀.factorial).factorization p with he
  have hpe : p.Coprime e := Nat.coprime_ordCompl hpp (Nat.factorial_ne_zero m₀)
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq ((p : (PadicAlgCl p))) he0
  set M := (m₀ * e + e).factorial with hMdef
  have hM : ∀ k, 1 ≤ k → k ≤ m₀ * e → k ∣ M := fun k hk1 hk => Nat.dvd_factorial hk1 (by omega)
  have hM0 : 0 < M := Nat.factorial_pos _
  have hpM : p ≤ p ^ M := Nat.le_self_pow hM0.ne' p
  have hN0 : 0 < p ^ M - 1 := by have := hpp.two_le; omega
  have hpN : p.Coprime (p ^ M - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro h
    have h2 : p ∣ p ^ M := dvd_pow_self p hM0.ne'
    have h3 : p ∣ p ^ M - (p ^ M - 1) := Nat.dvd_sub h2 h
    rw [show p ^ M - (p ^ M - 1) = 1 by omega] at h3
    exact hpp.one_lt.ne' (Nat.dvd_one.1 h3)
  have : NeZero (((p ^ M - 1 : ℕ)) : (PadicAlgCl p)) := ⟨Nat.cast_ne_zero.2 hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : (PadicAlgCl p), IsPrimitiveRoot ζ (p ^ M - 1) := HasEnoughRootsOfUnity.prim
  have heN : e ∣ p ^ M - 1 := by
    have h1 := Nat.ModEq.pow_totient hpe
    have ht : e.totient ∣ M := Nat.dvd_factorial (Nat.totient_pos.2 he0) (by have := Nat.totient_le e; omega)
    obtain ⟨t, ht⟩ := ht
    have h2 : p ^ M ≡ 1 [MOD e] := by
      rw [ht, pow_mul]
      simpa using h1.pow t
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hpp.pos)).1 h2.symm
  exact ⟨⟨e, M, π, ζ, he, he0, hpe, hπ, hM, hM0, hN0, hpN, hζ, heN⟩⟩

section field
variable {m₀ : ℕ}

theorem Dat.zeta_pow (D : Dat (p := p) m₀) : D.ζ ^ (p ^ D.M - 1) = 1 := D.hζ.pow_eq_one

theorem Dat.root_eq_pow (D : Dat (p := p) m₀) {c : (PadicAlgCl p)} (hc : c ^ (p ^ D.M - 1) = 1) : ∃ i, D.ζ ^ i = c := by
  have : NeZero (p ^ D.M - 1) := ⟨D.hN0.ne'⟩
  obtain ⟨i, -, hi⟩ := D.hζ.eq_pow_of_pow_eq_one hc
  exact ⟨i, hi⟩

theorem Dat.gal_zeta (D : Dat (p := p) m₀) (g : Gal((PadicAlgCl p)/ℚ_[p])) : ∃ i, D.ζ ^ i = g D.ζ :=
  D.root_eq_pow (by rw [← map_pow, D.zeta_pow, map_one])

theorem Dat.root_e (D : Dat (p := p) m₀) {c : (PadicAlgCl p)} (hc : c ^ D.e = 1) : ∃ i, D.ζ ^ i = c := by
  obtain ⟨t, ht⟩ := D.heN
  exact D.root_eq_pow (by rw [ht, pow_mul, hc, one_pow])

theorem Dat.pi_ne_zero (D : Dat (p := p) m₀) : D.π ≠ 0 := by
  intro h
  have := D.hπ
  rw [h, zero_pow D.he0.ne'] at this
  exact (Nat.cast_ne_zero.2 hp.out.ne_zero) this.symm

theorem Dat.gal_pi (D : Dat (p := p) m₀) (g : Gal((PadicAlgCl p)/ℚ_[p])) : ∃ i, g D.π = D.ζ ^ i * D.π := by
  have h1 : (g D.π / D.π) ^ D.e = 1 := by
    rw [div_pow, ← map_pow, D.hπ, map_natCast, div_self (Nat.cast_ne_zero.2 hp.out.ne_zero)]
  obtain ⟨i, hi⟩ := D.root_e h1
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ D.pi_ne_zero]⟩


def Dat.K1z (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.adjoin ℚ_[p] ((𝒦₁ : Set (PadicAlgCl p)) ∪ {D.ζ})

def Dat.K2 (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] (((𝒦₁ : Set (PadicAlgCl p)) ∪ {D.ζ}) ∪ {D.π})

theorem Dat.sub_K1z (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) {y : (PadicAlgCl p)} (hy : y ∈ 𝒦₁) : y ∈ D.K1z 𝒦₁ :=
  IntermediateField.subset_adjoin _ _ (Or.inl hy)

theorem Dat.zeta_K1z (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : D.ζ ∈ D.K1z 𝒦₁ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)

theorem Dat.K1z_le (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : D.K1z 𝒦₁ ≤ D.K2 𝒦₁ :=
  IntermediateField.adjoin.mono _ _ _ Set.subset_union_left

theorem Dat.le_K1z (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : 𝒦₁ ≤ D.K1z 𝒦₁ := fun _ hy => D.sub_K1z 𝒦₁ hy

theorem Dat.le_K2 (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : 𝒦₁ ≤ D.K2 𝒦₁ := (D.le_K1z 𝒦₁).trans (D.K1z_le 𝒦₁)

theorem Dat.zeta_K2 (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : D.ζ ∈ D.K2 𝒦₁ := D.K1z_le 𝒦₁ (D.zeta_K1z 𝒦₁)

theorem Dat.pi_K2 (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : D.π ∈ D.K2 𝒦₁ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)

theorem Dat.tower_property_of_datum (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) : IsGaloisTower₂ 𝒦₁ (D.K2 𝒦₁) := by
  refine Relation.ReflTransGen.tail (b := D.K1z 𝒦₁) (Relation.ReflTransGen.single ⟨D.le_K1z 𝒦₁, ?_⟩)
    ⟨D.K1z_le 𝒦₁, ?_⟩
  · intro s hs y hy
    refine map_mem_adjoin s _ ?_ hy
    rintro a (ha | ha)
    · rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hs a ha]
      exact D.sub_K1z 𝒦₁ ha
    · rw [Set.mem_singleton_iff.1 ha]
      obtain ⟨i, hi⟩ := D.gal_zeta s
      rw [← hi]
      exact pow_mem (D.zeta_K1z 𝒦₁) i
  · intro s hs y hy
    refine map_mem_adjoin s _ ?_ hy
    rintro a (ha | ha)
    · have ha' : a ∈ D.K1z 𝒦₁ := IntermediateField.subset_adjoin _ _ ha
      rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hs a ha']
      exact D.K1z_le 𝒦₁ ha'
    · rw [Set.mem_singleton_iff.1 ha]
      obtain ⟨i, hi⟩ := D.gal_pi s
      rw [hi]
      exact mul_mem (pow_mem (D.zeta_K2 𝒦₁) i) (D.pi_K2 𝒦₁)

theorem Dat.fd (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] 𝒦₁] : FiniteDimensional ℚ_[p] (D.K2 𝒦₁) := by
  have h1 : D.K2 𝒦₁ = (𝒦₁ ⊔ ℚ_[p]⟮D.ζ⟯) ⊔ ℚ_[p]⟮D.π⟯ := by
    rw [Dat.K2, IntermediateField.adjoin_union, IntermediateField.adjoin_union, IntermediateField.adjoin_self]
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮D.ζ⟯ := IntermediateField.adjoin.finiteDimensional (isIntegral _)
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮D.π⟯ := IntermediateField.adjoin.finiteDimensional (isIntegral _)
  rw [h1]
  infer_instance

theorem Dat.mem_fix_K2 (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) (s : Gal((PadicAlgCl p)/ℚ_[p])) (h1 : ∀ a ∈ 𝒦₁, s a = a) (hz : s D.ζ = D.ζ) (hpi : s D.π = D.π) :
    s ∈ (D.K2 𝒦₁).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  refine fix_adjoin s _ ?_ hy
  rintro a ((ha | ha) | ha)
  · exact h1 a ha
  · rw [Set.mem_singleton_iff.1 ha]; exact hz
  · rw [Set.mem_singleton_iff.1 ha]; exact hpi

theorem Dat.plain (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) (h1 : Plain 𝒦₁) : Plain (D.K2 𝒦₁) := by
  have hfd := h1.fd
  have hle : (D.K2 𝒦₁).fixingSubgroup ≤ 𝒦₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone (D.le_K2 𝒦₁)
  refine ⟨D.fd 𝒦₁, fun s hs => h1.mu s (hle hs), ?_⟩
  obtain ⟨s₁, hs₁, hd, hnd⟩ := h1.ex
  have hz1 : ‖D.ζ‖ = 1 := by
    have := congrArg norm D.zeta_pow
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) D.hN0.ne').1 this
  have hsz : s₁ D.ζ = D.ζ := by
    by_contra hne
    have h2 := hd D.ζ hz1.le
    simp only [pow_zero, pow_one] at h2
    set η := s₁ D.ζ / D.ζ with hη
    have hζ0 : D.ζ ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
    have hη1 : η ≠ 1 := by
      intro h; apply hne
      rw [hη, div_eq_one_iff_eq hζ0] at h; exact h
    have hηN : η ^ (p ^ D.M - 1) = 1 := by
      rw [hη, div_pow, ← map_pow, D.zeta_pow, map_one, one_div_one]
    have h3 := root_far hηN hη1 D.hpN
    have h4 : s₁ D.ζ - D.ζ = D.ζ * (η - 1) := by
      rw [hη, mul_sub, mul_div_cancel₀ _ hζ0, mul_one]
    rw [h4, norm_mul, hz1, one_mul] at h2
    linarith
  have hszp : ∀ i : ℕ, s₁ (D.ζ ^ i) = D.ζ ^ i := fun i => by rw [map_pow, hsz]
  obtain ⟨i, hi⟩ := D.gal_pi s₁
  have hpow : ∀ n : ℕ, (s₁ ^ n) D.π = (D.ζ ^ i) ^ n * D.π := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hszp, hi, pow_succ]
      ring
  have hce : (D.ζ ^ i) ^ D.e = 1 := by
    have h2 : (s₁ D.π) ^ D.e = D.π ^ D.e := by
      rw [← map_pow, D.hπ, map_natCast]
    rw [hi, mul_pow] at h2
    have hπe : D.π ^ D.e ≠ 0 := pow_ne_zero _ D.pi_ne_zero
    calc (D.ζ ^ i) ^ D.e = (D.ζ ^ i) ^ D.e * D.π ^ D.e / D.π ^ D.e := by rw [mul_div_cancel_right₀ _ hπe]
      _ = 1 := by rw [h2, div_self hπe]
  refine ⟨s₁ ^ D.e, ?_, hasDeg0_pow hd D.e, ?_⟩
  · apply D.mem_fix_K2 𝒦₁
    · intro a ha
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (pow_mem hs₁ D.e) a ha
    · have h5 : s₁ ∈ MulAction.stabilizer Gal((PadicAlgCl p)/ℚ_[p]) D.ζ := MulAction.mem_stabilizer_iff.2 hsz
      exact MulAction.mem_stabilizer_iff.1 (pow_mem h5 D.e)
    · rw [hpow, hce, one_mul]
  · rw [map_pow, Units.val_pow_eq_pow_val]
    exact not_dvd_pow_sub_one (h1.mu s₁ hs₁) hnd D.hpe

end field

end ArtinAllFieldsProofs.TameRamificationKillingField
