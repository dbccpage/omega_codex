import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.NoetherianSupremum
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.FoxCalculus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

def FoxCalculusForcing.multiplePlusScalarSubmodule (𝔟 J : Ideal R) (x : Mat n R) : Submodule R (Mat n R) where
  carrier := {z | (∃ l ∈ 𝔟, ∃ s ∈ 𝔟, z = l • x + s • (1 : Mat n R)) ∧ z.trace ∈ J}
  add_mem' := by
    rintro _ _ ⟨⟨l, hl, s, hs, rfl⟩, ht⟩ ⟨⟨l', hl', s', hs', rfl⟩, ht'⟩
    refine ⟨⟨l + l', add_mem hl hl', s + s', add_mem hs hs', by rw [add_smul, add_smul]; abel⟩, ?_⟩
    rw [Matrix.trace_add]; exact add_mem ht ht'
  zero_mem' := ⟨⟨0, zero_mem _, 0, zero_mem _, by simp⟩, by simp⟩
  smul_mem' := by
    rintro c _ ⟨⟨l, hl, s, hs, rfl⟩, ht⟩
    refine ⟨⟨c * l, Ideal.mul_mem_left _ _ hl, c * s, Ideal.mul_mem_left _ _ hs, by rw [smul_add, smul_smul, smul_smul]⟩, ?_⟩
    rw [Matrix.trace_smul, smul_eq_mul]; exact Ideal.mul_mem_left _ _ ht

theorem FoxCalculusForcing.red_add (I : Ideal R) (x y : Mat n R) : red I (x + y) = red I x + red I y := by
  ext i k; simp [red]

theorem FoxCalculusForcing.red_zero (I : Ideal R) : red I (0 : Mat n R) = 0 := by
  ext i k; simp [red]

theorem FoxCalculusForcing.red_smul_one (I : Ideal R) (s : R) : red I (s • (1 : Mat n R)) = Ideal.Quotient.mk I s • (1 : Mat n (R ⧸ I)) := by
  ext i k; by_cases h : i = k <;> simp [red, h]

theorem FoxCalculusForcing.trace_red (I : Ideal R) (x : Mat n R) : (red I x).trace = Ideal.Quotient.mk I x.trace := by
  simp [red, Matrix.trace, map_sum]

theorem FoxCalculusForcing.trace_smul_one (s : R) : (s • (1 : Mat n R)).trace = s * ((n + 1 : ℕ) : R) := by
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

theorem FoxCalculusForcing.red_mem {𝔟 J : Ideal R} {x z : Mat n R} (hz : z ∈ FoxCalculusForcing.multiplePlusScalarSubmodule 𝔟 J x) (N : ℕ) :
    red (lvl J N) z ∈ slB n 𝔟 (lvl J N) ∧ Mult 𝔟 (lvl J N) x (red (lvl J N) z) := by
  obtain ⟨⟨l, hl, s, hs, rfl⟩, ht⟩ := hz
  refine ⟨⟨fun i k => ?_, ?_⟩, ⟨l, hl, Ideal.Quotient.mk _ s, by rw [FoxCalculusForcing.red_add, FoxCalculusForcing.red_smul_one]⟩⟩
  · simp only [red, Matrix.map_apply]
    refine Ideal.mem_map_of_mem _ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ hl) (Ideal.mul_mem_right _ _ hs)
  · rw [FoxCalculusForcing.trace_red, Ideal.Quotient.eq_zero_iff_mem]
    exact (le_sup_left : J ≤ J ⊔ Ring.jacobson R ^ N) ht

theorem FoxCalculusForcing.split {𝔟 J : Ideal R} (hn : IsUnit ((n + 1 : ℕ) : R)) {x : Mat n R} {N : ℕ}
    {m : Mat n (R ⧸ lvl J N)} (hm : m ∈ slB n 𝔟 (lvl J N)) (hM : Mult 𝔟 (lvl J N) x m) :
    ∃ z ∈ FoxCalculusForcing.multiplePlusScalarSubmodule 𝔟 J x, red (lvl J N) z = m := by
  obtain ⟨l, hl, s, rfl⟩ := hM
  have hs : s ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)) := by
    have h0 := hm.1 0 0
    have h1 : (red (lvl J N) (l • x)) 0 0 ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)) := by
      simp only [red, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ hl)
    have := sub_mem h0 h1
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using this
  obtain ⟨s₀, hs₀, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hs
  obtain ⟨u, hu⟩ := hn
  set t := (l • x + s₀ • (1 : Mat n R)).trace with ht
  have htb : t ∈ 𝔟 := by
    rw [ht, Matrix.trace_add, Matrix.trace_smul, FoxCalculusForcing.trace_smul_one, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ hl) (Ideal.mul_mem_right _ _ hs₀)
  have htN : t ∈ lvl J N := by
    have h2 := hm.2
    rw [← FoxCalculusForcing.red_smul_one, ← FoxCalculusForcing.red_add, FoxCalculusForcing.trace_red, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  have hut : (↑u⁻¹ : R) * t ∈ lvl J N := Ideal.mul_mem_left _ _ htN
  refine ⟨l • x + (s₀ - ↑u⁻¹ * t) • (1 : Mat n R), ⟨⟨l, hl, s₀ - ↑u⁻¹ * t, sub_mem hs₀ (Ideal.mul_mem_left _ _ htb), rfl⟩, ?_⟩, ?_⟩
  · have hinv : (↑u⁻¹ : R) * ↑u = 1 := Units.inv_mul u
    have ht' : t = (l • x).trace + s₀ * ↑u := by rw [ht, Matrix.trace_add, FoxCalculusForcing.trace_smul_one, hu]
    have e : (l • x + (s₀ - ↑u⁻¹ * t) • (1 : Mat n R)).trace = 0 := by
      rw [Matrix.trace_add, FoxCalculusForcing.trace_smul_one, ← hu]
      linear_combination -ht' - t * hinv
    rw [e]; exact zero_mem _
  · rw [FoxCalculusForcing.red_add, FoxCalculusForcing.red_smul_one, map_sub, sub_smul, (Ideal.Quotient.eq_zero_iff_mem).2 hut,
      zero_smul, sub_zero]

theorem FoxCalculusForcing.isUnit_size [IsLocalRing R] (hp : ¬ IsUnit (p : R)) (hN : ¬ p ∣ n + 1) : IsUnit ((n + 1 : ℕ) : R) := by
  by_contra h
  have hm : ((n + 1 : ℕ) : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 h
  have hpm : (p : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 hp
  have hcop : Nat.Coprime p (n + 1) := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hN
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have e := congrArg (Int.cast : ℤ → R) huv
  push_cast at e hm
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← e]; exact add_mem (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hm)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem FoxCalculusForcing.forcing_of_unit {D : Setting p} (A : D.Cls) [CA.IsCNL R]
    [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R} (S : A.Level)
    {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (cont : IsCont R ρ)
    (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) (hn : IsUnit ((n + 1 : ℕ) : R)) :
    ∃ W : Set (Place p), W.Finite ∧ W ⊆ A.set \ S.1.set ∧
      ∀ (N a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
        (∀ w ∈ W, ∀ φ : D.K.G, Place.IsFrob D.K.G w φ → Good 𝔟 J N a ρ y φ) →
        ∀ w ∈ A.set \ S.1.set, ∀ φ : D.K.G, Place.IsFrob D.K.G w φ → Good 𝔟 J N a ρ y φ := by
  have : IsNoetherianRing R := CA.IsCNL.isNoetherianRing
  obtain ⟨k, Λ, hΛ, hY⟩ := FoxCalculusForcing.exists_fox_coordinates A hp S hρ cont unr
  let T := {q : Place p × D.K.G // q.1 ∈ A.set \ S.1.set ∧ Place.IsFrob D.K.G q.1 q.2}
  let X : T → Submodule R (Fin k → Mat n R) := fun t => (FoxCalculusForcing.multiplePlusScalarSubmodule 𝔟 J (ρ t.1.2)).map (Λ t.1.2)
  obtain ⟨s, hs⟩ := FoxCalculusForcing.exists_finset_iSup X
  refine ⟨(fun t : T => t.1.1) '' (s : Set T), s.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩; exact t.2.1
  intro N a ρ' hd y hy hW w hw φ hφ m hm
  obtain ⟨Y, hYf⟩ := hY N a ρ' hd y hy
  obtain ⟨z, hz, hzm⟩ := FoxCalculusForcing.split hn m.2 hm
  have hmem : Λ φ z ∈ ⨆ i : s, X i :=
    hs (le_iSup X (⟨(w, φ), hw, hφ⟩ : T) (Submodule.mem_map_of_mem hz))
  have key : ∀ v ∈ ⨆ i : s, X i, ∃ hv : ∀ c, red (lvl J N) (v c) ∈ slB n 𝔟 (lvl J N),
      ∑ c, Y c ⟨red (lvl J N) (v c), hv c⟩ = 0 := by
    intro v hv
    refine Submodule.iSup_induction (fun i : s => X i)
      (motive := fun v => ∃ hv : ∀ c, red (lvl J N) (v c) ∈ slB n 𝔟 (lvl J N),
        ∑ c, Y c ⟨red (lvl J N) (v c), hv c⟩ = 0) hv ?_ ?_ ?_
    · rintro ⟨t, ht⟩ _ ⟨z', hz', rfl⟩
      obtain ⟨hsl, hmult⟩ := FoxCalculusForcing.red_mem hz' N
      refine ⟨hΛ N t.1.2 z' hsl, ?_⟩
      rw [← hYf t.1.2 z' hsl]
      exact hW t.1.1 ⟨t, Finset.mem_coe.2 ht, rfl⟩ t.1.2 t.2.2 ⟨_, hsl⟩ hmult
    · refine ⟨fun c => by rw [Pi.zero_apply, FoxCalculusForcing.red_zero]; exact zero_mem _, ?_⟩
      refine Finset.sum_eq_zero fun c _ => ?_
      have e : (⟨red (lvl J N) ((0 : Fin k → Mat n R) c), by rw [Pi.zero_apply, FoxCalculusForcing.red_zero]; exact zero_mem _⟩ :
          slB n 𝔟 (lvl J N)) = 0 := Subtype.ext (by simp [FoxCalculusForcing.red_zero])
      rw [e, map_zero]
    · rintro v₁ v₂ ⟨h₁, e₁⟩ ⟨h₂, e₂⟩
      have h₃ : ∀ c, red (lvl J N) ((v₁ + v₂) c) ∈ slB n 𝔟 (lvl J N) := fun c => by
        rw [Pi.add_apply, FoxCalculusForcing.red_add]; exact add_mem (h₁ c) (h₂ c)
      refine ⟨h₃, ?_⟩
      have e : ∀ c, (⟨red (lvl J N) ((v₁ + v₂) c), h₃ c⟩ : slB n 𝔟 (lvl J N)) =
          ⟨red (lvl J N) (v₁ c), h₁ c⟩ + ⟨red (lvl J N) (v₂ c), h₂ c⟩ := fun c =>
        Subtype.ext (by simp [FoxCalculusForcing.red_add])
      simp only [e, map_add, Finset.sum_add_distrib, e₁, e₂, add_zero]
  obtain ⟨hv, hsum⟩ := key _ hmem
  have hx : red (lvl J N) z ∈ slB n 𝔟 (lvl J N) := hzm ▸ m.2
  have em : m = ⟨red (lvl J N) z, hx⟩ := Subtype.ext hzm.symm
  rw [em, hYf φ z hx]
  exact hsum

end ArtinAllFieldsProofs.UniformLevel
