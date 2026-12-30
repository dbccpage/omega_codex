import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.Sizes
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Main

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower

open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Two.Dyadic

variable {K₀ K : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g}

namespace Localises

variable {X : Tow Φ K N} {Y : Tow (invertTwo Φ) K N} (L : Localises X Y) {ν κ s s' : ℕ} {w : ℕ → X.S}

theorem inclusion_gt (a t : ℕ) : Subring.inclusion L.le (X.gt a t) = Y.gt a t :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun x _ => by cases x <;> rfl)

theorem fixes_iff (σ : X.G) (f : X.S) :
    (L.equiv σ).1 (Subring.inclusion L.le f) = Subring.inclusion L.le f ↔ σ.1 f = f := by
  rw [L.equiv_apply, (Subring.inclusion_injective _).eq_iff]

theorem flag (c : Y.Flag ν κ s fun k => Subring.inclusion L.le (w k)) (le : s ≤ s')
    (nice : ∀ k < ν, X.Nice s' s' (w k)) : X.Flag ν κ s' w where
  gen k := by simpa only [← L.inclusion_gt, (Subring.inclusion_injective _).eq_iff] using c.gen k
  orb k hk := by
    refine le_trans (Set.ncard_le_ncard_of_injOn _ ?_ (Subring.inclusion_injective L.le).injOn ?_)
      (c.orb k hk)
    · rintro _ ⟨σ, fix, rfl⟩
      exact ⟨L.equiv σ, by simpa only [L.fixes_iff] using fix, (L.equiv_apply _ _).symm⟩
    · exact (Set.finite_range fun σ : Y.G => σ.1 (Subring.inclusion L.le (w k))).subset
        fun _ ⟨σ, _, e⟩ => ⟨σ, e.symm⟩
  faithful σ fix := L.equiv.map_eq_one_iff.1 (c.faithful _ (by simpa only [L.fixes_iff] using fix))
  nice := nice
  card := ((Fintype.card_congr L.equiv.toEquiv).trans_le c.card).trans (Nat.pow_le_pow_right two_pos le)

theorem flagApart {F : Type} [NormedField F] {ψ : Y.S →+* F}
    (c : Y.FlagApart ν s (fun k => Subring.inclusion L.le (w k)) ψ) (le : s ≤ s') :
    X.FlagApart ν s' w (ψ.comp (Subring.inclusion L.le)) := fun τ k hk => by
  have pow : (2 : ℝ) ^ s ≤ 2 ^ s' := pow_le_pow_right₀ one_le_two le
  obtain ⟨above, below⟩ := c (L.equiv τ) k hk
  rw [L.equiv_apply] at above
  refine ⟨above.trans pow, fun σ fix move => (inv_anti₀ (by positivity) pow).trans ?_⟩
  have := below (L.equiv σ) (by simpa only [L.fixes_iff] using fix) ((L.fixes_iff _ _).not.2 move)
  rwa [L.equiv_apply σ, ← map_sub, L.equiv_apply] at this

end Localises

theorem exists_points (h : Standing K l Φ) {F : Type} [Field F] [CharZero F]
    (A : Finset (RegK Φ K →+* F)) : ∃ A' : Finset (RegK (invertTwo Φ) K →+* F),
      ∀ N (X : Tow Φ K N) Y (L : Localises X Y) (φ : X.S →+* F), φ.comp (Subring.inclusion X.le) ∈ A →
        ∃ ψ : Y.S →+* F, ψ.comp (Subring.inclusion L.le) = φ ∧ ψ.comp (Subring.inclusion Y.le) ∈ A' := by
  refine ⟨A.preimage (·.comp (Subring.inclusion h.regularFunctions_le_invertTwo_of_model)) fun φ _ ψ _ e => RingHom.ext fun f =>
    eq_of_mem_saturation two_ne_zero.isUnit φ ψ (fun f m => RingHom.congr_fun e ⟨f, m⟩)
      (h.regularFunctions_invertTwo_le_saturation f.2), fun N X Y L φ m => ?_⟩
  obtain ⟨ψ, rfl⟩ := exists_extension L.le L.le_saturation (h.isUnit_two Y.le) two_ne_zero φ
  exact ⟨ψ, rfl, Finset.mem_preimage.2 m⟩

theorem hasFrames [Fact l.Prime] (d : IsDyadicFamily Φ l) (h : Standing K l Φ)
    (root : MumfordTateTateForms.ee (1 / (16 * l)) ∈ K) : HasFrames Φ K l := by
  intro p p' _ _ A₁ A₂ A₃ _ _
  obtain ⟨B₁, h₁⟩ := exists_points h A₁
  obtain ⟨B₂, h₂⟩ := exists_points h A₂
  obtain ⟨B₃, h₃⟩ := exists_points h A₃
  obtain ⟨κ, C, C1, flag⟩ := exists_flag torsionTowerSize_holds _ _ _ l _ K d.fam h.le h.fin root p p' B₁ B₂ B₃
  obtain ⟨C', jets⟩ := torsionTowerSize_holds _ _ _ l _ K d.fam h.le h.fin root
  obtain ⟨M, M1, nice⟩ := exists_size_bound_with_derivatives h
  refine ⟨(2 * (3 * κ + 1) + 1) * (M * C) + M * C', fun ν hν => ?_⟩
  obtain ⟨X, Y, hY, ⟨L⟩⟩ := exists_cover d h ν
  obtain ⟨w', c, t₁, t₂, t₃⟩ := flag ν hν Y hY
  obtain ⟨w, rfl⟩ : ∃ w : ℕ → X.S, w' = fun k => Subring.inclusion L.le (w k) := by
    choose a t e using c.gen
    exact ⟨_, funext fun k => (e k).trans (L.inclusion_gt _ _).symm⟩
  have le : C * ν ≤ M * C * ν := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ M1)
  obtain ⟨b, card, tame⟩ := (L.flag c le fun k hk => by
    simpa only [mul_assoc] using nice _ X Y L _ _ _ (c.nice k hk)).frame h.base (Nat.mul_pos M1 C1)
      (Nat.pos_of_ne_zero hν) (Nat.le_add_right _ (M * C'))
  refine ⟨X, b, card, fun m i α => ?_, fun φ m => ?_, fun φ m => ?_, fun φ m => ?_⟩
  · refine (nice _ X Y L _ _ ⟨_, X.fibreDerivative_mem m i α⟩ (jets ν hν Y m i α)).mono h.base ?_ ?_ <;>
      simp only [← mul_assoc] <;> gcongr <;> omega
  · obtain ⟨ψ, rfl, mem⟩ := h₁ _ X Y L φ m
    exact tame _ _ (L.flagApart (t₁ ψ mem) le)
  · obtain ⟨ψ, rfl, mem⟩ := h₂ _ X Y L φ m
    exact tame _ _ (L.flagApart (t₂ ψ mem) le)
  · obtain ⟨ψ, rfl, mem⟩ := h₃ _ X Y L φ m
    exact tame _ _ (L.flagApart (t₃ ψ mem) le)

theorem wide (d : IsDyadicFamily Φ l) : Φ.Fam (𝔉 := .wide) l :=
  ⟨isBaseFamily_of_isModel d.toIsModel, fun _ le fin ν => ⟨(exists_cover d ⟨d.toIsModel, le, fin⟩ ν).choose⟩,
    fun prime _ le fin => have := Fact.mk prime; hasFrames d ⟨d.toIsModel, le, fin⟩,
    _, (invertTwo Φ).d, d.fam, fun _ le fin _ m =>
      let ⟨k, m⟩ := Standing.regularFunctions_invertTwo_le_saturation ⟨d.toIsModel, le, fin⟩ m
      ⟨2 ^ k, by positivity, by rwa [Nat.cast_pow]⟩⟩

theorem oddSeeded [Fact l.Prime] {k : ℕ} {z : Fin n → ℂ} {e : TensorCoordinates₂ g k ℤ}
    (h : (invertTwo Φ).Seeded l K z e) : Φ.PeriodBoundDef1 l K z e := by
  obtain ⟨cls, p, _, j, y₀, s, y, c, γ, mem, fld, good, rest⟩ := h
  exact ⟨cls, p, inferInstance, j, y₀, s, y, c, γ, good.ne_two (dvd_mul_right 2 _), mem, fld,
    ⟨fun k => good.1 (k.mul_left 2), good.2.1, aeval_discriminant_invertTwo (Φ := Φ) _ ▸ good.2.2.1, good.2.2.2⟩, rest⟩

end MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower
