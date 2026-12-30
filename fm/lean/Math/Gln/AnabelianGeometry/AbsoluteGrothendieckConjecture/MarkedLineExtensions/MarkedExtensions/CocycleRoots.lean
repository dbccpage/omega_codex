import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.NormaliserCocycle

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)

def IsCuspCocycleRoot (j i l : Fin (m + 2)) (M : ℕ+) (r : Kb k) : Prop :=
  ∀ la : E → ZMod M, IsCharacterModOn pr.ker M la → (∀ c : Fin (m + 2), la (x c.castSucc) = if c = j then 1 else 0) →
    ∀ e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i.castSucc) : Set E), ∀ e' ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x l.castSucc) : Set E),
      pr e = pr e' → pr e r = ε M ^ (la (e * e'⁻¹)).val * r

variable {pr ε x} {j i l : Fin (m + 2)}

theorem exists_character_dual_cusp (hm : Mark pr x) (j : Fin (m + 2)) (M : ℕ+) : ∃ la : E → ZMod M, IsCharacterModOn pr.ker M la ∧
    ∀ c : Fin (m + 2), la (x c.castSucc) = if c = j then 1 else 0 := by
  obtain ⟨la, hl, hv⟩ := ((hm.ab M).1 (Fin.snoc (α := fun _ => ZMod M)
    (fun c : Fin (m + 2) => if c = j then 1 else 0) (-1))).2 (by rw [Fin.sum_univ_castSucc]; simp)
  exact ⟨la, hl, fun c => by rw [hv]; simp⟩

theorem character_ext_of_eq_on_cusps (hm : Mark pr x) {M : ℕ+} {la la' : E → ZMod M} (hl : IsCharacterModOn pr.ker M la) (hl' : IsCharacterModOn pr.ker M la')
    (h : ∀ c : Fin (m + 2), la (x c.castSucc) = la' (x c.castSucc)) : ∀ u ∈ pr.ker, la u = la' u :=
  ab_eq hm.ab hl hl' (Fin.last _) fun c hc => by
    obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.2 hc
    exact h c'

theorem exists_cocycle_root [CharZero k] [CompactSpace E] (hε : Eps ε) (hm : Mark pr x) (hi : i ≠ j) (hl : l ≠ j)
    (M : ℕ+) : ∃ r : Kb k, r ≠ 0 ∧ IsCuspCocycleRoot pr ε x j i l M r := by
  obtain ⟨la, h1, h2⟩ := exists_character_dual_cusp hm j M
  obtain ⟨r, hr, h⟩ := exists_normaliser_cocycle_root hm h1 (i := i.castSucc) (l := l.castSucc) (by rw [h2, if_neg hi])
    (by rw [h2, if_neg hl]) (hε.1 M)
  refine ⟨r, hr, fun la' h1' h2' e he e' he' hp => ?_⟩
  rw [character_ext_of_eq_on_cusps hm h1' h1 (fun c => by rw [h2, h2']) _ (ker_of_eq hp)]
  exact h e he e' he' hp

theorem exists_cocycle_root_eq_mul [CharZero k] (hm : Mark pr x) {M : ℕ+} {r r' : Kb k} (hε : Eps ε) (h0 : r ≠ 0) (h0' : r' ≠ 0)
    (hr : IsCuspCocycleRoot pr ε x j i l M r) (hr' : IsCuspCocycleRoot pr ε x j i l M r') :
    ∃ z : kˣ, r' = algebraMap k (Kb k) z * r := by
  obtain ⟨la, h1, h2⟩ := exists_character_dual_cusp hm j M
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (r' / r)).2 fun σ => by
    obtain ⟨e, he, rfl⟩ := hm.onto σ i.castSucc
    obtain ⟨e', he', hp⟩ := hm.onto (pr e) l.castSucc
    rw [map_div₀, hr la h1 h2 e he e' he' hp.symm, hr' la h1 h2 e he e' he' hp.symm,
      mul_div_mul_left _ _ (pow_ne_zero _ ((hε.1 M).ne_zero M.ne_zero))]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact div_ne_zero h0' h0 hz.symm
  exact ⟨Units.mk0 z hz0, by rw [Units.val_mk0, hz, div_mul_cancel₀ _ h0]⟩

theorem isCuspCocycleRoot_pow (hε : Eps ε) (hm : Mark pr x) {M N : ℕ+} {r : Kb k} (hr : IsCuspCocycleRoot pr ε x j i l (M * N) r) :
    IsCuspCocycleRoot pr ε x j i l M (r ^ (N : ℕ)) := by
  intro la h1 h2 e he e' he' hp
  obtain ⟨lb, h3, h4⟩ := exists_character_dual_cusp hm j (M * N)
  let φ : ZMod (M * N : ℕ+) →+* ZMod M := ZMod.castHom (Dvd.intro (N : ℕ) rfl) (ZMod M)
  have h5 : IsCharacterModOn pr.ker M (fun u => φ (lb u)) :=
    ⟨h3.1.comp φ, fun u hu v hv => by simp only [h3.2 u hu v hv, map_add]⟩
  have h6 := character_ext_of_eq_on_cusps hm h1 h5 (fun c => by rw [h2, h4]; split_ifs <;> simp only [map_one, map_zero]) _
    (ker_of_eq hp)
  have h7 : la (e * e'⁻¹) = ((lb (e * e'⁻¹)).val : ZMod M) := by
    rw [h6]
    conv_lhs => rw [← ZMod.natCast_zmod_val (lb (e * e'⁻¹)), map_natCast]
  rw [map_pow, hr lb h3 h4 e he e' he' hp, mul_pow, ← pow_mul, mul_comm _ (N : ℕ), pow_mul, hε.2, h7,
    ZMod.val_natCast]
  conv_rhs => rw [(hε.1 M).eq_orderOf, pow_mod_orderOf]

theorem exists_cocycle_root_pow_eq_algebraMap [CharZero k] (hε : Eps ε) (hm : Mark pr x) {M : ℕ+} {r : Kb k} (h0 : r ≠ 0)
    (hr : IsCuspCocycleRoot pr ε x j i l M r) : ∃ z : kˣ, r ^ (M : ℕ) = algebraMap k (Kb k) z := by
  have h1 : IsCuspCocycleRoot pr ε x j i l 1 (r ^ (M : ℕ)) := isCuspCocycleRoot_pow hε hm (by rw [one_mul]; exact hr)
  have h2 : IsCuspCocycleRoot pr ε x j i l 1 1 := fun la _ _ e _ e' _ _ => by
    have : ε 1 = 1 := by simpa using (hε.1 1).pow_eq_one
    rw [this, one_pow, one_mul, map_one]
  obtain ⟨z, hz⟩ := exists_cocycle_root_eq_mul hm hε one_ne_zero (pow_ne_zero _ h0) h2 h1
  exact ⟨z, by rw [hz, mul_one]⟩

theorem isCuspCocycleRoot_one (hm : Mark pr x) (hi : i ≠ j) (M : ℕ+) : IsCuspCocycleRoot pr ε x j i i M 1 := by
  intro la h1 h2 e he e' he' hp
  rw [nz_zero hm h1 (by rw [h2, if_neg hi]) he he' hp, ZMod.val_zero, pow_zero, one_mul, map_one]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
