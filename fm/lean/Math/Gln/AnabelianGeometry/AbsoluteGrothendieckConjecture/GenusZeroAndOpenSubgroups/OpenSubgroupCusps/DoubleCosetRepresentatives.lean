import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.TransferDoubleCosets
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
open MulAction Subgroup AbsoluteGrothendieck.GenusZeroAndOpenSubgroups

theorem exists_cuspData_last_eq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}
    (x : Fin n → F) (V : Subgroup F) [Finite (F ⧸ V)] (c1 : Fin n) :
    ∃ m cu τ μ, ∃ y : Fin (m + 1) → V, CuspData x V cu τ μ y ∧ cu (Fin.last m) = c1 := by
  classical
  let S := Σ c : Fin n, Quotient (orbitRel (zpowers (x c)) (F ⧸ V))
  have : Finite S := inferInstance
  let _ : Fintype S := Fintype.ofFinite S
  let s0 : S := ⟨c1, Quotient.mk _ ((1 : F) : F ⧸ V)⟩
  have hcard : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨s0⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card S = m + 1 := ⟨Fintype.card S - 1, by omega⟩
  let e0 : S ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let e1 : S ≃ Fin (m + 1) := e0.trans (Equiv.swap (e0 s0) (Fin.last m))
  have he1 : e1 s0 = Fin.last m := by simp [e1]
  have he1' : e1.symm (Fin.last m) = s0 := e1.symm_apply_eq.2 he1.symm
  let Rp : S → F := fun s => if s = s0 then 1 else s.2.out.out
  have hRp : ∀ s : S, Quotient.mk (orbitRel (zpowers (x s.1)) (F ⧸ V)) ((Rp s : F) : F ⧸ V) = s.2 := by
    intro s
    by_cases hs : s = s0
    · subst hs; simp only [Rp, if_true]; rfl
    · simp only [Rp, if_neg hs]
      rw [QuotientGroup.out_eq']; exact Quotient.out_eq _
  let τS : S → F := fun s => (Rp s)⁻¹
  let μS : S → ℕ := fun s => Function.minimalPeriod (x s.1 • ·) ((Rp s : F) : F ⧸ V)
  have hμ : ∀ s (a : ℕ), τS s * x s.1 ^ a * (τS s)⁻¹ ∈ V ↔ μS s ∣ a := by
    intro s a
    rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd]
    change _ ↔ ((x s.1 ^ a * Rp s : F) : F ⧸ V) = _
    rw [QuotientGroup.eq]
    have e1 : (x s.1 ^ a * Rp s)⁻¹ * Rp s = (τS s * x s.1 ^ a * (τS s)⁻¹)⁻¹ := by
      simp only [τS]; group
    rw [e1, V.inv_mem_iff]
  have hpos : ∀ s, 0 < μS s := fun s =>
    Function.minimalPeriod_pos_of_mem_periodicPts
      ((MulAction.injective (x s.1)).mem_periodicPts _)
  have aux : ∀ (s : S) (t : F), (∃ v ∈ V, ∃ a : ℕ, t = v * τS s * x s.1 ^ a) ↔
      Quotient.mk (orbitRel (zpowers (x s.1)) (F ⧸ V)) ((t⁻¹ : F) : F ⧸ V) = s.2 := by
    intro s t
    have := orbit_zpowers_mk_eq_iff_double_coset V (x s.1) (fun _ : Unit => τS s) (fun _ => μS s) (fun _ => hpos s)
      (fun _ => hμ s) () t
    rw [this, ← hRp s]
    simp only [τS, inv_inv]
  have hun : ∀ c (t : F), ∃! s : S, s.1 = c ∧ ∃ v ∈ V, ∃ a : ℕ, t = v * τS s * x c ^ a := by
    intro c t
    refine ⟨⟨c, Quotient.mk _ ((t⁻¹ : F) : F ⧸ V)⟩, ⟨rfl, (aux ⟨c, _⟩ t).2 rfl⟩, ?_⟩
    rintro ⟨c', q⟩ ⟨hc, h⟩
    obtain rfl : c' = c := hc
    have hq : Quotient.mk _ ((t⁻¹ : F) : F ⧸ V) = q := (aux ⟨c', q⟩ t).1 h
    rw [hq]
  refine ⟨m, fun e => (e1.symm e).1, fun e => τS (e1.symm e), fun e => μS (e1.symm e),
    fun e => ⟨_, (hμ (e1.symm e) _).2 dvd_rfl⟩, ⟨fun e => ⟨rfl, hpos _, hμ _⟩, ?_, ?_⟩, ?_⟩
  · simp only [he1', τS, Rp, if_true, inv_one]
  · intro c t
    exact (e1.symm.bijective.existsUnique_iff (p := fun s : S =>
      s.1 = c ∧ ∃ v ∈ V, ∃ a : ℕ, t = v * τS s * x c ^ a)).1 (hun c t)
  · simp only [he1']; rfl

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
