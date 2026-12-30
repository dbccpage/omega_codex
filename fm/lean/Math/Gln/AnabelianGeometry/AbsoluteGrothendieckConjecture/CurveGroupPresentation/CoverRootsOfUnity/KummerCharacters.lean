import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.KummerCharacters

namespace AbsoluteGrothendieck.CurveGroupType.CoverRootsOfUnity
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.PuncturedLineGroup AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {m : ℕ} {y : Fin m → K}
  {F : Type} [Group F] [TopologicalSpace F] {π : Geo K Ω →* F}

theorem exists_root_X_sub_const (a : K) (l : ℕ+) :
    ∃ r : Ω, r ≠ 0 ∧ r ^ (l : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω a := by
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω a) l.pos
  refine ⟨r, ?_, hr⟩
  rintro rfl
  rw [zero_pow l.pos.ne'] at hr
  exact X_sub_ne_zero_of_isAlgebraic (isAlgebraic_algebraMap a) hr.symm

theorem kummerCharacter_eq_pow_of_isConj (hπ : PuncturedLineGroup.Grp K y π) (c : Fin m) {l : ℕ} (hl : 0 < l) {r : Ω} (hr0 : r ≠ 0)
    (hr : r ^ l = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) {δ ν : Geo K Ω} {e : ℕ}
    (h : IsConj (π δ) (π ν ^ e)) {u v : Ω} (hu : ν.1 r = u * r) (hw : δ.1 r = v * r) : v = u ^ e := by
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  have hal : IsAlgebraic K (algebraMap K Ω (y c)) := isAlgebraic_algebraMap _
  obtain ⟨χ, hχ⟩ := exists_kummer_character_of_root (K := K) hl hr0 fun γ => by rw [hr, map_sub, AlgEquiv.commutes, cl_K]
  have hv : ∀ (γ : Geo K Ω) (u : Ω), (γ : Ω ≃ₐ[RatFunc K] Ω) r = u * r → (χ γ : Ω) = u := fun γ u e =>
    mul_right_cancel₀ hr0 ((hχ γ).symm.trans e)
  have h1 : ∀ γ : Geo K Ω, (γ : Ω ≃ₐ[RatFunc K] Ω) r = r → χ γ = 1 := fun γ e =>
    Units.ext (hv γ 1 (e.trans (one_mul r).symm))
  have hA : Adm K y χ.ker := by
    refine ⟨inferInstance, ?_, ?_⟩
    · have e : (χ.ker : Set (Geo K Ω)) = Subtype.val ⁻¹' {γ : Ω ≃ₐ[RatFunc K] Ω | γ r = r} :=
        Set.ext fun γ => ⟨fun e => (hχ γ).trans (by rw [show χ γ = 1 from e, Units.val_one, one_mul]), h1 γ⟩
      rw [e]
      exact ((ge_ev_lc r).isOpen_fiber r).preimage continuous_subtype_val
    · rintro γ ⟨O, a, hO, ha, hI⟩
      exact h1 γ (ac_fixF hO hal (ha c) hI hl hr)
  obtain ⟨f, hf⟩ := isConj_iff.1 h
  obtain ⟨g, rfl⟩ := hπ.2.1 f
  have e1 : π (g * δ * g⁻¹ * (ν ^ e)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hf, map_pow, mul_inv_cancel]
  obtain ⟨h2, h3⟩ := (hπ.2.2 _).1 e1
  have e2 : χ (g * δ * g⁻¹ * (ν ^ e)⁻¹) = 1 := h3 _ hA
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, map_pow, mul_inv_eq_one] at e2
  rw [← hv δ v hw, e2, Units.val_pow_eq_pow_val, hv ν u hu]

theorem rootsOfUnitySystem_eq_of_isConj_pow (hy : Function.Injective y) (hπ : PuncturedLineGroup.Grp K y π) {ζ η : ℕ+ → Ω} {ν : Fin (m + 1) → Geo K Ω}
    (hζ : PuncturedLineGroup.Sys ζ) (hν : AreCanonicalGenerators K y ζ ν) (hη : ∀ l : ℕ+, IsPrimitiveRoot (η l) (l : ℕ)) {c c' : Fin m} (hc : c ≠ c')
    {δ : Geo K Ω} (hδ : Can K η (algebraMap K Ω (y c)) δ.1) {i : Fin (m + 1)} {e : ℕ} (he : 0 < e)
    (h : IsConj (π δ) (π (ν i) ^ e)) (l : ℕ+) : η l = ζ l := by
  obtain ⟨O, hO, hI, hr⟩ := hδ
  have ne : ∀ {a b : Fin m}, a ≠ b → algebraMap K Ω (y a) ≠ algebraMap K Ω (y b) := fun hab e =>
    hab (hy ((algebraMap K Ω).injective e))
  induction i using Fin.lastCases with
  | last =>
    exfalso
    obtain ⟨A, a1, a2, a3, a4⟩ := hν.2
    let n : ℕ+ := ⟨e + 1, e.succ_pos⟩
    obtain ⟨r, r0, r1⟩ := exists_root_X_sub_const (Ω := Ω) (y c') n
    have e1 := ac_inf ⟨a1, a2⟩ n.pos ((hζ.1 n).ne_zero n.pos.ne') a3 (a4 n) (isAlgebraic_algebraMap _) r1
    have e2 := ac_fixF hO (isAlgebraic_algebraMap _) (ne hc) hI n.pos r1
    have e3 := kummerCharacter_eq_pow_of_isConj hπ c' n.pos r0 r1 h e1 (e2.trans (one_mul r).symm)
    rw [inv_pow, eq_comm, inv_eq_one] at e3
    exact (hζ.1 n).pow_ne_one_of_pos_of_lt he.ne' e.lt_succ_self e3
  | cast i =>
    obtain ⟨A, a1, a2, a3⟩ := hν.1 i
    by_cases hi : i = c
    · subst hi
      have key : ∀ n : ℕ+, η n = ζ n ^ e := fun n => by
        obtain ⟨r, r0, r1⟩ := exists_root_X_sub_const (Ω := Ω) (y i) n
        exact kummerCharacter_eq_pow_of_isConj hπ i n.pos r0 r1 h (a3 n r r1) (hr n r r1)
      have e1 : η ⟨e, he⟩ = 1 := (key _).trans (hζ.1 ⟨e, he⟩).pow_eq_one
      have e2 : e ∣ 1 := (hη ⟨e, he⟩).dvd_of_pow_eq_one 1 (by rw [e1, one_pow])
      rw [key, Nat.dvd_one.1 e2, pow_one]
    · exfalso
      obtain ⟨r, r0, r1⟩ := exists_root_X_sub_const (Ω := Ω) (y c) 2
      have e2 := ac_fixF a1 (isAlgebraic_algebraMap _) (ne hi) a2 (2 : ℕ+).pos r1
      have e3 := kummerCharacter_eq_pow_of_isConj hπ c (2 : ℕ+).pos r0 r1 h (e2.trans (one_mul r).symm) (hr 2 r r1)
      exact (hη 2).ne_one (by decide) (e3.trans (one_pow e))

end
end AbsoluteGrothendieck.CurveGroupType.CoverRootsOfUnity
