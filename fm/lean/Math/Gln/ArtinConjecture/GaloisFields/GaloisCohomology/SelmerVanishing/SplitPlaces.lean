import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel ArtinGalois.Data
namespace ArtinGaloisProofs.AdjointSelmerVanishing

theorem gal_mem_of {K : Fld} {g : G} {x : Qb} (h : g ∈ Gal K) (hx : x ∈ K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff K g).1 h x hx

theorem mem_gal_adjoin {g : G} {δ : Qb} (h : g δ = δ) : g ∈ Gal (IntermediateField.adjoin ℚ {δ}) := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hle : IntermediateField.adjoin ℚ {δ} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    rintro ⟨f, hf⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    show (g ^ k) δ = δ
    clear hf
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, h, ih]
    | pred k ih =>
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      have : g⁻¹ δ = δ := (AlgEquiv.symm_apply_eq g).2 h.symm
      rw [this, ih]
  exact (hle hx) ⟨g, Subgroup.mem_zpowers g⟩

theorem mem_gal_kF_of_apply_eq {g : G} {δ : Qb} {F : Fld} (hF : g ∈ Gal F) (h : g δ = δ) : g ∈ Gal (kF δ F) := by
  unfold kF; rw [Gal, IntermediateField.fixingSubgroup_sup]
  exact ⟨hF, mem_gal_adjoin h⟩

theorem loc_le_gal_kF {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} (d3 : I3 p d1 d2) {δ : Qb} (hδ : δ = ArtinGalois.Data.sq (-(d2.q1 : ℚ)))
    (F : Fld) {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) : loc F P ≤ Gal (kF δ F) := by
  intro g hg
  refine mem_gal_kF_of_apply_eq (Subgroup.mem_inf.1 hg).2 ?_
  have := d3.split P hP hpP g (Subgroup.mem_inf.1 hg).1 1 δ ?_
  · simpa using this
  · rw [hδ]
    refine (le_sup_left : d2.E ≤ d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) ?_
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

theorem frobenius_fixes_delta_moves_sqrt {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
    {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} (d11 : ReflectionTowerDatum d10) {δ s : Qb}
    (hδ : δ = ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (hs : s = ArtinGalois.Data.sq (d2.l1 : ℚ)) (Q : ℕ → FrobeniusTameData d11.gs)
    (hQP : ∀ m g, (Q m).P g = d11.q g m) (auxDataAdmissible : ∀ m, (Q m).Ok p m d9.F) (n : ℕ) (j : d11.gs) :
    (Q n).φ j δ = δ ∧ (Q n).φ j s ≠ s := by
  have hfr := (d11.frob j j.2 n).2.2 ((Q n).φ j)⁻¹ (by rw [← hQP]; exact (auxDataAdmissible n).frob j)
  have key : ∀ x ∈ d11.Fn n, (Q n).φ j x = (j : G) x := fun x hx => by simpa using hfr x hx
  have hEK : d2.E ≤ d9.K := by
    unfold ArtinGalois.Data.I9.K ArtinGalois.Data.Kf ArtinGalois.Data.I2.k
    exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left le_sup_left)))
  have hδK : δ ∈ d9.K := hEK (hδ ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hKF : d9.K ≤ d11.Fn n := (le_sup_of_le_left le_sup_left).trans (d11.big n)
  have hsF : s ∈ d11.Fn n := d11.big n ((le_sup_of_le_left le_sup_right :
    sqrtF (d2.l1 : ℚ) ≤ d9.K ⊔ sqrtF (d2.l1 : ℚ) ⊔ DworkFamily.St.cyc (p ^ n))
      (hs ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))
  have hr := (d11.refl j j.2).1
  refine ⟨?_, ?_⟩
  · rw [key δ (hKF hδK)]
    exact gal_mem_of hr.2.1 ((le_sup_left : d9.K ≤ d9.K ⊔ d10.Ω) hδK)
  · rw [key s hsF]
    intro e
    have h2 := hr.2.2
    simp only [I2.ω, quad, ← hs, e, if_true] at h2
    exact absurd h2 (by decide)

theorem unr_of_fst {p : ℕ} [Fact p.Prime] {E : Cf p} {δ : Qb} {F : Fld} {S : Ideal Zb → Prop}
    {ρ : Rep p (DualNumber E)} {r₀ : Rep p (OE E)} (hu : UnrOff δ F S ρ)
    (hf : ∀ g ∈ Gal F, (ρ g).val.map TrivSqZeroExt.fst = (r₀ g).val.map fun o => (⟨o, o.2.1⟩ : E)) :
    UnrOff δ F S r₀ := by
  intro P hP hS g hg
  obtain ⟨h1, h2⟩ := hu P hP hS g hg
  refine ⟨Units.ext ?_, h2⟩
  have := hf g (Subgroup.mem_inf.1 hg).2
  rw [h1] at this
  ext i j
  have e := congrArg (fun M : Matrix (Fin p) (Fin p) E => M i j) this
  have e' := congrArg (fun x : E => (x : Ql p)) e
  by_cases hij : i = j
  · subst hij
    simp at e' ⊢
    exact_mod_cast e'.symm
  · simp [hij] at e' ⊢
    exact_mod_cast e'.symm

theorem totReal_of {F : Fld} (h : TR F) : ArtinGalois.Data.TotReal F := by
  intro c ⟨φ, hφ⟩ x hx
  have hreal : NumberField.ComplexEmbedding.IsReal (φ.comp (algebraMap F Qb)) :=
    NumberField.InfinitePlace.isReal_mk_iff.1 (h.2.isReal _)
  have e : star (φ x) = φ x := by
    have := RingHom.congr_fun hreal ⟨x, hx⟩
    simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using this
  exact φ.injective ((hφ x).trans e)

end ArtinGaloisProofs.AdjointSelmerVanishing
