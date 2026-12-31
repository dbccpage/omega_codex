import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Detection
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Main
noncomputable section
namespace ArtinSoluble.R.Moduli
open Setting Matrix Lines
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y : D.Pt X} {x : D.W} {𝓕 : Filter D.Probe}
  {A κ R : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] [CommRing R] {S : Set (Place p)} {Q Q₀ : Finset D.Probe}
  {P : D.Probe → Prop} {L : D.Layer}

theorem φ_mem (h : L.Splits Q) : ∀ q ∈ Q, q.φ ∈ L.U := fun q hq => (q.split_iff L).1 (h.split q hq)

theorem res_marked (ρ : MatRep D.GK (ZMod p) R) {q : D.Probe} (hq : q.φ ∈ L.U) (g : L.Gal) :
    ρ.res (L := L.U.toSubgroup) L.le_K (inK _ (L.marked q g).φ) = ρ (L.lift g * q.φK * (L.lift g)⁻¹) :=
  congrArg (ρ.res (L := L.U.toSubgroup) L.le_K) (inK_of_mem (L.conj_mem _ (D.setting_le_conjugationFixedField (L.lift g).2) _ hq))

def RowFixed (ρ : MatRep D.GK (ZMod p) R) : Prop := ∀ (q : D.Probe) j, ρ q.φK 0 j = if 0 = j then 1 else 0

theorem RowFixed.map {ρ : MatRep D.GK (ZMod p) R} (h : RowFixed ρ) {R' : Type} [CommRing R'] (f : R →+* R') :
    RowFixed (ρ.map f) := fun q j => by simp [h q j]

theorem RowFixed.mulVec {ρ : MatRep D.GK (ZMod p) R} (h : RowFixed ρ) (Q : Finset D.Probe) :
    ∀ q ∈ Q, ∀ v, (ρ q.φK *ᵥ v) 0 = v 0 := fun q _ v => by simp [Matrix.mulVec, dotProduct, h q]

theorem RowFixed.vecMul {ρ : MatRep D.GK (ZMod p) R} (h : RowFixed ρ) (q : D.Probe) (g : D.GK) :
    ρ g⁻¹ 0 ᵥ* ρ (g * q.φK * g⁻¹) = ρ g⁻¹ 0 := by
  rw [← mul_apply_eq_vecMul, ← map_mul, mul_assoc, inv_mul_cancel_left, map_mul]
  ext j; simp [Matrix.mul_apply, h q]

theorem eventually_insert (h𝓕 : D.Generic X x 𝓕) (h : L.Splits Q) : ∀ᶠ q in 𝓕, L.Splits (insert q Q) := by
  filter_upwards [h𝓕.split L, h𝓕.notMem ((D.isPrimeSet_primesUnderProbes Q).mono D.setting_le_conjugationFixedField)] with q h1 h2
  refine ⟨fun a ha b hb e => ?_, Finset.forall_mem_insert _ _ _ |>.2 ⟨h1, h.split⟩⟩
  rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
  · exact ha.trans hb.symm
  · exact (h2 ⟨b, hb, by rw [Place.prime_eq_of_mem e, ha]; exact Place.mem_prime_self _ _⟩).elim
  · exact (h2 ⟨a, ha, hb ▸ e⟩).elim
  · exact h.distinct a ha b hb e

theorem finite_cocycles {K : LimitField p} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatRep K.toSubgroup ι κ}
    (hρ : ρ.IsRep A S) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) : FiniteDimensional κ (ρ.cocycles A S) := by
  obtain ⟨m, n, M, u, -, h, -⟩ := hρ.exists_presents_Z1 hK hS
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (LinearMap.pi fun t => matVecLin κ (u t))) fun k hk => ?_
  obtain ⟨v, -, e⟩ := (h κ).surjOn hk
  exact ⟨v, e⟩

theorem exists_detects (h𝓕 : D.Generic X x 𝓕) (hy : D.MemOpenSet y) {ρ : MatRep D.GK (ZMod p) κ} (hn : D.Near y ρ)
    (hρ : ρ.IsRep A S) (hr : RowFixed ρ) (hS : IsLevel D.Kω S) (hP : ∀ᶠ q in 𝓕, P q) (h₀ : (⊤ : D.Layer).Splits Q₀)
    (hP₀ : ∀ q ∈ Q₀, P q) : ∃ Q, Q₀ ⊆ Q ∧ (⊤ : D.Layer).Splits Q ∧ (∀ q ∈ Q, P q) ∧ (⊤ : D.Layer).Detects A ρ S Q := by
  let C := (ρ.res (L := (⊤ : D.Layer).U.toSubgroup) (⊤ : D.Layer).le_K).cocycles A S
  have : FiniteDimensional κ C := finite_cocycles (K := (⊤ : D.Layer).U) (hρ.res _) (D.K_complex.mono D.Kω_le_K) hS
  obtain ⟨Q, ⟨h1, h2, h3⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun Q => Q₀ ⊆ Q ∧ (⊤ : D.Layer).Splits Q ∧ ∀ q ∈ Q, P q)
    (fun Q => ((⊤ : D.Layer).cochainsVanishingAbove ρ Q).comap C.subtype) ⟨Q₀, subset_rfl, h₀, hP₀⟩
  refine ⟨Q, h1, h2, h3, (Layer.detects_iff (hr.mulVec Q) (φ_mem h2)).2 fun h hh => ?_⟩
  by_contra hne
  obtain ⟨q, hq, hs, hf⟩ := h𝓕.exists (hP.and ((eventually_insert h𝓕 h2).and
    (h𝓕.detect (A := A) hy hn (M := (⊤ : D.Layer).U.toSubgroup) (⊤ : D.Layer).le_K le_rfl hS.toIsPrimeSet hh.1 hne)))
  have hu : h ∈ (⊤ : D.Layer).cochainsVanishingAbove ρ (insert q Q) :=
    @hmin (insert q Q) ⟨h1.trans (Finset.subset_insert _ _), hs, (Finset.forall_mem_insert _ _ _).2 ⟨hq, h3⟩⟩
      (fun k hk a ha => hk a (Finset.mem_insert_of_mem ha)) ⟨h, hh.1⟩ hh.2
  have hφ := φ_mem hs q (Finset.mem_insert_self _ _)
  have := hu q (Finset.mem_insert_self _ _) 1 ⟨q.φ, hφ⟩ (by simp)
  rw [inv_one, map_one, one_mulVec] at this
  exact hf hφ this

theorem detects_spread {ρ : MatRep D.GK (ZMod p) A} (hρ : ρ.IsRep A (pPlaces p)) (hr : RowFixed ρ) (hs : L.Splits Q)
    (hy : D.MemOpenSet y) (hn : D.Near y (ρ.base κ)) (h : L.Detects A (ρ.base κ) (pPlaces p) Q) :
    ∃ r : A, algebraMap A κ r ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] [Algebra A R'], IsUnit (algebraMap A R' r) →
      L.Detects A (ρ.base R') (pPlaces p) Q := by
  obtain ⟨r, h1, h2⟩ := MatRep.Detects.spread (A := A) (k := κ) (K := L.U) (ρ := ρ.res (L := L.U.toSubgroup) L.le_K)
    (Q := fun w : L.Places Q => L.marked w.1 w.2) (ℓ := fun w => ρ (L.lift w.2)⁻¹ 0) D.p_ne_two (L.le_K.trans D.K_le_E)
    (isLevel_pPlaces _) (hρ.res _) (fun w => by rw [res_marked ρ (φ_mem hs _ w.1.2), hr.vecMul])
    (fun v hv => hn.eq_zero_of_fixed hy L.U fun g hg => hv ⟨g, hg⟩) h
  exact ⟨r, h1, fun R' _ _ hu => h2 R' hu⟩

variable (D X)

theorem VΓ_apply {g : D.GK} (h1 : (g : 𝔾 p) ∈ D.K1) (h2 : D.toΓ g = 1) :
    D.VΓ X g = diagonal fun j => (D.θtw X D.Γ (D.ξ j g)).1 := by
  simp [Vtw, D.V_K1 _ h1, h2]

theorem VΓ_φ (q : D.Probe) : D.VΓ X q.φK = diagonal fun j => (D.θtw X D.Γ (D.ξ j q.φ)).1 :=
  VΓ_apply D X q.φ_mem_K1 (q.toT_eq_one_of_mem_decomposition q.notMem_pPlaces q.isDeep.isFrob.mem_D)

theorem rowFixed_VΓ : RowFixed (D.VΓ X) := fun q j => by simp [VΓ_φ, diagonal_apply]

theorem rowFixed_dual : RowFixed (D.VΓ X).dual := fun q j => by
  have : (D.VΓ X q.φK⁻¹ * D.VΓ X q.φK) j 0 = if j = 0 then 1 else 0 := by
    rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_apply]
  simpa [VΓ_φ, eq_comm (a := j)] using this

theorem isCompleteNoetherianLocal_Lambdabar : CA.IsCNL X.Λbar := CA.isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective

theorem isCompleteNoetherianLocal_iwasawa : CA.IsCNL (Iwasawa X.Λbar D.Γ) := by have := isCompleteNoetherianLocal_Lambdabar D X; exact {}

end ArtinSoluble.R.Moduli
