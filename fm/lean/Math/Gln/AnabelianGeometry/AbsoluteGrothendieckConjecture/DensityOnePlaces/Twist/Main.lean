import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Twist.RootsOfUnityChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.AdicPowers

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.CanonicalGeneratorTwist
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo Ine IsPlaceOverPoint ClosedCyclicSubgroup₂)
open AbsoluteGrothendieck.GenusZeroProLGluing
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem exists_canonicalGenerator_padicPow {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {ζ ζ' : ℕ+ → Ω} {h : ℤ_[l]} (hr : Rel l ζ ζ' h)
    (h1 : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) (h3 : ∀ M : ℕ+, IsPrimitiveRoot (ζ' M) (M : ℕ))
    (h4 : ∀ M N : ℕ+, ζ' (M * N) ^ (N : ℕ) = ζ' M) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (π : Geo K Ω →* F) (ν : Geo K Ω) (hP : ProP l F)
    (hc : Continuous π) :
    (∀ a : Ω, Can K ζ a ν → ∃ ν' : Geo K Ω, Can K ζ' a ν' ∧ IsPadicPower₂ l (π ν) h (π ν')) ∧
      (CanI K ζ ν → ∃ ν' : Geo K Ω, CanI K ζ' ν' ∧ IsPadicPower₂ l (π ν) h (π ν')) := by
  refine ⟨fun a ⟨O, o1, o2, o3⟩ => ?_, fun ⟨O, o0, o1, o2, o3⟩ => ?_⟩
  · obtain ⟨ν', n1, n2⟩ := LocalLinesDensityOne.LineInertia.ge_can K Ω O a ζ' o1 h3 h4
    exact ⟨⟨ν', n1.1⟩, ⟨O, o1, n1, n2⟩, tw_core l hr h1 hP hc (X_sub_ne_zero_of_isAlgebraic o1.1) o3 n2
      ((LocalLinesDensityOne.LineInertia.canonical_generator_generates_inertia K Ω O a _ ζ o1 o2 h1 o3 ν').1 n1)⟩
  · obtain ⟨ν', n1, n2⟩ := LocalLinesDensityOne.LineInertia.exists_canonical_generator_at_infinity K Ω O ζ' ⟨o0, o1⟩ h3 h4
    have hX : algebraMap (RatFunc K) Ω RatFunc.X ≠ 0 := fun e => o1 (by rw [e]; exact O.zero_mem)
    exact ⟨⟨ν', n1.1⟩, ⟨O, o0, o1, n1, n2⟩, tw_core l hr h1 hP hc (inv_ne_zero hX) o3 n2
      ((LocalLinesDensityOne.LineInertia.canonical_generator_generates_inertia_at_infinity K Ω O _ ζ ⟨o0, o1⟩ o2 h1 o3 ν').1 n1)⟩

theorem tw_one {Ω : Type} [Field Ω] {ζ ζ' : ℕ+ → Ω} {h : ℤ_[l]} (hr : Rel l ζ ζ' h)
    (h2 : ∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) (h4 : ∀ M N : ℕ+, ζ' (M * N) ^ (N : ℕ) = ζ' M) (a : ℕ) (M : ℕ+)
    (hd : l ^ a ∣ (M : ℕ)) (e : ζ' M = ζ M) : (l : ℤ_[l]) ^ a ∣ h - 1 := by
  obtain ⟨c, hc⟩ := hd
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun e0 => M.ne_zero (by rw [hc, e0, mul_zero])
  obtain rfl : M = lp l a * ⟨c, hc0⟩ := Subtype.ext hc
  simpa using hr a 1 (by rw [zpow_one, ← h4 _ ⟨c, hc0⟩, ← h2 _ ⟨c, hc0⟩, e])

theorem canonicalGenerator_powers : Pwr_Cut l := by
  intro K _ _ Ω _ _ _ _ _ ζ ζ' h1 h2 h3 h4
  obtain ⟨h, hr⟩ := tw_rel l h1 h2 h3 h4
  exact ⟨h, tw_one l hr h2 h4, fun F _ _ _ _ _ _ π ν hP hc => exists_canonicalGenerator_padicPow l hr h1 h3 h4 π ν hP hc⟩

theorem tw_ex {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {χ : G →* ℤ_[l]ˣ}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {E' : Type} [Group E'] [TopologicalSpace E']
    [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] {pr : E →* G} {pr' : E' →* G} {n : ℕ}
    {x : Fin n → pr.ker} {x' x'' : Fin n → pr'.ker} {h : ℤ_[l]ˣ} {D : Subgroup G} {σ : G} {θ : pr'.ker ≃* pr.ker}
    (hχ : Continuous χ) (hx : IsMarkedExtension₂ l χ pr' x') (hp : ∀ c : Fin n, IsPadicPower₂ l (x' c) (h : ℤ_[l]) (x'' c))
    (hθ : Iso D pr pr' x x'' θ) (hσ : σ ∈ D)
    (hh : (h : ℤ_[l]) ∈ closure (Set.range fun i : ℤ => ((χ σ ^ i : ℤ_[l]ˣ) : ℤ_[l]))) :
    ∃ e : E', χ (pr' e) = h ∧ Iso (Subgroup.zpowers σ) pr pr' x x' ((MulAut.conjNormal e).trans θ) := by
  obtain ⟨e', rfl⟩ := hx.2.1 σ
  have hc : Continuous fun e : E' => ((χ (pr' e) : ℤ_[l]ˣ) : ℤ_[l]) := Units.continuous_val.comp (hχ.comp hx.1)
  have hcl := ((Subgroup.zpowers e').isClosed_topologicalClosure.isCompact.image hc).isClosed
  obtain ⟨e, he, he2⟩ := closure_minimal (by
    rintro _ ⟨i, rfl⟩
    exact ⟨e' ^ i, Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers e' i), by
      simp only [map_zpow]⟩) hcl hh
  have hcm : e * e' = e' * e := by
    have : (Subgroup.zpowers e').topologicalClosure ≤ Subgroup.centralizer {e'} :=
      Subgroup.topologicalClosure_minimal _ (by
        rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]) (by
        have : (Subgroup.centralizer {e'} : Set E') = {g : E' | g * e' = e' * g} :=
          Set.ext fun g => Subgroup.mem_centralizer_singleton_iff
        rw [this]; exact isClosed_eq (by fun_prop) (by fun_prop))
    exact Subgroup.mem_centralizer_singleton_iff.1 (this he)
  have he3 : χ (pr' e) = h := Units.ext he2
  refine ⟨e, he3, hθ.1.comp ((by fun_prop : Continuous fun f : pr'.ker => e * (f : E') * e⁻¹).subtype_mk _),
    fun c => ?_, fun e1 h1 => ?_⟩
  · obtain ⟨g, hg⟩ := hx.2.2 e c
    rw [he3] at hg
    obtain ⟨u, u1, u2, u3⟩ := hp c
    have e1 := eq_one_parameter_of_pw hg u u1 u2
    refine IsConj.trans (isConj_iff.2 ⟨θ g, ?_⟩) (hθ.2.1 c)
    rw [u3, ← e1, map_mul, map_mul, map_inv]; rfl
  · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h1
    have hc2 : Commute (pr' e) (pr' e1) := by
      rw [← hi]; exact (show Commute (pr' e) (pr' e') by rw [commute_iff_eq, ← map_mul, hcm, map_mul]).zpow_right i
    have h2 : pr' (e * e1 * e⁻¹) = pr' e1 := by rw [map_mul, map_mul, map_inv, hc2.eq, mul_inv_cancel_right]
    obtain ⟨e2, a1, a2⟩ := hθ.2.2 (e * e1 * e⁻¹) (by rw [h2, ← hi]; exact zpow_mem hσ i)
    refine ⟨e2, a1.trans h2, fun f => ?_⟩
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← a2]
    congr 1
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply]
    group

theorem twist_by_closedCyclicGroup : TwistByClosedCyclicGroup l := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
  (tw_ex l h1 h2 h3 h4 h5 h6).elim fun _ h => ⟨_, h.2⟩

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.CanonicalGeneratorTwist
