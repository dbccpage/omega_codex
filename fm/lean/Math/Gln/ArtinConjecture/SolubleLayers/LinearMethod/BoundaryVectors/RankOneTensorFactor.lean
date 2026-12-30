import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ScalarsFactor
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  {S : Site K E}

theorem exists_scalars (hp : 7 ≤ p) (hS : S.IsUniv) (F : Model 𝔈 K) (𝒱 : Weight N) : ∃ u, IsScalars F 𝒱 u ∧
    ∀ s (f : GL (Fin N) K → Z2 p), IsCoef 𝒱 (fun k => inc (f k)) → ∃ A : Pole p (F.Idx N) → E.𝔸 (Z2 p), (∃ c, Bdry.Null c A) ∧
      ((∃ k, IsUnit (f k)) → ∃ α, IsUnit (A α)) ∧
      ∀ (I : Type) [Fintype I] (ϰ : I → (Z2 p)ˣ →* ℂ_[p]ˣ) (Φ : I → GL (Fin N) K → 𝒱.End K ℂ_[p]), (∀ i, IsCc (Φ i)) →
        (∀ i z k, (ϰ i z : ℂ_[p]) • Φ i (cen N F z * k) = Φ i k) → (∀ k, inc (f k) = ∑ i, coef 𝒱 (Φ i) k) →
        ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s 𝒱 y.1.χ → ∀ α,
          E.val inc (A α) y.2 = ∑ i, dilate (y.1.n / 2 : ℕ) (tf F 𝒱 s y.1.χ (Φ i)) α / u s (ϰ i) y.1.n y.1.χ := by
  classical
  obtain ⟨B⟩ := GroupRingFactorisation.nonempty_base F 𝒱
  obtain ⟨D⟩ := GroupRingFactorisation.nonempty_sc hS B hp
  refine ⟨D.u, D.isScalars, fun s f hf => ?_⟩
  have tr {ϰ : GroupRingFactorisation.Ch p} {Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]} (h : ∀ z k, (ϰ z).1 • Φ (cen N F z * k) = Φ k) (z k) :
      Φ (cen N F z * k) = (ϰ z⁻¹).1 • Φ k := by rw [← h z k]; simp
  by_cases H : ∃ (I : Type) (_ : Fintype I) (ϰ : I → _) (Φ : I → _), (∀ i, GroupRingFactorisation.Eig F 𝒱 (ϰ i) (Φ i)) ∧ ∀ k, inc (f k) = ∑ i, coef 𝒱 (Φ i) k
  · obtain ⟨I, _, ϰ, Φ, h, e⟩ := H
    have int (k) := GroupRingFactorisation.mem_unramifiedIntegers_iff.2 ⟨f k, rfl⟩
    obtain ⟨A, hA, v⟩ := D.exists_vec h hf int e s
    refine ⟨A, hA, fun ⟨k, u⟩ => D.exists_unit h hf int e s ((GroupRingFactorisation.norm_inc _).trans (GroupRingFactorisation.isUnit_iff.1 u)) hA v, fun J _ ϰ' Φ' cc h' e' => ?_⟩
    filter_upwards [GroupRingFactorisation.to_far.eventually v, GroupRingFactorisation.val_eq hS] with y v w pos a
    obtain ⟨c, hc⟩ := GroupRingFactorisation.exists_sum B pos (fun k => inc (f k)) (D.u s · y.1.n y.1.χ) y.1.n a
    rw [w, v pos, hc I ϰ Φ (fun i => (h i).cc) (fun i => (h i).eq) e]
    exact (hc J ϰ' Φ' cc (fun i => tr (h' i)) e').symm
  obtain ⟨o⟩ := GroupRingFactorisation.nonempty_pole (p := p) (α := F.Idx N)
  refine ⟨fun a => if a = o then 1 else 0, ⟨0, ⟨0, fun a => by split_ifs; exacts [Bdry.over_one, Bdry.over_zero]⟩,
    fun j => (eventually_cofinite_ne o).mono fun a n => by rw [if_neg n, mul_zero]; exact Bdry.over_zero⟩,
    fun _ => ⟨o, by simp only [if_true, isUnit_one]⟩, fun I i _ Φ cc h e => H.elim ?_⟩
  choose ϰ hϰ using fun i => GroupRingFactorisation.exists_eig (cc i) (tr (h i))
  refine ⟨I, i, ϰ, _, hϰ, fun k => ?_⟩
  by_cases m : k ∈ cpt K N
  · simp [e, coef, m]
  · simp [support_subset_iff'.1 hf.1 k m, coef, m]

end ArtinSoluble.L.Vec
