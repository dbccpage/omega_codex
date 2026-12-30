import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFour.Part02
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : Lw b a ε k}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ} {S : Sv Λ.P r} (X : ModelInDiscsAtInfinity M τ S.C)
theorem sectionFour_lemma3 {j} (h : j ∈ InducedHomLattice X Λ.E) : j ∈ p0C S Λ.E.toSv := by
  obtain ⟨U⟩ := hY0 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X
  refine (AddSubgroup.closure_le (p0C S Λ.E.toSv).toAddSubgroup).2 ?_ h
  rintro J ⟨i, u, hJ⟩
  exact mem_boundedMaps_of_continuous ((hU0 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X U i u).2.2 J hJ).1
theorem p0_sa {G : Type} [AddCommGroup G] (H : AddSubgroup G) {a b : G} (h1 : a - b ∈ H) (h2 : b ∈ H) : a ∈ H := by
  simpa using add_mem h1 h2
omit [Field F] [Algebra Ω F] in
set_option maxHeartbeats 800000 in
theorem p0_up {x y e J'} (h : Up Λ.E S x y e J') : J' ∈ p0C Λ.E.toSv S := by
  have hρ0 := (heightTwoPeriodRing_norm_bounds Λ.P).1
  have hρ1 := (heightTwoPeriodRing_norm_bounds Λ.P).2.1
  refine Exists.elim (h Λ.ρ hρ1) fun δ' h' => Exists.elim h'.2 fun φ hh => ?_
  refine mem_boundedMaps_of_continuous ⟨Λ.ρ, hρ0, δ', h'.1, fun z n hz => ?_⟩
  have him := Λ.E.ok.2.2.2.2.2.2.2.2.1
  have hp : Λ.E.γ (Λ.E.toSv.at z n) ∈ NearOriginSubgroup Λ.E.la.1 Λ.ρ := (Set.ext_iff.1 (him Λ.ρ hρ0.le) _).1 ⟨_, hz, rfl⟩
  exact p0_sa _ (hh.2.1 z n) ((hh.1 _ (nearOriginSubgroup_mono₂ _ hρ1.le hp)).2.1 hp)
theorem p0_nz {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (W : Submodule ℚ_[l] V) {n : ℤ} (hn : n ≠ 0) {v : V} (h : n • v ∈ W) : v ∈ W := by
  rw [← Int.cast_smul_eq_zsmul ℚ_[l]] at h
  exact (W.smul_mem_iff (Int.cast_ne_zero.2 hn)).1 h
set_option maxHeartbeats 1600000 in
theorem p0_pack {n : Fin M.n → ℕ} {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ} (bl : IsRationalDualBasisFamily M k τ a u u' N) (s : Σ i, Fin (n i)) :
    (∀ q, Λ.Y.I q ∈ p0C Λ.E.toSv Λ.E.toSv) ∧ ∀ j' ∈ RationalPullbacks Λ.Y X, j' ∈ p0C Λ.E.toSv S := by
  have N0 : N ≠ 0 := ((bl (X.w 0).1).1).1.ne'
  have k0 : ∀ (V W : Type) [AddCommMonoid V] [Module ℚ_[l] V] [AddCommMonoid W] [Module ℚ_[l] W] (C : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] W))
      (f g : V →ₗ[ℚ_[l]] W), (∀ z, N • f z = g z) → g ∈ C → f ∈ C := by
    intro V W _ _ _ _ C f g e hg
    have e' : (N : ℚ_[l]) • f = g := LinearMap.ext fun z => by rw [LinearMap.smul_apply, Nat.cast_smul_eq_nsmul, e]
    rw [← e'] at hg
    exact (C.smul_mem_iff (Nat.cast_ne_zero.2 N0)).1 hg
  have k1 : ∀ (V W : Type) [AddCommMonoid V] [Module ℚ_[l] V] [AddCommMonoid W] [Module ℚ_[l] W] (C : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] V))
      (f : V →ₗ[ℚ_[l]] V) (g : W →ₗ[ℚ_[l]] V) (g' : V →ₗ[ℚ_[l]] W), g ∘ₗ g' = N • LinearMap.id → (f ∘ₗ g) ∘ₗ g' ∈ C → f ∈ C := by
    intro V W _ _ _ _ C f g g' e hg
    refine k0 V V C f _ (fun z => ?_) hg
    rw [LinearMap.comp_assoc, e, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]
  have k2 : ∀ (V W ι : Type) [AddCommMonoid V] [Module ℚ_[l] V] [AddCommMonoid W] [Module ℚ_[l] W] [Fintype ι] (C : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] W))
      (f : V →ₗ[ℚ_[l]] W) (g : ι → W →ₗ[ℚ_[l]] V) (g' : ι → V →ₗ[ℚ_[l]] W), (∀ z, N • f z = ∑ s, g' s (g s (f z))) → (∀ s, g' s ∘ₗ (g s ∘ₗ f) ∈ C) → f ∈ C := by
    intro V W ι _ _ _ _ _ C f g g' e hg
    refine k0 V W C f (∑ s, g' s ∘ₗ (g s ∘ₗ f)) (fun z => ?_) (C.sum_mem fun s _ => hg s)
    rw [LinearMap.sum_apply]
    exact e z
  have k3 : ∀ (H : Type) [AddCommGroup H] [Module ℚ_[l] H] (C : Submodule ℚ_[l] H) (v v₁ v₂ v₃ v₄ : H),
      (∃ m : ℤ, m ≠ 0 ∧ m • v ∈ AddSubgroup.closure {v₁, v₂, v₃, v₄}) → v₁ ∈ C → v₂ ∈ C → v₃ ∈ C → v₄ ∈ C → v ∈ C := by
    rintro H _ _ C v v₁ v₂ v₃ v₄ ⟨m, m0, hm⟩ h₁ h₂ h₃ h₄
    refine p0_nz _ m0 ((AddSubgroup.closure_le C.toAddSubgroup).2 ?_ hm)
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [h₁, h₂, h₃, h₄]
  refine Exists.elim (hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X n u u' N bl) fun x hx => Exists.elim hx fun y hy =>
    Exists.elim hy fun d hd => Exists.elim hd fun J hJ => Exists.elim hJ fun J' hw => ?_
  have w1 := hw.1
  have w2 := hw.2.1
  have w := hw.2.2.2
  have la : ∀ s, J s ∈ InducedHomLattice X Λ.E := fun s => AddSubgroup.subset_closure ⟨_, _, (w1 s).2.2.1⟩
  have up : ∀ s, J' s ∈ p0C Λ.E.toSv S := fun s => p0_up (w1 s).2.1
  have hI : ∀ q, Λ.Y.I q ∈ p0C Λ.E.toSv Λ.E.toSv := fun q =>
    @k1 Λ.E.toSv.Z S.Z _ Λ.E.toSv.md _ S.md (p0C Λ.E.toSv Λ.E.toSv) (Λ.Y.I q) (J s) (J' s) (((w1 s).2.2.2.1 s).trans (if_pos rfl))
      (comp_mem_boundedMaps (up s) (sectionFour_lemma3 X ((w _ (la s)).2.1 q)))
  refine ⟨hI, fun j' h => @k2 Λ.E.toSv.Z S.Z _ _ Λ.E.toSv.md _ S.md _ (p0C Λ.E.toSv S) j' J J' (fun z => w2 (j' z) ?_) fun s => comp_mem_boundedMaps ?_ (up s)⟩
  · rw [h.1, r_pi]
    exact map_zsmul j' _ z
  · exact k3 _ (p0C Λ.E.toSv Λ.E.toSv) _ _ _ _ _ (h.2 _ (la s)) id_mem_boundedMaps (hI 0) (hI 1) (comp_mem_boundedMaps (hI 1) (hI 0))
end ProPGrothendieck.ProPGrothendieckLemmas
