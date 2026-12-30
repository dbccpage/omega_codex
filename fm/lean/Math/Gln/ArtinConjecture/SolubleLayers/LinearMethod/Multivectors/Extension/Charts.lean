import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.GoodTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.BoundedHolomorphicFunctions
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Chars Function
open Blk (H twist IsSec AvoidsH2Collisions)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A R G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  {V : Type} [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {E : V → Type} [∀ v, NormedAddCommGroup (E v)] [∀ v, NormedSpace ℂ_[p] (E v)] [(retr ℂ_[p] C).NeBot] [Module.Free R A]

variable (N C A R G K E) in
structure Data where
  P : ∀ v, Spot N R (K v) (E v)
  ν : ∀ v, Chars (K v)ˣ ℂ_[p]
  β : Blocks N A K
  loc : ∀ v, (K v)ˣ →ₜ* G
  σ : ContinuousMultilinearMap ℂ_[p] E (C(G, ℂ_[p]) →L[ℂ_[p]] A)
  odd : p ≠ 2
  ok : ∀ v, (P v).Ok
  tw : ∀ v i ψ, IsTw (up C (ν v) * ψ) ((P v).β i) (twist (β v i) (.id _) ψ)
  isEquivariantAtAllPlaces₂ : ∀ χ : Chars G ℂ_[p], IsEquivariantAtAllPlaces P (fun v => ν v * χ.comp (loc v)) (atChar σ χ)

namespace Data
variable (D : Data N C A R G K E) (χ : Chars G C) (v : V)

abbrev Ψ : Chars (K v)ˣ C := up C (D.ν v) * χ.comp (D.loc v)

abbrev x (ρ : C → ℂ_[p]) : Chars (K v)ˣ ℂ_[p] := D.ν v * ((lift p ℂ_[p] χ).x ρ).comp (D.loc v)

theorem isTw (i) : IsTw (D.Ψ χ v) ((D.P v).β i) (blk D.β D.loc χ v i) := D.tw v i _

theorem clim : IsTwistLimit (D.x χ v) (D.Ψ χ v) := (lift p ℂ_[p] χ).lim.affine _ _

def Gives (y : ∀ a : Fin N × Fin (half (K v)), H (blk D.β D.loc χ v a.1)) (c : A) {n : ℕ} (r : Fin n → R) (t : Fin n → Chars G ℂ_[p] → E v) : Prop :=
  (D.P v).Gives (δ := blk D.β D.loc χ v) (D.Ψ χ v) (D.x χ v) y c r fun j ρ => t j ((lift p ℂ_[p] χ).x ρ)

def IsMultivectorAtGoodTwists (z : Chars G C → ∀ δ : Blocks N A K, Multi δ) : Prop :=
  ∀ χ, (∀ v, Good (blk D.β D.loc χ v)) → ∀ (y : Position (blk D.β D.loc χ)) (c : V → A) (n : V → ℕ) (r : ∀ v, Fin (n v) → R)
    (t : ∀ v, Fin (n v) → Chars G ℂ_[p] → E v), (∀ v, D.Gives χ v (fun a => y ⟨v, a⟩) (c v) (r v) (t v)) →
    ext p (sumAt D.σ r t) χ = (∏ v, c v) * z χ _ y

theorem exists_z : ∃ z, (∀ χ δ, Alt (z χ δ)) ∧ D.IsMultivectorAtGoodTwists z := by
  have this (χ : Chars G C) := exists_point (Ψ := D.Ψ χ) (x := D.x χ) D.odd D.ok (fun ρ => atChar D.σ ((lift p ℂ_[p] χ).x ρ)) (fun _ => D.isEquivariantAtAllPlaces₂ _)
    fun U t h a => by
      have aff := (lift p ℂ_[p] χ).aff.mono (Set.inter_subset_left (t := {ψ | ∀ v, D.ν v * ψ.comp (D.loc v) ∈ U v}))
      exact (lift p ℂ_[p] χ).lim.exists_lim (unif_atChar (p := p) D.σ le_rfl aff aff.unif fun v => ((a v).affine aff _ _ fun _ m => m.2 v).unif)
        ((eventually_all.2 fun v => (h v).mem).mono fun ρ m => ⟨(lift p ℂ_[p] χ).mem ρ, m⟩)
  choose z alt h using this
  exact ⟨z, alt, fun χ g y c n r t k => (h χ _ (D.isTw χ) g y c n r _ k).limit_eq⟩

variable {χ v}

theorem chart_one {B : Set G} (hB : ∀ u : (K v)ˣ, ‖(u : K v)‖ = 1 → D.loc v u ∈ B) {r s : ℝ} (lt : r < s) (s0 : 0 ≤ s) (s1 : s < 1)
    (m : χ ∈ ball C B r) (gd : Good (blk D.β D.loc χ v)) :
    ∃ (g : Chars (K v)ˣ C → C) (S : ∀ i, Set (∀ ψ : Chars (K v)ˣ C, H (twist (D.β v i) (.id _) ψ))),
      Approx ((·.comp (D.loc v)) '' ball C B r) g ∧ g (χ.comp (D.loc v)) ≠ 0 ∧
      (∀ i, ∀ y ∈ S i, IsSec (monomials (K v)ˣ C) ((·.comp (D.loc v)) '' ball C B r) y) ∧
      (∀ i, Submodule.span A ((· (χ.comp (D.loc v))) '' S i) = ⊤) ∧
      ∀ y : ∀ (a : Fin N × Fin (half (K v))) (ψ : Chars (K v)ˣ C), H (twist (D.β v a.1) (.id _) ψ), (∀ a, y a ∈ S a.1) →
        ∃ (n : ℕ) (c : Fin n → R) (t : Fin n → Chars G ℂ_[p] → E v), (∀ j, Tame (monomials G ℂ_[p]) (ball ℂ_[p] B s) (t j)) ∧
          ∀ ξ ∈ ball C B r, g (ξ.comp (D.loc v)) ≠ 0 → D.Gives ξ v (fun a => y a (ξ.comp (D.loc v))) (algebraMap C A (g (ξ.comp (D.loc v)))) c t := by
  obtain ⟨U, aff, sub, null⟩ : ∃ U, Affinoid U ∧ (∀ ψ ∈ ball ℂ_[p] B s, D.ν v * ψ.comp (D.loc v) ∈ U) ∧ Null (D.x χ v) U :=
    ⟨_, ((affinoid_loc ℂ_[p] hB s1).affine (D.ν v) (.id _)).union ((lift p ℂ_[p] χ).aff.affine (D.ν v) (D.loc v)),
      fun ψ m => .inl ⟨_, ⟨ψ, m, rfl⟩, rfl⟩, (lift p ℂ_[p] χ).null.affine (lift p ℂ_[p] χ).aff _ _ fun ψ m => .inr ⟨ψ, m, rfl⟩⟩
  have h (ξ) (m : ξ ∈ ball C B r) : To U (D.Ψ ξ v) (D.x ξ v) :=
    ⟨aff, D.clim ξ v, ((lift p ℂ_[p] ξ).lim.mem_ball (p := p) m lt s0 s1).mono fun _ => sub _⟩
  have ex : ∀ ψ ∈ (·.comp (D.loc v)) '' ball C B r, ∃ x, To U (up C (D.ν v) * ψ) x := Set.forall_mem_image.2 fun ξ m => ⟨_, h ξ m⟩
  obtain ⟨f, c, den, l, ne⟩ := (D.ok v).adm (h χ m) null (D.isTw χ v) gd
  obtain ⟨g, hg, lg⟩ := (above (up C (D.ν v)) (.id _) ex).scalar den.1.unif
  replace lg (ξ m) := lg _ ⟨ξ, m, rfl⟩ _ (h ξ m)
  have hY := let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C; affinoid_loc C hB (lt.trans s1)
  choose S sec sp val using fun i => exists_twistSections_values D.odd hY _ ex (D.tw v i) (Set.mem_image_of_mem _ m) (gd.1 i).2
  refine ⟨g, S, hg.approx, fun e => ne (l.eq_zero_iff.2 ((lg χ m).eq_zero_iff.1 e)), sec, sp, fun y hy => ?_⟩
  choose w hw using fun a => val _ _ (hy a)
  obtain ⟨n, c, t, ht, rep⟩ := den.2 w fun a => (hw a _ ⟨χ, m, rfl⟩).isSec
  refine ⟨n, c, _, fun j => .of_approx (ht j) aff sub, fun ξ m ne => ?_⟩
  refine ⟨U, w, fun ρ => algebraMap ℂ_[p] R (f (D.x ξ v ρ)), h ξ m, ⟨f, _, den, lg ξ m, ne⟩, fun a => hw a _ ⟨ξ, m, rfl⟩, ?_, (h ξ m).mem.mono fun _ => rep _⟩
  simp only [← IsScalarTower.algebraMap_apply]
  exact (lg ξ m).lim A

variable {D} {z : Chars G C → ∀ δ : Blocks N A K, Multi δ}

theorem IsMultivectorAtGoodTwists.hasChart (hz : D.IsMultivectorAtGoodTwists z) {r : ℝ} (r1 : r < 1) (m : χ ∈ ball C (units D.loc) r) (gd : ∀ v, Good (blk D.β D.loc χ v)) :
    HasChart D.β D.loc z (ball C (units D.loc) r) χ := by
  obtain ⟨s, a, s1⟩ := exists_between (max_lt r1 one_pos)
  rw [max_lt_iff] at a
  choose g S hg ne sec sp h using fun v => D.chart_one (B := units D.loc) (fun u h => ⟨v, u, h, rfl⟩) a.1 a.2.le s1 m (gd v)
  refine ⟨fun ξ => ∏ v, g v (ξ.comp (D.loc v)), S, fun X hX sub => (UnifLim.prod hX.unif _ fun v _ => ?_).approx,
    Finset.prod_ne_zero_iff.2 fun v _ => ne v, sec, sp, fun y hy => ?_⟩
  · simpa only [one_mul] using ((hg v).affine hX 1 (D.loc v) fun ξ m => ⟨ξ, sub m, (one_mul _).symm⟩).unif
  choose n c t ht k using fun v => h v (fun a => y ⟨v, a⟩) fun a => hy ⟨v, a⟩
  obtain ⟨hol, M, le⟩ := (tame_sumAt (p := p) D.σ c le_rfl (fun X h => (h.mono Set.inter_subset_left).unif) ht).ext_ball p C a.1 a.2.le s1
  refine ⟨_, M, fun X hX sub => ((hol X hX).mono (Set.subset_inter le_rfl sub)).approx, fun ξ m => ⟨le ξ m, fun gd ne => ?_⟩⟩
  rw [Algebra.smul_def, map_prod]
  exact hz ξ gd _ _ n c t fun v => k v ξ m (Finset.prod_ne_zero_iff.1 ne v (Finset.mem_univ v))

end Data
end ArtinSoluble.L.Multivectors.MultivectorExtension
