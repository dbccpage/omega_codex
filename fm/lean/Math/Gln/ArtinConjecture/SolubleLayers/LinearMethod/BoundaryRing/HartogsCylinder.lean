import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HartogsPolydisc
open Filter Topology
namespace ArtinSoluble.L.Chars.Polydisc
open Tate CommGroup Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {G C V : Type} [CommGroup G] [TopologicalSpace G] [NontriviallyNormedField C] [IsUltrametricDist C]
  [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C] {X Y : Set (Chars G C)} {D : Set G}

def Small (Y : Set (Chars G C)) (x : G) : Prop := ∃ m ≠ 0, ∀ χ ∈ Y, ‖(χ (x ^ m) : C) - 1‖ ≤ 2⁻¹

include hp

theorem exists_coord (Y : Set (Chars G C)) : ∃ (n : ℕ) (g : Fin n → G) (I : Set (Fin n)), Coord C g ∧ (∀ i ∈ I, Small Y (g i)) ∧
    ∀ x, Small Y x → x ∈ closure (Subgroup.closure (↑(torsion G) ∪ g '' I) : Set G) := by
  obtain ⟨n, q, s, qs, ker⟩ := IsFiniteZpModule.exists_torus (p := p) G
  have sub : ∀ S : Subgroup G, ∃ N : Submodule ℤ_[p] (Fin n → ℤ_[p]), ∀ y, y ∈ N ↔ s (ofAdd y) ∈ S.topologicalClosure := fun S => ⟨{
    carrier := {y | s (ofAdd y) ∈ S.topologicalClosure}
    zero_mem' := by simp
    add_mem' := fun a b => by simpa using S.topologicalClosure.mul_mem a b
    smul_mem' := fun c y m => PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[p] => s (ofAdd (c • y)) ∈ S.topologicalClosure) c
      (S.isClosed_topologicalClosure.preimage (s.continuous.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const))))
      fun k => by rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow]; exact Subgroup.pow_mem _ m k }, fun _ => .rfl⟩
  have gen : ∀ {D : Set G} {x}, x ∈ D → x ∈ (Subgroup.closure D).topologicalClosure := fun m => subset_closure (Subgroup.subset_closure m)
  have tor : ∀ x, IsOfFinOrder (x / s (q x)) := by simp [ker, qs]
  obtain ⟨N, hN⟩ := sub (.closure {x | ∀ χ ∈ Y, ‖(χ x : C) - 1‖ ≤ 2⁻¹})
  obtain ⟨l, B⟩ := N.smithNormalForm (Pi.basisFun ℤ_[p] (Fin n))
  let g := fun i => s (ofAdd (B.bM i))
  have mem : ∀ (I : Set (Fin n)) x, (∀ i ∉ I, B.bM.repr (q x).toAdd i = 0) → x ∈ (Subgroup.closure (↑(torsion G) ∪ g '' I)).topologicalClosure := fun I x z => by
    obtain ⟨M, hM⟩ := sub (.closure (↑(torsion G) ∪ g '' I))
    rw [← div_mul_cancel x (s (q x))]
    refine mul_mem (gen (.inl (tor x))) ((hM (q x).toAdd).1 ?_)
    rw [← B.bM.sum_repr (q x).toAdd]
    exact sum_mem fun i _ => (em (i ∈ I)).elim (fun m => M.smul_mem _ ((hM _).2 (gen (.inr ⟨i, m, rfl⟩)))) fun n => by simp [z i n]
  refine ⟨n, g, .range B.f, ⟨fun χ₀ b hb => ?_, fun x => by rw [← Set.image_univ]; exact mem _ x (by simp)⟩, ?_, fun x ⟨m, m0, k⟩ => mem _ x fun i ni => ?_⟩
  · obtain ⟨ψ, e, -⟩ := exists_of_free (p := p) (g := g) (fun i => by
      obtain ⟨π, e⟩ : ∃ π : G →ₜ* Multiplicative ℤ_[p], ∀ x, π x = ofAdd (B.bM.coord i (q x).toAdd) :=
        ⟨.comp ⟨(B.bM.coord i).toAddMonoidHom.toMultiplicative, (B.bM.coord i).continuous_on_pi⟩ q, fun _ => rfl⟩
      exact ⟨π, by simp +contextual [e, g, qs]⟩) b hb
    exact ⟨χ₀ * (ψ / χ₀).comp (s.comp q), MonoidHom.ext fun t => show χ₀ t * (ψ / χ₀) (s (q t)) = χ₀ t by simp [(ker t).1 t.2], fun i => by rw [← e, Units.val_inj]; simp [g, qs]⟩
  · rintro _ ⟨i, rfl⟩
    have a0 : B.a i ≠ 0 := fun z => B.bN.ne_zero i (Subtype.ext (by rw [B.snf, z, zero_smul]; rfl))
    have := (B.bN i).2
    rw [B.snf, PadicInt.unitCoeff_spec a0, mul_smul, N.smul_mem_iff_of_isUnit (Units.isUnit _), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hN, ofAdd_nsmul, map_pow] at this
    exact ⟨_, pow_ne_zero (B.a i).valuation hp.out.ne_zero, fun χ m =>
      (ball_closure (C := C) (r := 2⁻¹) (D := {x | ∀ χ ∈ Y, ‖(χ x : C) - 1‖ ≤ 2⁻¹}) (by norm_num) (by norm_num)).ge (show χ ∈ _ from fun _ h => h χ m) _ this⟩
  · obtain ⟨t, t0, e⟩ := (tor (x ^ m)).exists_pow_eq_one
    rw [div_pow, div_eq_one, map_pow] at e
    have : B.bM.repr (t • m • (q x).toAdd) i = 0 := B.repr_eq_zero_of_notMem_range ⟨t • m • (q x).toAdd, by
      rw [hN, ofAdd_nsmul, map_pow, ofAdd_nsmul, ofAdd_toAdd, ← e]; exact Subgroup.pow_mem _ (gen (by exact k)) t⟩ ni
    rw [map_nsmul, map_nsmul] at this
    simpa [t0.ne', m0] using this

theorem exists_nhds (χ : Chars G C) : ∃ U ∈ 𝓝 χ, Affinoid U := by
  obtain ⟨_, g, _, hg, -⟩ := exists_coord {χ}
  obtain ⟨r, hr, k⟩ := exists_subset (.singleton χ)
  exact ⟨_, disc_nhds (fun _ => hr) ⟨rfl, fun i => k rfl (g i) trivial⟩, disc_aff hg (fun _ => hr) χ⟩

theorem Thin.neBot (h : Thin X) (χ) : (𝓝[X] χ).NeBot := (exists_nhds χ).elim fun _ k => h.neBot_of k.2 k.1

variable (V) in
theorem Thin.extend [NormedAddCommGroup V] [NormedSpace C V] [FiniteDimensional C V] (hX : Thin X) (sm : ∀ x ∈ D, Small Y x) : ∃ r < 1, (∀ χ ∈ Y, ball C D r ∈ 𝓝 χ) ∧
    ∀ f : Chars G C → V, (∀ χ₀ ∈ ball C D r, χ₀ ∈ X → ∃ (a : Chars G C → V) (b : Chars G C → C) (M : ℝ), b χ₀ ≠ 0 ∧
      (∀ U, Affinoid U → U ⊆ ball C D r → Approx U a ∧ Approx U b) ∧ ∀ χ ∈ ball C D r, ‖a χ‖ ≤ M ∧ (χ ∈ X → b χ ≠ 0 → a χ = b χ • f χ)) →
    ∃ (F : Chars G C → V) (M : ℝ), (∀ U, Affinoid U → U ⊆ Y → Approx U F) ∧ ∀ χ ∈ Y, ‖F χ‖ ≤ M ∧ Tendsto f (𝓝[X] χ) (𝓝 (F χ)) := by
  obtain ⟨n, g, I, hg, hI, mem⟩ := exists_coord Y
  choose m m0 k using fun i : I => hI i i.2
  obtain ⟨t, ht, lt⟩ := ((eventually_all.2 fun i : I => root_le C (g i) (m0 i)).and self_mem_nhdsWithin).exists
  obtain ⟨s, hs, le⟩ := exists_isRad p C lt
  obtain ⟨r, hr, sub⟩ := exists_mem_ball_of_norm_sub_one_le C g I fun _ => hs.lt
  let W := {χ : Chars G C | ∀ i ∈ I, ‖(χ (g i) : C) - 1‖ ≤ s}
  have lo : Y ⊆ W := fun χ y i j => (ht ⟨i, j⟩ χ (k _ χ y)).trans le
  have hi : W ⊆ ball C D r := fun χ w x d => sub χ w x (mem x (sm x d))
  refine ⟨r, hr, fun χ y => ?_, fun f h => ?_⟩
  · obtain ⟨ρ, hρ, a, b⟩ := exists_radii (g := g) I hs (.singleton χ) fun _ e => e ▸ lo y
    exact mem_of_superset (disc_nhds hρ ⟨rfl, a χ rfl⟩) fun ψ m => hi (b χ ψ m)
  have B := Module.finBasis C V
  let L := fun i => (B.coord i).toContinuousLinearMap
  choose F M ap bd t using fun i => cylinder (Y := W) (f := fun χ => L i (f χ)) hg hX hs rfl fun χ w x =>
    have ⟨a, b, M, n, ap, e⟩ := h χ (hi w) x
    ⟨fun χ => L i (a χ), b, ‖L i‖ * M, n, fun U hU le => (ap U hU (le.trans hi)).imp_left fun h => (h.unif.map (L i)).approx,
      fun ψ w => (e ψ (hi w)).imp (L i).le_opNorm_of_le fun e x n => by simp [e x n]⟩
  exact ⟨fun χ => ∑ i, F i χ • B i, ∑ i, M i * ‖B i‖, fun U hU le => (UnifLim.sum _ fun i _ => ((ap i U hU (le.trans lo)).smul hU (.const _)).unif).approx, fun χ y =>
    ⟨norm_sum_le_of_le _ fun i _ => by grw [norm_smul, bd i χ (lo y)], (tendsto_finset_sum _ fun i _ => (t i χ (lo y)).smul_const (B i)).congr fun ψ => B.sum_repr (f ψ)⟩⟩

end ArtinSoluble.L.Chars.Polydisc
