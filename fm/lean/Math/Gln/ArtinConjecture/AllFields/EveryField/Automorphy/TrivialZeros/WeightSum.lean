import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Points
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble ArtinSoluble.L IsLocalRing
open ArtinSoluble.L.Blk (weilToGalois recip)
open scoped Classical MC
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : RankInduction₂.DistinguishedWildPrimes D} {B : Bases O A} {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}

theorem Lw.norm_eq_one {G C : Type} [Group G] [NormedField C] (f : G →* C) (h : ∃ M, ∀ g, ‖f g‖ ≤ M) (g) : ‖f g‖ = 1 := by
  obtain ⟨M, h⟩ := h
  have le (g) : ‖f g‖ ≤ 1 := not_lt.1 fun l => (pow_unbounded_of_one_lt M l).elim fun n k => k.not_ge (by simpa using h (g ^ n))
  exact (le g).antisymm ((inv_le_one₀ (norm_pos_iff.2 ((Group.isUnit g).map f).ne_zero)).1 (by simpa using le g⁻¹))

theorem Lw.norm_char {G C : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [NormedField C] (χ : G →ₜ* Cˣ) (g) : ‖(χ g).1‖ = 1 :=
  Lw.norm_eq_one ((Units.coeHom C).comp χ.toMonoidHom)
    ((isCompact_univ.exists_bound_of_continuousOn (Units.continuous_val.comp χ.continuous).continuousOn).imp fun _ h g => h g trivial) g

theorem Lw.abs_h (i) : |D.h i| ≤ D.h 0 := by
  have : i.1 < 2 * D.b + 1 := i.2
  rw [Const.h, Const.h, abs_mul, Nat.abs_cast, Fin.val_zero]
  exact mul_le_mul_of_nonneg_left (abs_le.2 (by omega)) (by omega)

theorem Test.sum (c : Test σ P i b) : ∃ j, (c.first → j = i) ∧ ∑ x, (c.m x - D.h j - if c.first then 0 else 1) = 0 := by
  obtain ⟨j, f, e⟩ := c.centre
  obtain ⟨w, hw⟩ := Blk.recip_surjective (Blk.BlockBundleRank.P σ.v.K)
  obtain ⟨M, _, -, -, bd⟩ := P.point
  obtain ⟨a, ha⟩ : IsUnit (σ.chr j (weilToGalois w)) := Ideal.isUnit_of_sub_one_mem_jacobson_bot _
    (maximalIdeal_le_jacobson _ (Pl.uP_mem' (O := O) (D := D) (J := Empty) (.inl (.loc (.par (.δ u _ j))))))
  have un (a : N.Λˣ) : ‖(a.1 : C)‖ = 1 := Lw.norm_eq_one (N.Λ.val.toMonoidHom.comp (Units.coeHom _))
    ⟨M, fun a => by simpa [P.ι_eq] using bd 0 (algebraMap _ _ a.1)⟩ a
  have h := congrArg norm (e w)
  rw [norm_mul, Lw.norm_char, ← ha, show ‖(P.a a : C)‖ = 1 from un (a.map P.a.toMonoidHom), hw, map_mul, ← Blk.BlockBundleRank.X_val, Blk.BlockBundleRank.X_P, Blk.absK, ← Blk.BlockBundleRank.ord, Blk.BlockBundleRank.ord_P] at h
  have np : ‖(p : C)‖ = ‖(p : ℚ_[p])‖ := by rw [← norm_algebraMap' (PadicAlgCl p) (p : ℚ_[p]), ← norm_algebraMap' C (algebraMap _ _ (p : ℚ_[p])), map_natCast, map_natCast]
  refine ⟨j, f, (zpow_eq_one_iff_right₀ (norm_nonneg _) (np.trans_lt Padic.norm_p_lt_one).ne).1 ?_⟩
  rw [Finset.sum_sub_distrib, zpow_sub₀ (norm_ne_zero_iff.2 (NeZero.ne _)), div_eq_mul_inv]
  split_ifs at h ⊢ <;> simpa using h.symm

theorem Test.np (c : Test σ P i b) (h : D.h 0 + 2 ≤ b) : ∃ x y, c.m x ≠ c.m y := by
  by_contra! e
  obtain ⟨j, -, s⟩ := c.sum
  have x : Emb p σ.v.K := σ.v.K.val
  simp only [e _ x, Finset.sum_const] at s
  have s := (smul_eq_zero.1 s).resolve_left (Finset.card_ne_zero_of_mem (Finset.mem_univ x))
  have := abs_le.1 (Lw.abs_h j)
  have m := c.moving
  split_ifs at m s
  · by_cases r : x ∈ cmType σ.v.K k.t
    · have := c.rigid x r; omega
    · have := m x r; omega
  · obtain ⟨y, -, _⟩ := m; have := e x y; omega

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
