import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem disc_parameter_abv_derivation_eq {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L x W s} (p2 : p ≠ 2) (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
    (h : IsSmoothWithCoordinate v D L x) (k : IsDiscParameter₂ v D L W s) : IsSmoothWithCoordinate v D L s ∧ v (D s) = v (D x) := by
  obtain ⟨pt, un, -, -, -, m, φ, f1, f2, -⟩ := k
  have s1 : v s = 1 := le_antisymm (pt.1 _ (W.W.mem_of_valuation_le_one _ un.2.1.le)) (by simpa [f1] using (f2 ⟨s, m⟩).2.1.2 ⟨1, rfl⟩)
  have s0 : s ≠ 0 := v.pos_iff.1 (s1 ▸ one_pos)
  have r : ResidueNotPthPower v L s := ⟨un.1, s1.le, fun b o => not_lt.1 fun q => by
    have a : W.W.valuation ((s - b ^ p) / s) < 1 := by
      have := (W.W.valuation_le_one_iff _).2 (pt.2.1 ((s - b ^ p) / s / s) (by simpa [s1] using q))
      rw [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using s0)] at this
      exact this.trans_lt un.2.1
    have e := W.W.valuation.map_one_sub_of_lt a
    rw [one_sub_div s0, sub_sub_cancel, map_div₀, div_eq_one_iff_eq (by simpa using s0), map_pow] at e
    have := un.2.2 b o ((pow_lt_one_iff hp.out.ne_zero).1 (e ▸ un.2.1))
    exact (pow_lt_self_of_lt_one₀ (by simpa [pos_iff_ne_zero] using s0) un.2.1 hp.out.one_lt).not_ge (e.ge.trans (pow_le_pow_left' this p))⟩
  have := (s0_holds p F v D L p2 na cv x h).2 s un.1
  exact ⟨this.2.2 r, (this.2.1 s1.le).1 r⟩
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
theorem Ck_comp_ringAut {W : ResidueDisc₂ T.KK} {s ρ w} (h : LiesOverCircle T W s ρ w) (σ : RingAut T.KK) {g : padicAbsGaloisGroup p} (e : ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) (a : σ s = s) (b : σ '' W.A = W.A) : LiesOverCircle T W s ρ (w.comp σ.toRingHom.injective) := by
  have n : ∀ c, ‖g c‖ = ‖c‖ := fun c => (PadicComplex.norm_extends p _).symm.trans ((congrArg norm (padicAbsGalois_smul_coe g c).symm).trans ((norm_padicAbsGalois_smul g _).trans (PadicComplex.norm_extends p c)))
  exact ⟨fun x y => (congrArg w (map_add σ x y)).trans_le (h.1 _ _), fun c => ⟨(congrArg w (e c)).trans ((h.2.1 _).1.trans (n c)), show w (σ _) = _ by rw [map_sub, a, e, (h.2.1 _).2, n]⟩, fun x m => h.2.2 _ (b.le ⟨x, m, rfl⟩)⟩
theorem ker_retraction_transitive_of_range_le {g t} {H : Subgroup Y.Q} (r : IsRetractionOfRank g t) (h : t.range ≤ H) : SubgroupPairCondition₂ t.ker H ⊤ := fun u _ => ⟨(t u)⁻¹ * u, by simp [r.2.1], h ⟨u, by simp⟩⟩
theorem eventually_inertia_trivial_near_rim {γ r} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {V} (c : AreCuspPlaces T S V) {s} (m : s ∈ fx (Qb p) T.af ⊤) : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ V' (a : Qb p) d, IsPlaceTrivialOnConstants (Qb p) V' → ‖a‖ = ρ → V'.valuation (s - algebraMap _ _ a) < 1 → Kv (T.af d) V' → d = 1 := by
  have u : ∀ i, {a : Qb p | (V i).valuation (s - algebraMap _ _ a) < 1}.Subsingleton := fun i a x b y => by_contra fun n => by
    have := (V i).valuation.map_sub_lt y x
    rw [sub_sub_sub_cancel_left, ← map_sub, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, sub_eq_zero, ← map_inv₀] at this
    exact this.elim n (· ((c.1 i).1.2 _ (isAlgebraic_algebraMap _)))
  have f := ((Set.finite_iUnion fun i => (u i).finite).image norm).diff (t := {1})
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (f.isClosed.compl_mem_nhds fun o => o.2 rfl)] with ρ l o V' a d pl e k kv
  by_contra n
  obtain ⟨i, q, h⟩ := c.2 V' d pl n kv
  refine o ⟨⟨a, Set.mem_iUnion.2 ⟨i, ?_⟩, e⟩, l.ne⟩
  have z : T.af q (s - algebraMap _ _ a) = s - algebraMap _ _ a := by rw [map_sub, (tower_mem_fixedField_iff T _ _).1 m q trivial, T.lin.1]
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at k
  rw [Set.mem_setOf_eq, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← h, map_inv₀, z]
  exact k
end ProPGrothendieck.CurveTowers.W
