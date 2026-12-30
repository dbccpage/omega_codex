import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem eig_in_pieces {K V J X : Type} [Field K] [AddCommGroup V] [Module K V] (T : J → Module.End K V)
    (P : X → Submodule K V) (μ : X → J → K) (hP : ∀ x, ∀ z ∈ P x, ∀ j, T j z = μ x j • z) (ν : J → K)
    (z : V) (h0 : z ≠ 0) (hz : ∀ j, T j z = ν j • z) (s : Finset X) (hs : z ∈ ⨆ x ∈ s, P x) :
    ∃ x ∈ s, ∀ j, μ x j = ν j := by
  induction s using Finset.induction_on with
  | empty => simp at hs; exact absurd hs h0
  | insert y s _ ih =>
    by_cases hy : ∀ j, μ y j = ν j
    · exact ⟨y, Finset.mem_insert_self _ _, hy⟩
    · obtain ⟨j, hj⟩ := not_forall.1 hy
      rw [Finset.iSup_insert, Submodule.mem_sup] at hs
      obtain ⟨p, hp, q, hq, rfl⟩ := hs
      have stab : ∀ f ∈ ⨆ x ∈ s, P x, T j f ∈ ⨆ x ∈ s, P x := by
        have : (⨆ x ∈ s, P x) ≤ (⨆ x ∈ s, P x).comap (T j) := iSup₂_le fun x hx f hf => by
          rw [Submodule.mem_comap, hP x f hf j]
          exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx hf))
        exact fun f hf => this hf
      have e : (ν j - μ y j) • (p + q) = T j q - μ y j • q := by
        have := hz j
        rw [map_add, hP y p hp j] at this
        rw [sub_smul, ← this]
        simp only [smul_add]; abel
      have hne : ν j - μ y j ≠ 0 := sub_ne_zero.2 (Ne.symm hj)
      have hmem : p + q ∈ ⨆ x ∈ s, P x := by
        have h1 : (ν j - μ y j) • (p + q) ∈ ⨆ x ∈ s, P x := by
          rw [e]; exact sub_mem (stab q hq) (Submodule.smul_mem _ _ hq)
        exact (Submodule.smul_mem_iff _ hne).1 h1
      obtain ⟨x, hx, hμ⟩ := ih hmem
      exact ⟨x, Finset.mem_insert_of_mem hx, hμ⟩

namespace Ctx
variable (c : Ctx)

lemma generic_conj_iso {l a : ℕ} [Fact l.Prime] (H : Subgroup G) (X : GL (Fin a) (Ol l)) (r : Rep a (Ol l)) :
    AutomorphyLiftingStatement.Iso H (gen (cj X r)) (gen r) := by
  refine ⟨(Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X)⁻¹, fun h _ => ?_⟩
  simp [gen, cj, map_mul, map_inv, mul_assoc]

lemma trace_generic_eq_trace_constituent (k : c.κ) (x : c.X0 k) (g : G) :
    (gen (c.rr k x) g).val.trace = (gen ((c.𝒜 k).r x.1) g).val.trace := trace_generic_conj _ _ _

lemma good_of_split₂ {P : Ideal Zb} {w : Pl c.L} (hw : Ov w P) (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P)
    (hs : loc c.F P ≤ Gal c.L) : Gd c.F c.T w := by
  intro P' hP'
  have hLF : Gal c.L ≤ Gal c.F := Gal_anti c.res.cm.le
  obtain ⟨s, hsL, rfl⟩ := (c.galConj c.L).1 w P P' hw hP'
  refine ⟨S1.out_same hO ⟨s, hLF hsL, rfl⟩, fun g hg => ?_⟩
  have hg1 : g • s • P = s • P := mem_Dec.1 (Subgroup.mem_inf.1 hg).1
  have h1 : s⁻¹ * g * s ∈ loc c.F P := by
    refine Subgroup.mem_inf.2 ⟨mem_Dec.2 ?_, mul_mem (mul_mem (inv_mem (hLF hsL)) (Subgroup.mem_inf.1 hg).2) (hLF hsL)⟩
    rw [mul_smul, mul_smul, hg1, inv_smul_smul]
  have := mul_mem (mul_mem hsL (hs h1)) (inv_mem hsL)
  simpa [mul_assoc] using this

lemma unram_r (k : c.κ) (x : c.X0 k) {P : Ideal Zb} (hP : P.IsMaximal) (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P) :
    Unram c.L P ((c.𝒜 k).r x.1) := by
  by_cases hs : loc c.F P ≤ Gal c.L
  · obtain ⟨w, hw⟩ : ∃ w : Pl c.L, (PolarisedDeformation.pt c.L P hP).v = w := ⟨_, rfl⟩
    have hov : Ov w P := hw ▸ UnitaryFormTowers.liesOver_place₂ hP
    have hgd := c.good_of_split₂ hov hO hs
    refine ((c.𝒜 k).sph x.1 w P hgd hov ?_).1
    obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.baseLevelPieceCoords_ne_bot_iff k x.1).1 (c.baseLevelPieceCoords_ne_bot k x))
    refine (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, ?_⟩, h0⟩
    exact SphericalAtGoodPlaces.S_le_Iso' c.D (c.𝒜 k) (c.admissible_empty_level _) hgd (fun w' h => absurd h (Finset.notMem_empty w')) hf.2
  · exact (c.𝒜 k).inert x.1 P hP hO hs

end Ctx

theorem m0Base (c : Ctx) : M0Base c := by
  intro k (x : c.X0 k)
  refine ⟨c.pointRep_mem_lifts k x, fun s hs hsL g hg => ?_, fun P hP hO _ g hg => ?_⟩
  · show _ * (gen (c.rr k x) _).val.trace = (gen (c.rr k x) _).val.trace
    rw [c.trace_generic_eq_trace_constituent k x, c.trace_generic_eq_trace_constituent k x]
    exact (c.𝒜 k).pol x.1 s hs hsL g hg
  · show c.rr k x g = 1
    have := c.unram_r k x hP hO g hg
    simp [Ctx.rr, cj, this]

theorem baseLevelOccurrence₂ (c : Ctx) : BaseLevelOccurrence c := by
  intro k
  refine ⟨fun z => ⟨z.1, (c.baseLevelPieceCoords_ne_bot_iff k z.1).1 (c.baseLevelPieceCoords_ne_bot k z), Ctx.generic_conj_iso _ _ _⟩, fun x ho hcg => ?_⟩
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.baseLevelPieceCoords_ne_bot_iff k x).2 ho)
  have hfix := (c.pieces0 k).1 x (c.close_of_cg k x hcg) z hz
  have hr : z ∈ LinearMap.range (Matrix.toLin' ((c.e0 k).map (io c.E))) :=
    ⟨z, by rw [Matrix.toLin'_apply]; exact hfix⟩
  obtain ⟨y, hy, hμ⟩ := eig_in_pieces (fun j => Matrix.toLin' ((c.T0 k j).map (io c.E))) (c.BaseLevelPieceCoords k) (c.μ0 k)
    (fun x z hz j => by rw [Matrix.toLin'_apply]; exact c.mulVec_eq_smul_of_mem_baseLevelPieceCoords k x z hz j) (c.μ0 k x) z h0
    (fun j => by rw [Matrix.toLin'_apply]; exact c.mulVec_eq_smul_of_mem_baseLevelPieceCoords k x z hz j) _ ((c.pieces0 k).2 hr)
  let y' : c.X0 k := ⟨y, hy⟩
  refine ⟨y', ?_⟩
  show AutomorphyLiftingStatement.Iso (Gal c.L) (gen (c.rr k y')) (gen ((c.𝒜 k).r x))
  have htr : Continuous fun M : Matrix (Fin c.a) (Fin c.a) (Ql c.l) => M.trace := continuous_id.matrix_trace
  have hE : Set.EqOn (fun g => (gen ((c.𝒜 k).r y) g).val.trace) (fun g => (gen ((c.𝒜 k).r x) g).val.trace)
      (Gal c.L : Set G) := by
    refine Set.EqOn.of_subset_closure (s := c.GoodGeometricFrobenius) ?_ (htr.comp_continuousOn ((c.𝒜 k).cont y).2)
      (htr.comp_continuousOn ((c.𝒜 k).cont x).2) c.goodGeometricFrobenius_subset_gal c.gal_subset_closure_goodGeometricFrobenius
    rintro _ ⟨j, rfl⟩
    exact hμ j
  have e : ∀ g ∈ Gal c.L, (gen (c.rr k y') g).val.trace = (gen ((c.𝒜 k).r x) g).val.trace := fun g hg => by
    rw [c.trace_generic_eq_trace_constituent k y']; exact hE hg
  have h1 : IsHom (Gal c.L) (gen (c.rr k y')) := by
    have := (c.pointRep_mem_lifts k y').1
    exact this.1.gen
  have h2 : IsHom (Gal c.L) (gen ((c.𝒜 k).r x)) := ((c.𝒜 k).cont x).1.gen
  have i1 : Irr (Gal c.L) (gen (c.rr k y')) := c.irrGen c.l c.a (Gal c.L) c.ρb _ (c.pointRep_mem_lifts k y') c.irreducible_residual_restrict
  exact brauer_nesbitt c.apos h1 h2 i1 (PolarisedDeformation.ka.irr_of_tr c.apos h2 h1 i1 fun g hg => (e g hg).symm) e

end
end TameTaylorWilesSystems.TaylorWilesLevels
