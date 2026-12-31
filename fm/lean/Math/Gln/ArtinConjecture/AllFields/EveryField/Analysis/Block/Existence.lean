import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Ordinary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.LocalValuation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.LocalReciprocity
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PlacesAboveP.DoubleCosets
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Block
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) {S : D.K.Lev}

theorem _root_.ArtinAllFields.EF.An.BlockExistence.mem_V {w w'} (e : D.K.prime w = D.K.prime w') (h : w' ∈ D.V) : w ∈ D.V := by
  obtain ⟨g, m, rfl⟩ := D.K.prime_eq_iff.1 e
  obtain ⟨a, h, rfl⟩ := h
  rw [← inv_inv g, ← D.B.place_mul, D.place_mem_V, map_mul, map_inv, D.sgn_F g (D.K_le_F m), inv_one, mul_one]; exact h

variable (𝔫) in
theorem _root_.ArtinAllFields.EF.An.BlockExistence.exists_isCompletionAt_inducedPlace (x : ArtinSoluble.GQ) : ∃ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 ∧ HasQuad 𝒦 ∧ ∃ π : ArtinAllFields.Cx.Af 𝔫.K →+* 𝒦,
    BlockExistence.IsCompletionAt π (FieldType₂.under 𝔫.fld (D.B.toZ.inducedPlace x)) ∧ ∀ y : 𝔫.fld, (π (algebraMap 𝔫.K _ y) : PadicAlgCl p) = D.B.j (x y) := by
  obtain ⟨𝒦, d, q, fix⟩ : ∃ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 ∧ HasQuad 𝒦 ∧ ∀ s, s ∈ 𝒦.fixingSubgroup ↔ D.B.toZ.loc x s ∈ 𝔫.fld.fixingSubgroup := by
    refine ⟨D.B.fld D.K.K (ArtinSoluble.ofAbsGaloisRat p x), inferInstance, inferInstance, fun s => ?_⟩
    rw [D.B.fixingSubgroup_fld]
    show D.B.dec _ s ∈ D.K.G ↔ _
    rw [D.B.dec_apply, D.B.dec₀_eq, ← D.B.toZ.dec_mul_left, one_mul, D.B.toZ.dec_apply, BlockExistence.mem_G 𝔫, ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]
  obtain ⟨E, h⟩ := ArtinSoluble.X.PlacesAboveP₂.DoubleCosetPlaces.exists_completionIso fix
  rw [D.B.j_eq]
  exact ⟨𝒦, d, q, _, BlockExistence.IsCompletionAt.of_equiv (K := 𝔫.fld) E h.homeo.continuous, h.eq⟩

variable (𝔫) in
theorem _root_.ArtinAllFields.EF.An.BlockExistence.exists_isCpl_under_fld (g : ArtinSoluble.𝔾 p) : ∃ (P : _) (π : ArtinAllFields.Cx.Af 𝔫.K →+* D.B.fld D.K.K g), D.K.prime (.ofQ p P) = D.K.prime (D.B.place g) ∧
    BlockExistence.IsCompletionAt π (FieldType₂.under 𝔫.fld P) ∧ ∀ y : 𝔫.fld, (π (algebraMap 𝔫.K _ y) : PadicAlgCl p) = D.B.j (ArtinSoluble.toAbsoluteGalois p g y.1) := by
  have fix (s) : s ∈ (D.B.fld D.K.K g).fixingSubgroup ↔ D.B.toZ.loc (ArtinSoluble.toAbsoluteGalois p g) s ∈ 𝔫.fld.fixingSubgroup := by
    rw [D.B.fixingSubgroup_fld]
    show D.B.dec _ s ∈ D.K.G ↔ _
    rw [BlockExistence.mem_G 𝔫, D.B.dec_apply, D.B.dec₀_eq, map_mul, map_mul, map_inv, D.B.toZ.toAbsoluteGalois_decomposition_eq_local, ← D.B.toZ.loc_mul_left, one_mul]
  have fd : FiniteDimensional ℚ_[p] (D.B.fld D.K.K g) := inferInstance
  generalize D.B.fld D.K.K g = 𝒦 at *
  obtain ⟨E, h⟩ := ArtinSoluble.X.PlacesAboveP₂.DoubleCosetPlaces.exists_completionIso fix
  rw [D.B.j_eq]
  refine ⟨D.B.toZ.inducedPlace (ArtinSoluble.toAbsoluteGalois p g), _, D.K.prime_eq_iff.2 ⟨(ArtinSoluble.ofAbsGaloisRat p (ArtinSoluble.toAbsoluteGalois p g))⁻¹ * g, (BlockExistence.mem_G 𝔫).2 ?_, ?_⟩, BlockExistence.IsCompletionAt.of_equiv (K := 𝔫.fld) E h.homeo.continuous, h.eq⟩
  · rw [map_mul, map_inv, ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat, inv_mul_cancel]; exact one_mem _
  · rw [D.B.place_eq, mul_smul, smul_inv_smul, ← D.B.toZ.place_mul, one_mul]; rfl

theorem _root_.ArtinAllFields.EF.An.BlockExistence.prime_iff {a b} : D.K.prime (D.B.place a) = D.K.prime (D.B.place b) ↔ D.B.pr D.K.K b = D.B.pr D.K.K a := by
  rw [D.B.pr_eq_iff_place_mem_prime, D.K.prime_eq_iff]; first | rfl | simp [ArtinSoluble.Place.prime, eq_comm]

variable (D 𝔫) in
theorem nonempty : Nonempty (Block D 𝔫) := by
  have ex (u : EveryFieldAutomorphy.InV D) : ∃ v : D.B.PrimesAboveP D.K.K, D.K.prime (D.B.place v.emb) = u.1.1 := by
    obtain ⟨g, -, e⟩ := D.B.exists_place u.1.2
    exact ⟨D.B.pr _ g, by rw [← D.K.prime_place u.1.1, ← e, BlockExistence.prime_iff, Base.PrimesAboveP.prime_of_embedding_eq]⟩
  choose v hv using ex
  choose P π e c root using fun u => BlockExistence.exists_isCpl_under_fld 𝔫 (v u).emb
  replace e (u) := (e u).trans (hv u)
  choose ϖ f unif using fun u => exists_isUnif (v u).K
  obtain ⟨𝒱, wt⟩ := Weight.exists_of_wt (N := D.N) (Nat.succ_pos _) (w := D.h) fun i j l => by have := D.h_gap l; have := D.κ_pos; omega
  have : Finite (RankInduction₂.WildPrime D.K) := (Gal.wildLev D.K).finite_primes
  exact ⟨{
    ι := EveryFieldAutomorphy.InV D, fin := .ofFinite _, 𝒦 := fun u => (v u).K, π, ϖ, q := _, unif, 𝒱, wt, idx := .refl _
    pl := ⟨fun u => FieldType₂.under 𝔫.fld (P u), fun a b h => Subtype.ext (Subtype.ext ((e a).symm.trans ((BlockExistence.prime_eq 𝔫 h).trans (e b))))⟩
    cont := fun u => (c u).1, onto := fun u => (c u).2, ker := fun u => (c u).3, s := fun u => Gal.up u.1.1, s_eq := fun _ => rfl
    pl_eq := fun u m => (congrArg (𝔫.pl · m) (e u).symm).trans (𝔫.gen_const _ m)
    root := fun u y h => (root u y).trans (by rw [h, D.B.mem_E₀.1 (v u).emb_mem])
    eqCompletion := fun u => ⟨v u, hv u, rfl, root u⟩ }⟩
theorem set_eq : V.set = 𝔫.under D.V := by
  have key (P) {u} (e : D.K.prime (.ofQ p P) = (V.idx u).1.1) : V.pl u = FieldType₂.under 𝔫.fld P := by rw [← V.pl_eq u 0, ← e]; exact 𝔫.gen_const P 0
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun u => ?_) (Set.image_subset_iff.2 fun P h => ?_)
  · obtain ⟨x, -, e⟩ := BlockExistence.exists_inducedPlace 𝔫 D.B (V.idx u).1.2
    exact ⟨_, BlockExistence.mem_V (e.trans (D.K.prime_place _).symm) (V.idx u).2, (key _ e).symm⟩
  · have m := BlockExistence.mem_V (D.K.prime_place (D.K.prime (.ofQ p P))) h
    exact ⟨V.idx.symm ⟨⟨_, D.V_subset m⟩, m⟩, key P (by rw [Equiv.apply_symm_apply])⟩
theorem set_le : V.set ⊆ ArtinAllFields.Cx.wild p 𝔫.K := Set.range_subset_iff.2 fun u => (BlockExistence.isCpl V.toPlaces u).wild p
theorem mem_P (u) : V.pl u ∈ 𝔫.X.P ↔ V.s u = true := by rw [← V.pl_eq u 0, (𝔫.stagePlace_wild _ 0).2.1, V.s_eq, Gal.up, decide_eq_true_iff]
theorem q_eq (u) : V.q u = p ^ (V.idx u).1.1.place.resDeg D.K.G := by
  obtain ⟨x, -, e⟩ := BlockExistence.exists_inducedPlace 𝔫 D.B (V.idx u).1.2
  rw [BlockExistence.q_eq V.toPlaces 𝔫.X, ← V.pl_eq u 0, ← e, BlockExistence.resDeg_eq 𝔫, Num.pl, 𝔫.gen_const]
  exact (ArtinSoluble.C.Zeta.FunctionalEquation₂.absNorm_eq (F := 𝔫.fld) (v := D.B.toZ.inducedPlace x)).trans (by rw [D.B.toZ.char_inducedPlace])
theorem gap (i i') : V.𝒱.wt i + 1 ≠ V.𝒱.wt i' := by
  have := D.two_le_κ
  rw [V.wt]
  obtain l | rfl | l := lt_trichotomy i i' <;> first | omega | have := D.h_gap l; omega

theorem isOrd {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (deep : S.IsDeep) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (δ : Fin D.N → S.H →* Rˣ)
    (small : ∀ i h, ¬ IsUnit ((δ i h : R) - 1)) (z : V.ι → Fin D.N → Rˣ) (h : ∀ u i (g : Gal.Dec (V.idx u).1.1),
      let a : R := (δ i (S.loc (V.idx u).1.1.place g.1) ^ cond (V.s u) (1 : ℤ) (-1) : Rˣ) * algebraMap ℤ_[p] R (D.K.ε g.1 ^ (-D.h i) : ℤ_[p]ˣ)
      (g.1.1 ∈ (V.idx u).1.1.place.I → a = 1) ∧ (g.1 = Gal.frob (V.idx u).1.1 → a = z u i)) (m : ℕ) :
    V.IsOrd V.𝒱 V.k j 𝔫.X (fun i => 𝔫.chr (δ i) m) z⁻¹ := by
  have := ArtinSoluble.PComplete.of_isNilpotent (IsSt.nil (p := p) (R := R))
  refine BlockExistence.isOrd_of V.toPlaces 𝔫.X V.𝒱 V.mem_P j _ z fun u i => ?_
  obtain ⟨x, -, e⟩ := BlockExistence.exists_inducedPlace 𝔫 D.B (V.idx u).1.2
  rw [V.wt]
  exact BlockExistence.chr_unr 𝔫 e (V.pl_eq u 0) (V.set_le ⟨u, rfl⟩) (δ i) _ _ _ (h u i) m

end ArtinAllFields.EF.An.Block
