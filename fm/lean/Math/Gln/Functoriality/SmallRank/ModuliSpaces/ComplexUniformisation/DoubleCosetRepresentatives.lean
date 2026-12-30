import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.FamilyExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComponentGroupsLattices
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
def FiniteDoubleCosets₃ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D), UnitaryLift.Unr F →
  ∃ (n : ℕ) (x : Fin n → GUa F), ∀ g : GUa F, ∃ j, ∃ γ ∈ GUq F, ∃ k ∈ Kof c i, g.1 = rationalToAdelicGL₆ γ * (x j).1 * k.1
namespace DoubleCosetUniformisation
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem heckePointDescription_one_id₂ {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (S : MiddleDegreeVanishing.SG.Sh i s₀) (ok : i.Ok s₀) : MiddleDegreeVanishing.SG.HeckePointDescription S S 1 (𝟙 S.X) := by
  refine ⟨Category.id_comp _, ?_⟩
  intro Ω _ _ _ s p p' u u' x _ hR hu hu' hx
  have hd : IsUnit ((s.comp s₀) D.dis) := ok.2.2.map s
  have hi := ((MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃ k D Ω (s.comp s₀) i hd).2.2 p p' u u' hu hu').2 ⟨1, i.K.one_mem, hR⟩
  rw [Category.id_comp, hx]
  exact (S.pt_iff s u u').2 hi
theorem card_g (c : UnitarySimilitudeSetting F) : c.D.g = Fintype.card (InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) := by
  have h1 : Module.finrank ℤ c.D.O = Module.finrank ℚ F := by
    rw [← c.D.cardI, Fintype.card_congr c.emb, Embeddings.card]
  have h2 : Module.finrank ℚ F = 2 * Fintype.card (InfinitePlace F) := by
    rw [IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  have h3 : Fintype.card (UnitaryLift.EvenUnitaryIndex 2) = 4 := by simp
  rw [← c.D.rk, h1, h2, Fintype.card_prod, h3]; ring
theorem rat_mul (a b : GL (UnitaryLift.EvenUnitaryIndex 2) F) : rationalToAdelicGL₆ (a * b) = rationalToAdelicGL₆ a * rationalToAdelicGL₆ b :=
  map_mul (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) a b
theorem rat_inv (a : GL (UnitaryLift.EvenUnitaryIndex 2) F) : rationalToAdelicGL₆ a⁻¹ = (rationalToAdelicGL₆ a)⁻¹ :=
  map_inv (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) a
theorem rat_one : rationalToAdelicGL₆ (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F) = 1 := map_one (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
def dc (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) : Setoid (GUa F) where
  r g g' := ∃ γ ∈ GUq F, ∃ k ∈ Kof c i, g.1 = rationalToAdelicGL₆ γ * g'.1 * k.1
  iseqv := ⟨fun g => ⟨1, one_mem _, 1, one_mem _, by simp⟩,
    fun {g g'} ⟨γ, hγ, k, hk, e⟩ => ⟨γ⁻¹, inv_mem hγ, k⁻¹, inv_mem hk, by
      rw [e, rat_inv]; simp [mul_assoc]⟩,
    fun {g g' g''} ⟨γ, hγ, k, hk, e⟩ ⟨γ', hγ', k', hk', e'⟩ => ⟨γ * γ', mul_mem hγ hγ', k' * k, mul_mem hk' hk, by
      rw [e, e', rat_mul]; simp [mul_assoc]⟩⟩
theorem reps_of (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) {n : ℕ} {x : Fin n → GUa F}
    (h : ∀ g : GUa F, ∃ j, ∃ γ ∈ GUq F, ∃ k ∈ Kof c i, g.1 = rationalToAdelicGL₆ γ * (x j).1 * k.1) :
    ∃ (J : Type) (_ : Fintype J) (y : J → GUa F), IsReps c i y := by
  let s := dc c i
  have : Finite (Quotient s) := Finite.of_surjective (fun j => (Quotient.mk s (x j))) fun q => by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    obtain ⟨j, hj⟩ := h g
    exact ⟨j, (Quotient.sound (s := s) hj).symm⟩
  refine ⟨Quotient s, Fintype.ofFinite _, Quotient.out, fun g => ?_, fun j j' γ hγ k hk e => ?_⟩
  · exact ⟨Quotient.mk s g, (Setoid.symm' s (Quotient.mk_out (s := s) g))⟩
  · have := Quotient.sound (s := s) (a := Quotient.out j) (b := Quotient.out j') ⟨γ, hγ, k, hk, e⟩
    rwa [Quotient.out_eq, Quotient.out_eq] at this
theorem reps_equiv {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {J J' : Type} {x : J → GUa F} (h : IsReps c i x) (e : J' ≃ J) :
    IsReps c i (x ∘ e) := by
  refine ⟨fun g => ?_, fun j j' γ hγ k hk q => e.injective (h.2 _ _ γ hγ k hk q)⟩
  obtain ⟨j, r⟩ := h.1 g
  exact ⟨e.symm j, by simpa using r⟩
end DoubleCosetUniformisation
theorem uniformisation_of_finiteDoubleCosets (h : CoverUniformisation₂) (fd : FiniteDoubleCosets₃) : MiddleDegreeVanishing.SG.UniformisationWithRepresentatives₂ := by
  intro F _ _ _ c i R _ _ _ s₀ S ω o XC fC b hU hs hi hψ ok hn hr hP
  obtain ⟨n, x₀, h₀⟩ := fd F c i hU
  obtain ⟨J, _, x, hx⟩ := DoubleCosetUniformisation.reps_of c i h₀
  have ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2 := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact DoubleCosetUniformisation.card_g c)
  have t := h F c i i R s₀ S S (𝟙 _) ω o XC fC b J x ε hU hs hi hψ ok ok hn hn hr le_rfl (DoubleCosetUniformisation.heckePointDescription_one_id₂ S ok) hP hx
  rw [Category.comp_id b] at t
  obtain ⟨u, e, h1, h2, h3, h4⟩ := t
  exact ⟨ε, u, x ∘ e, DoubleCosetUniformisation.reps_equiv hx e, h1, h2, h3, h4⟩
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
def FinRed : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F →
  ∃ d : F, d ≠ 0 ∧ ∀ g : GUa F, ∃ γ ∈ GUq F, rationalToAdelicGL₆ γ * g.1 ∈ ModularityOverCMFields.PGLTwoReductionCM.BoundedDenominatorMatrices F (UnitaryLift.EvenUnitaryIndex 2) d
namespace DoubleCosetUniformisation
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def lat (c : UnitarySimilitudeSetting F) : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) := c.eV '' (c.D.Λ : Set c.D.V)
theorem mem_lat (c : UnitarySimilitudeSetting F) (y : c.D.V) : c.eV y ∈ lat c ↔ y ∈ c.D.Λ := c.eV.injective.mem_set_image
theorem lat_zero (c : UnitarySimilitudeSetting F) : (0 : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ lat c := ⟨0, c.D.Λ.zero_mem, map_zero _⟩
theorem lat_add {c : UnitarySimilitudeSetting F} {y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : y ∈ lat c) (h' : y' ∈ lat c) : y + y' ∈ lat c := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨z', hz', rfl⟩ := h'
  exact ⟨z + z', c.D.Λ.add_mem hz hz', map_add _ _ _⟩
theorem lat_neg {c : UnitarySimilitudeSetting F} {y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : y ∈ lat c) : -y ∈ lat c := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨-z, c.D.Λ.neg_mem hz, map_neg _ _⟩
theorem inv_vec (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (t : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : (g⁻¹).val *ᵥ (g.val *ᵥ t) = t := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
theorem vec_inv (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (t : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : g.val *ᵥ ((g⁻¹).val *ᵥ t) = t := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
def lvW (c : UnitarySimilitudeSetting F) (T : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : Subgroup (GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) where
  carrier := {g | (∀ y ∈ lat c, g.val *ᵥ y ∈ lat c) ∧ (∀ y ∈ lat c, (g⁻¹).val *ᵥ y ∈ lat c) ∧
    ∀ t ∈ T, g.val *ᵥ t - t ∈ lat c}
  one_mem' := ⟨fun y h => by simpa using h, fun y h => by simpa using h, fun t _ => by simpa using lat_zero c⟩
  mul_mem' := fun {a b} ha hb => by
    refine ⟨fun y h => ?_, fun y h => ?_, fun t ht => ?_⟩
    · rw [Units.val_mul, ← mulVec_mulVec]; exact ha.1 _ (hb.1 _ h)
    · rw [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec]; exact hb.2.1 _ (ha.2.1 _ h)
    · have := lat_add (ha.1 _ (hb.2.2 t ht)) (ha.2.2 t ht)
      rwa [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec, ← Units.val_mul] at this
  inv_mem' := fun {a} ha => by
    refine ⟨ha.2.1, fun y h => ?_, fun t ht => ?_⟩
    · rw [inv_inv]; exact ha.1 y h
    · have := lat_neg (ha.2.1 _ (ha.2.2 t ht))
      rwa [mulVec_sub, inv_vec, neg_sub] at this
theorem isOpen_levelSubgroup_of_finite (c : UnitarySimilitudeSetting F) {T : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (hT : T.Finite) : IsOpen (lvW c T : Set (GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := by
  have ho : IsOpen (lat c) := c.Λ_open
  have hc : IsCompact (lat c) := c.Λ_cpt
  have hv : Continuous fun p : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) × (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) => p.1.val *ᵥ p.2 :=
    (Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd
  have hi : Continuous fun p : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) × (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) => (p.1⁻¹).val *ᵥ p.2 :=
    (Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_mulVec continuous_snd
  have e1 : ∀ᶠ g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) in 𝓝 1, ∀ y ∈ lat c, g.val *ᵥ y ∈ lat c :=
    hc.eventually_forall_of_forall_eventually fun y hy => (hv.tendsto ((1 : GL _ _), y)).eventually
      (ho.mem_nhds (by simpa using hy))
  have e2 : ∀ᶠ g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) in 𝓝 1, ∀ y ∈ lat c, (g⁻¹).val *ᵥ y ∈ lat c :=
    hc.eventually_forall_of_forall_eventually fun y hy => (hi.tendsto ((1 : GL _ _), y)).eventually
      (ho.mem_nhds (by simpa using hy))
  have e3 : ∀ᶠ g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) in 𝓝 1, ∀ t ∈ T, g.val *ᵥ t - t ∈ lat c := by
    refine (Filter.eventually_all_finite hT).2 fun t _ => ?_
    have hs : Continuous fun g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => g.val *ᵥ t - t :=
      (Units.continuous_val.matrix_mulVec continuous_const).sub continuous_const
    exact (hs.tendsto 1).eventually (ho.mem_nhds (by simpa using lat_zero c))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [e1, e2, e3] with g a b d
  exact ⟨a, b, d⟩
def lvT (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  Set.range (fun j => c.eV ((i.n : ℚ)⁻¹ • c.D.e j)) ∪ Set.range (fun s => c.eV (i.x s))
theorem levelVectorSet_finite (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) : (lvT c i).Finite :=
  (Set.finite_range _).union (Set.finite_range _)
theorem le_K (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) : (lvW c (lvT c i)).comap (GUa F).subtype ≤ Kof c i := by
  intro k hk
  have act : ∀ y, c.eV (c.eG.symm k • y) = k.1.val *ᵥ c.eV y := fun y => by
    rw [c.groupEquiv_smul, MulEquiv.apply_symm_apply]
  have hs : ∀ y, c.eV y ∈ lvT c i → c.eG.symm k • y - y ∈ c.D.Λ := fun y hy => by
    rw [← mem_lat, map_sub, act]; exact hk.2.2 _ hy
  refine Subgroup.mem_map.2 ⟨c.eG.symm k, ?_, by simp⟩
  refine ⟨fun y => ⟨fun h => ?_, fun h => ?_⟩, fun j => hs _ (.inl ⟨j, rfl⟩), fun s => hs _ (.inr ⟨s, rfl⟩)⟩
  · have := hk.2.1 _ ((mem_lat c _).2 h)
    rw [act] at this
    rw [← mem_lat]
    simpa [inv_vec] using this
  · rw [← mem_lat, act]; exact hk.1 _ ((mem_lat c _).2 h)
end DoubleCosetUniformisation
theorem finiteDoubleCosets_of_compact_reduction₂ (h : FinRed) : FiniteDoubleCosets₃ := by
  intro F _ _ _ c i hU
  obtain ⟨d, d0, hd⟩ := h F hU
  obtain ⟨R, hR, hc⟩ := ModularityOverCMFields.PGLTwoReductionCM.reps (GUa F).subtype (Kof c i) (DoubleCosetUniformisation.lvW c (DoubleCosetUniformisation.lvT c i))
    (DoubleCosetUniformisation.isOpen_levelSubgroup_of_finite c (DoubleCosetUniformisation.levelVectorSet_finite c i)) (DoubleCosetUniformisation.le_K c i) (ModularityOverCMFields.PGLTwoReductionCM.isCompact_CB₂ (ι := UnitaryLift.EvenUnitaryIndex 2) d0)
  obtain ⟨n, f, -, hf⟩ := hR.fin_param
  refine ⟨n, f, fun g => ?_⟩
  obtain ⟨γ, hγ, hm⟩ := hd g
  have hg : rationalToAdelicGL₆ γ * g.1 ∈ GUa F := mul_mem (NegativeFrameRationalAction.rat_mem ⟨γ, hγ⟩) g.2
  obtain ⟨r, hr, k, hk, e⟩ := hc ⟨_, hg⟩ hm
  rw [← hf] at hr
  obtain ⟨j, rfl⟩ := hr
  refine ⟨j, γ⁻¹, inv_mem hγ, k, hk, ?_⟩
  have e' : rationalToAdelicGL₆ γ * g.1 = (f j).1 * k.1 := congrArg Subtype.val e
  rw [DoubleCosetUniformisation.rat_inv, mul_assoc, ← e', inv_mul_cancel_left]
theorem double_coset_uniformisation_of_inputs (ui : UnIff) (us : UniformisationSurjective₄) (ue : UniformisationExists₃) (ar : ComponentGroupArithmeticWithTorsion) (ph : PhiIn) (fr : FinRed) : MiddleDegreeVanishing.SG.UniformisationWithRepresentatives₂ :=
  uniformisation_of_finiteDoubleCosets (uniformisation_on_component_of_inputs ui us ue MiddleDegreeVanishing.SG.Done.entry MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃ ar ph) (finiteDoubleCosets_of_compact_reduction₂ fr)
end MiddleDegreeVanishing
end
end
