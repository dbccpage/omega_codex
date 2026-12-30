import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.IrreducibleFactor
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.ComponentStatements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.IwasawaDecomposition
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.RegularElements
section
open scoped InnerProductSpace
open Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.UnitaryProductComponents
open LocalHarmonicAnalysis SymplecticTransfer
open ContinuousLinearMap (adjoint)
theorem ex_sep_aux {B : Type} (n : ℕ) : ∀ (T : Submodule ℂ (B → ℂ)) [FiniteDimensional ℂ T], Module.finrank ℂ T = n →
    ∃ t : Finset B, ∀ f ∈ T, (∀ b ∈ t, f b = 0) → f = 0 := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T _ h
    by_cases e : T = ⊥
    · exact ⟨∅, fun f hf _ => by subst e; simpa using hf⟩
    obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 e
    obtain ⟨b, hb⟩ := Function.ne_iff.1 f0
    let ev : (B → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj b
    have lt : T ⊓ LinearMap.ker ev < T := lt_of_le_of_ne inf_le_left fun e' => hb (by
      have : f ∈ T ⊓ LinearMap.ker ev := by rw [e']; exact hf
      exact this.2)
    have l2 := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨t, ht⟩ := ih _ (h ▸ l2) (T ⊓ LinearMap.ker ev) rfl
    exact ⟨insert b t, fun g hg h0 => ht g ⟨hg, h0 b (Finset.mem_insert_self ..)⟩
      fun c hc => h0 c (Finset.mem_insert_of_mem hc)⟩
theorem ex_sep {B : Type} (T : Submodule ℂ (B → ℂ)) [FiniteDimensional ℂ T] :
    ∃ t : Finset B, ∀ f ∈ T, (∀ b ∈ t, f b = 0) → f = 0 := ex_sep_aux _ T rfl
def Sep {A B C : Type} (s : A → B → C) (Ta : Submodule ℂ (A → ℂ)) (Tb : Submodule ℂ (B → ℂ)) :
    Submodule ℂ (C → ℂ) where
  carrier := {f | (∀ a, (fun b => f (s a b)) ∈ Tb) ∧ ∀ b, (fun a => f (s a b)) ∈ Ta}
  zero_mem' := ⟨fun _ => Tb.zero_mem, fun _ => Ta.zero_mem⟩
  add_mem' := fun h h' => ⟨fun a => Tb.add_mem (h.1 a) (h'.1 a), fun b => Ta.add_mem (h.2 b) (h'.2 b)⟩
  smul_mem' := fun c _ h => ⟨fun a => Tb.smul_mem c (h.1 a), fun b => Ta.smul_mem c (h.2 b)⟩
theorem sep_fd {A B C : Type} (s : A → B → C) (hs : ∀ c, ∃ a b, s a b = c) (Ta : Submodule ℂ (A → ℂ))
    (Tb : Submodule ℂ (B → ℂ)) [FiniteDimensional ℂ Ta] [FiniteDimensional ℂ Tb] :
    FiniteDimensional ℂ (Sep s Ta Tb) := by
  obtain ⟨t, ht⟩ := ex_sep Tb
  let Φ : Sep s Ta Tb →ₗ[ℂ] (t → Ta) :=
    { toFun := fun f b => ⟨fun a => f.1 (s a b.1), f.2.2 b.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective Φ ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (funext fun c => ?_))
  obtain ⟨a, b, rfl⟩ := hs c
  have := ht _ (f.2.1 a) fun b hb => congrFun (congrArg Subtype.val (congrFun e ⟨b, hb⟩)) a
  exact congrFun this b
section co
variable {H G : Type} [Group H] [Group G] [TopologicalSpace G] (σ : URep G) (a : H →* G)
def MatrixCoefficientSpan₂ (F : Submodule ℂ σ.E) : Submodule ℂ (H → ℂ) :=
  Submodule.span ℂ (Set.range fun p : σ.E × F => fun h => ⟪p.1, σ.ρ (a h) p.2⟫_ℂ)
theorem cs_fd (F : Submodule ℂ σ.E) [FiniteDimensional ℂ F] (hF : ∀ h, ∀ x ∈ F, σ.ρ (a h) x ∈ F) :
    FiniteDimensional ℂ (MatrixCoefficientSpan₂ σ a F) := by
  let Ah : H → Module.End ℂ F := fun h => (σ.ρ (a h)).toLinearEquiv.toLinearMap.restrict (hF h)
  let Ψ : Module.Dual ℂ (Module.End ℂ F) →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun φ h => φ (Ah h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Ψ) (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨y, f⟩, rfl⟩
  exact ⟨(innerSL ℂ y).toLinearMap ∘ₗ F.subtype ∘ₗ LinearMap.applyₗ f, rfl⟩
def VectorsWithCoefficientsIn (T : Submodule ℂ (H → ℂ)) : Submodule ℂ σ.E where
  carrier := {v | ∀ y, (fun h => ⟪y, σ.ρ (a h) v⟫_ℂ) ∈ T}
  zero_mem' := fun y => by
    have := T.zero_mem
    convert this using 1
    funext h; simp
  add_mem' := fun {u v} hu hv y => by
    have := T.add_mem (hu y) (hv y)
    convert this using 1
    funext h; simp
  smul_mem' := fun c v hv y => by
    have := T.smul_mem c (hv y)
    convert this using 1
    funext h; simp
theorem isClosed_Cf (T : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ T] : IsClosed (VectorsWithCoefficientsIn σ a T : Set σ.E) := by
  have : (VectorsWithCoefficientsIn σ a T : Set σ.E) = ⋂ y, (fun v h => ⟪y, σ.ρ (a h) v⟫_ℂ) ⁻¹' (T : Set (H → ℂ)) := by
    ext v; simp [VectorsWithCoefficientsIn]
  rw [this]
  exact isClosed_iInter fun y => T.closed_of_finiteDimensional.preimage
    (continuous_pi fun h => continuous_const.inner (σ.ρ (a h)).continuous)
theorem apply_mem_Cf_of_commute {T : Submodule ℂ (H → ℂ)} (B : σ.E →L[ℂ] σ.E) (hB : ∀ h x, B (σ.ρ (a h) x) = σ.ρ (a h) (B x)) {v}
    (hv : v ∈ VectorsWithCoefficientsIn σ a T) : B v ∈ VectorsWithCoefficientsIn σ a T := fun y => by
  have := hv (adjoint B y)
  convert this using 1
  funext h
  rw [ContinuousLinearMap.adjoint_inner_left, hB]
theorem inner_rho (g : G) (y x : σ.E) : ⟪y, σ.ρ g x⟫_ℂ = ⟪σ.ρ g⁻¹ y, x⟫_ℂ := by
  rw [← (σ.ρ g).inner_map_map (σ.ρ g⁻¹ y) x, ← (ur σ).mul, mul_inv_cancel, (ur σ).one]
end co
theorem exists_irreducible_of_finiteDimensional_inf {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H) (W L : Submodule ℂ π.E) (hW : π.IsClosedInvariant W)
    [FiniteDimensional ℂ (W ⊓ L : Submodule ℂ π.E)] (h0 : W ⊓ L ≠ ⊥)
    (hB : ∀ V (hV : π.IsClosedInvariant V), haveI := hV.hop; ∀ y ∈ L, V.starProjection y ∈ L) : ∃ V ≤ W, π.IrrSub V := by
  classical
  have ex : ∃ k, ∃ V ≤ W, π.IsClosedInvariant V ∧ V ⊓ L ≠ ⊥ ∧ Module.finrank ℂ (V ⊓ L : Submodule ℂ π.E) = k :=
    ⟨_, W, le_rfl, hW, h0, rfl⟩
  obtain ⟨V, VW, hV, V0, Vk⟩ := Nat.find_spec ex
  have fdV : FiniteDimensional ℂ (V ⊓ L : Submodule ℂ π.E) :=
    Submodule.finiteDimensional_of_le (inf_le_inf_right _ VW)
  have mn : ∀ V' ≤ V, π.IsClosedInvariant V' → V' ⊓ L ≠ ⊥ → V' ⊓ L = V ⊓ L := fun V' le h h0 =>
    Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le)
      (Vk ▸ Nat.find_min' ex ⟨V', le.trans VW, h, h0, rfl⟩)
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 V0
  have cV := UnitaryContinuousRep.cyc_le hV hv.1
  refine ⟨π.cyc v, cV.trans VW, π.cyc_ci v, (Submodule.ne_bot_iff _).2 ⟨v, π.mem_cyc v, v0⟩, fun V' le h => ?_⟩
  have := h.hop
  by_cases z : V'.starProjection v = 0
  · have := (UnitaryContinuousRep.cyc_le h.orth ((Submodule.starProjection_apply_eq_zero_iff _).1 z))
    exact .inl (eq_bot_iff.2 ((le_inf le_rfl (le.trans this)).trans (V'.inf_orthogonal_eq_bot).le))
  · have := mn V' (le.trans cV) h ((Submodule.ne_bot_iff _).2 ⟨_, ⟨V'.starProjection_apply_mem v,
      hB _ h v hv.2⟩, z⟩)
    exact .inr (le_antisymm le (UnitaryContinuousRep.cyc_le h (this.ge hv).1))
end AutomorphicTensorProduct.UnitaryProductComponents
end
end
section
open scoped InnerProductSpace
open Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.UnitaryProductComponents
open LocalHarmonicAnalysis SymplecticTransfer
section main
variable {I : Type} [Fintype I] [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
theorem comm_single {x : ∀ i, G i} {j : I} (hx : x j = 1) (g : G j) :
    x * MonoidHom.mulSingle G j g = MonoidHom.mulSingle G j g * x := by
  funext i
  by_cases h : i = j
  · subst h; simp [hx]
  · simp [Pi.mulSingle_eq_of_ne h]
variable [IsTopologicalGroup (∀ i, G i)] [LocallyCompactSpace (∀ i, G i)] [T2Space (∀ i, G i)]
  [SecondCountableTopology (∀ i, G i)]
abbrev fR (X : URep (∀ i, G i)) (j : I) : UnitaryContinuousRep (G j) :=
  (ur X).comp (MonoidHom.mulSingle G j) (continuous_mulSingle (A := G) j)
theorem ex_irr {K : ∀ i, Subgroup (G i)} (hA : Adm (∀ i, G i) (Subgroup.pi Set.univ K))
    (hc : IsCompact ((Subgroup.pi Set.univ K : Subgroup (∀ i, G i)) : Set (∀ i, G i))) (X : URep (∀ i, G i)) (j : I) :
    ∃ V, (fR X j).IrrSub V := by
  set Kp : Subgroup (∀ i, G i) := Subgroup.pi Set.univ K with hKp
  obtain ⟨u, u0, hu⟩ := GlobalFlathSymplectic.ex_kf X Kp hc
  let F : Submodule ℂ X.E := Submodule.span ℂ ((fun k => X.ρ k u) '' (Kp : Set (∀ i, G i)))
  haveI : FiniteDimensional ℂ F := hu
  have uF : u ∈ F := Submodule.subset_span ⟨1, Kp.one_mem, by simp [(ur X).one u]⟩
  have Fst : ∀ k ∈ Kp, ∀ x ∈ F, X.ρ k x ∈ F := fun k hk x hx => by
    have : F ≤ F.comap (X.ρ k).toLinearEquiv.toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨k', h', rfl⟩
      exact Submodule.subset_span ⟨k * k', Kp.mul_mem hk h', (ur X).mul _ _ _⟩)
    exact this hx
  have sK : ∀ g ∈ K j, MonoidHom.mulSingle G j g ∈ Kp := fun g hg i _ => by
    by_cases h : i = j
    · subst h; simpa using hg
    · simpa [Pi.mulSingle_eq_of_ne h] using (K i).one_mem
  let aj : K j →* (∀ i, G i) := (MonoidHom.mulSingle G j).comp (K j).subtype
  let K' : Subgroup (∀ i, G i) := Kp ⊓ (Pi.evalMonoidHom G j).ker
  let a' : K' →* (∀ i, G i) := K'.subtype
  have k1 : ∀ b : K', (b.1 : ∀ i, G i) j = 1 := fun b => b.2.2
  have fj : FiniteDimensional ℂ (MatrixCoefficientSpan₂ X aj F) := cs_fd X aj F fun h x hx => Fst _ (sK _ h.2) x hx
  have f' : FiniteDimensional ℂ (MatrixCoefficientSpan₂ X a' F) := cs_fd X a' F fun h x hx => Fst _ h.2.1 x hx
  let V := VectorsWithCoefficientsIn X a' (MatrixCoefficientSpan₂ X a' F)
  let L := VectorsWithCoefficientsIn X aj (MatrixCoefficientSpan₂ X aj F)
  have hV : (fR X j).IsClosedInvariant V := ⟨isClosed_Cf X a' _, fun g x hx => apply_mem_Cf_of_commute X a' ((ur X).L (MonoidHom.mulSingle G j g))
    (fun h y => by
      show X.ρ _ (X.ρ _ y) = X.ρ _ (X.ρ _ y)
      have e : (h.1 : ∀ i, G i) * MonoidHom.mulSingle G j g = MonoidHom.mulSingle G j g * h.1 := comm_single (k1 h) g
      rw [← (ur X).mul, ← (ur X).mul]
      exact congrArg (fun z => X.ρ z y) e.symm) hx⟩
  let s : K j → K' → Kp := fun a b => ⟨aj a * b.1, Kp.mul_mem (sK _ a.2) b.2.1⟩
  have hs : ∀ c, ∃ a b, s a b = c := fun c => by
    have h1 : c.1 j ∈ K j := c.2 j trivial
    refine ⟨⟨_, h1⟩, ⟨(aj ⟨_, h1⟩)⁻¹ * c.1, Kp.mul_mem (Kp.inv_mem (sK _ h1)) c.2, ?_⟩, Subtype.ext ?_⟩
    · simp [aj]
    · simp [s]
  haveI := sep_fd s hs (MatrixCoefficientSpan₂ X aj F) (MatrixCoefficientSpan₂ X a' F)
  obtain ⟨W, fW, hW⟩ := (hA X).2.1 (Sep s (MatrixCoefficientSpan₂ X aj F) (MatrixCoefficientSpan₂ X a' F)) inferInstance
  have le : V ⊓ L ≤ W := fun v hv => hW v fun y => ⟨fun a => by
      have := hv.1 (X.ρ (aj a)⁻¹ y)
      convert this using 1
      funext b
      show ⟪y, X.ρ (aj a * b.1) v⟫_ℂ = _
      rw [(ur X).mul, inner_rho]
      rfl, fun b => by
      have := hv.2 (X.ρ (b.1)⁻¹ y)
      convert this using 1
      funext a
      show ⟪y, X.ρ (aj a * b.1) v⟫_ℂ = _
      have e : (b.1 : ∀ i, G i) * aj a = aj a * b.1 := comm_single (k1 b) a.1
      rw [← e, (ur X).mul, inner_rho]⟩
  haveI : FiniteDimensional ℂ (V ⊓ L : Submodule ℂ X.E) := Submodule.finiteDimensional_of_le le
  have n0 : V ⊓ L ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨u, ⟨fun y => Submodule.subset_span ⟨(y, ⟨u, uF⟩), rfl⟩,
    fun y => Submodule.subset_span ⟨(y, ⟨u, uF⟩), rfl⟩⟩, u0⟩
  obtain ⟨V₀, -, h⟩ := exists_irreducible_of_finiteDimensional_inf (fR X j) V L hV n0 fun V' hV' y hy => by
    haveI := hV'.hop
    exact apply_mem_Cf_of_commute X aj _ (fun h x => hV'.proj h.1 x) hy
  exact ⟨V₀, h⟩
theorem iso_of (X : URep (∀ i, G i)) (j : I) {V} (h : (fR X j).IrrSub V) :
    (⨆ T ∈ BoundedIntertwiners h.irreducibleSubrep (fR X j) (MonoidHom.id _), LinearMap.range T.toLinearMap).topologicalClosure = ⊤ := by
  set N : Submodule ℂ X.E := ⨆ T ∈ BoundedIntertwiners h.irreducibleSubrep (fR X j) (MonoidHom.id _), LinearMap.range T.toLinearMap with hN
  have st : ∀ x, (∀ T ∈ BoundedIntertwiners h.irreducibleSubrep (fR X j) (MonoidHom.id _), ∀ u, X.ρ x (T u) ∈ N) → ∀ y ∈ N.topologicalClosure,
      X.ρ x y ∈ N.topologicalClosure := fun x hx y hy => by
    have l1 : N ≤ N.topologicalClosure.comap ((ur X).L x).toLinearMap :=
      iSup₂_le fun T hT => by
        rintro _ ⟨u, rfl⟩
        exact N.le_topologicalClosure (hx T hT u)
    exact Submodule.topologicalClosure_minimal _ l1
      ((Submodule.isClosed_topologicalClosure _).preimage ((ur X).L x).continuous) hy
  have mem : ∀ T ∈ BoundedIntertwiners h.irreducibleSubrep (fR X j) (MonoidHom.id _), ∀ u, T u ∈ N := fun T hT u =>
    Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem hT ⟨u, rfl⟩)
  have s1 : ∀ g, ∀ T ∈ BoundedIntertwiners h.irreducibleSubrep (fR X j) (MonoidHom.id _), ∀ u, X.ρ (MonoidHom.mulSingle G j g) (T u) ∈ N :=
    fun g T hT u => by
      have := hT g u
      exact (congrArg (· ∈ N) this).mp (mem T hT _)
  have s2 : ∀ x : (∀ i, G i), x j = 1 → ∀ T ∈ BoundedIntertwiners h.irreducibleSubrep (fR X j) (MonoidHom.id _), ∀ u, X.ρ x (T u) ∈ N :=
    fun x hx T hT u => mem (((ur X).L x).comp T) (fun g v => by
      show X.ρ x (T _) = X.ρ _ (X.ρ x (T v))
      rw [hT g v]
      have e := comm_single hx g
      show X.ρ x (X.ρ _ (T v)) = _
      rw [← (ur X).mul, ← (ur X).mul]
      exact congrArg (fun z => X.ρ z (T v)) e) u
  have inv : ∀ x : (∀ i, G i), ∀ y ∈ N.topologicalClosure, X.ρ x y ∈ N.topologicalClosure := fun x y hy => by
    have e : x = MonoidHom.mulSingle G j (x j) * Function.update x j 1 := by
      funext i
      by_cases c : i = j
      · subst c; simp
      · simp [Pi.mulSingle_eq_of_ne c, Function.update_of_ne c]
    rw [e, (ur X).mul]
    exact st _ (s1 _) _ (st _ (s2 _ (by simp)) _ hy)
  refine (X.irr _ (Submodule.isClosed_topologicalClosure _) inv).resolve_left fun z => ?_
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  have m := mem (V.subtypeL) (fun g u => rfl) ⟨v, hv⟩
  have := N.le_topologicalClosure m
  rw [z] at this
  exact v0 this
end main
end AutomorphicTensorProduct.UnitaryProductComponents
namespace UnitaryBaseChange
open LocalHarmonicAnalysis
theorem isotypicAlongFactors_holds : IsotypicAlongFactors := fun E _ _ _ n A _ _ ι κ _ _ _ _ S g hr hS lg Zs X hZ hO j => by
  have hI : ∀ i, UnitaryWhittaker.IsHermitianInvolution (A.S i) := fun i => ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    ext a; simp), UnitaryBaseChange.RegularElementLinearAlgebra.S_sq A i⟩
  let M := HarishChandraAdmissibility.IwasawaMatrixGroup.pi fun i => UnitaryWhittaker.unitaryGroupIwasawaData (hI i)
  obtain ⟨V, h⟩ := AutomorphicTensorProduct.UnitaryProductComponents.ex_irr (G := fun i => UnitaryWhittaker.UC (A.S i)) (adm_of M) M.cpt X j
  exact ⟨h.irreducibleSubrep, LatticeDatumSpectrum.unitaryRep_irreducible _, AutomorphicTensorProduct.UnitaryProductComponents.iso_of (G := fun i => UnitaryWhittaker.UC (A.S i)) X j h⟩
end UnitaryBaseChange
end
end
