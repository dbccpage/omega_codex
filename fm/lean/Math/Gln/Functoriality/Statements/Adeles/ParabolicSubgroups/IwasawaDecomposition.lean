import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.LeviSubgroup
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Grp
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RamanujanSelberg (GK)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct AdelicMaximalCompact₂ jG tG jG_tG_eq_self tG_jG_eq_self mem_adelicMaximalCompact_iff eR eC eV)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
def BlockTriangularElements (K : Type) [Field K] [NumberField K] (m : Fin r → ℕ) : Set (GK K (∑ i, m i)) :=
  {p | (∀ w, (p.1.1 w).val.BlockTriangular (blockIndex₂ m)) ∧ (∀ w, (p.1.2 w).val.BlockTriangular (blockIndex₂ m)) ∧
    p.2.val.BlockTriangular (blockIndex₂ m)}
theorem exists_adelicLevi_of_mem_parabolic {p : GK K (∑ i, m i)} (hp : p ∈ BlockTriangularElements K m) : ∃ y, HasAdelicLeviComponent p y := by
  choose y1 h1 using fun w => exists_levi (hp.1 w)
  choose y2 h2 using fun w => exists_levi (hp.2.1 w)
  obtain ⟨y3, h3⟩ := exists_levi hp.2.2
  exact ⟨fun i => ((fun w => y1 w i, fun w => y2 w i), y3 i), h1, h2, h3⟩
theorem setOf_exists_levI_eq_PG : {p : GK K (∑ i, m i) | ∃ y, HasAdelicLeviComponent p y} = BlockTriangularElements K m :=
  Set.ext fun p => ⟨fun ⟨y, h⟩ => ⟨fun w => (h.1 w).1, fun w => (h.2.1 w).1, h.2.2.1⟩, exists_adelicLevi_of_mem_parabolic⟩
theorem isClosed_blockTriangular {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T1Space A] :
    IsClosed {p : GL (Fin (∑ i, m i)) A | p.val.BlockTriangular (blockIndex₂ m)} := by
  simp only [Matrix.BlockTriangular, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
theorem isClosed_adelicParabolic : IsClosed (BlockTriangularElements K m) := by
  simp only [BlockTriangularElements, Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.inter
    (isClosed_iInter fun w => (isClosed_blockTriangular (A := ℝ) (m := m)).preimage (f := fun p : GK K (∑ i, m i) => p.1.1 w)
      ((continuous_apply w).comp (continuous_fst.comp continuous_fst)))
    (IsClosed.inter
      (isClosed_iInter fun w => (isClosed_blockTriangular (A := ℂ) (m := m)).preimage (f := fun p : GK K (∑ i, m i) => p.1.2 w)
        ((continuous_apply w).comp (continuous_snd.comp continuous_fst)))
      ((isClosed_blockTriangular (A := FiniteAdeles₄ K) (m := m)).preimage (f := fun p : GK K (∑ i, m i) => p.2) continuous_snd))
theorem cont_block {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {X : Type} [TopologicalSpace X]
    (p : X → GL (Fin (∑ i, m i)) A) (hp : Continuous p)
    (y : X → ∀ i, GL (Fin (m i)) A) (h : ∀ x, HasLeviBlocks (p x) (y x)) (i : Fin r) :
    Continuous fun x => y x i := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
  · have : (fun x => ((Units.val ∘ fun x => y x i) x) a b) =
        fun x => (p x).val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) :=
      funext fun x => ((h x).2 i a b).symm
    rw [this]
    exact (Units.continuous_val.comp hp).matrix_elem _ _
  · have : (fun x => ((y x i)⁻¹).val a b) =
        fun x => ((p x)⁻¹).val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) :=
      funext fun x => ((levi_inv (h x)).2 i a b).symm
    rw [this]
    exact (Units.continuous_val.comp (continuous_inv.comp hp)).matrix_elem _ _
def lev (p : GK K (∑ i, m i)) : AdelicLevi K m := if h : ∃ y, HasAdelicLeviComponent p y then h.choose else 1
theorem lev_eq {p : GK K (∑ i, m i)} {y : AdelicLevi K m} (h : HasAdelicLeviComponent p y) : lev p = y := by
  have e : ∃ y, HasAdelicLeviComponent p y := ⟨y, h⟩
  rw [lev, dif_pos e]
  exact adelicLevi_unique e.choose_spec h
theorem lev_cont : ContinuousOn (lev (K := K) (m := m)) {p | ∃ y, HasAdelicLeviComponent p y} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_pi fun i => ?_
  let S := {p : GK K (∑ i, m i) | ∃ y : AdelicLevi K m, HasAdelicLeviComponent p y}
  have hs : ∀ p : S, HasAdelicLeviComponent p.1 (lev (m := m) p.1) := fun p => by
    obtain ⟨y, h⟩ := p.2
    rw [lev_eq h]; exact h
  have c0 : Continuous fun p : S => p.1 := continuous_subtype_val
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)) ?_
  · exact cont_block (fun p : S => p.1.1.1 w)
      ((continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp c0)))
      (fun p i => (lev (m := m) p.1 i).1.1 w) (fun p => (hs p).1 w) i
  · exact cont_block (fun p : S => p.1.1.2 w)
      ((continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp c0)))
      (fun p i => (lev (m := m) p.1 i).1.2 w) (fun p => (hs p).2.1 w) i
  · exact cont_block (fun p : S => p.1.2) (continuous_snd.comp c0)
      (fun p i => (lev (m := m) p.1 i).2) (fun p => (hs p).2.2) i
theorem tG_mem_KA_of_mem_KK {n : ℕ} {k : GL (Fin n) (AdeleRingProduct K)} (h : k ∈ AdelicMaximalCompact₂ K (Fin n)) : tG k ∈ StandardMaximalCompactAdelic K n := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_adelicMaximalCompact_iff.1 h
  exact AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun w => mem_compact_iff_mem_unitaryGroup.2 (h1 w), fun w => mem_compact_iff_mem_unitaryGroup.2 (h2 w), AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => h3 v⟩
theorem adelicSplitting_mul {n : ℕ} (a b : GL (Fin n) (AdeleRingProduct K)) : tG (a * b) = tG a * tG b := by
  have hj : Function.Injective (jG : GA K (Fin n) → _) := Function.LeftInverse.injective tG_jG_eq_self
  apply hj
  rw [map_mul, jG_tG_eq_self, jG_tG_eq_self, jG_tG_eq_self]
theorem exists_iwasawa_decomposition (g : GK K (∑ i, m i)) : ∃ p y, ∃ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y ∧ g = p * k := by
  obtain ⟨b, k, hk, hb, e⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL (jG g)
  have hp : tG b ∈ BlockTriangularElements K m := by
    refine ⟨fun w c d hcd => ?_, fun w c d hcd => ?_, ?_⟩
    · exact (congrArg (eR w) (blockTriangular_of_isUpperTriangular (m := m) hb hcd)).trans (map_zero _)
    · exact (congrArg (eC w) (blockTriangular_of_isUpperTriangular (m := m) hb hcd)).trans (map_zero _)
    · intro c d hcd
      exact (congrArg Prod.snd (blockTriangular_of_isUpperTriangular (m := m) hb hcd))
  obtain ⟨y, hy⟩ := exists_adelicLevi_of_mem_parabolic hp
  exact ⟨tG b, y, tG k, tG_mem_KA_of_mem_KK hk, hy, by rw [← adelicSplitting_mul, ← e, tG_jG_eq_self]⟩
end InducedModule.Grp
namespace InducedModule
open InducedModule.Grp
theorem grp : Grp := fun K _ _ r m =>
  ⟨fun A _ y => levi_leviMatrix₂ y, adelicLevi_leviEmbedding₂, fun y y' => ⟨adelicLeviEmbedding_mul y y', leviModulus_mul₂ y y', leviModulus_ne_zero₂ y⟩, adelicLeviEmbedding_one, continuous_adelicLeviEmbedding, continuous_dlt,
    fun _ _ _ _ => adelicLevi_mul₂, fun p y h => ⟨adelicLevi_inv₂ h, fun y' h' => adelicLevi_unique h h',
      fun hp => ⟨adelicLevi_component_mem_adelicCompact h hp, leviModulus_eq_one_of_mem_adelicCompact (adelicLevi_component_mem_adelicCompact h hp)⟩⟩, fun y => adelicLeviEmbedding_mem_adelicCompact, exists_iwasawa_decomposition,
    by rw [setOf_exists_levI_eq_PG]; exact isClosed_adelicParabolic, ⟨lev, lev_cont, fun p y h => lev_eq h⟩, fun n => AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄⟩
end InducedModule
