import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Defs
import Gln.ForMathlib.Compatibility.MemLp
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} {n : ℕ}
instance : ContinuousStar (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨DefiniteUnitaryGroup.cont_c (cA E)⟩
instance : ContinuousStar (ArchimedeanCompletionProduct E) := inferInstance
instance : ContinuousStar (AdeleRingProduct E) := inferInstance
theorem isClosed_unitaryGroup (S : Matrix ι ι (AdeleRingProduct E)) : IsClosed (UnitaryLift.UG S : Set (GL ι (AdeleRingProduct E))) :=
  isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_val.matrix_conjTranspose)
    continuous_const
instance : LocallyCompactSpace (UnitaryLift.UG S) := locallyCompactSpace_closed_subgroup (isClosed_unitaryGroup S)
instance : IsTopologicalGroup (UnitaryLift.UG S) := inferInstance
instance : SecondCountableTopology (UnitaryLift.UG S) := inferInstance
instance : T2Space (UnitaryLift.UG S) := inferInstance
instance : BorelSpace (UnitaryLift.UG S) := inferInstance
theorem mem_ΓU {g : UnitaryLift.UG S} : g ∈ ΓU S ↔ ∃ γ : GL ι E, GeneralLinearGroup.map (φK E) γ = g.1 := by
  simp [ΓU, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
theorem mem_unitaryAdelicMaximalCompact_iff {g : UnitaryLift.UG S} : g ∈ UnitaryAdelicMaximalCompact S ↔ g.1 ∈ AdelicMaximalCompact₂ E ι := Subgroup.mem_subgroupOf
theorem mem_unipotentRadical_iff {wt : ι → ℤ} {g : UnitaryLift.UG S} : g ∈ unitaryUnipotentRadical S wt ↔ Rad wt (mat g) :=
  Subgroup.mem_subgroupOf.trans mem_unipotentRadicalGL
theorem isClosed_unipotentRadical (wt : ι → ℤ) : IsClosed (unitaryUnipotentRadical S wt : Set (UnitaryLift.UG S)) :=
  (isClosed_unipotentRadicalGL wt).preimage continuous_subtype_val
instance (wt : ι → ℤ) : LocallyCompactSpace (unitaryUnipotentRadical S wt) := locallyCompactSpace_closed_subgroup (isClosed_unipotentRadical wt)
instance (wt : ι → ℤ) : IsTopologicalGroup (unitaryUnipotentRadical S wt) := inferInstance
instance (wt : ι → ℤ) : SecondCountableTopology (unitaryUnipotentRadical S wt) := inferInstance
instance (wt : ι → ℤ) : T2Space (unitaryUnipotentRadical S wt) := inferInstance
instance (wt : ι → ℤ) : BorelSpace (unitaryUnipotentRadical S wt) := inferInstance
instance : Countable (ΓU S) := by
  have : Countable (GL ι E) := AutomorphicRepresentationsGL.glCount
  have h : ∀ g : ΓU S, ∃ γ : GL ι E, GeneralLinearGroup.map (φK E) γ = g.1.1 := fun g => mem_ΓU.1 g.2
  choose f hf using h
  exact Function.Injective.countable (f := f) fun a b e => Subtype.ext (Subtype.ext (by rw [← hf a, ← hf b, e]))
theorem UnitaryBorelDatum.ττ (u : UnitaryBorelDatum S) (i : ι) : u.τ (u.τ i) = i := u.inj (by rw [u.neg, u.neg, neg_neg])
theorem UnitaryBorelDatum.S_sq (u : UnitaryBorelDatum S) : S * S = 1 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (u.τ i) (fun j _ h => by rw [u.hS i j, if_neg h, zero_mul]) (by simp),
    u.hS i, if_pos rfl, one_mul, u.hS, u.ττ, one_apply]
  simp [eq_comm]
theorem UnitaryBorelDatum.S_star (u : UnitaryBorelDatum S) : Sᴴ = S := by
  refine Matrix.ext fun i j => ?_
  rw [conjTranspose_apply, u.hS, u.hS]
  have : (i = u.τ j) ↔ (j = u.τ i) := ⟨fun h => by rw [h, u.ττ], fun h => by rw [h, u.ττ]⟩
  by_cases h : j = u.τ i
  · rw [if_pos h, if_pos (this.2 h), star_one]
  · rw [if_neg h, if_neg (fun e => h (this.1 e)), star_zero]
theorem inv_eq (hS : S * S = 1) (g : UnitaryLift.UG S) : mat g⁻¹ = S * (mat g)ᴴ * S := by
  have h : mat g * S * (mat g)ᴴ = S := g.2
  have e : mat g * (S * (mat g)ᴴ * S) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS]
  exact (Matrix.inv_eq_right_inv e ▸ (by
    show ((g.1⁻¹ : GL ι (AdeleRingProduct E))).val = (g.1.val)⁻¹
    rw [Matrix.coe_units_inv]))
theorem SH_mul_self : (EvenFormMatrix n (AdeleRingProduct E)) * EvenFormMatrix n (AdeleRingProduct E) = 1 := evenFormMatrix_mul_self
theorem SG_mul_self₂ : (OddFormMatrix n (AdeleRingProduct E)) * OddFormMatrix n (AdeleRingProduct E) = 1 := oddFormMatrix_mul_self
theorem continuous_unitaryGroup_of_continuous_mat {X : Type} [TopologicalSpace X] {f : X → UnitaryLift.UG S} (hS : S * S = 1)
    (h : Continuous fun x => mat (f x)) : Continuous f := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h, ?_⟩)
  have : (fun x => ((f x).1⁻¹ : GL ι (AdeleRingProduct E)).val) = fun x => S * (mat (f x))ᴴ * S := funext fun x => inv_eq hS (f x)
  show Continuous fun x => ((f x).1⁻¹ : GL ι (AdeleRingProduct E)).val
  rw [this]
  exact (continuous_const.matrix_mul h.matrix_conjTranspose).matrix_mul continuous_const
theorem mat_cont : Continuous fun g : UnitaryLift.UG S => mat g := Units.continuous_val.comp continuous_subtype_val
theorem continuous_siegelLevi₃ : Continuous (mH : GL (Fin n) (AdeleRingProduct E) → EvenUnitaryGroup n (AdeleRingProduct E)) := by
  refine continuous_unitaryGroup_of_continuous_mat SH_mul_self ?_
  show Continuous fun a : GL (Fin n) (AdeleRingProduct E) => fromBlocks a.val 0 0 (a⁻¹).valᴴ
  exact Continuous.matrix_fromBlocks Units.continuous_val continuous_const continuous_const
    (Units.continuous_val.comp continuous_inv).matrix_conjTranspose
theorem continuous_adelicSiegelLevi₂ : Continuous (mA : LA E n → AdelicUnitaryNN E n) := continuous_siegelLevi₃.comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous
theorem emb_cont : Continuous (emb : EvenUnitaryGroup n (AdeleRingProduct E) → GG n (AdeleRingProduct E)) := by
  refine continuous_unitaryGroup_of_continuous_mat SG_mul_self₂ ?_
  show Continuous fun a : EvenUnitaryGroup n (AdeleRingProduct E) => fromBlocks (mat a) 0 0 1
  exact Continuous.matrix_fromBlocks mat_cont continuous_const continuous_const continuous_const
theorem continuous_siegelUnipotent₂ : Continuous (UnitaryLift.nH : Skew n (AdeleRingProduct E) → EvenUnitaryGroup n (AdeleRingProduct E)) := by
  refine continuous_unitaryGroup_of_continuous_mat SH_mul_self ?_
  show Continuous fun a : Skew n (AdeleRingProduct E) => fromBlocks 1 a.1 0 1
  exact Continuous.matrix_fromBlocks continuous_const continuous_subtype_val continuous_const continuous_const
theorem mat_siegelLevi_adelic (a : GL (Fin n) (AdeleRingProduct E)) : mat (mH a) = fromBlocks a.val 0 0 (a⁻¹).valᴴ := rfl
theorem mat_siegelUnipotent_adelic (b : Skew n (AdeleRingProduct E)) : mat (UnitaryLift.nH b) = fromBlocks 1 b.1 0 1 := rfl
theorem rad_maximalParabolicWeight_iff {M : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AdeleRingProduct E)} : Rad (maximalParabolicWeight n n) M ↔ ∃ b, M = fromBlocks 1 b 0 1 := by
  have e : ∀ i : Fin n, (if (i : ℕ) < n then (1 : ℤ) else 0) = 1 := fun i => if_pos i.2
  have e' : ∀ i : Fin n, (if (i : ℕ) < n then (-1 : ℤ) else 0) = -1 := fun i => if_pos i.2
  constructor
  · intro h
    refine ⟨M.toBlocks₁₂, Matrix.ext ?_⟩
    rintro (i | i) (j | j)
    · simpa [one_apply] using h (.inl i) (.inl j) (by simp [maximalParabolicWeight, e])
    · rfl
    · simpa using h (.inr i) (.inl j) (by simp [maximalParabolicWeight, e, e'])
    · simpa [one_apply] using h (.inr i) (.inr j) (by simp [maximalParabolicWeight, e'])
  · rintro ⟨b, rfl⟩ (i | i) (j | j) h
    · simp [one_apply]
    · simp [maximalParabolicWeight, e, e'] at h
    · simp
    · simp [one_apply]
theorem mem_siegelRadical_iff₂ {g : EvenUnitaryGroup n (AdeleRingProduct E)} : g ∈ SiegelUnipotentRadical n (AdeleRingProduct E) ↔ ∃ b, UnitaryLift.nH b = g := by
  rw [SiegelUnipotentRadical, mem_unipotentRadical_iff, rad_maximalParabolicWeight_iff]
  constructor
  · rintro ⟨b, e⟩
    have h : mat g * EvenFormMatrix n (AdeleRingProduct E) * (mat g)ᴴ = EvenFormMatrix n (AdeleRingProduct E) := g.2
    rw [e] at h
    have h2 : b + bᴴ = 0 := by
      have := congrArg Matrix.toBlocks₁₁ h
      simpa [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₁₁] using this
    refine ⟨⟨b, ?_⟩, Subtype.ext (Units.ext e.symm)⟩
    show star b = -b
    exact (eq_neg_of_add_eq_zero_right h2)
  · rintro ⟨b, rfl⟩
    exact ⟨b.1, rfl⟩
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AdelicUnitaryHeight
open SymplecticTransfer AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
def lw (w : Pl E) (M : Matrix ι ι (FiniteAdeles₄ E)) : ℝ := max 1 ‖fun i j => ev w (M i j)‖
def PP (M : Matrix ι ι (FiniteAdeles₄ E)) : ℝ := ∏ᶠ w : Pl E, lw w M
def RR (M : Matrix ι ι (AdeleRingProduct E)) : ℝ := 1 + ∑ i, ∑ j, ‖(M i j).1‖
def fM (M : Matrix ι ι (AdeleRingProduct E)) : Matrix ι ι (FiniteAdeles₄ E) := M.map (RingHom.snd (ArchimedeanCompletionProduct E) (FiniteAdeles₄ E))
theorem ht_eq (g : GL ι (AdeleRingProduct E)) : ht g = RR g.val * PP (fM g.val) := rfl
theorem finitePartMatrix_mul (M N : Matrix ι ι (AdeleRingProduct E)) : fM (M * N) = fM M * fM N := Matrix.map_mul
theorem one_le_localHeight (w : Pl E) (M : Matrix ι ι (FiniteAdeles₄ E)) : 1 ≤ lw w M := le_max_left _ _
theorem localHeight_le {w : Pl E} {M : Matrix ι ι (FiniteAdeles₄ E)} {r : ℝ} (h1 : 1 ≤ r) (h : ∀ i j, ‖ev w (M i j)‖ ≤ r) : lw w M ≤ r :=
  max_le h1 ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => (pi_norm_le_iff_of_nonneg (by linarith)).2 (h i))
theorem norm_entry_le_localHeight (w : Pl E) (M : Matrix ι ι (FiniteAdeles₄ E)) (i j) : ‖ev w (M i j)‖ ≤ lw w M :=
  ((norm_le_pi_norm (fun j => ev w (M i j)) j).trans (norm_le_pi_norm (fun i j => ev w (M i j)) i)).trans (le_max_right _ _)
def Off (T : Finset (Pl E)) (M : Matrix ι ι (FiniteAdeles₄ E)) : Prop := ∀ i j, M i j ∈ AfT T
theorem exists_Off (M : Matrix ι ι (FiniteAdeles₄ E)) : ∃ T, Off T M := by
  classical
  choose T hT using fun p : ι × ι => exists_mem_integralOutside (M p.1 p.2)
  exact ⟨Finset.univ.biUnion T, fun i j w hw => hT (i, j) w fun h => hw (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, h⟩)⟩
theorem Off.mono {T T' : Finset (Pl E)} {M : Matrix ι ι (FiniteAdeles₄ E)} (h : Off T M) (s : T ⊆ T') : Off T' M :=
  fun i j w hw => h i j w fun e => hw (s e)
theorem lw_eq_one_of_not_mem {T : Finset (Pl E)} {M : Matrix ι ι (FiniteAdeles₄ E)} (h : Off T M) {w} (hw : w ∉ T) : lw w M = 1 :=
  le_antisymm (localHeight_le le_rfl fun i j => h i j w hw) (one_le_localHeight _ _)
theorem finiteHeight_eq_prod_localHeight {T : Finset (Pl E)} {M : Matrix ι ι (FiniteAdeles₄ E)} (h : Off T M) : PP M = ∏ w ∈ T, lw w M :=
  finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
    by_contra c
    exact hw (lw_eq_one_of_not_mem h c)
theorem one_le_finiteHeight (M : Matrix ι ι (FiniteAdeles₄ E)) : 1 ≤ PP M := one_le_finprod fun _ => one_le_localHeight _ _
theorem lw_le_PP_matrix (w : Pl E) (M : Matrix ι ι (FiniteAdeles₄ E)) : lw w M ≤ PP M := by
  classical
  obtain ⟨T, hT⟩ := exists_Off M
  rw [finiteHeight_eq_prod_localHeight (hT.mono (Finset.subset_insert w T)), ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self w T)]
  refine le_mul_of_one_le_right (by linarith [one_le_localHeight w M]) ?_
  exact (Finset.prod_const_one).ge.trans (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => one_le_localHeight _ _)
theorem norm_mul_entry (w : Pl E) (M N : Matrix ι ι (FiniteAdeles₄ E)) (i j) :
    ‖ev w ((M * N) i j)‖ ≤ lw w M * lw w N := by
  rw [Matrix.mul_apply, map_sum]
  refine norm_sum_le_of_le_local _ _ (mul_nonneg (by linarith [one_le_localHeight w M]) (by linarith [one_le_localHeight w N])) fun k _ => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul (norm_entry_le_localHeight _ _ _ _) (norm_entry_le_localHeight _ _ _ _) (norm_nonneg _) (by linarith [one_le_localHeight w M])
theorem localHeight_mul_le (w : Pl E) (M N : Matrix ι ι (FiniteAdeles₄ E)) : lw w (M * N) ≤ lw w M * lw w N :=
  localHeight_le (one_le_mul_of_one_le_of_one_le (one_le_localHeight _ _) (one_le_localHeight _ _)) (norm_mul_entry w M N)
theorem off_mul {T : Finset (Pl E)} {M N : Matrix ι ι (FiniteAdeles₄ E)} (h : Off T M) (h' : Off T N) : Off T (M * N) := fun i j w hw => by
  have := norm_mul_entry w M N i j
  rwa [lw_eq_one_of_not_mem h hw, lw_eq_one_of_not_mem h' hw, one_mul] at this
theorem finiteHeight_mul_le (M N : Matrix ι ι (FiniteAdeles₄ E)) : PP (M * N) ≤ PP M * PP N := by
  classical
  obtain ⟨T, hT⟩ := exists_Off M
  obtain ⟨T', hT'⟩ := exists_Off N
  have a := hT.mono (Finset.subset_union_left (s₂ := T'))
  have b := hT'.mono (Finset.subset_union_right (s₁ := T))
  rw [finiteHeight_eq_prod_localHeight a, finiteHeight_eq_prod_localHeight b, finiteHeight_eq_prod_localHeight (off_mul a b), ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun w _ => by linarith [one_le_localHeight w (M * N)]) fun w _ => localHeight_mul_le _ _ _
theorem one_le_archimedeanEntrySize (M : Matrix ι ι (AdeleRingProduct E)) : 1 ≤ RR M :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
theorem RR_mul_le (M N : Matrix ι ι (AdeleRingProduct E)) : RR (M * N) ≤ RR M * RR N := by
  set a := ∑ i, ∑ j, ‖(M i j).1‖ with ha
  set b := ∑ i, ∑ j, ‖(N i j).1‖ with hb
  have a0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have b0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have k : ∑ i, ∑ j, ‖((M * N) i j).1‖ ≤ a * b := by
    have e : ∀ i j, ‖((M * N) i j).1‖ ≤ ∑ k, ‖(M i k).1‖ * ‖(N k j).1‖ := fun i j => by
      rw [Matrix.mul_apply, Prod.fst_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [Prod.fst_mul]; exact norm_mul_le _ _)
    calc _ ≤ ∑ i, ∑ j, ∑ k, ‖(M i k).1‖ * ‖(N k j).1‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e i j
      _ = ∑ i, ∑ k, ‖(M i k).1‖ * ∑ j, ‖(N k j).1‖ := Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i, ∑ k, ‖(M i k).1‖ * b := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ∑ j, ‖(N k j).1‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)) (norm_nonneg _)
      _ = a * b := by simp only [← Finset.sum_mul, ha]
  show 1 + _ ≤ (1 + a) * (1 + b)
  nlinarith
theorem one_le_ht (g : GL ι (AdeleRingProduct E)) : 1 ≤ ht g := one_le_mul_of_one_le_of_one_le (one_le_archimedeanEntrySize _) (one_le_finiteHeight _)
theorem ht_mul (g h : GL ι (AdeleRingProduct E)) : ht (g * h) ≤ ht g * ht h := by
  rw [ht_eq, ht_eq, ht_eq, Units.val_mul, finitePartMatrix_mul, mul_mul_mul_comm]
  exact mul_le_mul (RR_mul_le _ _) (finiteHeight_mul_le _ _) (by linarith [one_le_finiteHeight (fM g.val * fM h.val)])
    (mul_nonneg (by linarith [one_le_archimedeanEntrySize g.val]) (by linarith [one_le_archimedeanEntrySize h.val]))
theorem ent_cont (i j) : Continuous fun g : GL ι (AdeleRingProduct E) => (fM g.val) i j :=
  continuous_snd.comp (gl_entry_cont i j)
theorem ht_cont : Continuous (ht (E := E) (ι := ι)) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨T, hT⟩ := exists_Off (fM g.val)
  have hU : IsOpen {h : GL ι (AdeleRingProduct E) | Off T (fM h.val)} := by
    simp only [Off, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (isOpen_integralOutside₃ T).preimage (ent_cont i j)
  have e : (fun h : GL ι (AdeleRingProduct E) => RR h.val * ∏ w ∈ T, lw w (fM h.val)) =ᶠ[𝓝 g] ht :=
    Filter.Eventually.mono (hU.mem_nhds hT) fun h hh => by rw [ht_eq, finiteHeight_eq_prod_localHeight hh]
  refine ContinuousAt.congr (Continuous.continuousAt ?_) e
  refine Continuous.mul ?_ (continuous_finsetProd _ fun w _ => ?_)
  · exact continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_fst.comp (gl_entry_cont (A := AdeleRingProduct E) i j)).norm)
  · exact continuous_const.max (continuous_pi fun i => continuous_pi fun j =>
      (ev_cont w).comp (ent_cont i j)).norm
end UnitaryWhittaker.AdelicUnitaryHeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AdelicUnitaryHeight
open SymplecticTransfer AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem norm_mem_pow (w : Pl E) (k : ℕ) {a : 𝓞 E} (h : a ∈ w.asIdeal ^ k) : ‖toV w (a : E)‖ ≤ (qv w ^ k)⁻¹ := by
  induction k generalizing a with
  | zero => simpa using norm_toCompletion_integer_le_one (v := w) a
  | succ k ih =>
    rw [pow_succ] at h
    have q0 := residueCard_pos₃ w
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have h1 := ih hx
      have h2 : ‖toV w (y : E)‖ ≤ (qv w)⁻¹ := (norm_lt_one_iff _).1 ((norm_toCompletion_lt_one_iff₂ (v := w) y).2 hy)
      simp only [smul_eq_mul, MulMemClass.coe_mul, map_mul, norm_mul, pow_succ, mul_inv]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    · simp only [AddMemClass.coe_add, map_add]
      exact norm_add_le_of_le_local hx hy
theorem exists_localHeight_eq_pow (w : Pl E) (M : Matrix ι ι (FiniteAdeles₄ E)) : ∃ k : ℕ, lw w M = qv w ^ k := by
  by_cases h : ∀ i j, ‖ev w (M i j)‖ ≤ 1
  · exact ⟨0, le_antisymm ((localHeight_le le_rfl h).trans (by simp)) (by simpa using one_le_localHeight w M)⟩
  · push Not at h
    obtain ⟨i, j, hij⟩ := h
    have : Nonempty (ι × ι) := ⟨(i, j)⟩
    obtain ⟨p, hp⟩ := Finite.exists_max fun p : ι × ι => ‖ev w (M p.1 p.2)‖
    have h1 : 1 < ‖ev w (M p.1 p.2)‖ := hij.trans_le (hp (i, j))
    have e : lw w M = ‖ev w (M p.1 p.2)‖ := le_antisymm (localHeight_le h1.le fun a b => hp (a, b)) (norm_entry_le_localHeight _ _ _ _)
    obtain ⟨z, hz⟩ := exists_norm_zpow (norm_pos_iff.1 (zero_lt_one.trans h1))
    have z0 : 0 ≤ z := by
      by_contra c
      have := zpow_lt_one_of_neg₀ (one_lt_residueCard₇ w) (not_le.1 c)
      linarith
    lift z to ℕ using z0
    exact ⟨z, by rw [e, hz, zpow_natCast]⟩
theorem norm_nat (w : Pl E) {N k : ℕ} (h : (N : 𝓞 E) ∈ w.asIdeal ^ k) : ‖(N : Fv E w)‖ ≤ (qv w ^ k)⁻¹ := by
  have := norm_mem_pow w k h
  rwa [RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast] at this
theorem den_aux (M : Matrix ι ι (FiniteAdeles₄ E)) {T : Finset (Pl E)} (hT : Off T M) (k : Pl E → ℕ)
    (hk : ∀ w, lw w M = qv w ^ k w) {N : ℕ} (h : ∀ w ∈ T, (N : 𝓞 E) ∈ w.asIdeal ^ k w) (i j) (w : Pl E) :
    ‖ev w ((N : FiniteAdeles₄ E) * M i j)‖ ≤ 1 := by
  have b : ‖(N : Fv E w)‖ ≤ (lw w M)⁻¹ := by
    by_cases hw : w ∈ T
    · rw [hk]; exact norm_nat w (h w hw)
    · rw [lw_eq_one_of_not_mem hT hw, inv_one]
      have := norm_toCompletion_integer_le_one (v := w) (N : 𝓞 E)
      rwa [RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast] at this
  rw [map_mul, norm_mul, map_natCast]
  have l1 := one_le_localHeight w M
  calc _ ≤ (lw w M)⁻¹ * lw w M := mul_le_mul b (norm_entry_le_localHeight _ _ _ _) (norm_nonneg _) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)
theorem den (M : Matrix ι ι (FiniteAdeles₄ E)) : ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ PP M ∧ ∀ i j, (N : FiniteAdeles₄ E) * M i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  classical
  choose k hk using fun w => exists_localHeight_eq_pow w M
  obtain ⟨T, hT⟩ := exists_Off M
  have e : ((Ideal.absNorm (∏ w ∈ T, w.asIdeal ^ k w) : ℕ) : ℝ) = PP M := by
    rw [finiteHeight_eq_prod_localHeight hT, map_prod]
    push_cast
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hk, map_pow]; simp [qv]
  have pos : 0 < Ideal.absNorm (∏ w ∈ T, w.asIdeal ^ k w) := by
    have := one_le_finiteHeight M
    rw [← e] at this
    exact_mod_cast zero_lt_one.trans_le this
  refine ⟨_, pos, e.le, fun i j w => den_aux M hT k hk (fun w hw => ?_) i j w⟩
  have h0 := Ideal.absNorm_mem (∏ w ∈ T, w.asIdeal ^ k w)
  exact (Finset.mul_prod_erase T (fun w => w.asIdeal ^ k w) hw).ge.trans Ideal.mul_le_left h0
theorem ent_le {g : GL ι (AdeleRingProduct E)} (i j) : ‖(g.val i j).1‖ ≤ ht g := by
  have h1 : ‖(g.val i j).1‖ ≤ ∑ i, ∑ j, ‖(g.val i j).1‖ :=
    (Finset.single_le_sum (f := fun j => ‖(g.val i j).1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(g.val i j).1‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  rw [ht_eq]
  have p := one_le_finiteHeight (fM g.val)
  have q := one_le_archimedeanEntrySize g.val
  have e : ∑ i, ∑ j, ‖(g.val i j).1‖ ≤ RR g.val := le_add_of_nonneg_left zero_le_one
  exact (h1.trans e).trans (le_mul_of_one_le_right (by linarith) p)
theorem finiteHeight_le_height (g : GL ι (AdeleRingProduct E)) : PP (fM g.val) ≤ ht g := by
  rw [ht_eq]
  exact le_mul_of_one_le_left (by linarith [one_le_finiteHeight (fM g.val)]) (one_le_archimedeanEntrySize _)
def cB (R : ℝ) : Set (AdeleRingProduct E) := {x | ‖x.1‖ ≤ R ∧ ((⌈R⌉₊.factorial : ℕ) : FiniteAdeles₄ E) * x.2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E}
theorem isCompact_cB (R : ℝ) : IsCompact (cB (E := E) R) := by
  have := FiniteDimensional.proper_real (ArchimedeanCompletionProduct E)
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈R⌉₊.factorial := ⟨_, rfl⟩
  have m0 : (m : E) ≠ 0 := Nat.cast_ne_zero.2 (hm ▸ Nat.factorial_ne_zero _)
  have e : ((m : ℕ) : FiniteAdeles₄ E) * algebraMap E (FiniteAdeles₄ E) (m : E)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap E (FiniteAdeles₄ E)), ← map_mul, mul_inv_cancel₀ m0, map_one]
  have c : IsCompact (Metric.closedBall (0 : ArchimedeanCompletionProduct E) R ×ˢ ((fun y => algebraMap E (FiniteAdeles₄ E) (m : E)⁻¹ * y) '' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E)))) :=
    (isCompact_closedBall (0 : ArchimedeanCompletionProduct E) R).prod (isCompact_integralFiniteAdeles₄.image (continuous_const_mul _))
  convert c using 1
  ext x
  simp only [cB, Set.mem_ofPred_eq, Set.mem_prod, mem_closedBall_zero_iff, Set.mem_image, SetLike.mem_coe, ← hm]
  refine and_congr_right fun _ => ⟨fun h => ⟨_, h, ?_⟩, ?_⟩
  · rw [← mul_assoc, mul_comm (algebraMap E (FiniteAdeles₄ E) _), e, one_mul]
  · rintro ⟨y, hy, e'⟩
    rwa [← e', ← mul_assoc, e, one_mul]
theorem ent_mem {g : GL ι (AdeleRingProduct E)} {R : ℝ} (h : ht g ≤ R) (i j) : g.val i j ∈ cB (E := E) R := by
  refine ⟨(ent_le i j).trans h, ?_⟩
  obtain ⟨N, n0, n1, n2⟩ := den (fM g.val)
  have : N ≤ ⌈R⌉₊ := by
    have := (n1.trans (finiteHeight_le_height g)).trans h
    exact_mod_cast this.trans (Nat.le_ceil R)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial n0 this
  rw [hc, Nat.cast_mul, mul_comm (N : FiniteAdeles₄ E), mul_assoc]
  exact mul_mem (natCast_mem _ c) (n2 i j)
theorem ht_cpt (R : ℝ) : IsCompact {g : GL ι (AdeleRingProduct E) | ht g ≤ R ∧ ht g⁻¹ ≤ R} := by
  refine (gl_closedEmb.isCompact_preimage ((LocalHarmonicAnalysis.Red.ent_cpt (isCompact_cB R)).prod
    (LocalHarmonicAnalysis.Red.ent_cpt (isCompact_cB R)))).of_isClosed_subset ?_ fun g hg => ⟨ent_mem hg.1, ent_mem hg.2⟩
  exact (isClosed_le ht_cont continuous_const).inter (isClosed_le (ht_cont.comp continuous_inv) continuous_const)
theorem ht_count : ∃ C r : ℝ, ∀ R ≥ (1 : ℝ),
    {γ : GL ι E | ht (GeneralLinearGroup.map (φK E) γ) ≤ R}.Finite ∧
    ({γ : GL ι E | ht (GeneralLinearGroup.map (φK E) γ) ≤ R}.ncard : ℝ) ≤ C * R ^ r := by
  classical
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := ι)
  obtain ⟨c, r, c0, h⟩ := LocalHarmonicAnalysis.FlathNumberField.lattice (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) (C := (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E))) isCompact_integralFiniteAdeles₄
  have lat : ∀ T ≥ (1 : ℝ), {q : E | ‖(φK E q).1‖ ≤ T ∧ (φK E q).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E}.Finite ∧
      ({q : E | ‖(φK E q).1‖ ≤ T ∧ (φK E q).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E}.ncard : ℝ) ≤ c * T ^ r := h
  set m := Fintype.card (ι × ι) with hm
  refine ⟨c ^ m, ((1 + 2 * r * m : ℕ) : ℝ), fun R hR => ?_⟩
  obtain ⟨f1, f2⟩ := lat (R * R) (by nlinarith)
  choose N n0 n1 n2 using fun γ : GL ι E => den (fM (GeneralLinearGroup.map (φK E) γ).val)
  let f : GL ι E → ℕ × (ι × ι → E) := fun γ => (N γ, fun p => N γ * γ.val p.1 p.2)
  let T : Finset (ℕ × (ι × ι → E)) := Finset.Icc 1 ⌊R⌋₊ ×ˢ Fintype.piFinset fun _ : ι × ι => f1.toFinset
  have mp : Set.MapsTo f {γ : GL ι E | ht (GeneralLinearGroup.map (φK E) γ) ≤ R} T := fun γ hγ => by
    have hN : (N γ : ℝ) ≤ R := (n1 γ).trans ((finiteHeight_le_height _).trans hγ)
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨n0 γ, Nat.le_floor hN⟩, Fintype.mem_piFinset.2 fun p => f1.mem_toFinset.2 ⟨?_, ?_⟩⟩
    · simp only [f, map_mul, map_natCast, Prod.fst_mul, Prod.fst_natCast]
      refine (norm_mul_le _ _).trans (mul_le_mul ((Nat.norm_cast_le _).trans (by simpa using hN))
        ((ent_le (g := GeneralLinearGroup.map (φK E) γ) p.1 p.2).trans hγ) (norm_nonneg _) (by linarith))
    · have := n2 γ p.1 p.2
      simp only [f, map_mul, map_natCast, Prod.snd_mul, Prod.snd_natCast]
      exact this
  have inj : Set.InjOn f {γ : GL ι E | ht (GeneralLinearGroup.map (φK E) γ) ≤ R} := fun a _ b _ e => by
    have e1 : N a = N b := congrArg Prod.fst e
    refine Units.ext (Matrix.ext fun i j => ?_)
    have e2 := congrFun (congrArg Prod.snd e) (i, j)
    simp only [f, e1] at e2
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (n0 b).ne') e2
  refine ⟨Set.Finite.of_injOn mp inj T.finite_toSet, ?_⟩
  have h1 := Set.ncard_le_ncard_of_injOn f mp inj T.finite_toSet
  rw [Set.ncard_coe_finset, Finset.card_product, Nat.card_Icc, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    ← Set.ncard_eq_toFinset_card _ f1, Nat.add_sub_cancel] at h1
  rw [Real.rpow_natCast]
  refine (Nat.cast_le.2 h1).trans ?_
  push_cast
  have a1 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
  have a2 : (f2 : _) = f2 := rfl
  calc _ ≤ R * (c * (R * R) ^ r) ^ m := mul_le_mul a1 (pow_le_pow_left₀ (Nat.cast_nonneg _) f2 m) (by positivity) (by linarith)
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_two]; ring
end UnitaryWhittaker.AdelicUnitaryHeight
namespace UnitaryWhittaker
theorem tHt : THt := fun E ι _ _ _ _ => ⟨AdelicUnitaryHeight.one_le_ht, AdelicUnitaryHeight.ht_mul, AdelicUnitaryHeight.ht_cont, AdelicUnitaryHeight.ht_cpt, by
  obtain ⟨C, r, h⟩ := AdelicUnitaryHeight.ht_count (E := E) (ι := ι)
  exact ⟨C, r, h⟩⟩
end UnitaryWhittaker
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer
section alg
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] {ι : Type} [Fintype ι] [DecidableEq ι]
  {wt : ι → ℤ} {τ : ι → ι}
def IsStrictlyWeightTriangular (wt : ι → ℤ) (X : Matrix ι ι A) : Prop := ∀ a b, wt a ≤ wt b → X a b = 0
theorem IsStrictlyWeightTriangular.add {X Y : Matrix ι ι A} (hX : IsStrictlyWeightTriangular wt X) (hY : IsStrictlyWeightTriangular wt Y) : IsStrictlyWeightTriangular wt (X + Y) := fun a b h => by
  simp [hX a b h, hY a b h]
theorem IsStrictlyWeightTriangular.neg {X : Matrix ι ι A} (hX : IsStrictlyWeightTriangular wt X) : IsStrictlyWeightTriangular wt (-X) := fun a b h => by simp [hX a b h]
theorem IsStrictlyWeightTriangular.smul (c : A) {X : Matrix ι ι A} (hX : IsStrictlyWeightTriangular wt X) : IsStrictlyWeightTriangular wt (c • X) := fun a b h => by simp [hX a b h]
theorem IsStrictlyWeightTriangular.mul {X Y : Matrix ι ι A} (hX : IsStrictlyWeightTriangular wt X) (hY : IsStrictlyWeightTriangular wt Y) : IsStrictlyWeightTriangular wt (X * Y) := fun a b h => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases le_total (wt a) (wt c) with e | e
  · rw [hX a c e, zero_mul]
  · rw [hY c b (e.trans h), mul_zero]
theorem IsStrictlyWeightTriangular.mul_mul_eq_zero_of_strict_weight (hw : ∀ i, |wt i| ≤ 1) {X Y Z : Matrix ι ι A} (hX : IsStrictlyWeightTriangular wt X) (hY : IsStrictlyWeightTriangular wt Y) (hZ : IsStrictlyWeightTriangular wt Z) :
    X * Y * Z = 0 := by
  ext a b
  rw [mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  have := abs_le.1 (hw a); have := abs_le.1 (hw d); have := abs_le.1 (hw b)
  by_cases e : wt d < wt a - 1
  · rw [hZ d b (by omega), mul_zero]
  · rw [mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases le_or_gt (wt a) (wt c) with e2 | e2
    · rw [hX a c e2]; simp
    · rw [hY c d (by omega)]; simp
def sz (wt : ι → ℤ) (Z : Matrix ι ι A) : Matrix ι ι A := of fun a b => if wt b < wt a then Z a b else 0
theorem sz_st (Z : Matrix ι ι A) : IsStrictlyWeightTriangular wt (sz wt Z) := fun a b h => by simp [sz, not_lt.2 h]
theorem sz_of {X : Matrix ι ι A} (h : IsStrictlyWeightTriangular wt X) : sz wt X = X := by
  ext a b
  by_cases e : wt b < wt a
  · simp [sz, e]
  · simp [sz, e, h a b (not_lt.1 e)]
def dl (τ : ι → ι) (X : Matrix ι ι A) : Matrix ι ι A := of fun a b => star (X (τ b) (τ a))
theorem twistedAdjoint_add (X Y : Matrix ι ι A) : dl τ (X + Y) = dl τ X + dl τ Y := by ext; simp [dl]
theorem twistedAdjoint_neg (X : Matrix ι ι A) : dl τ (-X) = -dl τ X := by ext; simp [dl]
theorem twistedAdjoint_sub (X Y : Matrix ι ι A) : dl τ (X - Y) = dl τ X - dl τ Y := by ext; simp [dl]
theorem dl_smul_eq_star_smul (c : A) (X : Matrix ι ι A) : dl τ (c • X) = star c • dl τ X := by ext; simp [dl, mul_comm]
theorem twistedAdjoint_one₂ (hτ : ∀ i, τ (τ i) = i) : dl τ (1 : Matrix ι ι A) = 1 := by
  ext a b
  have : τ b = τ a ↔ a = b := ⟨fun e => by rw [← hτ a, ← e, hτ], fun e => by rw [e]⟩
  by_cases e : a = b
  · subst e; simp [dl, one_apply]
  · simp [dl, one_apply, this, e]
theorem twistedAdjoint_mul₂ (hτ : ∀ i, τ (τ i) = i) (X Y : Matrix ι ι A) : dl τ (X * Y) = dl τ Y * dl τ X := by
  ext a b
  simp only [dl, of_apply, mul_apply, star_sum, star_mul']
  exact Fintype.sum_equiv ⟨τ, τ, hτ, hτ⟩ _ _ fun c => by simp [hτ, mul_comm]
theorem st_dl_of_st (hn : ∀ i, wt (τ i) = -wt i) {X : Matrix ι ι A} (h : IsStrictlyWeightTriangular wt X) : IsStrictlyWeightTriangular wt (dl τ X) := fun a b e => by
  simp [dl, h (τ b) (τ a) (by rw [hn, hn]; omega)]
variable (h : A)
def prj (τ : ι → ι) (X : Matrix ι ι A) : Matrix ι ι A := h • (X - dl τ X)
def ex (X : Matrix ι ι A) : Matrix ι ι A := 1 + X + h • (X * X)
def lo (N : Matrix ι ι A) : Matrix ι ι A := N - h • (N * N)
variable {h}
theorem ex_mul (hh : h + h = 1) {X : Matrix ι ι A} (e : X * X * X = 0) : ex h X * ex h (-X) = 1 := by
  have e' : X * (X * X) = 0 := by rw [← Matrix.mul_assoc, e]
  have e4 : X * X * (X * X) = 0 := by rw [← Matrix.mul_assoc, e, Matrix.zero_mul]
  have t : h • (X * X) + h • (X * X) = X * X := by rw [← add_smul, hh, one_smul]
  simp only [ex, neg_mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, e, e', e4, smul_zero, add_zero, neg_zero, zero_add]
  linear_combination (norm := module) t
theorem ex_mul' (hh : h + h = 1) {X : Matrix ι ι A} (e : X * X * X = 0) : ex h (-X) * ex h X = 1 := by
  have := ex_mul hh (X := -X) (by simpa [neg_mul_neg, Matrix.mul_neg, Matrix.neg_mul] using e)
  rwa [neg_neg] at this
theorem ex_lo (hh : h + h = 1) {N : Matrix ι ι A} (e : N * N * N = 0) : ex h (lo h N) = 1 + N := by
  have e' : N * (N * N) = 0 := by rw [← Matrix.mul_assoc, e]
  have e4 : N * N * (N * N) = 0 := by rw [← Matrix.mul_assoc, e, Matrix.zero_mul]
  have t : h • (N * N) + h • (N * N) = N * N := by rw [← add_smul, hh, one_smul]
  simp only [ex, lo, sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, e, e', e4, smul_zero, add_zero, neg_zero, zero_add, smul_neg]
  module
theorem twistedAdjoint_exp (hτ : ∀ i, τ (τ i) = i) (hs : star h = h) {X : Matrix ι ι A} (l : dl τ X = -X) : dl τ (ex h X) = ex h (-X) := by
  simp only [ex, twistedAdjoint_add, dl_smul_eq_star_smul, twistedAdjoint_mul₂ hτ, twistedAdjoint_one₂ hτ, l, hs]
theorem dl_prj (hs : star h = h) (hτ : ∀ i, τ (τ i) = i) (X : Matrix ι ι A) : dl τ (prj h τ X) = -prj h τ X := by
  have : dl τ (dl τ X) = X := by ext; simp [dl, hτ]
  simp only [prj, dl_smul_eq_star_smul, twistedAdjoint_sub, this, hs]
  module
theorem prj_of (hh : h + h = 1) {X : Matrix ι ι A} (l : dl τ X = -X) : prj h τ X = X := by
  rw [prj, l, sub_neg_eq_add, smul_add, ← add_smul, hh, one_smul]
theorem prj_st (hn : ∀ i, wt (τ i) = -wt i) {X : Matrix ι ι A} (e : IsStrictlyWeightTriangular wt X) : IsStrictlyWeightTriangular wt (prj h τ X) :=
  (e.add (st_dl_of_st hn e).neg).smul h |> fun r => by simpa [prj, sub_eq_add_neg] using r
theorem dl_lo_eq_neg_of_mul_dl_eq_one (hh : h + h = 1) (hs : star h = h) (hτ : ∀ i, τ (τ i) = i) {N : Matrix ι ι A} (e : N * N * N = 0)
    (hu : (1 + N) * dl τ (1 + N) = 1) : dl τ (lo h N) = -lo h N := by
  have e' : N * (N * N) = 0 := by rw [← Matrix.mul_assoc, e]
  have e4 : N * N * (N * N) = 0 := by rw [← Matrix.mul_assoc, e, Matrix.zero_mul]
  have c : (1 - N + N * N) * (1 + N) = 1 := by noncomm_ring; simp [e']
  have d1 : dl τ N = -N + N * N := by
    have := congrArg (fun M => (1 - N + N * N) * M) hu
    simp only [← Matrix.mul_assoc, c, Matrix.one_mul, Matrix.mul_one, twistedAdjoint_add, twistedAdjoint_one₂ hτ] at this
    linear_combination (norm := abel) this
  have t : h • (N * N) + h • (N * N) = N * N := by rw [← add_smul, hh, one_smul]
  have d2 : dl τ N * dl τ N = N * N := by
    rw [d1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, e, e', e4, neg_zero, add_zero]
  simp only [lo, twistedAdjoint_sub, dl_smul_eq_star_smul, twistedAdjoint_mul₂ hτ, hs, d2]
  rw [d1]
  linear_combination (norm := module) -t
structure Hf (h : A) : Prop where
  two : h + h = 1
  st : star h = h
structure WeightInvolutionCompatible (τ : ι → ι) (wt : ι → ℤ) : Prop where
  inv : ∀ i, τ (τ i) = i
  neg : ∀ i, wt (τ i) = -wt i
  bd : ∀ i, |wt i| ≤ 1
def P (h : A) (τ : ι → ι) (wt : ι → ℤ) (Z : Matrix ι ι A) : Matrix ι ι A := prj h τ (sz wt Z)
theorem P_st (tw : WeightInvolutionCompatible τ wt) (Z : Matrix ι ι A) : IsStrictlyWeightTriangular wt (P h τ wt Z) := prj_st tw.neg (sz_st Z)
theorem P_3 (tw : WeightInvolutionCompatible τ wt) (Z : Matrix ι ι A) : P h τ wt Z * P h τ wt Z * P h τ wt Z = 0 :=
  IsStrictlyWeightTriangular.mul_mul_eq_zero_of_strict_weight tw.bd (P_st tw Z) (P_st tw Z) (P_st tw Z)
def RadicalParametrization (hf : Hf h) (tw : WeightInvolutionCompatible τ wt) (Z : Matrix ι ι A) : GL ι A :=
  ⟨ex h (P h τ wt Z), ex h (-P h τ wt Z), ex_mul hf.two (P_3 tw Z), ex_mul' hf.two (P_3 tw Z)⟩
theorem rad_iff {g : Matrix ι ι A} : Rad wt g ↔ IsStrictlyWeightTriangular wt (g - 1) :=
  forall₂_congr fun a b => forall_congr' fun _ => by rw [Matrix.sub_apply, sub_eq_zero]
theorem Fg_rad (hf : Hf h) (tw : WeightInvolutionCompatible τ wt) (Z : Matrix ι ι A) : Rad wt (RadicalParametrization hf tw Z).val := rad_iff.2 (by
  show IsStrictlyWeightTriangular wt (ex h (P h τ wt Z) - 1)
  have := (P_st (h := h) tw Z).add (((P_st (h := h) tw Z).mul (P_st (h := h) tw Z)).smul h)
  convert this using 1
  simp only [ex]; abel)
theorem radicalParametrization_mul_twistedAdjoint (hf : Hf h) (tw : WeightInvolutionCompatible τ wt) (Z : Matrix ι ι A) : (RadicalParametrization hf tw Z).val * dl τ (RadicalParametrization hf tw Z).val = 1 := by
  show ex h (P h τ wt Z) * dl τ (ex h (P h τ wt Z)) = 1
  rw [twistedAdjoint_exp tw.inv hf.st (X := P h τ wt Z) (dl_prj hf.st tw.inv _)]
  exact ex_mul hf.two (P_3 tw Z)
theorem Fg_lo (hf : Hf h) (tw : WeightInvolutionCompatible τ wt) {u : GL ι A} (h1 : Rad wt u.val) (h2 : u.val * dl τ u.val = 1) :
    RadicalParametrization hf tw (lo h (u.val - 1)) = u := by
  have s := rad_iff.1 h1
  have e := IsStrictlyWeightTriangular.mul_mul_eq_zero_of_strict_weight tw.bd s s s
  have s' : IsStrictlyWeightTriangular wt (lo h (u.val - 1)) := by
    have := s.add ((s.mul s).smul (-h))
    convert this using 1
    simp [lo, sub_eq_add_neg]
  have h3 : (1 + (u.val - 1)) * dl τ (1 + (u.val - 1)) = 1 := by simpa using h2
  refine Units.ext ?_
  show ex h (prj h τ (sz wt _)) = _
  rw [sz_of s', prj_of hf.two (dl_lo_eq_neg_of_mul_dl_eq_one hf.two hf.st tw.inv e h3), ex_lo hf.two e]
  simp
theorem twistedAdjoint_map (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (X : Matrix ι ι A) :
    (dl τ X).map f = dl τ (X.map f) := by ext; simp [dl, hf]
theorem sz_map (f : A →+* B) (X : Matrix ι ι A) : (sz wt X).map f = sz wt (X.map f) := by
  ext a b; simp only [sz, map_apply, of_apply]; split_ifs <;> simp
theorem ex_map (f : A →+* B) {h' : B} (e : f h = h') (X : Matrix ι ι A) : (ex h X).map f = ex h' (X.map f) := by
  have : ∀ Y : Matrix ι ι A, (h • Y).map f = h' • Y.map f := fun Y => by ext; simp [e]
  rw [ex, ex, Matrix.map_add _ (map_add f), Matrix.map_add _ (map_add f), this,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_mul]
theorem Fg_map (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) {h' : B} (e : f h = h') (a : Hf h) (b : Hf h')
    (tw : WeightInvolutionCompatible τ wt) (Z : Matrix ι ι A) :
    GeneralLinearGroup.map f (RadicalParametrization a tw Z) = RadicalParametrization b tw (Z.map f) := Units.ext (by
  have k : (P h τ wt Z).map f = P h' τ wt (Z.map f) := by
    ext a b
    simp only [P, prj, map_apply, Matrix.smul_apply, Matrix.sub_apply, dl, of_apply, sz, smul_eq_mul, map_mul, map_sub, hf, e]
    split_ifs <;> simp [hf]
  show (ex h (P h τ wt Z)).map f = ex h' (P h' τ wt (Z.map f))
  rw [ex_map f e, k])
theorem dl_eq_mul_conjTranspose_mul {S : Matrix ι ι A} (hS : ∀ i j, S i j = if j = τ i then 1 else 0) (hτ : ∀ i, τ (τ i) = i)
    (X : Matrix ι ι A) : dl τ X = S * Xᴴ * S := by
  ext a b
  have e1 : ∀ Y : Matrix ι ι A, ∀ a c, (S * Y) a c = Y (τ a) c := fun Y a c => by
    rw [mul_apply, Finset.sum_eq_single (τ a) (fun j _ h => by rw [hS, if_neg h, zero_mul]) (by simp), hS, if_pos rfl, one_mul]
  have e2 : ∀ Y : Matrix ι ι A, ∀ a c, (Y * S) a c = Y a (τ c) := fun Y a c => by
    rw [mul_apply, Finset.sum_eq_single (τ c) (fun j _ h => by
      rw [hS, if_neg (fun e => h (by rw [e, hτ])), mul_zero]) (by simp), hS, if_pos (hτ c).symm, mul_one]
  rw [e2, e1]; simp [dl]
theorem mem_unitaryGroup_iff_mul_twistedAdjoint {S : Matrix ι ι A} (hS : ∀ i j, S i j = if j = τ i then 1 else 0) (hτ : ∀ i, τ (τ i) = i)
    (hS2 : S * S = 1) {g : GL ι A} : g ∈ UnitaryLift.UG S ↔ g.val * dl τ g.val = 1 := by
  rw [dl_eq_mul_conjTranspose_mul hS hτ]
  constructor
  · intro (h : g.val * S * g.valᴴ = S)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS2]
  · intro h
    show g.val * S * g.valᴴ = S
    have := congrArg (· * S) h
    simp only [Matrix.mul_assoc, hS2, Matrix.mul_one, Matrix.one_mul] at this
    simpa only [Matrix.mul_assoc] using this
theorem map_mul_dl_eq_one (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) {g : GL ι A} (h : g.val * dl τ g.val = 1) :
    (GeneralLinearGroup.map f g).val * dl τ (GeneralLinearGroup.map f g).val = 1 := by
  have := congrArg (Matrix.map · f) h
  simp only [Matrix.map_mul, twistedAdjoint_map f hf, Matrix.map_one _ (map_zero f) (map_one f)] at this
  exact this
theorem rad_gl (f : A →+* B) {g : GL ι A} (h : Rad wt g.val) : Rad wt (GeneralLinearGroup.map f g).val := fun a b e => by
  show f (g.val a b) = _
  rw [h a b e, one_apply, one_apply]; split_ifs <;> simp
def mkV (X : Matrix ι ι A) (Y : Matrix ι ι B) : Matrix ι ι (A × B) := of fun i j => (X i j, Y i j)
theorem prodMatrix_mul₂ (X X' : Matrix ι ι A) (Y Y' : Matrix ι ι B) : mkV X Y * mkV X' Y' = mkV (X * X') (Y * Y') := by
  ext a b <;> simp [mkV, mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem prodMatrix_one₂ : mkV (1 : Matrix ι ι A) (1 : Matrix ι ι B) = 1 := by
  ext a b <;> by_cases e : a = b <;> simp [mkV, one_apply, e]
theorem twistedAdjoint_prodMatrix (X : Matrix ι ι A) (Y : Matrix ι ι B) : dl τ (mkV X Y) = mkV (dl τ X) (dl τ Y) := rfl
def mkP (a : GL ι A) (b : GL ι B) : GL ι (A × B) :=
  ⟨mkV a.val b.val, mkV (a⁻¹).val (b⁻¹).val, by simp [prodMatrix_mul₂, prodMatrix_one₂], by simp [prodMatrix_mul₂, prodMatrix_one₂]⟩
theorem prodUnit_mul_twistedAdjoint {a : GL ι A} {b : GL ι B} (h1 : a.val * dl τ a.val = 1) (h2 : b.val * dl τ b.val = 1) :
    (mkP a b).val * dl τ (mkP a b).val = 1 := by
  show mkV _ _ * dl τ (mkV _ _) = 1
  rw [twistedAdjoint_prodMatrix, prodMatrix_mul₂, h1, h2, prodMatrix_one₂]
theorem rad_prodUnit {a : GL ι A} {b : GL ι B} (h1 : Rad wt a.val) (h2 : Rad wt b.val) : Rad wt (mkP a b).val := fun i j e => by
  show (a.val i j, b.val i j) = _
  rw [h1 i j e, h2 i j e]
  exact congrFun (congrFun (prodMatrix_one₂ (A := A) (B := B)) i) j
theorem map_fst (a : GL ι A) (b : GL ι B) : GeneralLinearGroup.map (RingHom.fst A B) (mkP a b) = a := Units.ext (by ext; rfl)
theorem map_snd (a : GL ι A) (b : GL ι B) : GeneralLinearGroup.map (RingHom.snd A B) (mkP a b) = b := Units.ext (by ext; rfl)
end alg
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI p_ext)
theorem Hf.map {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] {h : A} (a : Hf h) (f : A →+* B)
    (hf : ∀ x, f (star x) = star (f x)) : Hf (f h) :=
  ⟨by rw [← map_add, a.two, map_one], by rw [← hf, a.st]⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem hE : Hf (2⁻¹ : E) := ⟨by norm_num, by simp⟩
theorem hA : Hf (φK E 2⁻¹) := hE.map (φK E) φK_star
abbrev sn (E : Type) [Field E] [NumberField E] [IsCMField E] : AdeleRingProduct E →+* AutomorphicRepresentationsGL.FiniteAdeles₄ E := RingHom.snd _ _
abbrev fs (E : Type) [Field E] [NumberField E] [IsCMField E] : AdeleRingProduct E →+* ArchimedeanCompletionProduct E := RingHom.fst _ _
theorem adeleComponent_star (x : AdeleRingProduct E) : sn E (star x) = star (sn E x) := rfl
theorem fs_star (x : AdeleRingProduct E) : fs E (star x) = star (fs E x) := rfl
theorem hB : Hf (sn E (φK E 2⁻¹)) := hA.map _ adeleComponent_star
theorem tw_parabolicWeight {u : UnitaryBorelDatum S} {j : ℕ} (h : j ≤ u.n) : WeightInvolutionCompatible u.τ (u.maximalParabolicCocharacter₂ j) where
  inv := u.ττ
  neg i := by
    simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂, u.neg]
    split_ifs <;> omega
  bd i := by
    simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂]
    split_ifs <;> simp
theorem radical_mul_twistedAdjoint (u : UnitaryBorelDatum S) {wt} {x : unitaryUnipotentRadical S wt} : x.1.1.val * dl u.τ x.1.1.val = 1 := (mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).1 x.1.2
theorem fg_mem (u : UnitaryBorelDatum S) {wt} (tw : WeightInvolutionCompatible u.τ wt) (q : Matrix ι ι E) :
    ∃ η : unitaryUnipotentRadical S wt, η.1 ∈ ΓU S ∧ pF η.1.1 = RadicalParametrization hB tw (q.map ((sn E).comp (φK E))) := by
  have e : GeneralLinearGroup.map (φK E) (RadicalParametrization hE tw q) = RadicalParametrization hA tw (q.map (φK E)) :=
    Fg_map (φK E) φK_star rfl hE hA tw q
  have m : RadicalParametrization hA tw (q.map (φK E)) ∈ UnitaryLift.UG S := (mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).2 (radicalParametrization_mul_twistedAdjoint _ _ _)
  refine ⟨⟨⟨_, m⟩, mem_unipotentRadical_iff.2 (Fg_rad hA tw _)⟩, mem_ΓU.2 ⟨_, e⟩, ?_⟩
  exact Fg_map (sn E) adeleComponent_star rfl hA hB tw _
theorem Fg_cont {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    {h : A} (hf : Hf h) {wt τ} (tw : WeightInvolutionCompatible (ι := ι) τ wt) : Continuous (RadicalParametrization hf tw) := by
  have c0 : Continuous fun Z : Matrix ι ι A => sz wt Z := continuous_matrix fun a b => by
    simp only [sz, of_apply]
    split_ifs
    · exact continuous_id.matrix_elem a b
    · exact continuous_const
  have c1 : Continuous fun Z : Matrix ι ι A => P h τ wt Z := by
    have : Continuous fun X : Matrix ι ι A => dl τ X := continuous_matrix fun a b =>
      continuous_star.comp (continuous_id.matrix_elem _ _)
    exact ((continuous_id.sub this).const_smul h).comp c0
  have c2 : Continuous fun X : Matrix ι ι A => ex h X := by
    unfold ex; exact (continuous_const.add continuous_id).add ((continuous_id.matrix_mul continuous_id).const_smul h)
  exact cont_gl (fun i j => (c2.comp c1).matrix_elem i j) fun i j => (c2.comp c1.neg).matrix_elem i j
theorem dens (u : UnitaryBorelDatum S) {wt} (tw : WeightInvolutionCompatible u.τ wt) (x : unitaryUnipotentRadical S wt) {W : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hW : W ∈ 𝓝 1) :
    ∃ η : unitaryUnipotentRadical S wt, η.1 ∈ ΓU S ∧ pF (η⁻¹ * x).1.1 ∈ W := by
  set v := pF x.1.1 with hv
  have v1 : Rad wt v.val := rad_gl _ (mem_unipotentRadical_iff.1 x.2)
  have v2 : v.val * dl u.τ v.val = 1 := map_mul_dl_eq_one _ adeleComponent_star (radical_mul_twistedAdjoint u)
  set Z0 := lo (sn E (φK E 2⁻¹)) (v.val - 1)
  have c : Continuous fun Z => (RadicalParametrization hB tw Z)⁻¹ * v := (Fg_cont hB tw).inv.mul continuous_const
  have e0 : (RadicalParametrization hB tw Z0)⁻¹ * v = 1 := by rw [Fg_lo hB tw v1 v2, inv_mul_cancel]
  have hn := c.continuousAt.preimage_mem_nhds (x := Z0) (by rwa [e0])
  have h0 : DenseRange ((sn E).comp (φK E)) := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := E)
  have hd : DenseRange fun q : Matrix ι ι E => q.map ((sn E).comp (φK E)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => h0
  obtain ⟨_, h1, q, rfl⟩ := mem_closure_iff_nhds.1 (hd Z0) _ hn
  obtain ⟨η, h2, h3⟩ := fg_mem u tw q
  refine ⟨η, h2, ?_⟩
  have : pF (η⁻¹ * x).1.1 = (RadicalParametrization hB tw (q.map ((sn E).comp (φK E))))⁻¹ * v := by
    rw [← h3]; simp [hv]
  rw [this]; exact h1
def radicalArchimedeanPart (u : UnitaryBorelDatum S) {wt} (x : unitaryUnipotentRadical S wt) : unitaryUnipotentRadical S wt :=
  ⟨⟨mkP (pI x.1.1) 1, (mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).2 (prodUnit_mul_twistedAdjoint (map_mul_dl_eq_one _ fs_star (radical_mul_twistedAdjoint u)) (by simp [twistedAdjoint_one₂ u.ττ]))⟩,
    mem_unipotentRadical_iff.2 (rad_prodUnit (rad_gl _ (mem_unipotentRadical_iff.1 x.2)) (fun a b _ => rfl))⟩
def fP (u : UnitaryBorelDatum S) {wt} (x : unitaryUnipotentRadical S wt) : unitaryUnipotentRadical S wt :=
  ⟨⟨mkP 1 (pF x.1.1), (mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).2 (prodUnit_mul_twistedAdjoint (by simp [twistedAdjoint_one₂ u.ττ]) (map_mul_dl_eq_one _ adeleComponent_star (radical_mul_twistedAdjoint u)))⟩,
    mem_unipotentRadical_iff.2 (rad_prodUnit (fun a b _ => rfl) (rad_gl _ (mem_unipotentRadical_iff.1 x.2)))⟩
theorem archimedeanPart_mul_finitePart (u : UnitaryBorelDatum S) {wt} (x : unitaryUnipotentRadical S wt) : radicalArchimedeanPart u x * fP u x = x := Subtype.ext (Subtype.ext (p_ext
  (by show pI (mkP _ _ * mkP _ _) = _; simp [map_fst]) (by show pF (mkP _ _ * mkP _ _) = _; simp [map_snd])))
theorem continuous_rP (u : UnitaryBorelDatum S) {wt} : Continuous (radicalArchimedeanPart u (wt := wt)) := by
  have c : Continuous fun x : unitaryUnipotentRadical S wt => pI x.1.1 := (glMap_cont continuous_fst).comp (by fun_prop)
  refine Continuous.subtype_mk (Continuous.subtype_mk (cont_gl (fun i j => ?_) fun i j => ?_) _) _
  · exact ((gl_entry_cont i j).comp c).prodMk continuous_const
  · exact ((gl_inv_entry_cont i j).comp c).prodMk continuous_const
theorem reduceU (u : UnitaryBorelDatum S) {wt} (tw : WeightInvolutionCompatible u.τ wt) {K : Set (unitaryUnipotentRadical S wt)} (hK : IsCompact K) {W : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))}
    (hW : W ∈ 𝓝 1) : ∃ Sx : Set (unitaryUnipotentRadical S wt), IsCompact Sx ∧ (∀ Y ∈ Sx, pF Y.1.1 = 1) ∧
      ∀ x ∈ K, ∃ γ : unitaryUnipotentRadical S wt, γ.1 ∈ ΓU S ∧ ∃ Y ∈ Sx, ∃ w : unitaryUnipotentRadical S wt, pI w.1.1 = 1 ∧ pF w.1.1 ∈ W ∧ x = γ * Y * w := by
  have pc : Continuous fun x : unitaryUnipotentRadical S wt => pF x.1.1 := (glMap_cont continuous_snd).comp (by fun_prop)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun η : {η : unitaryUnipotentRadical S wt // η.1 ∈ ΓU S} => {x | pF (η.1⁻¹ * x).1.1 ∈ interior W})
    (fun η => isOpen_interior.preimage (pc.comp (continuous_const_mul _))) fun x hx => Set.mem_iUnion.2 (by
      obtain ⟨η, h1, h2⟩ := dens u tw x (interior_mem_nhds.2 hW)
      exact ⟨⟨η, h1⟩, h2⟩)
  refine ⟨⋃ η ∈ t, (fun x => radicalArchimedeanPart u (η.1⁻¹ * x)) '' K, t.isCompact_biUnion fun η _ =>
    hK.image ((continuous_rP u).comp (continuous_const_mul _)), fun Y hY => ?_, fun x hx => ?_⟩
  · obtain ⟨η, -, x, -, rfl⟩ := Set.mem_iUnion₂.1 hY
    exact map_snd _ _
  · obtain ⟨η, h1, h2⟩ := Set.mem_iUnion₂.1 (ht hx)
    refine ⟨η.1, η.2, _, Set.mem_iUnion₂.2 ⟨η, h1, x, hx, rfl⟩, fP u (η.1⁻¹ * x), map_fst _ _, ?_, ?_⟩
    · show pF (mkP _ _) ∈ W
      rw [show pF (mkP 1 (pF (η.1⁻¹ * x).1.1)) = _ from map_snd _ _]
      exact interior_subset h2
    · rw [mul_assoc, archimedeanPart_mul_finitePart, mul_inv_cancel_left]
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI p_ext d1 lL step_leftMul_archimedeanMatrix norm_leftMul_le continuous_archimedeanMatrix₂ archimedeanMatrix_mul₂ near_L)
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {R : Subgroup H}
  {d : H → ℝ} {α : H → ℂ} {μ : Measure H} [μ.IsHaarMeasure]
theorem norm_convolution_sub_integral_le (h : Ker M R d α) : ∃ K2 : Set H, IsCompact K2 ∧ ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧
    ∀ φ : H → ℂ, Continuous φ → ∀ (g : H) (A : ℝ), 0 ≤ A →
    ∫⁻ x in K2, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A → ‖cv μ α φ g‖ ≤ B * A ∧
    ∀ (Γ N : Subgroup H) [Countable Γ] [LocallyCompactSpace N] (ν : Measure N) (E S : Set N) (ε : ℝ), IsQ Γ N ν E → 0 ≤ ε →
    ε ≤ ε0 → (∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) →
    (∀ Y ∈ S, g⁻¹ * Y.1 * g ∈ R ∧ d (g⁻¹ * Y.1 * g)⁻¹ ≤ ε) →
    (∀ u ∈ E, ∃ γ : N, γ.1 ∈ Γ ∧ ∃ Y ∈ S, ∃ w : N, (∀ Y ∈ S, w * Y = Y * w) ∧
      (∀ z, α ((g⁻¹ * w.1 * g)⁻¹ * z) = α z) ∧ u = γ * Y * w) →
    ‖cv μ α φ g - ∫ u in E, cv μ α φ (u.1 * g) ∂ν‖ ≤ B * ε ^ (j + 1) * A := by
  obtain ⟨K2, hK2, H⟩ := diff (μ := μ) h
  refine ⟨K2, hK2, fun j => ?_⟩
  obtain ⟨B, ε0, B0, e0, H1⟩ := H (j + 1)
  obtain ⟨B', ε', B0', e0', H0⟩ := H 0
  refine ⟨B' + B, ε0, by positivity, e0, fun φ hφ g A A0 hA => ?_⟩
  have b0 : ‖cv μ α φ g‖ ≤ B' * A := by
    simpa [IteratedDifference₅] using H0 φ hφ _ A A0 hA 0 [] le_rfl e0'.le rfl (by simp)
  refine ⟨b0.trans (mul_le_mul_of_nonneg_right (by linarith) A0), fun Γ N _ _ ν E S ε q e1 hε hΓ hS hE => ?_⟩
  have cc := continuous_convolution_compactSupport (μ := μ) h.1 h.2.1 hφ
  have := mz q (S := S) (W := {w | (∀ Y ∈ S, w * Y = Y * w) ∧ ∀ z, α ((g⁻¹ * w.1 * g)⁻¹ * z) = α z})
    (f := fun u => cv μ α φ (u.1 * g)) (j := j) (B := B * ε ^ (j + 1) * A)
    (fun u hu => let ⟨γ, a, Y, b, w, c1, c2, c3⟩ := hE u hu; ⟨γ, a, Y, b, w, ⟨c1, c2⟩, c3⟩)
    (fun Y hY w hw => by rwa [mul_assoc, hw.1 Y hY, inv_mul_cancel_left]) (by fun_prop)
    (fun γ hγ u => by simp only [cv, Subgroup.coe_mul, mul_assoc, hΓ _ hγ])
    (fun w hw u => by
      have : (u * w).1 * g = u.1 * g * (g⁻¹ * w.1 * g) := by simp [mul_assoc]
      rw [this, convolution_mul_right]; simp only [hw.2, cv])
    fun L h1 h2 => by
      rw [iteratedDifference_eq_of_forall2 (g := fun y => cv μ α φ (g * y)) (fun _ u x => x = g⁻¹ * u.1 * g) L.length
        (fun _ _ _ h => h) (fun _ u x _ h => by rw [h]; congr 1; simp [mul_assoc])
        (l' := (L.map fun Y => g⁻¹ * Y.1 * g).map fun y u => u * y) ?_ 0 1 1 (by simp) (by simp)]
      · refine H1 φ hφ _ A A0 hA ε _ e1 hε (by simp [h1]) fun y hy => ?_
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hy
        exact hS Y (h2 Y hY)
      · rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        rintro Y hY k u x rfl
        simp [mul_assoc]
  simp only [OneMemClass.coe_one, one_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) A0)
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
def ArchimedeanSubgroup (S : Matrix ι ι (AdeleRingProduct E)) : Subgroup (UnitaryLift.UG S) := (pF.comp (UnitaryLift.UG S).subtype).ker
theorem mem_archimedeanSubgroup_iff {y : UnitaryLift.UG S} : y ∈ ArchimedeanSubgroup S ↔ pF y.1 = 1 := Iff.rfl
def dU (g : UnitaryLift.UG S) : ℝ := d1 g.1
def IsGen (α : UnitaryLift.UG S → ℂ) : Prop := HasCompactSupport α ∧
  ∃ (a : (ι → ι → ArchimedeanCompletionProduct E) → ℂ) (b : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ IsLocallyConstant b ∧
    ∀ g, α g = a (matL g.1) * b (pF g.1)
theorem continuous_finiteProjection : Continuous fun g : UnitaryLift.UG S => pF g.1 := (glMap_cont continuous_snd).comp continuous_subtype_val
theorem continuous_archimedeanMatrix : Continuous fun g : UnitaryLift.UG S => matL g.1 := continuous_archimedeanMatrix₂.comp continuous_subtype_val
theorem archimedeanMatrix_eq_of_infiniteProjection_eq {g h : GL ι (AdeleRingProduct E)} (e : pI g = pI h) : matL g = matL h := by
  funext a b
  exact congrArg (fun g : GL ι _ => g.val a b) e
theorem IsGen.cont {α : UnitaryLift.UG S → ℂ} (h : IsGen α) : Continuous α := by
  obtain ⟨_, a, b, ha, hb, e⟩ := h
  rw [funext e]
  exact (ha.continuous.comp continuous_archimedeanMatrix).mul (hb.continuous.comp continuous_finiteProjection)
theorem near_R {V : Set (UnitaryLift.UG S)} (hV : V ∈ 𝓝 1) : ∃ δ > (0 : ℝ), ∀ y ∈ ArchimedeanSubgroup S, dU y⁻¹ ≤ δ → y ∈ V := by
  obtain ⟨V', h1, h2⟩ := mem_nhds_subtype _ _ _ |>.1 hV
  have h3 : (fun x : GL ι (AdeleRingProduct E) => x⁻¹) ⁻¹' V' ∈ 𝓝 1 := (continuous_inv.tendsto' _ _ inv_one) h1
  obtain ⟨δ, d0, hδ⟩ := near_L h3
  refine ⟨δ, d0, fun y hy hd => h2 ?_⟩
  have := hδ y⁻¹.1 (by rw [InvMemClass.coe_inv, map_inv, mem_archimedeanSubgroup_iff.1 hy, inv_one]) hd
  simpa using this
theorem ker_and_exists_nhds_left_invariant {α : UnitaryLift.UG S → ℂ} (h : IsGen α) : Ker (ι → ι → ArchimedeanCompletionProduct E) (ArchimedeanSubgroup S) dU α ∧ ∃ V ∈ 𝓝 (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)),
    ∀ y : UnitaryLift.UG S, pI y.1 = 1 → pF y.1 ∈ V → ∀ z, α (y⁻¹ * z) = α z := by
  classical
  have ac := h.cont
  obtain ⟨as, a, b, ha, hb, e⟩ := h
  set C := (fun g : UnitaryLift.UG S => pF g.1) '' tsupport α with hCd
  have hC : IsCompact C := as.isCompact.image continuous_finiteProjection
  obtain ⟨C0, hC0⟩ := hC.exists_bound_of_continuousOn hb.continuous.continuousOn
  refine ⟨⟨ac, as, fun V hV => near_R hV, fun g => matL g.1, fun g => lL (matL g.1 - matL (1 : GL ι (AdeleRingProduct E))),
    Fintype.card ι, |C0|, a, fun g => if pF g.1 ∈ C then b (pF g.1) else 0, continuous_archimedeanMatrix, by positivity,
    fun g x => step_leftMul_archimedeanMatrix _ _, fun g => norm_leftMul_le _, ha, fun g => ?_, fun y hy g => ?_⟩, ?_⟩
  · beta_reduce
    split_ifs with hg
    · exact (hC0 _ hg).trans (le_abs_self _)
    · simp
  · have e1 : pF (y * g).1 = pF g.1 := by
      rw [Subgroup.coe_mul, map_mul, mem_archimedeanSubgroup_iff.1 hy, one_mul]
    beta_reduce
    split_ifs with hg
    · rw [e, e1]
    · rw [image_eq_zero_of_notMem_tsupport fun hs => hg (e1 ▸ ⟨_, hs, rfl⟩), mul_zero]
  · have tube : ∀ᶠ y in 𝓝 (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ∀ z ∈ C, b (y⁻¹ * z) = b z :=
      hC.eventually_forall_of_forall_eventually (P := fun y z => b (y⁻¹ * z) = b z) fun z0 _ => by
        have c : Continuous fun p : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) × GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => p.1⁻¹ * p.2 := by fun_prop
        have e1 := c.continuousAt (x := (1, z0)) |>.eventually (hb.eventually_eq _)
        have e2 := (continuous_snd (X := GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).continuousAt (x := ((1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), z0)) |>.eventually (hb.eventually_eq _)
        filter_upwards [e1, e2] with p h1 h2
        simp only [inv_one, one_mul] at h1 h2
        rw [h1, h2]
    refine ⟨_, inter_mem tube ((continuous_inv.tendsto' _ _ inv_one) tube), fun y h1 h2 z => ?_⟩
    have m : matL (y⁻¹ * z).1 = matL z.1 := archimedeanMatrix_eq_of_infiniteProjection_eq (by simp [h1])
    have f1 : pF (y⁻¹ * z).1 = (pF y.1)⁻¹ * pF z.1 := by simp
    by_cases hz : z ∈ tsupport α
    · rw [e, e z, m, f1, h2.1 _ ⟨z, hz, rfl⟩]
    by_cases hz' : y⁻¹ * z ∈ tsupport α
    · have := h2.2 (pF (y⁻¹ * z).1) ⟨_, hz', rfl⟩
      rw [inv_inv, f1, mul_inv_cancel_left] at this
      rw [e, e z, m, f1, this]
    · rw [image_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hz']
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI p_ext d1 lL step_leftMul_archimedeanMatrix norm_leftMul_le continuous_archimedeanMatrix₂ archimedeanMatrix_mul₂ near_L d1_conj contract
  aT_F e_norm)
section alg
variable {A : Type} [CommRing A] [StarRing A] {ι : Type} [Fintype ι] [DecidableEq ι] {wt : ι → ℤ} {τ : ι → ι}
def IsWeightTriangular (wt : ι → ℤ) (X : Matrix ι ι A) : Prop := ∀ a b, wt a < wt b → X a b = 0
theorem IsStrictlyWeightTriangular.conj {X Y Y' : Matrix ι ι A} (hX : IsStrictlyWeightTriangular wt X) (hY : IsWeightTriangular wt Y) (hY' : IsWeightTriangular wt Y') : IsStrictlyWeightTriangular wt (Y * X * Y') := by
  intro a b h
  rw [mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (wt a) (wt c) with e | e
  · rw [hY a c e]; simp
  rcases le_or_gt (wt c) (wt d) with e' | e'
  · rw [hX c d e']; simp
  rw [hY' d b (by omega)]; simp
theorem IsWeightTriangular.dl (hn : ∀ i, wt (τ i) = -wt i) {X : Matrix ι ι A} (h : IsWeightTriangular wt X) : IsWeightTriangular wt (dl τ X) := fun a b e => by
  rw [show UnitaryCuspidalDecay.dl τ X a b = star (X (τ b) (τ a)) from rfl, h (τ b) (τ a) (by rw [hn, hn]; omega), star_zero]
theorem IsWeightTriangular.mono {w w' : ι → ℤ} (hm : ∀ a b, w' a < w' b → w a < w b) {X : Matrix ι ι A} (h : IsWeightTriangular w X) : IsWeightTriangular w' X :=
  fun a b e => h a b (hm a b e)
end alg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem weight_lt_of_parabolicWeight_lt (u : UnitaryBorelDatum S) (j : ℕ) (a b : ι) (h : u.maximalParabolicCocharacter₂ j a < u.maximalParabolicCocharacter₂ j b) : u.wt a < u.wt b := by
  simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂] at h
  split_ifs at h <;> omega
theorem inv_val_eq_twistedAdjoint (u : UnitaryBorelDatum S) (g : UnitaryLift.UG S) : (g.1⁻¹).val = dl u.τ g.1.val := by
  have h := (mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).1 g.2
  rw [← Matrix.mul_one (g.1⁻¹).val, ← h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]
theorem conj_rad (u : UnitaryBorelDatum S) {j : ℕ} (hj : j ≤ u.n) {ω : UnitaryLift.UG S} (hω : Up u.wt ω) {Z : GL ι (AdeleRingProduct E)}
    (hZ : Rad (u.maximalParabolicCocharacter₂ j) Z.val) : Rad (u.maximalParabolicCocharacter₂ j) (ω.1⁻¹ * Z * ω.1).val := by
  have l1 : IsWeightTriangular (u.maximalParabolicCocharacter₂ j) ω.1.val := IsWeightTriangular.mono (weight_lt_of_parabolicWeight_lt u j) hω
  have l2 : IsWeightTriangular (u.maximalParabolicCocharacter₂ j) (ω.1⁻¹).val := by
    rw [inv_val_eq_twistedAdjoint u]; exact IsWeightTriangular.dl (tw_parabolicWeight hj).neg l1
  refine rad_iff.2 ?_
  have := IsStrictlyWeightTriangular.conj (rad_iff.1 hZ) l2 l1
  convert this using 1
  simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]
theorem a_eq {a : UnitaryLift.UG S} {t : ι → ℝ} (h : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) : a.1 = aT t :=
  Units.ext h
theorem aT_ent (t : ι → ℝ) (i j : ι) : ‖((aT t : GL ι (AdeleRingProduct E)).val i j).1‖ ≤ Real.exp ‖t‖ := by
  show ‖((diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i) : Matrix ι ι (AdeleRingProduct E)) i j).1‖ ≤ _
  by_cases e : i = j
  · subst e
    rw [diagonal_apply_eq]
    have := e_norm (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (t i) 1
    rw [mul_one, Prod.fst_one, norm_one, mul_one] at this
    rw [this]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (norm_le_pi_norm t i))
  · rw [diagonal_apply_ne _ e, Prod.fst_zero, norm_zero]; positivity
theorem ht_aT (t : ι → ℝ) : ht (aT t : GL ι (AdeleRingProduct E)) ≤ (1 + Fintype.card ι ^ 2) * Real.exp ‖t‖ := by
  have h2 : ∀ w : AdelicSymplecticBasics.Pl E, max 1 ‖fun i j => AutomorphicRepresentationsGL.ev w (((aT t : GL ι (AdeleRingProduct E)).val i j).2)‖ = 1 := fun w => by
    refine max_eq_left ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2
      fun j => ?_)
    have : ((aT t : GL ι (AdeleRingProduct E)).val i j).2 = (1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j :=
      congrArg (fun g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => g.val i j) (aT_F t)
    rw [this, one_apply]
    split_ifs <;> simp
  unfold ht
  simp only [h2, finprod_one, mul_one]
  have e1 : 1 ≤ Real.exp ‖t‖ := Real.one_le_exp (norm_nonneg _)
  have : ∑ i, ∑ j, ‖((aT t : GL ι (AdeleRingProduct E)).val i j).1‖ ≤ Fintype.card ι ^ 2 * Real.exp ‖t‖ := by
    calc _ ≤ ∑ i : ι, ∑ j : ι, Real.exp ‖t‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => aT_ent t i j
      _ = _ := by simp [Finset.card_univ]; ring
  nlinarith
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI p_ext d1 lL step_leftMul_archimedeanMatrix norm_leftMul_le continuous_archimedeanMatrix₂ archimedeanMatrix_mul₂ near_L d1_conj contract
  aT_F e_norm fin_comm)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
def ConvolutionConstantTermBound (μ : Measure (UnitaryLift.UG S)) (α : UnitaryLift.UG S → ℂ) (K2 : Set (UnitaryLift.UG S)) : Prop := ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧
    ∀ φ : UnitaryLift.UG S → ℂ, Continuous φ → ∀ (g : UnitaryLift.UG S) (A : ℝ), 0 ≤ A →
    ∫⁻ x in K2, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A → ‖cv μ α φ g‖ ≤ B * A ∧
    ∀ (Γ N : Subgroup (UnitaryLift.UG S)) [Countable Γ] [LocallyCompactSpace N] (ν : Measure N) (Q S' : Set N) (ε : ℝ),
    IsQ Γ N ν Q → 0 ≤ ε → ε ≤ ε0 → (∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) →
    (∀ Y ∈ S', g⁻¹ * Y.1 * g ∈ ArchimedeanSubgroup S ∧ dU (g⁻¹ * Y.1 * g)⁻¹ ≤ ε) →
    (∀ u ∈ Q, ∃ γ : N, γ.1 ∈ Γ ∧ ∃ Y ∈ S', ∃ w : N, (∀ Y ∈ S', w * Y = Y * w) ∧
      (∀ z, α ((g⁻¹ * w.1 * g)⁻¹ * z) = α z) ∧ u = γ * Y * w) →
    ‖cv μ α φ g - ∫ u in Q, cv μ α φ (u.1 * g) ∂ν‖ ≤ B * ε ^ (j + 1) * A
theorem exists_compact_convolutionConstantTermBound {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure] {α : UnitaryLift.UG S → ℂ} (h : Ker (ι → ι → ArchimedeanCompletionProduct E) (ArchimedeanSubgroup S) dU α) :
    ∃ K2, IsCompact K2 ∧ ConvolutionConstantTermBound μ α K2 := norm_convolution_sub_integral_le h
theorem convolution_rational_mul₂ {μ : Measure (UnitaryLift.UG S)} {α φ : UnitaryLift.UG S → ℂ} (hφ : Aut φ) {γ : UnitaryLift.UG S} (h : γ ∈ ΓU S) (y) :
    cv μ α φ (γ * y) = cv μ α φ y := by
  simp only [cv, mul_assoc, hφ.2 γ h]
theorem ht_sieg (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) {Ω : Set (UnitaryLift.UG S)} (hΩ : u.IsΩ Ω) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ ω ∈ Ω, ∀ a : UnitaryLift.UG S, ∀ k ∈ UnitaryAdelicMaximalCompact S, ∀ t : ι → ℝ, a.1 = aT t →
      ht (ω * a * k).1 ≤ C1 * Real.exp ‖t‖ := by
  obtain ⟨h1, hm, hc, -⟩ := hH
  obtain ⟨R1, hR1⟩ := hΩ.1.exists_bound_of_continuousOn (f := fun g : UnitaryLift.UG S => ht g.1)
    (hc.comp continuous_subtype_val).continuousOn
  obtain ⟨R2, hR2⟩ := hI.1.exists_bound_of_continuousOn (f := fun g : UnitaryLift.UG S => ht g.1)
    (hc.comp continuous_subtype_val).continuousOn
  refine ⟨1 + |R1| * |R2| * (1 + Fintype.card ι ^ 2), le_add_of_nonneg_right (by positivity), fun ω hω a k hk t e => ?_⟩
  have b1 : ht ω.1 ≤ |R1| := (Real.le_norm_self _).trans ((hR1 ω hω).trans (le_abs_self _))
  have b2 : ht k.1 ≤ |R2| := (Real.le_norm_self _).trans ((hR2 k hk).trans (le_abs_self _))
  have b3 := ht_aT (E := E) t
  rw [← e] at b3
  have p1 := h1 ω.1; have p2 := h1 a.1; have p3 := h1 k.1
  have := (hm (ω.1 * a.1) k.1).trans (mul_le_mul_of_nonneg_right (hm ω.1 a.1) (by linarith))
  have e1 : 1 ≤ Real.exp ‖t‖ := Real.one_le_exp (norm_nonneg _)
  calc ht (ω * a * k).1 = ht (ω.1 * a.1 * k.1) := rfl
    _ ≤ ht ω.1 * ht a.1 * ht k.1 := this
    _ ≤ |R1| * ((1 + Fintype.card ι ^ 2) * Real.exp ‖t‖) * |R2| := by gcongr <;> linarith
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg R1) (abs_nonneg R2)) (by positivity : (0:ℝ) ≤ 1 + Fintype.card ι ^ 2)]
theorem pF_conj_siegel_decomposition {ω a k : UnitaryLift.UG S} {t : ι → ℝ} (ea : a.1 = aT t) (w : UnitaryLift.UG S) :
    pF ((ω * a * k)⁻¹ * w * (ω * a * k)).1 = (pF ω.1 * pF k.1)⁻¹ * pF w.1 * (pF ω.1 * pF k.1) := by
  have hg : pF (ω * a * k).1 = pF ω.1 * pF k.1 := by
    show pF (ω.1 * a.1 * k.1) = _
    rw [map_mul, map_mul, ea, aT_F (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E), mul_one]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_mul, map_inv, hg]
theorem infiniteProjection_conj_eq_one (g w : UnitaryLift.UG S) (h : pI w.1 = 1) : pI (g⁻¹ * w * g).1 = 1 := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_mul, map_inv, h, mul_one, inv_mul_cancel]
theorem dU_conj_le_mul_exp_neg (u : UnitaryBorelDatum S) {j : ℕ} (hj : j ≤ u.n) {ω a k : UnitaryLift.UG S} (hω : Up u.wt ω) {t : ι → ℝ} (ea : a.1 = aT t)
    {Y : UnitaryLift.UG S} (hY : Y ∈ unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j)) {s : ℝ} (hs : ∀ a b, u.maximalParabolicCocharacter₂ j b < u.maximalParabolicCocharacter₂ j a → s ≤ t a - t b) {R0 Rk : ℝ}
    (h0 : ‖matL (ω.1⁻¹ * Y.1⁻¹ * ω.1)‖ ≤ R0) (h1 : ‖matL k.1‖ ≤ Rk) (h2 : ‖matL k.1⁻¹‖ ≤ Rk) :
    dU ((ω * a * k)⁻¹ * Y * (ω * a * k))⁻¹ ≤
      Fintype.card ι * (Fintype.card ι * (Rk * R0) * Rk) * Real.exp (-s) := by
  have eg : ((ω * a * k)⁻¹ * Y * (ω * a * k))⁻¹.1 = k.1⁻¹ * ((aT t)⁻¹ * (ω.1⁻¹ * Y.1⁻¹ * ω.1) * aT t) * k.1 := by
    simp only [_root_.mul_inv_rev, inv_inv, Subgroup.coe_mul, InvMemClass.coe_inv, ea]; group
  show LocalHarmonicAnalysis.FlathNumberField.d1 _ ≤ _
  rw [eg]
  have hZ := conj_rad u hj hω (Z := Y.1⁻¹) (mem_unipotentRadical_iff.1 (inv_mem hY))
  have c1 := contract (τ := t) hZ hs
  have d0 : 0 ≤ LocalHarmonicAnalysis.FlathNumberField.d1 ((aT t)⁻¹ * (ω.1⁻¹ * Y.1⁻¹ * ω.1) * aT t) := norm_nonneg _
  have R00 : 0 ≤ R0 := (norm_nonneg _).trans h0
  refine (d1_conj k.1 _).trans ?_
  have Rk0 : 0 ≤ Rk := (norm_nonneg _).trans h1
  have e0 : 0 ≤ Real.exp (-s) * R0 := mul_nonneg (Real.exp_pos _).le R00
  have a1 := mul_le_mul h2 (c1.trans (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)) d0 Rk0
  have a2 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  have a3 := mul_le_mul a2 h1 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg Rk0 e0))
  have a4 := mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  exact a4.trans_eq (by ring)
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI p_ext d1 lL step_leftMul_archimedeanMatrix norm_leftMul_le continuous_archimedeanMatrix₂ archimedeanMatrix_mul₂ near_L d1_conj contract
  aT_F e_norm fin_comm)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem d4j (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) (hM : StMeas u) {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure]
    {α : UnitaryLift.UG S → ℂ} {K2 : Set (UnitaryLift.UG S)} (hc : ConvolutionConstantTermBound μ α K2) {V : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hV : V ∈ 𝓝 1)
    (hαV : ∀ y : UnitaryLift.UG S, pI y.1 = 1 → pF y.1 ∈ V → ∀ z, α (y⁻¹ * z) = α z)
    {Ω : Set (UnitaryLift.UG S)} (hΩ : u.IsΩ Ω) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ u.n) (J : ℕ) :
    ∃ C c3 ε0 : ℝ, 0 ≤ C ∧ 0 ≤ c3 ∧ 0 < ε0 ∧ ∀ φ B, 0 ≤ B → Aut φ → LocBd μ K2 B r φ →
      ∀ ν D, IsQ (ΓU S) (unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j)) ν D → ∀ g t (s : ℝ), u.Sieg Ω c g t →
      (∀ a b, u.maximalParabolicCocharacter₂ j b < u.maximalParabolicCocharacter₂ j a → s ≤ t a - t b) →
      ‖cv μ α φ g - ∫ x in D, cv μ α φ (x.1 * g) ∂ν‖ ≤ C * B * Real.exp (r * ‖t‖) ∧
      (c3 * Real.exp (-s) ≤ ε0 → ‖cv μ α φ g - ∫ x in D, cv μ α φ (x.1 * g) ∂ν‖ ≤
        C * B * Real.exp (r * ‖t‖) * (c3 * Real.exp (-s)) ^ (J + 1)) := by
  have tw := tw_parabolicWeight (u := u) hj2
  obtain ⟨-, -, -, -, hQ⟩ := hM
  obtain ⟨⟨ν0, D0, q0⟩, -⟩ := hQ (u.maximalParabolicCocharacter₂ j) tw.neg
    (fun a b h => not_lt.1 fun h' => absurd (weight_lt_of_parabolicWeight_lt u j _ _ h') (not_lt.2 h))
  obtain ⟨K0, hK0, hDK⟩ := q0.2.2.2
  have hKU : IsCompact (UnitaryAdelicMaximalCompact S : Set (UnitaryLift.UG S)) := hI.1
  have hC2 : IsCompact ((fun p : UnitaryLift.UG S × UnitaryLift.UG S => pF p.1.1 * pF p.2.1) '' (Ω ×ˢ (UnitaryAdelicMaximalCompact S : Set _))) :=
    (hΩ.1.prod hKU).image ((continuous_finiteProjection.comp continuous_fst).mul (continuous_finiteProjection.comp continuous_snd))
  have hW := conj_unif' hC2 hV
  obtain ⟨Sx, hSx, hSxF, hred⟩ := reduceU u tw hK0 hW
  obtain ⟨R0, hR0⟩ := (hΩ.1.prod hSx).exists_bound_of_continuousOn
    (f := fun p : UnitaryLift.UG S × unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j) => matL (p.1.1⁻¹ * p.2.1.1⁻¹ * p.1.1)) (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
  obtain ⟨Rk, hRk⟩ := hKU.exists_bound_of_continuousOn (f := fun g : UnitaryLift.UG S => matL g.1) continuous_archimedeanMatrix.continuousOn
  obtain ⟨Rh, hRh⟩ := hK0.exists_bound_of_continuousOn (f := fun x : unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j) => ht x.1.1)
    (hH.2.2.1.comp (by fun_prop)).continuousOn
  obtain ⟨C1, C11, hC1⟩ := ht_sieg u hI hH hΩ
  obtain ⟨B0, ε0, B00, e0, H⟩ := hc J
  set n' := (Fintype.card ι : ℝ)
  refine ⟨B0 * (1 + |Rh| ^ r) * C1 ^ r, n' * (n' * (|Rk| * |R0|) * |Rk|), ε0, by positivity, by positivity, e0,
    fun φ B B0' hφ hL ν D q g t s hS hs => ?_⟩
  obtain ⟨ω, hω, a, k, hk, rfl, ha, -⟩ := hS
  have ea := a_eq ha
  have htg := hC1 ω hω a k hk t ea
  set A := B * (C1 * Real.exp ‖t‖) ^ r with hAd
  have A0 : 0 ≤ A := by positivity
  have eA : A = B * Real.exp (r * ‖t‖) * C1 ^ r := by
    rw [hAd, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm ‖t‖ r]; ring
  have hB : ∀ (g' : UnitaryLift.UG S) (X : ℝ), 1 ≤ X → ht g'.1 ≤ X * (C1 * Real.exp ‖t‖) →
      ∫⁻ y in K2, ‖φ (g' * y)‖ₑ ∂μ ≤ ENNReal.ofReal (X ^ r * A) := fun g' X X1 h => (hL g').trans
    (ENNReal.ofReal_le_ofReal (by
      rw [hAd, ← mul_assoc, mul_comm (X ^ r) B, mul_assoc, ← Real.mul_rpow (by linarith) (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hH.1 g'.1]) h hr) B0'))
  have hmain : ∫⁻ y in K2, ‖φ (ω * a * k * y)‖ₑ ∂μ ≤ ENNReal.ofReal A := by
    simpa using hB _ 1 le_rfl (by rw [one_mul]; exact htg)
  have hint : ∫ x in D, cv μ α φ (x.1 * (ω * a * k)) ∂ν = ∫ x in D0, cv μ α φ (x.1 * (ω * a * k)) ∂ν0 :=
    q.integral_eq q0 fun γ hγ x => by rw [Subgroup.coe_mul, mul_assoc]; exact convolution_rational_mul₂ hφ hγ _
  rw [hint]
  have cvb : ‖cv μ α φ (ω * a * k)‖ ≤ B0 * A := (H φ hφ.1 _ A A0 hmain).1
  refine ⟨?_, fun hε => ?_⟩
  · have ib : ‖∫ x in D0, cv μ α φ (x.1 * (ω * a * k)) ∂ν0‖ ≤ B0 * (|Rh| ^ r * A) :=
      ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le q0 ((ae_restrict_mem₀ q0.2.1.nullMeasurableSet).mono fun x hx => by
        have hx' := hDK hx
        have h1 : ht x.1.1 ≤ |Rh| := (Real.le_norm_self _).trans ((hRh x hx').trans (le_abs_self _))
        have X1 : 1 ≤ |Rh| := (hH.1 _).trans h1
        refine (H φ hφ.1 _ _ (by positivity) (hB _ |Rh| X1 ?_)).1
        calc ht (x.1 * (ω * a * k)).1 = ht (x.1.1 * (ω * a * k).1) := rfl
          _ ≤ ht x.1.1 * ht (ω * a * k).1 := hH.2.1 _ _
          _ ≤ |Rh| * (C1 * Real.exp ‖t‖) := mul_le_mul h1 htg (by linarith [hH.1 (ω * a * k).1]) (by linarith))
    calc _ ≤ ‖cv μ α φ (ω * a * k)‖ + ‖∫ x in D0, cv μ α φ (x.1 * (ω * a * k)) ∂ν0‖ := norm_sub_le _ _
      _ ≤ B0 * A + B0 * (|Rh| ^ r * A) := add_le_add cvb ib
      _ = _ := by rw [eA]; ring
  · have key := (H φ hφ.1 (ω * a * k) A A0 hmain).2 (ΓU S) (unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j)) ν0 D0 Sx
      (n' * (n' * (|Rk| * |R0|) * |Rk|) * Real.exp (-s)) q0 (by positivity) hε hφ.2 (fun Y hY => ⟨?_, ?_⟩)
      (fun x hx => ?_)
    · refine key.trans ?_
      rw [eA]
      have : (1 : ℝ) ≤ 1 + |Rh| ^ r := le_add_of_nonneg_right (by positivity)
      set e := n' * (n' * (|Rk| * |R0|) * |Rk|) * Real.exp (-s)
      calc B0 * e ^ (J + 1) * (B * Real.exp (r * ‖t‖) * C1 ^ r) =
          (B0 * C1 ^ r * B * Real.exp (r * ‖t‖) * e ^ (J + 1)) * 1 := by ring
        _ ≤ (B0 * C1 ^ r * B * Real.exp (r * ‖t‖) * e ^ (J + 1)) * (1 + |Rh| ^ r) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    · exact mem_archimedeanSubgroup_iff.2 (by simp [hSxF Y hY] <;> group)
    · have k1 : ‖matL k.1‖ ≤ |Rk| := (hRk k hk).trans (le_abs_self _)
      have k2 : ‖matL k.1⁻¹‖ ≤ |Rk| := by simpa using (hRk k⁻¹ (inv_mem hk)).trans (le_abs_self _)
      exact dU_conj_le_mul_exp_neg u hj2 (hΩ.2 ω hω) ea Y.2 hs ((hR0 (ω, Y) ⟨hω, hY⟩).trans (le_abs_self _)) k1 k2
    · obtain ⟨γ, hγ, Y, hY, w, hw1, hw2, e⟩ := hred x (hDK hx)
      refine ⟨γ, hγ, Y, hY, w, fun Y' hY' => Subtype.ext (Subtype.ext (fin_comm (hSxF Y' hY') hw1)), fun z => ?_, e⟩
      exact hαV _ (infiniteProjection_conj_eq_one _ _ hw1) (by rw [pF_conj_siegel_decomposition ea]; exact hw2 _ ⟨(ω, k), ⟨hω, hk⟩, rfl⟩) z
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI)
theorem arithM {M : ℝ} (hM : 0 ≤ M) {J : ℕ} (hJ : M ≤ J) {c3 ε0 : ℝ} (c30 : 0 ≤ c3) (e0 : 0 < ε0) :
    ∃ C', 0 ≤ C' ∧ ∀ s X K : ℝ, 0 ≤ K → X ≤ K → (c3 * Real.exp (-s) ≤ ε0 → X ≤ K * (c3 * Real.exp (-s)) ^ (J + 1)) →
      X ≤ C' * K * Real.exp (-M * s) := by
  set c4 := max c3 1
  have c41 : 1 ≤ c4 := le_max_right _ _
  set s0 := max 0 (Real.log (c4 / ε0))
  refine ⟨c4 ^ (J + 1) + Real.exp (M * s0), by positivity, fun s X K K0 h1 h2 => ?_⟩
  by_cases hs : s0 ≤ s
  · have s0' : 0 ≤ s := (le_max_left _ _).trans hs
    have hl : Real.log (c4 / ε0) ≤ s := (le_max_right _ _).trans hs
    have ee : Real.exp (-s) ≤ ε0 / c4 := by
      have e : Real.log (ε0 / c4) = -Real.log (c4 / ε0) := by rw [← Real.log_inv, inv_div]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ε0 / c4)]
      exact Real.exp_le_exp.2 (by rw [e]; linarith)
    have p1 : c3 * Real.exp (-s) ≤ c4 * Real.exp (-s) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have p2 : c4 * Real.exp (-s) ≤ ε0 := by
      have := mul_le_mul_of_nonneg_left ee (by positivity : (0 : ℝ) ≤ c4)
      rwa [mul_div_cancel₀ _ (by positivity : c4 ≠ 0)] at this
    have h3 := h2 (p1.trans p2)
    have p3 : (c3 * Real.exp (-s)) ^ (J + 1) ≤ c4 ^ (J + 1) * Real.exp (-M * s) := by
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ c30 (le_max_left _ _) _) ?_ (by positivity) (by positivity)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith
    calc X ≤ K * (c3 * Real.exp (-s)) ^ (J + 1) := h3
      _ ≤ K * (c4 ^ (J + 1) * Real.exp (-M * s)) := mul_le_mul_of_nonneg_left p3 K0
      _ ≤ (c4 ^ (J + 1) + Real.exp (M * s0)) * K * Real.exp (-M * s) := by
        have : 0 ≤ Real.exp (M * s0) * K * Real.exp (-M * s) := by positivity
        nlinarith
  · have hs' : s < s0 := not_le.1 hs
    have : Real.exp (M * s) ≤ Real.exp (M * s0) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs'.le hM)
    have e : K = K * Real.exp (M * s) * Real.exp (-M * s) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    calc X ≤ K := h1
      _ = K * Real.exp (M * s) * Real.exp (-M * s) := e
      _ ≤ K * Real.exp (M * s0) * Real.exp (-M * s) := by gcongr
      _ ≤ (c4 ^ (J + 1) + Real.exp (M * s0)) * K * Real.exp (-M * s) := by
        have : 0 ≤ c4 ^ (J + 1) * K * Real.exp (-M * s) := by positivity
        nlinarith
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem locBd_abs {μ : Measure (UnitaryLift.UG S)} {K : Set (UnitaryLift.UG S)} {B r : ℝ} {φ : UnitaryLift.UG S → ℂ} (hH : StHt E ι) (hB : 0 ≤ B)
    (h : LocBd μ K B r φ) : LocBd μ K B |r| φ := fun g => (h g).trans (by
  have := ofReal_mono (C := B) (r := r) (hH.1 g.1)
  rwa [abs_of_nonneg hB] at this)
theorem d4triv (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) {μ : Measure (UnitaryLift.UG S)} {α : UnitaryLift.UG S → ℂ}
    {K2 : Set (UnitaryLift.UG S)} (hc : ConvolutionConstantTermBound μ α K2) {Ω : Set (UnitaryLift.UG S)} (hΩ : u.IsΩ Ω) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∀ φ B, 0 ≤ B → Aut φ → LocBd μ K2 B r φ → ∀ g t, u.Sieg Ω c g t →
      ‖cv μ α φ g‖ ≤ C * B * Real.exp (r * ‖t‖) := by
  obtain ⟨C1, C11, hC1⟩ := ht_sieg u hI hH hΩ
  obtain ⟨B0, ε0, B00, e0, H⟩ := hc 0
  refine ⟨B0 * C1 ^ r, by positivity, fun φ B B0' hφ hL g t hS => ?_⟩
  obtain ⟨ω, hω, a, k, hk, rfl, ha, -⟩ := hS
  have htg := hC1 ω hω a k hk t (a_eq ha)
  have e : (C1 * Real.exp ‖t‖) ^ r = C1 ^ r * Real.exp (r * ‖t‖) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm ‖t‖ r]
  have := (H φ hφ.1 (ω * a * k) (B * (C1 * Real.exp ‖t‖) ^ r) (by positivity) ((hL _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hH.1 (ω * a * k).1]) htg hr) B0')))).1
  rw [e] at this
  exact this.trans_eq (by ring)
def UnitaryTestFunctionCondition (u : UnitaryBorelDatum S) (μ : Measure (UnitaryLift.UG S)) (α : UnitaryLift.UG S → ℂ) (K2 : Set (UnitaryLift.UG S)) : Prop :=
  ∀ Ω c (r : ℝ), u.IsΩ Ω → ∃ r' : ℝ, 0 ≤ r' ∧ ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ φ B, 0 ≤ B → Aut φ →
    LocBd μ K2 B r φ → (∀ g t, u.Sieg Ω c g t → ‖cv μ α φ g‖ ≤ C * B * Real.exp (r' * ‖t‖)) ∧
    ∀ j ν D, 1 ≤ j → j ≤ u.n → IsQ (ΓU S) (unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j)) ν D → ∀ g t (s : ℝ), u.Sieg Ω c g t →
      (∀ a b, u.maximalParabolicCocharacter₂ j b < u.maximalParabolicCocharacter₂ j a → s ≤ t a - t b) →
      ‖cv μ α φ g - ∫ x in D, cv μ α φ (x.1 * g) ∂ν‖ ≤ C * B * Real.exp (r' * ‖t‖ - M * s)
theorem exists_compact_unitaryTestFunctionCondition (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) (hMs : StMeas u) {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure]
    {α : UnitaryLift.UG S → ℂ} (hα : IsGen α) : ∃ K2, IsCompact K2 ∧ UnitaryTestFunctionCondition u μ α K2 := by
  obtain ⟨hK, V, hV, hαV⟩ := ker_and_exists_nhds_left_invariant hα
  obtain ⟨K2, hK2, hc⟩ := exists_compact_convolutionConstantTermBound (μ := μ) hK
  refine ⟨K2, hK2, fun Ω c r hΩ => ⟨|r|, abs_nonneg _, fun M hM => ?_⟩⟩
  set J := ⌈M⌉₊
  have key : ∀ j, 1 ≤ j → j ≤ u.n → ∃ C, 0 ≤ C ∧ ∀ φ B, 0 ≤ B → Aut φ → LocBd μ K2 B |r| φ →
      ∀ ν D, IsQ (ΓU S) (unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j)) ν D → ∀ g t (s : ℝ), u.Sieg Ω c g t →
      (∀ a b, u.maximalParabolicCocharacter₂ j b < u.maximalParabolicCocharacter₂ j a → s ≤ t a - t b) →
      ‖cv μ α φ g - ∫ x in D, cv μ α φ (x.1 * g) ∂ν‖ ≤ C * B * Real.exp (|r| * ‖t‖ - M * s) := by
    intro j hj1 hj2
    obtain ⟨C, c3, ε0, C0, c30, e0, H⟩ := d4j u hI hH hMs hc hV hαV hΩ c (abs_nonneg r) hj1 hj2 J
    obtain ⟨C', C'0, hC'⟩ := arithM hM (Nat.le_ceil M) c30 e0
    refine ⟨C' * C, by positivity, fun φ B B0 hφ hL ν D q g t s hS hs => ?_⟩
    obtain ⟨h1, h2⟩ := H φ B B0 hφ hL ν D q g t s hS hs
    refine (hC' s _ (C * B * Real.exp (|r| * ‖t‖)) (by positivity) h1 h2).trans_eq ?_
    rw [sub_eq_add_neg, Real.exp_add, neg_mul_eq_neg_mul]; ring
  choose! Cj hCj0 hCj using key
  obtain ⟨Ct, Ct0, hCt⟩ := d4triv u hI hH hc hΩ c (abs_nonneg r)
  have s0 : 0 ≤ ∑ j ∈ Finset.Icc 1 u.n, Cj j :=
    Finset.sum_nonneg fun j hj => hCj0 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  refine ⟨Ct + ∑ j ∈ Finset.Icc 1 u.n, Cj j, by positivity, fun φ B B0 hφ hL => ⟨fun g t hS => ?_,
    fun j ν D hj1 hj2 q g t s hS hs => ?_⟩⟩
  · refine (hCt φ B B0 hφ (locBd_abs hH B0 hL) g t hS).trans ?_
    gcongr
    linarith
  · refine (hCj j hj1 hj2 φ B B0 hφ (locBd_abs hH B0 hL) ν D q g t s hS hs).trans ?_
    have : Cj j ≤ ∑ j ∈ Finset.Icc 1 u.n, Cj j := Finset.single_le_sum (f := Cj)
      (fun j hj => hCj0 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2) (Finset.mem_Icc.2 ⟨hj1, hj2⟩)
    gcongr
    linarith
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)} {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure]
theorem integrable_convolution_integrand₄ {α φ : UnitaryLift.UG S → ℂ} (ha : Continuous α) (has : HasCompactSupport α) (hφ : Continuous φ) (g : UnitaryLift.UG S) :
    Integrable (fun x => α x * φ (g * x)) μ :=
  (ha.mul (hφ.comp (continuous_const_mul g))).integrable_of_hasCompactSupport has.mul_right
theorem convolution_add_left₂ {α β φ : UnitaryLift.UG S → ℂ} (ha : Continuous α) (has : HasCompactSupport α) (hb : Continuous β)
    (hbs : HasCompactSupport β) (hφ : Continuous φ) (g : UnitaryLift.UG S) :
    cv μ (α + β) φ g = cv μ α φ g + cv μ β φ g := by
  simp only [cv, Pi.add_apply, add_mul]
  exact integral_add (integrable_convolution_integrand₄ ha has hφ g) (integrable_convolution_integrand₄ hb hbs hφ g)
theorem convolution_smul_left (c : ℂ) (α φ : UnitaryLift.UG S → ℂ) (g : UnitaryLift.UG S) : cv μ (c • α) φ g = c * cv μ α φ g := by
  simp only [cv, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem UnitaryTestFunctionCondition.add (u : UnitaryBorelDatum S) {α β : UnitaryLift.UG S → ℂ} (ha : Continuous α) (has : HasCompactSupport α) (hb : Continuous β)
    (hbs : HasCompactSupport β) {K2 K2' : Set (UnitaryLift.UG S)} (h : UnitaryTestFunctionCondition u μ α K2) (h' : UnitaryTestFunctionCondition u μ β K2') :
    UnitaryTestFunctionCondition u μ (α + β) (K2 ∪ K2') := by
  intro Ω c r hΩ
  obtain ⟨r1, r10, H1⟩ := h Ω c r hΩ
  obtain ⟨r2, r20, H2⟩ := h' Ω c r hΩ
  refine ⟨max r1 r2, le_max_of_le_left r10, fun M hM => ?_⟩
  obtain ⟨C1, C10, G1⟩ := H1 M hM
  obtain ⟨C2, C20, G2⟩ := H2 M hM
  refine ⟨C1 + C2, by positivity, fun φ B B0 hφ hL => ?_⟩
  have l1 : LocBd μ K2 B r φ := fun g => (lintegral_mono_set Set.subset_union_left).trans (hL g)
  have l2 : LocBd μ K2' B r φ := fun g => (lintegral_mono_set Set.subset_union_right).trans (hL g)
  obtain ⟨a1, b1⟩ := G1 φ B B0 hφ l1
  obtain ⟨a2, b2⟩ := G2 φ B B0 hφ l2
  have m1 : ∀ x : ℝ, 0 ≤ x → Real.exp (r1 * x) ≤ Real.exp (max r1 r2 * x) := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  have m2 : ∀ x : ℝ, 0 ≤ x → Real.exp (r2 * x) ≤ Real.exp (max r1 r2 * x) := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
  refine ⟨fun g t hS => ?_, fun j ν D hj1 hj2 q g t s hS hs => ?_⟩
  · rw [convolution_add_left₂ ha has hb hbs hφ.1]
    refine (norm_add_le _ _).trans ((add_le_add (a1 g t hS) (a2 g t hS)).trans ?_)
    have p1 : 0 ≤ C1 * B := by positivity
    have p2 : 0 ≤ C2 * B := by positivity
    calc C1 * B * Real.exp (r1 * ‖t‖) + C2 * B * Real.exp (r2 * ‖t‖) ≤
        C1 * B * Real.exp (max r1 r2 * ‖t‖) + C2 * B * Real.exp (max r1 r2 * ‖t‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (m1 _ (norm_nonneg t)) p1)
            (mul_le_mul_of_nonneg_left (m2 _ (norm_nonneg t)) p2)
      _ = _ := by ring
  · have c1 : Continuous fun x : unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j) => cv μ α φ (x.1 * g) :=
      (continuous_convolution_compactSupport ha has hφ.1).comp (by fun_prop)
    have c2 : Continuous fun x : unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j) => cv μ β φ (x.1 * g) :=
      (continuous_convolution_compactSupport hb hbs hφ.1).comp (by fun_prop)
    have e : cv μ (α + β) φ g - ∫ x in D, cv μ (α + β) φ (x.1 * g) ∂ν =
        (cv μ α φ g - ∫ x in D, cv μ α φ (x.1 * g) ∂ν) + (cv μ β φ g - ∫ x in D, cv μ β φ (x.1 * g) ∂ν) := by
      simp only [convolution_add_left₂ ha has hb hbs hφ.1]
      rw [integral_add (q.integrableOn c1) (q.integrableOn c2)]; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (b1 j ν D hj1 hj2 q g t s hS hs) (b2 j ν D hj1 hj2 q g t s hS hs)).trans ?_)
    have f1 : Real.exp (r1 * ‖t‖ - M * s) ≤ Real.exp (max r1 r2 * ‖t‖ - M * s) :=
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right (le_max_left r1 r2) (norm_nonneg t); linarith)
    have f2 : Real.exp (r2 * ‖t‖ - M * s) ≤ Real.exp (max r1 r2 * ‖t‖ - M * s) :=
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right (le_max_right r1 r2) (norm_nonneg t); linarith)
    have p1 : 0 ≤ C1 * B := by positivity
    have p2 : 0 ≤ C2 * B := by positivity
    calc C1 * B * Real.exp (r1 * ‖t‖ - M * s) + C2 * B * Real.exp (r2 * ‖t‖ - M * s) ≤
        C1 * B * Real.exp (max r1 r2 * ‖t‖ - M * s) + C2 * B * Real.exp (max r1 r2 * ‖t‖ - M * s) :=
          add_le_add (mul_le_mul_of_nonneg_left f1 p1) (mul_le_mul_of_nonneg_left f2 p2)
      _ = _ := by ring
theorem UnitaryTestFunctionCondition.smul (u : UnitaryBorelDatum S) (c : ℂ) {α : UnitaryLift.UG S → ℂ} {K2 : Set (UnitaryLift.UG S)} (h : UnitaryTestFunctionCondition u μ α K2) : UnitaryTestFunctionCondition u μ (c • α) K2 := by
  intro Ω c' r hΩ
  obtain ⟨r1, r10, H1⟩ := h Ω c' r hΩ
  refine ⟨r1, r10, fun M hM => ?_⟩
  obtain ⟨C1, C10, G1⟩ := H1 M hM
  refine ⟨‖c‖ * C1, by positivity, fun φ B B0 hφ hL => ?_⟩
  obtain ⟨a1, b1⟩ := G1 φ B B0 hφ hL
  refine ⟨fun g t hS => ?_, fun j ν D hj1 hj2 q g t s hS hs => ?_⟩
  · rw [convolution_smul_left, norm_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((a1 g t hS).trans_eq (by ring)) (norm_nonneg _)
  · simp only [convolution_smul_left, integral_const_mul, ← mul_sub, norm_mul]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((b1 j ν D hj1 hj2 q g t s hS hs).trans_eq (by ring)) (norm_nonneg _)
theorem UnitaryTestFunctionCondition.zero (u : UnitaryBorelDatum S) : UnitaryTestFunctionCondition u μ 0 ∅ := fun Ω c r hΩ => ⟨0, le_rfl, fun M hM => ⟨0, le_rfl, fun φ B B0 hφ hL =>
  ⟨fun g t hS => by simp [cv], fun j ν D hj1 hj2 q g t s hS hs => by simp [cv]⟩⟩⟩
theorem d4test (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) (hMs : StMeas u) {α : UnitaryLift.UG S → ℂ} (hα : α ∈ UnitaryTestFunctions S) :
    Continuous α ∧ HasCompactSupport α ∧ ∃ K2, IsCompact K2 ∧ UnitaryTestFunctionCondition u μ α K2 := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    have hg : IsGen x := hx
    exact ⟨hg.cont, hg.1, exists_compact_unitaryTestFunctionCondition u hI hH hMs hg⟩
  | zero => exact ⟨continuous_const, HasCompactSupport.zero, ∅, isCompact_empty, UnitaryTestFunctionCondition.zero u⟩
  | add x y _ _ hx hy =>
    obtain ⟨a1, a2, K, hK, h1⟩ := hx
    obtain ⟨b1, b2, K', hK', h2⟩ := hy
    exact ⟨a1.add b1, a2.add b2, K ∪ K', hK.union hK', UnitaryTestFunctionCondition.add u a1 a2 b1 b2 h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨a1, a2, K, hK, h1⟩ := hx
    exact ⟨a1.const_smul c, a2.smul_left, K, hK, UnitaryTestFunctionCondition.smul u c h1⟩
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem root_bd (u : UnitaryBorelDatum S) {t : ι → ℝ} {c δ : ℝ} (c0 : 0 ≤ c) (δ0 : 0 ≤ δ)
    (hc : ∀ i j, u.wt j < u.wt i → t j - t i ≤ c) (hτ : ∀ i, t (u.τ i) = -t i)
    (hall : ∀ j, 1 ≤ j → j ≤ u.n → ∃ a b, u.maximalParabolicCocharacter₂ j b < u.maximalParabolicCocharacter₂ j a ∧ t a - t b < δ) :
    ∀ i, |t i| ≤ u.n * (δ + 2 * c) + 2 * c := by
  have mono : ∀ x y, u.wt x ≤ u.wt y → t x ≤ t y + c := fun x y h => by
    rcases h.lt_or_eq with h | h
    · linarith [hc y x h]
    · rw [u.inj h]; linarith
  have z : ∀ i, u.wt i = 0 → t i = 0 := fun i h => by
    have e : u.τ i = i := u.inj (by rw [u.neg, h, neg_zero])
    have := hτ i; rw [e] at this; linarith
  have step : ∀ m : ℕ, 1 ≤ m → m ≤ u.n → ∀ V : ℝ, (∀ b, u.wt b ≤ (m : ℤ) - 1 → t b ≤ V + c) →
      ∀ i, u.wt i = m → t i ≤ V + δ + 2 * c := by
    intro m h1 h2 V F1 i hi
    obtain ⟨a, b, hab, hδ⟩ := hall (u.n + 1 - m) (by omega) (by omega)
    have F2 : ∀ a, 1 - (m : ℤ) ≤ u.wt a → -V - c ≤ t a := fun a h => by
      have := F1 (u.τ a) (by rw [u.neg]; omega); rw [hτ] at this; linarith
    have cases : ((m : ℤ) ≤ u.wt a ∧ u.wt b ≤ m - 1) ∨ (1 - (m : ℤ) ≤ u.wt a ∧ u.wt b ≤ -m) := by
      simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂] at hab; split_ifs at hab <;> omega
    rcases cases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have := mono i a (by omega); have := F1 b hb; linarith
    · have := mono b (u.τ i) (by rw [u.neg]; omega); rw [hτ] at this; have := F2 a ha; linarith
  have base : ∀ b, u.wt b ≤ 0 → t b ≤ c := fun b hb => by
    rcases hb.lt_or_eq with h | h
    · have := mono b (u.τ b) (by rw [u.neg]; omega); rw [hτ] at this; linarith
    · rw [z b h]; exact c0
  have d0 : 0 ≤ δ + 2 * c := by linarith
  have P : ∀ m : ℕ, 1 ≤ m → m ≤ u.n → ∀ i, u.wt i = m → t i ≤ m * (δ + 2 * c) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro h2 i hi
      have := step 1 le_rfl h2 0 (fun b hb => by simpa using base b (by simpa using hb)) i hi
      push_cast; linarith
    | succ m hm ih =>
      intro h2 i hi
      obtain ⟨i', hi'⟩ := u.rng m (by omega) (by rw [abs_le]; constructor <;> omega)
      have := step (m + 1) (by omega) h2 (m * (δ + 2 * c)) (fun b hb => by
        rcases le_or_gt (u.wt b) 0 with h | h
        · have := base b h
          have : 0 ≤ (m : ℝ) * (δ + 2 * c) := by positivity
          linarith
        · have := mono b i' (by rw [hi']; push_cast at hb; omega)
          have := ih (by omega) i' hi'
          linarith) i hi
      push_cast; linarith
  have bd := u.bd
  have n0 : 0 ≤ (u.n : ℝ) * (δ + 2 * c) := by positivity
  intro i
  rw [abs_le]
  rcases lt_trichotomy (u.wt i) 0 with h | h | h
  · have hb := abs_le.1 (bd i)
    have hm : u.wt (u.τ i) = ((-(u.wt i)).toNat : ℕ) := by rw [u.neg]; omega
    have b1 := P _ (by omega) (by omega) (u.τ i) hm
    have b2 := mono i (u.τ i) (by rw [u.neg]; omega)
    rw [hτ] at b1 b2
    have : ((-(u.wt i)).toNat : ℝ) * (δ + 2 * c) ≤ u.n * (δ + 2 * c) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (-(u.wt i)).toNat ≤ u.n)) d0
    constructor <;> linarith
  · rw [z i h]; constructor <;> linarith
  · have hb := abs_le.1 (bd i)
    have hm : u.wt i = ((u.wt i).toNat : ℕ) := by omega
    have b1 := P _ (by omega) (by omega) i hm
    have b2 := mono (u.τ i) i (by rw [u.neg]; omega)
    rw [hτ] at b2
    have : ((u.wt i).toNat : ℝ) * (δ + 2 * c) ≤ u.n * (δ + 2 * c) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (u.wt i).toNat ≤ u.n)) d0
    constructor <;> linarith
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Hh
open UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
instance : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem mat_mul {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι (AdeleRingProduct E)} (x y : UnitaryLift.UG S) : mat (x * y) = mat x * mat y := rfl
theorem mat_one {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι (AdeleRingProduct E)} : mat (1 : UnitaryLift.UG S) = 1 := rfl
abbrev AdelicSplitFormMatrix (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AdeleRingProduct E) := EvenFormMatrix n (AdeleRingProduct E)
theorem inv_block {g : AdelicUnitaryNN E n} {A B D} (h : mat g = fromBlocks A B 0 D) :
    mat g⁻¹ = fromBlocks Dᴴ Bᴴ 0 Aᴴ := by
  rw [inv_eq SH_mul_self, h]
  simp [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply]
theorem block_eq {g : AdelicUnitaryNN E n} (h : (mat g).toBlocks₂₁ = 0) :
    mat g = fromBlocks (mat g).toBlocks₁₁ (mat g).toBlocks₁₂ 0 (mat g).toBlocks₂₂ := by
  rw [← h]; exact (fromBlocks_toBlocks _).symm
theorem block_mul {g : AdelicUnitaryNN E n} {A B D} (h : mat g = fromBlocks A B 0 D) : A * Dᴴ = 1 := by
  have e : mat g * mat g⁻¹ = 1 := congrArg Units.val (mul_inv_cancel g.1)
  rw [inv_block h, h, fromBlocks_multiply, ← fromBlocks_one] at e
  have := (fromBlocks_inj.1 e).1
  simpa using this
def lvl {g : AdelicUnitaryNN E n} {A B D} (h : mat g = fromBlocks A B 0 D) : GL (Fin n) (AdeleRingProduct E) :=
  ⟨A, Dᴴ, block_mul h, mul_eq_one_comm.1 (block_mul h)⟩
theorem par {g : AdelicUnitaryNN E n} (h : (mat g).toBlocks₂₁ = 0) : ∃ a : LA E n, ∃ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), g = mA a * u := by
  have e := block_eq h
  set x := lvl e with hx
  have hm : mA (tG x) = mH x := by show mH (jG (tG x)) = _; rw [jG_tG_eq_self]
  refine ⟨tG x, (mA (tG x))⁻¹ * g, ?_, by simp⟩
  rw [hm, SiegelUnipotentRadical, mem_unipotentRadical_iff, rad_maximalParabolicWeight_iff]
  refine ⟨(mat g).toBlocks₂₂ᴴ * (mat g).toBlocks₁₂, ?_⟩
  rw [← map_inv, mat_mul, mat_siegelLevi_adelic, e]
  have h1 : x.val = (mat g).toBlocks₁₁ := rfl
  have h2 : (x⁻¹).val = (mat g).toBlocks₂₂ᴴ := rfl
  have h3 : (mat g).toBlocks₂₂ᴴ * (mat g).toBlocks₁₁ = 1 := mul_eq_one_comm.1 (block_mul e)
  have h4 : (mat g).toBlocks₁₁ᴴ * (mat g).toBlocks₂₂ = 1 := by
    simpa [conjTranspose_mul] using congrArg conjTranspose h3
  rw [inv_inv, h1, h2, fromBlocks_multiply]
  simp [h3, h4, ← e]
theorem up_block {b : AdelicUnitaryNN E n} (h : Up (unitaryDatumH E n).wt b) : (mat b).toBlocks₂₁ = 0 :=
  Matrix.ext fun i j => h (.inr i) (.inl j) (by
    have := i.2; have := j.2
    simp only [unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr]; omega)
theorem exists_siegel_iwasawa_decomposition (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) (g : AdelicUnitaryNN E n) : ∃ a, ∃ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∃ k ∈ AdelicMaximalCompactH E n, g = mA a * u * k := by
  obtain ⟨b, k, hk, hb, rfl⟩ := hI.2 g
  obtain ⟨a, u, hu, rfl⟩ := par (up_block hb)
  exact ⟨a, u, hu, k, hk, rfl⟩
def cj (x : GL (Fin n) (AdeleRingProduct E)) (b : Skew n (AdeleRingProduct E)) : Skew n (AdeleRingProduct E) := ⟨x.val * b.1 * x.valᴴ, by
  have h : b.1ᴴ = -b.1 := b.2
  show star _ = -_
  rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h]
  simp [Matrix.mul_assoc]⟩
theorem mH_conj_nH₂ (x : GL (Fin n) (AdeleRingProduct E)) (b : Skew n (AdeleRingProduct E)) : mH x * UnitaryLift.nH b * (mH x)⁻¹ = UnitaryLift.nH (cj x b) := by
  rw [← map_inv]
  refine Subtype.ext (Units.ext ?_)
  have e : (x⁻¹).val * x.val = 1 := Units.inv_mul x
  have e' : x.valᴴ * (x⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, e, conjTranspose_one]
  have e2 : x.val * (x⁻¹).val = 1 := Units.mul_inv x
  have e2' : (x⁻¹).valᴴ * x.valᴴ = 1 := by rw [← conjTranspose_mul, e2, conjTranspose_one]
  show mat (mH x) * mat (UnitaryLift.nH b) * mat (mH x⁻¹) = mat (UnitaryLift.nH (cj x b))
  rw [mat_siegelLevi_adelic, mat_siegelLevi_adelic, mat_siegelUnipotent_adelic, mat_siegelUnipotent_adelic, inv_inv, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, e2, e2']
  simp only [cj, Matrix.mul_assoc]
theorem siegelLevi_conj_mem_siegelRadical (x : GL (Fin n) (AdeleRingProduct E)) {u : AdelicUnitaryNN E n} (h : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : mH x * u * (mH x)⁻¹ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  obtain ⟨b, rfl⟩ := mem_siegelRadical_iff₂.1 h
  exact mem_siegelRadical_iff₂.2 ⟨_, (mH_conj_nH₂ x b).symm⟩
theorem mA_conj_mem_UH (a : LA E n) {u : AdelicUnitaryNN E n} (h : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : mA a * u * (mA a)⁻¹ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := siegelLevi_conj_mem_siegelRadical _ h
theorem leviAbsDet_mul (a b : LA E n) : adL (a * b) = adL a * adL b := by
  simp only [adL, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃]
theorem leviAbsDet_one : adL (1 : LA E n) = 1 := by simp only [adL, AutomorphicRepresentationsGL.adelicDet_one, AutomorphicRepresentationsGL.ideleNorm_one₂]
theorem leviAbsDet_pos (a : LA E n) : 0 < adL a := AutomorphicRepresentationsGL.ideleNorm_pos₂ _
theorem leviAbsDet_inv (a : LA E n) : adL a⁻¹ = (adL a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← leviAbsDet_mul]; simp [leviAbsDet_one])
theorem mat_adelicSiegelLevi (a : LA E n) : mat (mA a) = fromBlocks (jG a).val 0 0 ((jG a)⁻¹).valᴴ := rfl
theorem mat_mA_mul_eq_fromBlocks (a : LA E n) {u : AdelicUnitaryNN E n} (h : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) :
    ∃ B, mat (mA a * u) = fromBlocks (jG a).val B 0 ((jG a)⁻¹).valᴴ := by
  obtain ⟨b, rfl⟩ := mem_siegelRadical_iff₂.1 h
  exact ⟨(jG a).val * b.1, by rw [mat_mul, mat_adelicSiegelLevi, mat_siegelUnipotent_adelic, fromBlocks_multiply]; simp⟩
end UnitaryWhittaker.Hh
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Hh
open UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem K_int {q : AdelicUnitaryNN E n} (h : q ∈ AdelicMaximalCompactH E n) (v : Pl E) (i j) : ‖eV v (mat q i j)‖ ≤ 1 :=
  (SymplecticTransfer.mem_integralGLSubgroup.1 ((mem_adelicMaximalCompact_iff.1 (mem_unitaryAdelicMaximalCompact_iff.1 h)).2 v)).1 i j
theorem leviAbsDet_eq_one_of_mem_maximalCompact {b : LA E n} {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (h : mA b * u ∈ AdelicMaximalCompactH E n) : adL b = 1 := by
  obtain ⟨B, hB⟩ := mat_mA_mul_eq_fromBlocks b hu
  have c : ∀ w, ‖((b.1.2 w).val).det‖ = 1 := fun w => by
    have h0 : ((mat (mA b * u)).map (eC w)) * ((mat (mA b * u)).map (eC w))ᴴ = 1 := (mem_adelicMaximalCompact_iff.1 (mem_unitaryAdelicMaximalCompact_iff.1 h)).1.2 w
    have h1 := mul_eq_one_comm.1 h0
    rw [hB, fromBlocks_map, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] at h1
    have h2 : (((jG b).val.map (eC w))ᴴ * (jG b).val.map (eC w)) = 1 := by
      simpa using (fromBlocks_inj.1 h1).1
    have h3 : (jG b).val.map (eC w) = (b.1.2 w).val := rfl
    rw [h3] at h2
    have h4 := congrArg det h2
    rw [det_mul, det_conjTranspose, det_one] at h4
    have e := congrArg (fun z : ℂ => ‖z‖) h4
    simp only [norm_mul, norm_star, norm_one] at e
    exact (mul_self_eq_one_iff.1 e).resolve_right (by linarith [norm_nonneg ((b.1.2 w).val).det])
  have f : ∀ v, ‖AutomorphicRepresentationsGL.ev v ((b.2.val).det)‖ = 1 := fun v => by
    have hi : mat (mA b * u)⁻¹ = fromBlocks (((jG b)⁻¹).valᴴ)ᴴ Bᴴ 0 ((jG b).val)ᴴ := inv_block hB
    have h1 : ∀ i j, ‖eV v ((jG b).val i j)‖ ≤ 1 := fun i j => by
      have := K_int h v (.inl i) (.inl j)
      rwa [hB] at this
    have h2 : ∀ i j, ‖eV v (((jG b)⁻¹).val i j)‖ ≤ 1 := fun i j => by
      have := K_int (inv_mem h) v (.inl i) (.inl j)
      rw [hi, conjTranspose_conjTranspose] at this
      exact this
    have hy : GeneralLinearGroup.map (eV v) (jG b) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := SymplecticTransfer.mem_integralGLSubgroup.2 ⟨h1, by
      rw [← map_inv]; exact h2⟩
    have := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hy).2
    rw [← this]
    exact congrArg norm (RingHom.map_det (AutomorphicRepresentationsGL.ev v) b.2.val)
  rw [adL, AutomorphicRepresentationsGL.ideleNorm_eq_prod]
  have e : AutomorphicRepresentationsGL.abF (AutomorphicRepresentationsGL.adelicDet b).2 = 1 := by
    rw [AutomorphicRepresentationsGL.abF]
    exact (finprod_congr fun v => f v).trans finprod_one
  rw [e]
  simp [AutomorphicRepresentationsGL.adelicDet, GeneralLinearGroup.det, c]
theorem adL_eq_of_iwasawa_eq {a a' : LA E n} {u u' k k' : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (hu' : u' ∈ SiegelUnipotentRadical n (AdeleRingProduct E))
    (hk : k ∈ AdelicMaximalCompactH E n) (hk' : k' ∈ AdelicMaximalCompactH E n) (e : mA a * u * k = mA a' * u' * k') : adL a = adL a' := by
  set b := a'⁻¹ * a with hb
  have m1 : (mA b)⁻¹ * u'⁻¹ * mA b * u ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
    refine mul_mem ?_ hu
    have := mA_conj_mem_UH b⁻¹ (inv_mem hu')
    simpa [map_inv] using this
  have m2 : mA b * ((mA b)⁻¹ * u'⁻¹ * mA b * u) ∈ AdelicMaximalCompactH E n := by
    have e2 : mA b * ((mA b)⁻¹ * u'⁻¹ * mA b * u) = k' * k⁻¹ := by
      have e3 : mA a * u = mA a' * u' * k' * k⁻¹ := by rw [← e]; group
      have e4 : mA b = (mA a')⁻¹ * mA a := by rw [hb, map_mul, map_inv]
      rw [e4]
      calc _ = u'⁻¹ * (mA a')⁻¹ * (mA a * u) := by group
        _ = _ := by rw [e3]; group
    rw [e2]
    exact mul_mem hk' (inv_mem hk)
  have := leviAbsDet_eq_one_of_mem_maximalCompact m1 m2
  rw [hb, leviAbsDet_mul, leviAbsDet_inv] at this
  have p := (leviAbsDet_pos a').ne'
  field_simp at this
  exact this
theorem siegelHeight_levi_mul_unipotent_mul_compact (a : LA E n) {u k : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (hk : k ∈ AdelicMaximalCompactH E n) : hH (mA a * u * k) = adL a := by
  have h := Classical.epsilon_spec (p := fun r => ∃ a', ∃ u' ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∃ k' ∈ AdelicMaximalCompactH E n,
    mA a * u * k = mA a' * u' * k' ∧ r = adL a') ⟨adL a, a, u, hu, k, hk, rfl, rfl⟩
  obtain ⟨a', u', hu', k', hk', e, r⟩ := h
  exact r.trans (adL_eq_of_iwasawa_eq hu hu' hk hk' e).symm
theorem siegelHeight_levi_mul_unipotent (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : hH (mA a * u) = adL a := by
  simpa using siegelHeight_levi_mul_unipotent_mul_compact a hu (one_mem _)
variable (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n))
include hI
theorem siegelHeight_pos (g : AdelicUnitaryNN E n) : 0 < hH g := by
  obtain ⟨a, u, hu, k, hk, rfl⟩ := exists_siegel_iwasawa_decomposition hI g
  rw [siegelHeight_levi_mul_unipotent_mul_compact a hu hk]; exact leviAbsDet_pos a
theorem hH_mA_mul_UH_mul (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (g : AdelicUnitaryNN E n) : hH (mA a * u * g) = adL a * hH g := by
  obtain ⟨a₁, u₁, hu₁, k, hk, rfl⟩ := exists_siegel_iwasawa_decomposition hI g
  have m : (mA a₁)⁻¹ * u * mA a₁ * u₁ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
    refine mul_mem ?_ hu₁
    simpa [map_inv] using mA_conj_mem_UH a₁⁻¹ hu
  have e : mA a * u * (mA a₁ * u₁ * k) = mA (a * a₁) * ((mA a₁)⁻¹ * u * mA a₁ * u₁) * k := by
    rw [map_mul]; group
  rw [e, siegelHeight_levi_mul_unipotent_mul_compact _ m hk, siegelHeight_levi_mul_unipotent_mul_compact _ hu₁ hk, leviAbsDet_mul]
theorem siegelHeight_mul_compact (g : AdelicUnitaryNN E n) {k : AdelicUnitaryNN E n} (hk : k ∈ AdelicMaximalCompactH E n) : hH (g * k) = hH g := by
  obtain ⟨a, u, hu, k₁, hk₁, rfl⟩ := exists_siegel_iwasawa_decomposition hI g
  rw [mul_assoc, siegelHeight_levi_mul_unipotent_mul_compact a hu (mul_mem hk₁ hk), siegelHeight_levi_mul_unipotent_mul_compact a hu hk₁]
omit hI in
theorem siegelHeight_one : hH (1 : AdelicUnitaryNN E n) = 1 := by
  have := siegelHeight_levi_mul_unipotent (1 : LA E n) (one_mem _)
  rwa [map_one, one_mul, leviAbsDet_one] at this
omit hI
def AdelicSiegelParabolic (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subgroup (AdelicUnitaryNN E n) where
  carrier := {g | (mat g).toBlocks₂₁ = 0}
  one_mem' := by
    show (mat (1 : AdelicUnitaryNN E n)).toBlocks₂₁ = 0
    rw [mat_one, ← fromBlocks_one]; rfl
  mul_mem' := fun {a b} ha hb => by
    show (mat (a * b)).toBlocks₂₁ = 0
    rw [mat_mul, block_eq ha, block_eq hb, fromBlocks_multiply]
    simp [toBlocks_fromBlocks₂₁]
  inv_mem' := fun {a} ha => by
    show (mat a⁻¹).toBlocks₂₁ = 0
    rw [inv_block (block_eq ha)]; rfl
theorem mem_adelicSiegelParabolic_iff {g : AdelicUnitaryNN E n} : g ∈ AdelicSiegelParabolic E n ↔ (mat g).toBlocks₂₁ = 0 := Iff.rfl
theorem isClosed_adelicSiegelParabolic : IsClosed (AdelicSiegelParabolic E n : Set (AdelicUnitaryNN E n)) := by
  have : Continuous fun g : AdelicUnitaryNN E n => (mat g).toBlocks₂₁ :=
    continuous_matrix fun i j => (mat_cont.matrix_elem _ _)
  exact isClosed_eq this continuous_const
theorem P_mem (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : mA a * u ∈ AdelicSiegelParabolic E n := by
  obtain ⟨B, hB⟩ := mat_mA_mul_eq_fromBlocks a hu
  show (mat _).toBlocks₂₁ = 0
  rw [hB]; rfl
def lQ (q : AdelicSiegelParabolic E n) : GL (Fin n) (AdeleRingProduct E) := lvl (block_eq q.2)
theorem continuous_siegelLeviProjection : Continuous (lQ : AdelicSiegelParabolic E n → _) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_matrix fun i j => (mat_cont.comp continuous_subtype_val).matrix_elem _ _
  · exact (continuous_matrix fun i j => (mat_cont.comp continuous_subtype_val).matrix_elem _ _ : Continuous fun q : AdelicSiegelParabolic E n =>
      (mat q.1).toBlocks₂₂).matrix_conjTranspose
theorem continuous_toLevi₂ : Continuous (tG : GL (Fin n) (AdeleRingProduct E) → LA E n) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk
    (SymplecticTransfer.glMap_cont continuous_snd)
def χQ (q : AdelicSiegelParabolic E n) : ℝ := adL (tG (lQ q))
theorem χQ_cont : Continuous (χQ : AdelicSiegelParabolic E n → ℝ) := AutomorphicRepresentationsGL.abDet_cont.comp (continuous_toLevi₂.comp continuous_siegelLeviProjection)
theorem χQ_eq (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : χQ ⟨mA a * u, P_mem a hu⟩ = adL a := by
  obtain ⟨B, hB⟩ := mat_mA_mul_eq_fromBlocks a hu
  have : lQ ⟨mA a * u, P_mem a hu⟩ = jG a := Units.ext (by
    show (mat (mA a * u)).toBlocks₁₁ = _
    rw [hB]; rfl)
  rw [χQ, this, tG_jG_eq_self]
include hI
theorem continuous_siegelHeight : Continuous (hH : AdelicUnitaryNN E n → ℝ) := by
  have : CompactSpace (AdelicMaximalCompactH E n) := isCompact_iff_compactSpace.1 hI.1
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have c1 : IsClosed ((Subtype.val '' (χQ ⁻¹' C)) : Set (AdelicUnitaryNN E n)) :=
    isClosed_adelicSiegelParabolic.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage χQ_cont)
  have c2 : IsClosed {p : AdelicUnitaryNN E n × AdelicMaximalCompactH E n | p.1 * p.2.1 ∈ (Subtype.val '' (χQ ⁻¹' C))} :=
    c1.preimage (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ c2 using 1
  ext g
  constructor
  · intro hg
    obtain ⟨a, u, hu, k, hk, rfl⟩ := exists_siegel_iwasawa_decomposition hI g
    refine ⟨(mA a * u * k, ⟨k⁻¹, inv_mem hk⟩), ⟨⟨mA a * u, P_mem a hu⟩, ?_, by simp⟩, rfl⟩
    show χQ _ ∈ C
    rw [χQ_eq a hu, ← siegelHeight_levi_mul_unipotent_mul_compact a hu hk]; exact hg
  · rintro ⟨⟨g, k⟩, ⟨⟨q, hq⟩, h1, h2⟩, rfl⟩
    obtain ⟨a, u, hu, rfl⟩ := par hq
    show hH g ∈ C
    have e : g = mA a * u * k.1⁻¹ := by
      have h2' : mA a * u = g * k.1 := h2
      rw [h2']; group
    rw [e, siegelHeight_levi_mul_unipotent_mul_compact a hu (inv_mem k.2), ← χQ_eq a hu]
    exact h1
end UnitaryWhittaker.Hh
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Hh
open UnitaryLift
open SymplecticTransfer (Jn)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open scoped ComplexOrder in
theorem det_le {C D : Matrix (Fin n) (Fin n) ℂ} (h : C * Cᴴ + D * Dᴴ = 1) : ‖C.det‖ ≤ 1 := by
  have hM := posSemidef_self_mul_conjTranspose C
  have hN := posSemidef_self_mul_conjTranspose D
  have sp := hM.1.spectral_theorem
  set U := hM.1.eigenvectorUnitary with hU
  set l := hM.1.eigenvalues with hl
  have sp' : C * Cᴴ = U.val * diagonal (fun i => (l i : ℂ)) * star U.val := sp
  have u1 : star U.val * U.val = 1 := U.2.1
  have u2 : U.val * star U.val = 1 := U.2.2
  have d : star U.val * (D * Dᴴ) * U.val = diagonal fun i => 1 - (l i : ℂ) := by
    have e : D * Dᴴ = 1 - C * Cᴴ := eq_sub_of_add_eq' h
    rw [e, sp', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, u1]
    have : star U.val * (U.val * diagonal (fun i => (l i : ℂ)) * star U.val) * U.val = diagonal fun i => (l i : ℂ) := by
      calc _ = (star U.val * U.val) * diagonal (fun i => (l i : ℂ)) * (star U.val * U.val) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [u1, Matrix.one_mul, Matrix.mul_one]
    rw [this, ← diagonal_one, ← diagonal_sub]
  have p : (star U.val * (D * Dᴴ) * U.val).PosSemidef := by
    have := hN.conjTranspose_mul_mul_same U.val
    simpa [star_eq_conjTranspose] using this
  have hle : ∀ i, l i ≤ 1 := fun i => by
    have := p.diag_nonneg (i := i)
    rw [d, diagonal_apply_eq] at this
    have h2 : (0 : ℂ) ≤ ((1 - l i : ℝ) : ℂ) := by push_cast; exact this
    have := Complex.zero_le_real.1 h2
    linarith
  have h0 : ∀ i, 0 ≤ l i := fun i => hM.eigenvalues_nonneg i
  have e1 : (C * Cᴴ).det = ((∏ i, l i : ℝ) : ℂ) := by
    rw [hM.1.det_eq_prod_eigenvalues]; push_cast; rfl
  have e2 : ‖C.det‖ ^ 2 = ∏ i, l i := by
    have : ((‖C.det‖ ^ 2 : ℝ) : ℂ) = ((∏ i, l i : ℝ) : ℂ) := by
      rw [← e1, det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast this
  have e3 : ∏ i, l i ≤ 1 := Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => hle i
  nlinarith [norm_nonneg C.det]
def σc (E : Type) [Field E] [NumberField E] [IsCMField E] : E ≃+* E := (IsCMField.complexConj E).toRingEquiv
theorem star_finiteAdele_eq_map_conj (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : star x = AutomorphicRepresentationsGL.afH (σc E) x :=
  congrFun (AutomorphicRepresentationsGL.ring_ext (DefiniteUnitaryGroup.cont_c (cA E)) AutomorphicRepresentationsGL.continuous_finiteAdeleTransport fun a => ((cA E).ext a).trans (AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap (σ := σc E) a).symm) x
theorem finiteIdeleNorm_star (x : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) : AutomorphicRepresentationsGL.abF (Units.map (starRingEnd (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).toMonoidHom x) = AutomorphicRepresentationsGL.abF x := by
  rw [← AutomorphicRepresentationsGL.finiteIdelicNorm_finiteAdeleTransport (σ := σc E) x]
  congr 1
  exact Units.ext (star_finiteAdele_eq_map_conj x.val)
theorem finiteIdeleNorm_le_one₃ {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ} (h : ∀ v, ‖AutomorphicRepresentationsGL.ev v x.val‖ ≤ 1) : AutomorphicRepresentationsGL.abF x ≤ 1 :=
  (finprod_induction (fun x : ℝ => 0 ≤ x ∧ x ≤ 1) ⟨zero_le_one, le_rfl⟩
    (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun w => ⟨norm_nonneg _, h w⟩).2
theorem det_inv_Jn_mul_self : ((Jn n (AdeleRingProduct E))⁻¹).val.det * ((Jn n (AdeleRingProduct E))⁻¹).val.det = 1 := by
  rw [← det_mul, ← Units.val_mul, SymplecticTransfer.Jn_inv_eq_self, SymplecticTransfer.Jn_mul_self_eq_one, Units.val_one, det_one]
theorem norm_map_det_inv_Jn {K : Type} [NormedField K] (f : AdeleRingProduct E →+* K) : ‖f ((Jn n (AdeleRingProduct E))⁻¹).val.det‖ = 1 := by
  have := congrArg (fun z => ‖f z‖) (det_inv_Jn_mul_self (E := E) (n := n))
  simp only [map_mul, norm_mul, map_one, norm_one] at this
  exact (mul_self_eq_one_iff.1 this).resolve_right (by linarith [norm_nonneg (f ((Jn n (AdeleRingProduct E))⁻¹).val.det)])
theorem mat_weylElement_inv : mat (wH n (AdeleRingProduct E))⁻¹ = EvenFormMatrix n (AdeleRingProduct E) := by
  rw [inv_eq SH_mul_self]
  show EvenFormMatrix n (AdeleRingProduct E) * (EvenFormMatrix n (AdeleRingProduct E))ᴴ * EvenFormMatrix n (AdeleRingProduct E) = _
  rw [evenFormMatrix_conjTranspose, evenFormMatrix_mul_self, Matrix.one_mul]
theorem w_block {a : LA E n} {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : ∃ P Q, mat ((w0 n (AdeleRingProduct E))⁻¹ * (mA a * u)) =
    fromBlocks 0 P (((Jn n (AdeleRingProduct E))⁻¹).val * (jG a).val) Q := by
  obtain ⟨B, hB⟩ := mat_mA_mul_eq_fromBlocks a hu
  have e : (w0 n (AdeleRingProduct E))⁻¹ * (mA a * u) = (wH n (AdeleRingProduct E))⁻¹ * (mH (Jn n (AdeleRingProduct E))⁻¹ * (mA a * u)) := by
    rw [w0, _root_.mul_inv_rev, map_inv, mul_assoc]
  rw [e, mat_mul, mat_mul, mat_weylElement_inv, mat_siegelLevi_adelic, hB, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, EvenFormMatrix, fromBlocks_multiply, Matrix.one_mul]
  exact ⟨_, _, rfl⟩
theorem ineq_aux {a a' : LA E n} {u₂ u' k' : AdelicUnitaryNN E n} (hu₂ : u₂ ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (hu' : u' ∈ SiegelUnipotentRadical n (AdeleRingProduct E))
    (hk' : k' ∈ AdelicMaximalCompactH E n) (e : (w0 n (AdeleRingProduct E))⁻¹ * (mA a * u₂) = mA a' * u' * k') : adL a' * adL a ≤ 1 := by
  obtain ⟨P, Q, hy⟩ := w_block (a := a) hu₂
  obtain ⟨B', hB'⟩ := mat_mA_mul_eq_fromBlocks a' hu'
  set X := ((Jn n (AdeleRingProduct E))⁻¹).val * (jG a).val with hX
  set A' := (jG a').val with hA'
  have hk : k' = (mA a' * u')⁻¹ * ((w0 n (AdeleRingProduct E))⁻¹ * (mA a * u₂)) := by rw [e]; group
  have hK : mat k' = fromBlocks (B'ᴴ * X) (((((jG a')⁻¹).val)ᴴ)ᴴ * P + B'ᴴ * Q) (A'ᴴ * X) (A'ᴴ * Q) := by
    rw [hk, mat_mul, hy, inv_block hB', fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  set Cb := A'ᴴ * X with hCb
  have dC : Cb.det = star A'.det * (((Jn n (AdeleRingProduct E))⁻¹).val.det * (jG a).val.det) := by
    rw [hCb, det_mul, det_conjTranspose, hX, det_mul]
  have cw : ∀ w, ‖eC w Cb.det‖ ≤ 1 := fun w => by
    have h0 : ((mat k').map (eC w)) * ((mat k').map (eC w))ᴴ = 1 := (mem_adelicMaximalCompact_iff.1 (mem_unitaryAdelicMaximalCompact_iff.1 hk')).1.2 w
    rw [hK, fromBlocks_map, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] at h0
    have := det_le (fromBlocks_inj.1 h0).2.2.2
    rw [RingHom.map_det]; exact this
  have cv : ∀ v, ‖eV v Cb.det‖ ≤ 1 := fun v => by
    rw [RingHom.map_det]
    refine SymplecticTransfer.IsIntegralMatrix₃.det fun i j => ?_
    have := K_int hk' v (.inr i) (.inl j)
    rwa [hK] at this
  have hd : A'.det = LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.adelicDet a') := LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA a'
  have hd2 : (jG a).val.det = LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.adelicDet a) := LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA a
  have z1 : ∀ w, ‖((AutomorphicRepresentationsGL.adelicDet a').1.2 w).val‖ * ‖((AutomorphicRepresentationsGL.adelicDet a).1.2 w).val‖ ≤ 1 := fun w => by
    have := cw w
    rw [dC, map_mul, map_mul, norm_mul, norm_mul, norm_map_det_inv_Jn, one_mul, eC_map_star, norm_star, hd, hd2] at this
    exact this
  have z2 : AutomorphicRepresentationsGL.abF (Units.map (starRingEnd (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).toMonoidHom (AutomorphicRepresentationsGL.adelicDet a').2 * (AutomorphicRepresentationsGL.adelicDet a).2) ≤ 1 :=
    finiteIdeleNorm_le_one₃ fun v => by
      have := cv v
      rw [dC, map_mul, map_mul, norm_mul, norm_mul, norm_map_det_inv_Jn, one_mul, hd, hd2] at this
      rw [Units.val_mul, map_mul, norm_mul]
      exact this
  rw [AutomorphicRepresentationsGL.finiteIdelicNorm_mul, finiteIdeleNorm_star] at z2
  rw [adL, adL, AutomorphicRepresentationsGL.ideleNorm_eq_prod, AutomorphicRepresentationsGL.ideleNorm_eq_prod]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have p1 : (∏ w, ‖((AutomorphicRepresentationsGL.adelicDet a').1.2 w).val‖ ^ 2) * ∏ w, ‖((AutomorphicRepresentationsGL.adelicDet a).1.2 w).val‖ ^ 2 ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (z1 w)
  have p2 := mul_nonneg (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ (AutomorphicRepresentationsGL.adelicDet a').2).le (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ (AutomorphicRepresentationsGL.adelicDet a).2).le
  calc _ = ((∏ w, ‖((AutomorphicRepresentationsGL.adelicDet a').1.2 w).val‖ ^ 2) * ∏ w, ‖((AutomorphicRepresentationsGL.adelicDet a).1.2 w).val‖ ^ 2) *
        (AutomorphicRepresentationsGL.abF (AutomorphicRepresentationsGL.adelicDet a').2 * AutomorphicRepresentationsGL.abF (AutomorphicRepresentationsGL.adelicDet a).2) := by ring
    _ ≤ 1 := mul_le_one₀ p1 p2 z2
theorem hH_weyl_inv_mul_mul_hH_le_one (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (g : AdelicUnitaryNN E n) :
    hH ((w0 n (AdeleRingProduct E))⁻¹ * u * g) * hH g ≤ 1 := by
  obtain ⟨a, u₁, hu₁, k, hk, rfl⟩ := exists_siegel_iwasawa_decomposition hI g
  have m : (mA a)⁻¹ * u * mA a * u₁ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
    refine mul_mem ?_ hu₁
    simpa [map_inv] using mA_conj_mem_UH a⁻¹ hu
  have e : (w0 n (AdeleRingProduct E))⁻¹ * u * (mA a * u₁ * k) =
      (w0 n (AdeleRingProduct E))⁻¹ * (mA a * ((mA a)⁻¹ * u * mA a * u₁)) * k := by group
  obtain ⟨a', u', hu', k', hk', e'⟩ := exists_siegel_iwasawa_decomposition hI ((w0 n (AdeleRingProduct E))⁻¹ * (mA a * ((mA a)⁻¹ * u * mA a * u₁)))
  rw [e, siegelHeight_mul_compact hI _ hk, siegelHeight_levi_mul_unipotent_mul_compact a hu₁ hk, e', siegelHeight_levi_mul_unipotent_mul_compact a' hu' hk']
  exact ineq_aux m hu' hk' e'
end UnitaryWhittaker.Hh
end
end
