import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.CarrierOrthogonality

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Dx
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc FunOf)
open Ca (ut Vr xa Ut)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {e e' : BoxSides c.b c.V} {ι κ ν : ExponentialSizeIndexSets c.b} {y : Lt} {w : c.S.X (P v)} {x : c.S.X (c.SideAuxiliaryType (P v) e)} {j : ℕ} {N s M : ℕ → ℕ} {Γ : ℕ → Type} {Y : Vr Γ}
theorem mod_iff {m N : ℕ} [NeZero m] (d : N ∣ m) {a b : ZMod m} : a.val % N = b.val % N ↔ a - b ∈ Ideal.span {(N : ZMod m)} := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun h => by simpa using map_dvd (Int.castRingHom (ZMod m)) (Nat.ModEq.dvd h.symm), fun ⟨t, h⟩ => (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_⟩
  have := congrArg (ZMod.castHom d (ZMod N)) h
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_sub, sub_eq_zero] at this
  simpa using this
variable (y) in
theorem parts_lemma155 (σ : c.Gx.ι j) : ∃ G : (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (c.Zn j))ˣ, AffineBlockCondition (yR c y j) G.1 ∧ PeriodBoundGradedLattices.unitOrOne₂ (θ j σ) = Units.map Aff.lin G := by
  by_cases h : IsUnit (θ j σ)
  · obtain ⟨G, b⟩ : IsUnit (θ j σ).a := .of_mul_eq_one _ (congrArg Aff.a h.mul_val_inv)
    exact ⟨G, b ▸ block_tensor_matrix _ _, Units.ext ((coe_toUnit_of_isUnit h).trans (Aff.ext b.symm rfl))⟩
  · exact ⟨1, fun _ _ z => one_apply_ne fun q => z (congrArg _ q), by rw [PeriodBoundGradedLattices.unitOrOne₂, dif_neg h, map_one]⟩
variable (c N y) in
abbrev tY : Vr fun _ => y.σ g δ → ℕ := fun j ω α => letterCount₂ (c := c) N y j α ω
theorem ξ_π (h : (c.AffineMapsAtLevel j)ˣ) (ω s) : c.ξ j s ((c.π j h).1 ω) = c.ξ j s ω := 
  ξ_dep (Finset.mem_singleton_self _) fun _ m => (c.π_eq j h ω).2 _ fun _ q => c.nl_ne_nc j _ s (congrArg Prod.snd (q.symm.trans (Finset.mem_singleton.1 m)))
theorem parts_lemma139 (d : N j ∣ l ^ c.ν j) {G : (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (c.Zn j))ˣ} (b : AffineBlockCondition (yR c y j) G.1) :
    FunOf (fun ω => tY c y N j ((c.π j (Units.map Aff.lin G)).1 ω)) (tY c y N j) := fun ω ω' e => funext fun α => (mod_iff d).2 (by
  have t : ∀ ω, c.LetterResidueMap j (y.at _ α) ((c.π j (Units.map Aff.lin G)).1 ω) = (G.1 *ᵥ fun z => c.LetterResidueMap j z ω) (y.at _ α) := fun ω =>
    (congrFun (c.π_eq j _ ω).1 _).trans (congrFun ((congrArg _ (zero_mulVec _)).trans (add_zero _)) _)
  rw [t, t, ← Pi.sub_apply, ← mulVec_sub]
  refine sum_mem fun z _ => ?_
  by_cases p : yR c y j z
  · obtain ⟨γ, rfl⟩ := p.ex
    exact Ideal.mul_mem_left _ _ ((mod_iff d).1 (congrFun e γ))
  · exact Ideal.mul_mem_right _ _ (Set.mem_of_eq_of_mem (b _ _ fun q => p (q ▸ blockRelation_at α)) (zero_mem _)))
variable (c) in
def nL (j : ℕ) : Finset Name := Finset.univ.image fun e => nm (l ^ c.ν j) (c.nl j (.inl e))
theorem Z_dep (j) : DependsOn (fun ω (α : y.σ g δ) => c.LetterResidueMap j (y.at _ α) ω) (nL c j : Set Name) := fun _ _ e => funext fun α =>
  JetTheory.Vars.dependsOn_coord _ _ fun y m => e y (by rw [Finset.mem_singleton.1 m]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
theorem parts_lemma135 (j) : DependsOn (tY c y N j) (nL c j : Set Name) := fun _ _ e => funext fun α => congrArg (·.val % N j) (congrFun (Z_dep j e) α)
theorem parts_lemma102 (j) (s : c.toRc.Co j) : nm (c.μ s.1 j) (c.nc j s) ∉ nL c j := fun m => let ⟨_, _, q⟩ := Finset.mem_image.1 m; c.nl_ne_nc j _ s (congrArg Prod.snd q)
theorem parts_lemma138 : (ut c.toRc).Sm (tY c y N) := (Ut.sm_card (Y := fun j ω (α : y.σ g δ) => c.LetterResidueMap j (y.at _ α) ω) (C := card (y.σ g δ) * (3 * c.lam : ℕ)) (c.ν_eq.mono fun j a => ⟨⟨_, Z_dep j⟩, by
    rw [card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.log_le_log (Nat.cast_pos.2 (NeZero.pos _)) (Nat.cast_le.2 a.2.1)).trans_eq ?_) (Nat.cast_nonneg _)
    rw [Nat.cast_pow, Real.log_pow]; rfl⟩)).mono (.of_forall fun j _ _ e => funext fun α => congrArg (·.val % N j) (congrFun e α))
theorem parts_lemma136 : c.Pv (tY c y N) := let ⟨C, a⟩ := parts_lemma138 (c := c) (y := y) (N := N)
  ⟨fun j => ⟨_, parts_lemma135 j⟩, C, 0, a.mono fun j a => ⟨a.2, _, parts_lemma135 j, fun s _ => parts_lemma102 j s⟩⟩
theorem parts_lemma137 (d : IsPowerInCellRange (c := c) N) (σ : ∀ j, c.Gx.ι j) : c.S.ren (fun j => c.π j (PeriodBoundGradedLattices.unitOrOne₂ (θ j (σ j)))⁻¹) (pK v (tY c y N)) = pK v (tY c y N) := by
    refine (Ca.ren_pt (S := c.K.S) parts_lemma138 _).trans (Ca.pt_congr (S := c.K.S) (parts_lemma138.vm _) (Eventually.mono d fun j d => ?_))
    obtain ⟨G, b, e⟩ := parts_lemma155 y (σ j)
    simp only [Ca.vm, e, map_inv]
    refine ⟨parts_lemma139 d b, fun ω ω' q => ?_⟩
    have := parts_lemma139 d b.inv _ _ q
    rw [map_inv, map_inv] at this
    exact (congrArg _ (Equiv.symm_apply_apply _ _).symm).trans (this.trans (congrArg _ (Equiv.symm_apply_apply _ _)))
theorem cn_iso {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} : Iso (cn (M := ι) S e) :=
  (lw.cp_iso _).comp ((lw.cp_iso _).comp ((lw.op_iso _ (quasiInvertible_of_equiv (ι := ι.mul c.Fx) (κ := c.Fx.mul ι) fun _ => Equiv.prodComm _ _)).1.comp (lw.cp_iso _)))
theorem parts_lemma152 {x'} (u : Up (e' := e') x x') (G : c.cov.Good e') : ∃ φ, Iso φ ∧ φ x = x' ∧ ∀ w, φ (cn c.S e w) = cn c.S e' w :=
  let ⟨f, _, q, a⟩ := u; let ⟨Ψ, F⟩ := full_ex' G
  ⟨_, (lw.op_iso _ q).1.comp (lw.cp_iso _), a.symm, fun _ => F.inj ((c.bk.up Ψ _ _ f.1 G q).1 (c.bk.const Ψ _ f.1)) (c.bk.const Ψ _ G)⟩
variable (H : c.Regs) (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (α : At (c := c) s M) (d : IsPowerInCellRange (c := c) N)
  (a : Car s M (Cx.letterAtom v N y) x)
include H hC I T L α d a
theorem parts_lemma60 (z : c.Sm' (c.sg fun _ => y.at _) 0) (z' : c.Sm' (c.sg fun _ => y.at _) fun j α ω => -(letterCount₂ (c := c) N y j α ω : ℤ)) :
    cn c.S e (pK v (tY c y N)) ⊞₂ x = cn c.S e (pK v (tY c y N)) ⊞₂ cn c.S e (M := P v) (xa v (c.sg fun _ => y.at _) 0) := by
  have p := parts_lemma138 (c := c) (y := y) (N := N)
  have m := variablePoint_mem (v := v) p fun j => c.wt (pw v 1) j * c.τ j ^ 2
  have q : ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (t : ∀ j, (Mx g (o.𝔞 j))ˣ × (o.𝔞 j)ˣ), c.S.AsymptoticMatrixCondition (o.on (M := P v) fun j => tq v j (tens (t j).1.1 (t j).2.1)) :=
    fun o t => qU (.of_forall fun j => isUnit_blockSubst _ (isUnit_affineActionMatrix (tens_unit _ _)))
  have a₁ := carrier_of_mem_of_forall_index hC I T L _ m (fun σ => (Ca.op_ind _ q1 _).trans (by rw [lw.op_one, parts_lemma137 d])) fun o t => by
    rw [copy_variablePoint p]; exact Ca.op_pt (S := c.K.S) p (q o t)
  have a₂ := carrier_of_mem_of_forall_index hC I T L _ ((c.isCone_boundCone _ _).box m (Ca.xa_mem H I z)) (fun σ => (Ca.op_ind _ q1 _).trans (by
      rw [lw.op_one, (lw.rename_iso _).box, parts_lemma137 d]
      exact congrArg (fun x => ind c.S (_ ⊞₂ x)) (Ca.rename_atomPoint H I z (fun j s => funext fun ω => ξ_π _ ω s) z.1))) fun o t =>
    Ca.xa_op (q o t) (fun r l => (H.hon v I _ r l _ _ z).2.span o _ (q o t) (eventually_abs_rowForm_le_pow.mono fun j s β => ⟨s _ _, vecMul_zero _, by
      rw [single_vecMul_eq_row₂, pi_eq_sum_univ' ((_ - 1 : Matrix _ _ _) _)]
      refine sum_mem fun z _ => ?_
      by_cases h : yR c y j z
      · obtain ⟨γ, rfl⟩ := h.ex
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl, funext fun _ => by simp [Rc.sg, Pi.single_apply]⟩)
      · rw [Matrix.sub_apply, block_tensor_matrix (y := y) _ _ (y.at _ β) z fun q => h (q ▸ blockRelation_at β), one_apply_ne fun q : y.at _ β = z => h (q ▸ blockRelation_at β), sub_zero, zero_smul]; exact zero_mem _⟩)) p
  obtain ⟨-, i, i', -⟩ := α.sees hC I T L
  have G := (c.bk.cn (FrameProductIndex v) e (T.good hC I)).1.inter (c.isCone_boundCone (s * c.τ ^ 3) _)
  rw [← cn_iso.box, ← dist_eq_zero, ← (i.2 _ (G.box a₁.1 a.1) _ a₂.1).1, (i.2 _ a₁.1 _ a.1).2, a₁.2, a₂.2, a.2, dist_eq_zero]
  exact (i'.2 _ m _ (Ca.xa_mem H I z')).2.symm.trans (congrArg _ (Ca.xa_shift H I z z' parts_lemma136 (.of_forall fun j β _ _ e =>
    congrArg (fun t : ℕ => -(t : ℤ) - 0) (congrFun e β))))

end TranscendenceDegreeOne.E.Dx
