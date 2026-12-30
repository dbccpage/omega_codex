import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.BlockProjector
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.GaloisFieldOfDefinition
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.ToralCuspForm
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.BiinvariantBlockIdempotent
noncomputable section
namespace ArtinSoluble.X.PrincipalBernsteinBlock
open LocalHarmonicAnalysis.Jac (φJ CosetPermutationRep₂ δJ)
open SymplecticTransfer.LB (fx)
open ArtinGalois.Fam
open scoped Classical

theorem IsProj.conj {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {n} {𝔤 : SymplecticTransfer.Fam n v} {U c} (h : IsProj (U := U) 𝔤 c) (sc : 𝔤.IsSupercuspidalFamily₂)
    (γ : ℂ ≃+* ℂ) {E} (P : Princ 𝔤 E) (fix : ∀ z ∈ E, γ z = z) : IsProj 𝔤 (c.mapRange γ γ.map_zero) := fun X _ _ τ s i x m => by
  obtain ⟨Y, _, _, σ, T, s, i, a, b⟩ := exists_twist γ s i
  obtain ⟨y, rfl⟩ := T.surjective x
  have e : InFam 𝔤 σ ↔ InFam 𝔤 τ := ⟨inFam_conj sc γ ⟨P.1, P.2, fun i g m => (P.3 i g m).imp fun z => .imp_left (fix z)⟩ ⟨T.toAddHom, a⟩ T.bijective b,
    inFam_conj sc γ.symm ⟨P.1, P.2, fun i g m => (P.3 i g m).imp fun z => .imp_left fun m => γ.symm_apply_eq.2 (fix z m).symm⟩
      ⟨⟨T.symm, T.symm.map_add⟩, fun _ _ => T.injective (by simp [a])⟩ T.symm.bijective fun g x =>
        show T.symm (τ g x) = σ g (T.symm x) from T.injective (by simp [b])⟩
  have := congrArg T (h Y σ s i y fun u k => T.injective ((b u y).trans (m u k)))
  rw [apply_ite T, map_zero, e] at this
  rw [← this]
  simp [φJ, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum, a, b]

variable {B : Base} {D : Datum B}

theorem exists_level (w : RamanujanSelberg.Pl D.K) : ∃ U : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)),
    IsOpen U.carrier ∧ IsCompact U.carrier ∧ Ucg (D := D) w = U := by
  let O := w.adicCompletionIntegers D.K
  let I : AddSubgroup (w.adicCompletion D.K) :=
    { carrier := {y | ∃ x ∈ D.nn, Valued.v y ≤ Valued.v (baseToCompletion w (x : D.F))}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := by simp only [Set.mem_setOf_eq, Valuation.map_neg]; exact id
      add_mem' := fun {a b} ⟨x, m, h⟩ ⟨y, n, k⟩ => (Valued.v.map_add' a b).elim (⟨x, m, ·.trans h⟩) (⟨y, n, ·.trans k⟩) }
  have mul (a b : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (x : ∀ i j, a i j ∈ O) (y : ∀ i j, (b - 1) i j ∈ I) (i j) : (a * b - a) i j ∈ I :=
    mul_sub_one a b ▸ I.sum_mem fun k _ => (y k j).imp fun _ h => ⟨h.1, (Valued.v.map_mul _ _).trans_le (mul_le_of_le_one_of_le (x i k) h.2)⟩
  have mem (k) : k ∈ Ucg (D := D) w ↔ (∀ i j, k.val i j ∈ O) ∧ (∀ i j, k⁻¹.val i j ∈ O) ∧ ∀ i j, (k.val - 1) i j ∈ I := .rfl
  let U : Subgroup _ :=
    { carrier := Ucg (D := D) w
      one_mem' := (mem 1).2 (by simp [Matrix.one_apply, apply_ite (· ∈ O)])
      mul_mem' := fun {a b} x y => (mem _).2 ⟨fun i j => sum_mem (t := .univ) (f := fun k => a.val i k * b.val k j) fun k _ => O.mul_mem _ _ (x.1 i k) (y.1 k j),
        fun i j => sum_mem (t := .univ) (f := fun k => b⁻¹.val i k * a⁻¹.val k j) fun k _ => O.mul_mem _ _ (y.2.1 i k) (x.2.1 k j),
        fun i j => by simpa using I.add_mem (mul a b x.1 y.2.2 i j) (((mem a).1 x).2.2 i j)⟩
      inv_mem' := fun {a} x => (mem _).2 ⟨x.2.1, x.1, fun i j => by simpa using I.neg_mem (mul a⁻¹.val a x.2.1 x.2.2 i j)⟩ }
  have oO : IsOpen (O : Set (w.adicCompletion D.K)) := Valued.isOpen_valuationSubring _
  have oI : IsOpen (I : Set (w.adicCompletion D.K)) := by
    obtain ⟨x, m, n⟩ := (Submodule.ne_bot_iff _).1 D.hnn
    have n : baseToCompletion w (x : D.F) ≠ 0 := by simpa [baseToCompletion] using n
    refine I.isOpen_of_mem_nhds (g := 0) (Filter.mem_of_superset ((oO.smul₀ n).mem_nhds ⟨0, O.zero_mem, mul_zero _⟩) ?_)
    rintro _ ⟨y, h, rfl⟩
    exact ⟨x, m, (Valued.v.map_mul _ y).trans_le (mul_le_of_le_one_right' h)⟩
  have o : IsOpen U.carrier := (oO.matrix.preimage Units.continuous_val).inter ((oO.matrix.preimage Units.continuous_coe_inv).inter
    (oI.matrix.preimage (Units.continuous_val.sub (continuous_const (y := 1)))))
  exact ⟨U, o, open SymplecticTransfer SymplecticTransfer.LB in (integralGLSubgroup_compact (v := w) (ι := Fin D.N)).of_isClosed_subset (U.isClosed_of_isOpen o) fun g m => Subgroup.subset_closure 
    ⟨fun i j => Valued.toNormedField.norm_le_one_iff.2 (m.1 i j), fun i j => Valued.toNormedField.norm_le_one_iff.2 (m.2.1 i j)⟩, rfl⟩

theorem VJ_apply_eq_inv_mul {G : Type} [Group G] {U : Subgroup G} (g y : G) (c) : CosetPermutationRep₂ U g c y = c ↑(g⁻¹ * y) := by
  simpa [CosetPermutationRep₂] using Finsupp.mapDomain_apply_of_injective (MulAction.injective g) c ↑(g⁻¹ * y)

theorem BernIdemW_holds : BernIdemW := by
  intro B D E ok w _ φ0 cusp tor ic
  obtain ⟨U, ho, hc, eU⟩ := exists_level w
  obtain ⟨c, val, fix, idem, act⟩ : ∃ c : _ ⧸ U →₀ ℂ, (∀ q, B.iC.symm (c q) ∈ E.Ep) ∧ c ∈ fx (CosetPermutationRep₂ U) U ∧ φJ U (CosetPermutationRep₂ U) c c = c ∧
      ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ → ∀ x ∈ fx σ.π U, φJ U σ.π x c = if SameInertialClass w φ φ0 then x else 0 := by
    obtain ⟨σ₀, l⟩ | n := em (∃ σ, ArtinGalois.Aut.Loc w φ0 σ); swap
    · have f : δJ U ∈ fx (CosetPermutationRep₂ U) U := fun u m => (LocalHarmonicAnalysis.Jac.VJ_deltaJ_eq_single U u).trans (congrArg (Finsupp.single · 1) (QuotientGroup.eq.2 (by simpa)))
      exact ⟨_, fun q => by rw [δJ, Finsupp.single_apply]; split_ifs <;> simp, f, LocalHarmonicAnalysis.Jac.φJ_δ _ f,
        fun φ _ σ _ x m => (LocalHarmonicAnalysis.Jac.φJ_δ _ m).trans (if_pos fun _ _ _ _ _ _ _ h => (n (h.imp fun _ h => h.1)).elim).symm⟩
    obtain ⟨𝔤, sc, P, same⟩ := exists_block ok cusp tor ic l
    obtain ⟨c, h⟩ := exists_proj ho sc
    refine ⟨c, fun q => ?_, h.fixed ho hc, h.idem ho hc, fun φ a σ b x m => (h _ σ.π σ.smooth (irred_of σ.irr) x m).trans (if_congr (same φ a σ b) rfl rfl)⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup E.Ep]
    exact fun γ => B.iC.eq_symm_apply.2 (DFunLike.congr_fun (h.unique ho hc
      (h.conj sc (B.iC.symm.trans (γ.1.toRingEquiv.trans B.iC)) P fun z m => B.iC.eq_symm_apply.1 (γ.2 ⟨_, m⟩))) q)
  rw [eU]
  refine ⟨fun g => B.iC.symm (c g), c.support.map ⟨_, Quotient.out_injective⟩, fun g => val g, fun g u u' a b => congrArg _ ?_, by simp,
    fun y n => ⟨(y : _ ⧸ U).out, ⟨by simpa using n, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩, ?_⟩, fun y => ?_, fun φ a σ b x m => ?_⟩
  · conv_lhs => rw [QuotientGroup.mk_mul_of_mem _ b, ← fix u a, VJ_apply_eq_inv_mul, inv_mul_cancel_left]
  · rintro _ ⟨m, e⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 m
    exact congrArg Quotient.out ((QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.2 e))
  · have := congrArg (fun c : _ ⧸ U →₀ ℂ => B.iC.symm (c y)) idem
    simp [φJ_sum, VJ_apply_eq_inv_mul] at this ⊢; exact this
  · simp only [FixedVectorsOfSet, Submodule.mem_iInf] at m
    simp; exact act φ a σ b x fun u h => sub_eq_zero.1 (m u h)

end ArtinSoluble.X.PrincipalBernsteinBlock
