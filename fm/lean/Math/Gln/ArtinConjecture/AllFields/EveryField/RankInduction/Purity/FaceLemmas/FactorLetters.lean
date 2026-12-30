import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Kunneth
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FaceFactors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Series
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}
open ProductConstituents HomologicalComplex
open TensorProduct (dualDistrib)
variable {V V' U : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] [AddCommGroup U] [Module k U]
namespace FactorLetters

theorem push_hecke {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) (v m) :
    𝔱.𝔫.push S φ (𝔱.𝔫.hecke n S R v m) = 𝔱.𝔫.hecke n S R' v m := funext fun i => by
  by_cases h : 𝔱.𝔫.pl v i.2 ∈ 𝔱.𝔫.lev S i.2
  · simp only [Sh.Num.push, Sh.Num.hecke, Sh.Oper.hecke, if_pos h]; exact (Sh.Oper.pushHom (φ i) le_rfl).map_zero
  · exact Sh.Oper.push_hecke (φ i) le_rfl (𝔱.𝔫.isLev S _) (𝔱.𝔫.isLev S _) _ h _

structure IsCoh (𝔞 : LevelAlphabet 𝔱 S) (τ : (𝔱.fr a S).Tower 𝔱.𝔫) (x : OO (𝔱.fr a S).Λ →+* k) (σ : 𝔞.L ⊕ HIx S → Module.End k V) : Prop where
  fin : Module.Finite k V
  comm : ∀ h l, Commute (σ (.inr h)) (σ l)
  one : ∀ v, σ (.inr (v, 0)) = 1
  big : ∀ h : HIx S, a + 1 < h.2 → σ (.inr h) = 0
  equiv : ∀ g : _ →+* k, x = g.comp (𝔱.fr a S).ι → ∃ (j : ℤ) (e : ((𝔱.fr a S).cx τ g).homology j ≃ₗ[k] V), ∀ l v, e (hm j ((𝔱.fr a S).op τ g (𝔞.ops a l)) v) = σ l (e v)

theorem isCoh (dp : S.IsDeep) {ω : NumberedSubdatum ν c a w} {t Y op 𝒵} (h : ω.IsFac f b t Y op 𝒵) (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) (𝔞 : LevelAlphabet 𝔱 S) (j) :
    IsCoh 𝔞 (t.tower a b S 𝔱) (f.comp ω.oo) fun l => hm j (op (ω.push (𝔞.ops a l))) := by
  obtain ⟨d, fin⟩ : ∃ d, 𝔱.𝔫.IsFin (𝔱.fr a S).y.st (p ^ d) (t.tower a b S 𝔱) := by
    induction h with
    | ord => exact ⟨0, .ord⟩
    | @blk t _ _ h => exact 𝔱.isFin dp (Nat.le_of_succ_le_succ h) _ (by cases t <;> simp [Test.tower])
  have eq (g : _ →+* k) (ov : f.comp ω.oo = g.comp (𝔱.fr a S).ι) : ∃ e : ((𝔱.fr a S).cx (t.tower a b S 𝔱) g).homology j ≃ₗ[k] Y.homology j,
      ∀ X v, e (hm j ((𝔱.fr a S).op _ g X) v) = hm j (op (ω.push X)) (e v) := by
    obtain ⟨e, h⟩ := h.equiv dp un ov
    refine ⟨(e.toHomologyIso j).toLinearEquiv, fun X v => ?_⟩
    have := (h X).some.homologyMap_eq j
    rw [homologyMap_comp, homologyMap_comp] at this
    exact congr($(this).hom v)
  generalize t.tower a b S 𝔱 = τ at *
  obtain ⟨g, ov, -⟩ := ω.exists_over dp f
  obtain ⟨e, he⟩ := eq g ov
  have ae : Sh.FactorsThroughGerm (g.comp (𝔱.fr a S).x) := ((Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim (𝔱.fr a S).Λ)).comp (𝔱.fr a S).ι).comp g
  obtain ⟨F, hF⟩ := (𝔱.fr a S).exists_opHom τ g
  have E (X) : hm j (op (ω.push X)) = e.conjRingEquiv (hm j (F X)) := LinearMap.ext fun v => by rw [hF]; exact ((he X (e.symm v)).trans (by simp)).symm
  have cg (h : HIx S) {X : (𝔱.fr a S).Ops 𝔱.𝔫} (z : ∀ i : StageIndex₂, 𝔱.𝔫.pl h.1.1.1 i.2 ∉ 𝔱.𝔫.lev S i.2 → 𝔞.ops a (.inr h) i = X i) : F (𝔞.ops a (.inr h)) = F X := by
    rw [hF]
    exact NatTrans.congr_app (Sh.patchOp_congr (h := ae) (e := Pat.eventually_stageUltrafilter_iff.2 <| .of_forall fun j =>
      (𝔱.𝔫.mem_lev S h.1.1.1).mono fun m e => z (j, m) (mt e.1 h.1.2)) ..) _
  refine ⟨?_, fun h l => ?_, fun v => ?_, fun h lt => ?_, fun g ov => ⟨j, (eq g ov).imp fun _ h _ => h _⟩⟩
  · obtain ⟨r, B⟩ : ∃ r, Sh.Betti ((p ^ d : ℕ) : k) ((𝔱.fr a S).cx τ g) r := fin.betti (InductionComplexes.frame_datum_valid_of_isDeep _ dp) ae (.inl rfl)
    have := (Sh.HomotopyMultiplicities.finite_homology B (by rw [Nat.cast_pow]; exact pow_ne_zero _ (left_ne_zero_of_mul un)) j).1
    exact .equiv e
  · obtain ⟨c⟩ : ArtinAllFields.OperatorCalculus.Htpy (F (𝔞.ops a l * 𝔞.ops a (.inr h))) (F (𝔞.ops a (.inr h) * 𝔞.ops a l)) := by
      rw [hF]
      obtain l | l := l
      exacts [Sh.patchOp_htpy _ _ _ _ _ _ _ ae ((𝔞.letter a l).comm _ _) _, (𝔱.fr a S).hecke_comm τ g _ _ _ _]
    have := c.homologyMap_eq j
    rw [F.map_mul, F.map_mul, End.mul_def, End.mul_def, homologyMap_comp, homologyMap_comp] at this
    rw [E, E]
    exact Commute.map (congrArg ModuleCat.Hom.hom this.symm) _
  · rw [E, cg (v, 0) (X := 1) fun i => MC.OperatorDuality.hecke_zero (𝔱.𝔫.isLev S _), F.map_one, End.one_def, hm, homologyMap_id]; exact map_one _
  · rw [E, cg h (X := 0) fun i n => MC.OperatorDuality.hecke_big (𝔱.𝔫.isLev S _) n lt, F.map_zero]; exact (congrArg _ (FibreComplexes.homologyMapLinear j).map_zero).trans (map_zero _)

theorem fac_comb {ω : NumberedSubdatum ν c a w} {t Y op 𝒵} (h : ω.IsFac f b t Y op 𝒵) (s : Finset ℕ) (c : ℕ → Sh.StageRingProduct (Sh.TruncatedStageRing ν.Λ)) (X : ℕ → 𝔱.𝔫.Ops (a + 1) S (Sh.TruncatedStageRing ν.Λ)) :
    op (fun i => ∑ m ∈ s, c m i • X m i) = ∑ m ∈ s, f.comp (Sh.lim _) (c m) • op (X m) := by
  obtain ⟨ad, sm⟩ : (∀ X X', op (X + X') = op X + op X') ∧ ∀ c X, f.comp (Sh.lim _) c • op X = op fun i => c i • X i := by
    induction h with
    | ord =>
      refine ⟨fun X X' => .trans (congrArg (Sh.patchingFunctor _).map (funext fun i => ?_)) (Sh.patF_map_add ..), fun c X => (Sh.patF_map_smul ..).symm.trans (congrArg (Sh.patchingFunctor _).map (funext fun i => ?_))⟩ <;>
        unfold Sh.Oper.on <;> split_ifs
      exacts [rfl, (add_zero _).symm, rfl, smul_zero _]
    | blk => exact ⟨fun _ _ => NatTrans.congr_app (Sh.patchOp_add ..) _, fun _ _ => (NatTrans.congr_app (Sh.patchOp_smul ..) _).symm⟩
  simp only [sm]
  exact (congrArg op (Finset.sum_fn s fun m i => c m i • X m i)).symm.trans (map_sum (AddMonoidHom.mk' op ad) _ _)

theorem sum_fixed {R : ℕ → Type} [∀ j, CommRing (R j)] {𝔫 : Sh.Num D.K} {Y : ArtinAllFields.OperatorCalculus.Cx k} {op : 𝔫.Ops a S R → (Y ⟶ Y)} {x : Sh.StageRingProduct R →+* k} {z : 𝔫.OperatorTensorSum a a' S R}
    {F : _ → V} {m} {d : Fin m → _} {v} (ex : z.Expands x F d v) {N X X'} (e : z = ⟨fun _ => N, X, X'⟩)
    (h : ∀ (s : Finset ℕ) (c : ℕ → Sh.StageRingProduct R) (X : ℕ → 𝔫.Ops a S R), op (fun i => ∑ m ∈ s, c m i • X m i) = ∑ m ∈ s, x (c m) • op (X m)) (j) :
    ∑ i, hm j (op (z.comb (d i))) ⊗ₜ[k] v i = ∑ i ∈ .range N, hm j (op (X i)) ⊗ₜ[k] F (X' i) := by
  have cb (d) : hm j (op (z.comb d)) = FibreComplexes.homologyMapLinear j (∑ i ∈ .range N, x (d i) • op (X i)) := by rw [← h, e]; rfl
  have pk (i) : F (X' i) = ∑ l, x (d l i) • v l := by subst e; exact ex fun _ => i
  simp only [cb, pk, map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_sum]
  exact Finset.sum_comm

theorem push_inr (ω : NumberedSubdatum ν c a w) (𝔞 : LevelAlphabet 𝔱 S) (v i) : ω.push (𝔞.ops a (.inr (v, i))) = 𝔱.𝔫.hecke (a + 1) S (Sh.TruncatedStageRing ν.Λ) v.1.1 i :=
  push_hecke (𝔱 := 𝔱) (S := S) (n := a + 1) (R := Sh.TruncatedStageRing (𝔱.fr a S).Λ) (R' := Sh.TruncatedStageRing ν.Λ) (fun i => ω.st i.1) v.1.1 i

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {g : OO (𝔱.fr n S).Λ →+* k}

theorem times_symm {x y z : (𝔷.zetaAlphabet r S).L → k} (h : Times' u g x y z) : Times' u g y x z := by
  obtain ⟨B, _, _, φ, f, _, a, b, c, h⟩ := h
  refine ⟨B, _, ‹_›, φ, f, ‹_›, a, b, c, fun κ T => ?_⟩
  obtain ⟨m, x, x', μ, μ', a, b, c⟩ := h κ T
  refine ⟨m, x', x, μ', μ, b, a, fun U g j h => (c U g j h).trans (Fintype.sum_equiv (.prodComm _ _) _ _ fun i => ?_)⟩
  exact congrArg₂ (fun x μ => x * φ (co μ U g j)) (mul_comm _ _) (mul_right_comm ..)

variable (u g) in
def Pair (ρ : (𝔷.zetaAlphabet r S).L ⊕ HIx S → Module.End k U) (σ : (𝔷.zetaAlphabet r S).L ⊕ HIx S → Module.End k V) (σ' : (𝔷.zetaAlphabet r S).L ⊕ HIx S → Module.End k V') : Prop :=
  ∃ z : _ → TensorProduct k (Module.End k V) (Module.End k V'), IsConstituentOf k ρ z ∧
    (∀ h : HIx S, z (.inr h) = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal h.2, σ (.inr (h.1, i.1)) ⊗ₜ σ' (.inr (h.1, i.2))) ∧
    ∀ (ℓ : Module.Dual k (Module.End k V)) (ℓ' : Module.Dual k (Module.End k V')),
      Times' u g (fun l => ℓ (σ (.inl l))) (fun l => ℓ' (σ' (.inl l))) fun l => dualDistrib k _ _ (ℓ ⊗ₜ ℓ') (z (.inl l))

variable {ρ : (𝔷.zetaAlphabet r S).L ⊕ HIx S → Module.End k U}

theorem Pair.symm {σ : _ → Module.End k V} {σ' : _ → Module.End k V'} (h : Pair u g ρ σ σ') : Pair u g ρ σ' σ := by
  obtain ⟨z, o, h, t⟩ := h
  let e := Algebra.TensorProduct.comm k (Module.End k V) (Module.End k V')
  refine ⟨fun l => e (z l), .of_map e.symm.toAlgHom (by simpa using o), fun v => ?_, fun ℓ ℓ' => ?_⟩
  · rw [← Finset.Nat.sum_antidiagonal_swap]; exact (congrArg e (h v)).trans (map_sum ..)
  have sw (x) : dualDistrib k _ _ (ℓ ⊗ₜ ℓ') (e x) = dualDistrib k _ _ (ℓ' ⊗ₜ ℓ) x := by
    induction x using TensorProduct.inductionOn with
    | tmul => simp [e, mul_comm]
    | add _ _ a b => simp only [map_add, a, b]
  simpa only [sw] using times_symm (t ℓ' ℓ)

theorem serves_hecke {ν : NumberedSplittingAlgebra (𝔱.fr (a + 1 + a') S)} (𝔞 : LevelAlphabet 𝔱 S) (h : HIx S) (s) (𝒵 𝒵' : 𝔱.𝔫.CentralCharacters (Sh.TruncatedStageRing ν.Λ)) :
    FibreComplexes.Serves (n := a + 1) (n' := a' + 1) s 𝒵 𝒵' (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) (𝔞.ops (a + 1 + a') (.inr h)))
      fun z => z = ⟨fun _ => h.2 + 1, 𝔱.𝔫.hecke _ S _ h.1.1.1, fun i => 𝔱.𝔫.hecke _ S _ h.1.1.1 (h.2 - i)⟩ := by
  have e := push_hecke (𝔱 := 𝔱) (S := S) (n := a + 1 + (a' + 1)) (R := Sh.TruncatedStageRing (𝔱.fr (a + 1 + a') S).Λ) (R' := Sh.TruncatedStageRing ν.Λ) (fun i => (ν.st i.1).toRingHom) h.1.1.1 h.2
  refine .inl ⟨_, rfl, (congrArg _ e).mpr ?_⟩
  apply 𝔱.𝔫.isBd_hecke (n := a + 1) (n' := a' + 1) h.1.2

set_option maxHeartbeats 600000 in
theorem pair [CharZero k] (dp : S.IsDeep) {ν : NumberedSplittingAlgebra (𝔱.fr (a + 1 + a') S)} {f : OO ν.Λ →+* k} {ω : NumberedSubdatum ν c a w} {ω' : NumberedSubdatum ν c' a' w'} {t Y op 𝒵 t' Y' op' 𝒵' s u}
    (h : ω.IsFac f b t Y op 𝒵) (h' : ω'.IsFac f b t' Y' op' 𝒵') (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) {υ : StageUnits 𝔷 (a + 1 + a') S} (near : υ.Near u (f.comp ν.oo))
    (bd : ∀ l : 𝔷.Kind × ThetaCoefficientIndex D.K, 𝔷.X l.1 ⊔ S ≤ l.2.S → ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, Sh.Oper.HasBdLoc (n := a + 1) (n' := a' + 1) s (𝒵 i) (𝒵' i)
      (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) (𝔷.op (a + 1 + a') S l) i) (atTop.map (υ.ser ω ω' l i)))
    (H : FibreComplexes.InProd (f.comp (Sh.lim _)) s 𝒵 𝒵' op op' (fun l => 𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) ((𝔷.zetaAlphabet r S).ops (a + 1 + a') l)) ρ) :
    ∃ j j', Pair u (f.comp ν.oo) ρ (fun l => hm j (op (ω.push ((𝔷.zetaAlphabet r S).ops a l)))) fun l => hm j' (op' (ω'.push ((𝔷.zetaAlphabet r S).ops a' l))) := by
  obtain ⟨j, j', z, m, d, q, B, ex, o⟩ := H (Sum.elim (fun l z => ∀ i : StageIndex₂, ∃ N ≥ i.1, z.at_ i = υ.ser ω ω' l.1 i N)
    fun h z => z = ⟨fun _ => h.2 + 1, 𝔱.𝔫.hecke _ S _ h.1.1.1, fun i => 𝔱.𝔫.hecke _ S _ h.1.1.1 (h.2 - i)⟩) (by
      rintro (l | h)
      · refine .inr ⟨_, bd l.1 l.2.le, fun z m => ?_⟩
        choose N le m using fun i : StageIndex₂ => ((eventually_ge_atTop i.1).and (m i)).exists
        exact ⟨⟨fun i => (υ.ser ω ω' l.1 i (N i)).1, fun s i => (υ.ser ω ω' l.1 i (N i)).2.1 s, fun s i => (υ.ser ω ω' l.1 i (N i)).2.2 s⟩, fun i => ⟨N i, le i, rfl⟩, m⟩
      · exact serves_hecke (𝔷.zetaAlphabet r S) h s 𝒵 𝒵')
  refine ⟨j, j', _, o, fun v => ?_, fun ℓ ℓ' => times_of_val dp h h' un near ℓ ℓ' fun l => ⟨_, _, d (.inl l), q (.inl l), B (.inl l), fun s => ?_, ?_⟩⟩
  · have e := B (.inr v)
    rw [Sum.elim_inr] at e
    have e := sum_fixed (op := op) (ex (.inr v)) e (fac_comb h) j
    simp only [push_inr, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← push_inr ω (𝔷.zetaAlphabet r S) v.1 i, ← push_inr ω' (𝔷.zetaAlphabet r S) v.1 (v.2 - i)] <;> rfl
  · exact (congrArg ℓ' (ex (.inl l) s)).trans (by simp only [map_sum, map_smul])
  · simp only [map_sum, TensorProduct.dualDistrib_apply]

end FactorLetters
end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
