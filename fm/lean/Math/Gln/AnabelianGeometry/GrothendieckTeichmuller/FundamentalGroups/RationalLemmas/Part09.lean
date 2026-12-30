import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part12

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem k1_of_lib_k0 (L : BaseFacts) (k0 : K0) : K1 := by
  intro e K _ x u
  refine ⟨k1_emb x u, k1_ev x u, ?_⟩
  let J := {i : Fin 3 ⊕ K // i ≠ .inr u}
  have : Nontrivial J := ⟨⟨.inl 0, by simp⟩, ⟨.inl 1, by simp⟩, by simp [J]⟩
  let j : J ↪ Fin 3 ⊕ K := .subtype _
  let a : PlaneConfiguration J := forgetConfiguration j (cw e x)
  have ha : ∀ (y : MovingPointFibre x u) (i : J), (cw e y.1).1 i.1 = a.1 i := by
    rintro y ⟨i | i, n⟩
    · show _ = (cw e x).1 _
      rw [cw_coe_apply, cw_coe_apply, y.2.1]; rfl
    · show _ = (cw e x).1 (.inr i)
      rw [cw_coe_apply, cw_coe_apply, y.2.1]
      exact congrArg _ (y.2.2 i fun h => n (congrArg _ h))
  have hu : ∀ y : MovingPointFibre x u, (cw e y.1).1 (.inr u) = e.W x.1.1 (y.1.1.2 u) := fun y => by
    rw [cw_coe_apply, y.2.1]; rfl
  let l : C(MovingPointFibre x u, PuncturedLine a) := ⟨fun y => ⟨e.W x.1.1 (y.1.1.2 u), fun ⟨i, h⟩ =>
      i.2 ((cw e y.1).2 (by rw [ha, hu, h]))⟩,
    (e.pillowcaseCoordinate₂.cont.comp_continuous (f := fun y : MovingPointFibre x u => (x.1.1, y.1.1.2 u)) (by fun_prop)
      fun y => not_pole (y.1.2.1 u)).subtype_mk _⟩
  let r : Fin 3 ⊕ K ≃ Option J := (Equiv.optionSubtypeNe _).symm
  let n : C(PuncturedLine a, MM K) := (fg r.toEmbedding).comp (inc a)
  have nl : ∀ y, n (l y) = e.Wm K y.1 := fun y => by
    rw [wm_eq_mk_cw]
    refine congrArg PadicSections.GrothendieckTeichmullerTheory.mk (Subtype.ext (funext fun i => ?_))
    obtain ⟨o, rfl⟩ := r.symm.surjective i
    show (r (r.symm o)).elim _ _ = _
    rw [r.apply_symm_apply]
    cases o
    exacts [(hu y).symm, (ha y _).symm]
  have jr : (fg j).comp (fg r.toEmbedding) = fg .some := by
    rw [← fg_trans]; congr 1; ext1 i
    exact r.apply_symm_apply (some i)
  have rr : ∀ z, fg r.symm.toEmbedding (fg r.toEmbedding z) = z := by
    rintro ⟨b⟩
    exact congrArg PadicSections.GrothendieckTeichmullerTheory.mk (Subtype.ext (funext fun i => by simp [forgetConfiguration]))
  have ni : Function.Injective n := (Function.LeftInverse.injective rr).comp (inc_inj a)
  have cov := (e.cov.cov K).1
  have stay : ∀ (A : Type) [TopologicalSpace A] [PreconnectedSpace A] (F : C(A, X K))
      (f : A → PuncturedLine a) (a0 : A) (y : MovingPointFibre x u), F a0 = y.1 → (∀ s, e.Wm K (F s) = n (f s)) →
      ∃ F' : C(A, MovingPointFibre x u), ∀ s, (F' s).1 = F s ∧ l (F' s) = f s := by
    intro A _ _ F f a0 y h0 h
    let k : {i // i ≠ u} ↪ K := .subtype _
    have c0 : ∀ z w, fg (sb k) (n z) = fg (sb k) (n w) := fun z w => by
      refine congrArg PadicSections.GrothendieckTeichmullerTheory.mk (Subtype.ext (funext fun i => ?_))
      have : r (sb k i) = some ⟨sb k i, by
          rcases i with i | i
          · simp [sb]
          · simpa [sb, k] using i.2⟩ := Equiv.optionSubtypeNe_symm_of_ne _
      show (r (sb k i)).elim _ _ = (r (sb k i)).elim _ _
      rw [this]; rfl
    have c := (e.cov.cov _).1.const_of_comp ((sx k).comp F).continuous fun s t => by
      have := fun z => DFunLike.congr_fun ((k0 e K).2.2.2.1 _ k) z
      simp only [ContinuousMap.comp_apply] at this ⊢
      rw [← this, ← this, h, h]; exact c0 _ _
    have m : ∀ s, (F s).1.1 = x.1.1 ∧ ∀ i ≠ u, (F s).1.2 i = x.1.2 i := fun s => by
      have := congrArg Subtype.val (c s a0)
      simp only [ContinuousMap.comp_apply, h0] at this
      exact ⟨(congrArg Prod.fst this).trans y.2.1, fun i hi =>
        (congrFun (congrArg Prod.snd this) ⟨i, hi⟩).trans (y.2.2 i hi)⟩
    exact ⟨⟨fun s => ⟨F s, m s⟩, F.continuous.subtype_mk _⟩, fun s => ⟨rfl, ni ((nl _).trans (h s))⟩⟩
  refine ⟨a, l, n, fun i => cw_coe_apply e x _, fun _ => rfl, ContinuousMap.ext nl, fun y => ?_,
    fun y b γ => ?_, fun y y' g hg h => ?_⟩
  · have B := L.b.ex J a (l y) (l y)
    have : ⇑(profinitePathMap n) = profinitePathMap (fg r.toEmbedding) ∘ profinitePathMap (inc a) := funext (profinitePathMap_comp _ _)
    rw [this]
    refine Set.BijOn.comp ?_ B
    refine ⟨fun g hg => ⟨?_, ?_⟩, (Function.LeftInverse.injective (fg_bij r)).injOn,
      fun g hg => ⟨profinitePathMap (fg r.symm.toEmbedding) g, ⟨?_, ?_⟩, fg_bij r.symm g⟩⟩
    · rw [← nl]; exact mem_Pi.2 (P.map (fg r.toEmbedding) hg.1)
    · rw [← profinitePathMap_comp]; exact jr ▸ hg.2
    · have := P.map (fg r.symm.toEmbedding) (mem_Pi.1 hg.1)
      rwa [← nl, show n (l y) = fg r.toEmbedding (inc a (l y)) from rfl, rr] at this
    · rw [← jr, profinitePathMap_comp]
      exact (congrArg _ (fg_bij r.symm g)).trans hg.2
  · obtain ⟨Γ, h, h0⟩ := cov.exists_path_lifts (n.comp γ.toContinuousMap) y.1 (by simp [nl])
    obtain ⟨F, hF⟩ := stay _ Γ γ 0 y h0 (congrFun h)
    exact ⟨F 1, ⟨F, Subtype.ext ((hF 0).1.trans h0), rfl⟩, fun s => (hF s).2⟩
  · obtain ⟨p, rfl⟩ := hg
    have h1 : discretePathClass (p.map l.continuous) = 1 := (PathGroupoidUniversalGroup.lift_apply_ucls _ _ _ p).symm.trans h
    have u1 : ∀ (Z : Type) [TopologicalSpace Z] (z : Z), discretePathClass (Path.refl z) = 1 := fun Z _ z => by
      have := ucls_path_trans (Path.refl z) (Path.refl z)
      rw [Path.refl_trans_refl] at this
      exact left_eq_mul.1 this
    have e1 : l y = l y' := by
      rcases L.ta.hSep _ _ _ (l y) (l y) _ (cls_mem (p.map l.continuous))
        (by rw [cls, h1, map_one]; exact P.one _) with h | h
      exacts [h.2.symm, h.1]
    have key : ∀ (b : PuncturedLine a) (q : Path (l y) b), l y = b → discretePathClass q = 1 →
        q.toContinuousMap.HomotopicRel (.const _ (l y)) {0, 1} := by
      rintro b q rfl hq
      exact (L.ta.hUBas _).2.1 _ _ q (Path.refl _) (hq.trans (u1 _ _).symm)
    obtain ⟨H⟩ := key _ _ e1 h1
    let H' := cov.liftHomotopyRel (H.compContinuousMap n) (f₀' := (fb x u).comp p.toContinuousMap)
      (f₁' := .const _ y.1) ⟨0, by simp, by simp [fb]⟩ (funext fun s => (nl _).symm)
      (funext fun s => (nl _).symm)
    obtain ⟨F, hF⟩ := stay _ H'.toContinuousMap H (1, 0) y (H'.apply_one 0)
      (congrFun (cov.liftHomotopy_lifts _ _ fun s =>
        ((H.compContinuousMap n).apply_zero s).trans (nl _)))
    have yy : y = y' := Subtype.ext (by simpa [fb] using (H'.fst_eq_snd (x := 1) (by simp)).symm)
    subst yy
    refine ⟨rfl, (ucls_eq_of_homotopic ⟨⟨⟨F, fun s => Subtype.ext ((hF _).1.trans (H'.apply_zero s)),
      fun s => Subtype.ext ((hF _).1.trans (H'.apply_one s))⟩, fun t s hs =>
      Subtype.ext ((hF _).1.trans (H'.eq_fst t hs))⟩⟩).trans (u1 _ y)⟩

end PadicSections.GrothendieckTeichmullerTheory.R
