import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialTensorDual₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section val
variable {F : Type} [Field F] [NumberField F]
abbrev Val (F : Type) [Field F] [NumberField F] : Type :=
  (∀ v : RamanujanSelberg.Pl F, (lf v).W → ℂ) × ({w : InfinitePlace F // w.IsReal} → RealParameter₄) × ({w : InfinitePlace F // w.IsComplex} → ComplexParameter₅)
def val (φ : Fam F) : Val F := (fun v => (φ.fin v).tr, fun w => φ.re w.1 w.2, fun w => φ.co w.1 w.2)

theorem bind_sum {α β ι : Type} [Fintype ι] (f : α → Multiset β) (a : ι → Multiset α) :
    (∑ i, a i).bind f = ∑ i, (a i).bind f :=
  map_sum (⟨⟨fun s => s.bind f, Multiset.zero_bind f⟩, fun s t => Multiset.add_bind s t f⟩ : Multiset α →+ Multiset β) a _

theorem map_sum' {α β ι : Type} [Fintype ι] (f : α → β) (a : ι → Multiset α) :
    (∑ i, a i).map f = ∑ i, (a i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) a _

theorem sumEq_iff {ι κ : Type} [Fintype ι] [Fintype κ] (φ : ι → Fam F) (ψ : κ → Fam F) :
    SumEq φ ψ ↔ ∑ i, val (φ i) = ∑ j, val (ψ j) := by
  simp only [SumEq, val, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, funext_iff, Finset.sum_apply, Subtype.forall]

def valueMul (a b : Val F) : Val F :=
  (fun v => a.1 v * b.1 v, fun w => tensorReal (a.2.1 w) (b.2.1 w), fun w => tensorComplex (a.2.2 w) (b.2.2 w))

theorem valueMul_add (a b c : Val F) : valueMul a (b + c) = valueMul a b + valueMul a c := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext v
  · exact mul_add _ _ _
  · exact (Multiset.bind_congr fun x _ => Multiset.add_bind _ _ _).trans (Multiset.bind_add _ _ _)
  · simp only [valueMul, Prod.snd_add, Pi.add_apply, tensorComplex, Multiset.map_add, Multiset.bind_add]

theorem add_valueMul (a b c : Val F) : valueMul (a + b) c = valueMul a c + valueMul b c := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext v
  · exact add_mul _ _ _
  · exact Multiset.add_bind _ _ _
  · simp only [valueMul, Prod.snd_add, Pi.add_apply, tensorComplex, Multiset.add_bind]

theorem valueMul_zero (a : Val F) : valueMul a 0 = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext v
  · exact mul_zero _
  · exact (Multiset.bind_congr fun x _ => Multiset.zero_bind _).trans (Multiset.bind_zero _)
  · simp [valueMul, tensorComplex]

theorem zero_valueMul (a : Val F) : valueMul 0 a = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext v
  · exact zero_mul _
  · rfl
  · simp [valueMul, tensorComplex]

theorem valueMul_sum {ι : Type} [Fintype ι] (a : Val F) (b : ι → Val F) : valueMul a (∑ i, b i) = ∑ i, valueMul a (b i) :=
  map_sum (⟨⟨valueMul a, valueMul_zero a⟩, valueMul_add a⟩ : Val F →+ Val F) b Finset.univ

def valueDual : Val F →+ Val F where
  toFun a := (fun v w => a.1 v w⁻¹, fun w => dualReal (a.2.1 w), fun w => dualComplex (a.2.2 w))
  map_zero' := rfl
  map_add' a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext v
    · rfl
    · exact Multiset.map_add _ _ _
    · exact Multiset.map_add _ _ _

theorem val_tensor_eq_valueMul (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {φ ψ η : Fam F} (h : IsTensorFamily₃ φ ψ η) : val η = valueMul (val φ) (val ψ) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext v; exact hR.2.2.2.1 _ _ _ _ _ _ _ (h.1 v)
  · funext w; exact h.2.1 w.1 w.2
  · funext w; exact h.2.2 w.1 w.2

theorem val_dual (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {φ η : Fam F} (h : Dual φ η) : val η = valueDual (val φ) := by
  obtain ⟨n, fin, re, co, d1, d2, hu⟩ := φ
  obtain ⟨h₀, h1, h2, h3⟩ := h
  dsimp only at h₀
  subst h₀
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext v w; exact hR.2.2.2.2.1 _ _ _ _ (h1 v) w
  · funext w; exact h2 w.1 w.2
  · funext w; exact h3 w.1 w.2

theorem dual_N {x : LocalCorrespondence.LF} {n : ℕ} {V U : WD x n} (h : V.IsDual U) (hV : V.N = 0) : U.N = 0 := by
  obtain ⟨B, hB, -⟩ := h
  rw [hV, Matrix.transpose_zero, Matrix.zero_mul, eq_comm, neg_eq_zero] at hB
  have := congrArg (fun M => (B⁻¹ : GL (Fin n) ℂ).val * M) hB
  simpa [← Matrix.mul_assoc] using this

theorem monodromy_eq_zero_of_isTensor {x : LocalCorrespondence.LF} {n m l : ℕ} {V : WD x n} {W : WD x m} {U : WD x l} (h : V.IsTensorProductWD W U) (hV : V.N = 0)
    (hW : W.N = 0) : U.N = 0 := by
  obtain ⟨-, t, hs, ht⟩ := h
  have hk : ({c | ∃ a b, c = t a b} : Set (Fin l → ℂ)) ⊆ LinearMap.ker U.N.mulVecLin := by
    rintro c ⟨a, b, rfl⟩
    simp [(ht a b).1, hV, hW]
  have h1 : LinearMap.ker U.N.mulVecLin = ⊤ := top_le_iff.1 (hs ▸ Submodule.span_le.2 hk)
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact LinearMap.ker_eq_top.1 h1

end val

def triv (x : LocalCorrespondence.LF) (m : ℕ) : WD x m where
  ρ := 1
  N := 0
  smooth := by simp
  nil := ⟨1, by simp⟩
  rel := by simp
  ss w := by
    rw [MonoidHom.one_apply, Matrix.mulVecLin_one]
    exact Module.End.isSemisimple_id

theorem triv_unr (x : LocalCorrespondence.LF) (m : ℕ) : (triv x m).Unr := ⟨rfl, by simp [WD.inv, triv]⟩

section ind
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem res_local (hE : ∀ φ : Fam F, ∃ φ' : Fam K, Res φ φ') (v : RamanujanSelberg.Pl F) {m : ℕ} (U : WD (lf v) m) (w : RamanujanSelberg.Pl K) (hw : w.under (𝓞 F) = v)
    (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) : ∃ Y : WD (lf w) m, WD.IsRes e U Y := by
  subst hw
  let φ : Fam F :=
    { n := m
      fin := Function.update (fun u => triv (lf u) m) (w.under (𝓞 F)) U
      re := fun _ _ => Multiset.replicate m ((Sum.inl (false, (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))
      co := fun _ _ => Multiset.replicate m ((0 : ℤ), (0 : ℂ))
      dimR := by intros; simp [SymmetricPowerDeduction.RI.dim]
      dimC := by intros; simp
      unr := by
        refine (Set.finite_singleton (w.under (𝓞 F))).subset fun u hu => ?_
        by_contra hne
        apply hu
        simp only [Set.mem_setOf_eq]
        rw [Function.update_of_ne (Set.mem_singleton_iff.not.1 hne)]
        exact triv_unr _ _ }
  obtain ⟨φ', h⟩ := hE φ
  obtain ⟨n', fin', re', co', d1, d2, hu⟩ := φ'
  obtain ⟨h₀, h1, -⟩ := h
  dsimp only [φ] at h₀
  subst h₀
  have := h1 w e he
  exact ⟨fin' w, by simpa [φ] using this⟩

end ind

section hom
open ArtinGalois.EL
theorem tr_eq_of_hom (hA : WDa) {x : LocalCorrespondence.LF} {k l : ℕ} {d : Fin k → ℕ} {d' : Fin l → ℕ} (V : ∀ i, WD x (d i))
    (V' : ∀ j, WD x (d' j)) (h : ∀ (m : ℕ) (U : WD x m), U.Irr → ∑ i, hom (V i) U = ∑ j, hom (V' j) U) :
    ∑ i, (V i).tr = ∑ j, (V' j).tr := by
  choose a b c hc hV using fun i => (hA x).2.1 _ (V i)
  choose a' b' c' hc' hV' using fun j => (hA x).2.1 _ (V' j)
  set M : Multiset (x.W → ℂ) := ∑ i, Finset.univ.val.map fun p => (c i p).tr with hM
  set M' : Multiset (x.W → ℂ) := ∑ j, Finset.univ.val.map fun p => (c' j p).tr with hM'
  have key : ∀ (m : ℕ) (U : WD x m), U.Irr → ∀ (e : ℕ) (W : WD x e) (q : ℕ) (g : Fin q → ℕ) (G : ∀ p, WD x (g p)),
      (∀ p, (G p).Irr ∧ (G p).N = 0) → W.tr = ∑ p, (G p).tr →
      hom W U = (Finset.univ.val.map fun p => (G p).tr).count U.tr := by
    intro m U hU e W q g G hG hW
    have h4 := (hA x).2.2.2.1 1 q m (fun _ => e) g (fun _ => W) G U (by simpa using hW)
    rw [Fin.sum_univ_one] at h4
    rw [h4, Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [((hA x).2.2.1 _ _ (G p) U).2 (hG p).1 hU]
    simp only [eq_comm]
  have cnt : ∀ (m : ℕ) (U : WD x m), U.Irr → M.count U.tr = M'.count U.tr := by
    intro m U hU
    rw [hM, hM', Multiset.count_sum', Multiset.count_sum']
    have := h m U hU
    simpa only [key m U hU _ _ _ _ _ (hc _) (hV _), key m U hU _ _ _ _ _ (hc' _) (hV' _)] using this
  have hMM : M = M' := by
    refine Multiset.ext.2 fun f => ?_
    by_cases hf : f ∈ M
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hf
      obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hi
      exact cnt _ _ (hc i p).1
    by_cases hf' : f ∈ M'
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hf'
      obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hi
      exact cnt _ _ (hc' i p).1
    rw [Multiset.count_eq_zero.2 hf, Multiset.count_eq_zero.2 hf']
  have sM : ∀ {q : ℕ} (A : Fin q → Multiset (x.W → ℂ)), (∑ i, A i).sum = ∑ i, (A i).sum := fun A =>
    map_sum (Multiset.sumAddMonoidHom : Multiset (x.W → ℂ) →+ (x.W → ℂ)) A Finset.univ
  calc ∑ i, (V i).tr = M.sum := by rw [hM, sM]; exact Finset.sum_congr rfl fun i _ => hV i
    _ = M'.sum := by rw [hMM]
    _ = ∑ j, (V' j).tr := by rw [hM', sM]; exact Finset.sum_congr rfl fun i _ => (hV' i).symm

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_sumEq (hA : WDa) (hC : WDc) (hS : LocalCorrespondence.LocalDataNonempty) (hE : ∀ φ : Fam F, ∃ φ' : Fam K, Res φ φ') {k l : ℕ}
    (φ : Fin k → Fam K) (ψ : Fin l → Fam K) (Φ : Fin k → Fam F) (Ψ : Fin l → Fam F)
    (hφ : ∀ i, Ind (φ i) (Φ i)) (hψ : ∀ j, Ind (ψ j) (Ψ j)) (h : SumEq φ ψ) : SumEq Φ Ψ := by
  refine ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · haveI : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v).fintype
    let p := (Fintype.equivFin {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}).symm
    have ext : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over := by
      rintro w rfl
      exact hS.2.2 F K w
    choose e he using fun i => ext (p i).1 (p i).2
    refine tr_eq_of_hom hA (fun i => (Φ i).fin v) (fun j => (Ψ j).fin v) fun m U _ => ?_
    choose Y hY using fun i => res_local hE v U (p i).1 (p i).2 (e i) (he i)
    have r1 := fun i => (hC _ _ _ _ e _ _ _ ((hφ i).1 v _ p e he)).1 m U Y hY
    have r2 := fun i => (hC _ _ _ _ e _ _ _ ((hψ i).1 v _ p e he)).1 m U Y hY
    simp only [r1, r2]
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin l)]
    exact Finset.sum_congr rfl fun q _ => (hA _).2.2.2.1 _ _ _ _ _ _ _ (Y q) (h.1 (p q).1)
  · simp only [(hφ _).2.1 v hv, (hψ _).2.1 v hv]
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin l)]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w.1.IsReal
    · simp only [dif_pos hw]; exact h.2.1 w.1 hw
    · simp only [dif_neg hw]
      have := congrArg (Multiset.bind · fun a => (SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re))
        (h.2.2 w.1 (InfinitePlace.not_isReal_iff_isComplex.1 hw))
      simpa only [AutomorphicRepresentationsGL.weilInductionComplexReal, bind_sum] using this
  · simp only [(hφ _).2.2 v hv, (hψ _).2.2 v hv]
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin l)]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w.1.IsComplex
    · simp only [dif_pos hw, orient]
      split_ifs
      · exact h.2.2 w.1 hw
      · have := congrArg (Multiset.map fun a : ℤ × ℂ => (-a.1, a.2)) (h.2.2 w.1 hw)
        simpa only [map_sum'] using this
    · simp only [dif_neg hw, Finset.sum_const_zero]

end hom
end ArtinGaloisProofs.MonomialTensorDual₂
