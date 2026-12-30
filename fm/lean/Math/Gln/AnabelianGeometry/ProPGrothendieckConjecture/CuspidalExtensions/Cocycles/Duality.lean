import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Cocycles.CocycleKillsBoundaries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable (F : Type) [Group F] [TopologicalSpace F] [Pf F] (j : ℕ) (R : Type) [CommRing R]
def TupleTranslationRep : F →* Module.End R (LocallyConstant (Fin (j + 1) → F) R) where
  toFun x :=
    { toFun := fun φ => φ.comap ⟨fun t => x⁻¹ • t, continuous_const_smul _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ t; simp
  map_mul' x y := by ext φ t; exact congrArg φ (by rw [mul_inv_rev]; exact mul_smul _ _ _ : (x * y)⁻¹ • t = y⁻¹ • x⁻¹ • t)
variable {F j R}
theorem translationRep_apply (x : F) (φ : LocallyConstant (Fin (j + 1) → F) R) (t) : TupleTranslationRep F j R x φ t = φ (x⁻¹ • t) := rfl
theorem isLocallyConstant_translationRep (φ : LocallyConstant (Fin (j + 1) → F) R) : IsLocallyConstant fun x => TupleTranslationRep F j R x φ := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro ψ
  have h : IsLocallyConstant fun z : F × (Fin (j + 1) → F) => φ (z.1⁻¹ • z.2) - ψ z.2 :=
    (φ.isLocallyConstant.comp_continuous (by fun_prop)).sub (ψ.isLocallyConstant.comp_continuous continuous_snd)
  have h2 := isClosedMap_fst_of_compactSpace _ (h.isOpen_fiber 0).isClosed_compl
  convert h2.isOpen_compl using 1
  ext x
  simp [LocallyConstant.ext_iff, translationRep_apply, sub_eq_zero]
theorem isLocallyConstant_eval_diagonal {Y Z W : Type} [TopologicalSpace Y] (z : Y → Z) (hz : IsLocallyConstant z) (f : Y → Z → W) (hf : ∀ v, IsLocallyConstant fun y => f y v) :
    IsLocallyConstant fun y => f y (z y) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  filter_upwards [hz.eventually_eq y, (hf (z y)).eventually_eq y] with y' h1 h2
  rw [h1, h2]
theorem translationRep_cocycle_isCoboundary (z : F → LocallyConstant (Fin (j + 1) → F) R) (hz : IsLocallyConstant z) (h : ∀ x y, z (x * y) = z x + TupleTranslationRep F j R x (z y)) :
    ∃ ξ, ∀ x, TupleTranslationRep F j R x ξ - ξ = z x := by
  refine ⟨-⟨fun t => z (t 0) t, isLocallyConstant_eval_diagonal (fun t : Fin (j + 1) → F => z (t 0)) (hz.comp_continuous (continuous_apply 0)) (fun t v => v t)
    fun v => v.isLocallyConstant⟩, fun x => ?_⟩
  ext t
  have := congrArg (fun v => v t) (h x (x⁻¹ * t 0))
  simp only [mul_inv_cancel_left, LocallyConstant.add_apply, translationRep_apply] at this
  change -(z (x⁻¹ * t 0) (x⁻¹ • t)) - -(z (t 0) t) = z x t
  rw [this]; abel
variable {p : ℕ} [Fact p.Prime]
theorem Tv_one_smul_iff_translationRep {k : ℕ} (x : F) (φ ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) :
    IsScaledPullback 1 (x • ·) φ ψ ↔ ψ = TupleTranslationRep F j _ x⁻¹ φ := by
  simp [IsScaledPullback, LocallyConstant.ext_iff, translationRep_apply]
theorem infinite_surface_group_of_hyperbolic (hZ : CentralisersProcyclicMalnormal) (hU : HyperbolicSurfaceCuspLemma) {g n : ℕ} (S : ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n) : Infinite F := by
  rcases n with _ | n
  · have i : Fin g := ⟨0, by omega⟩
    have hp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
    obtain ⟨t, ⟨-, ht, -⟩, -⟩ := S.univ (Multiplicative (ZMod p)) hp (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [rel])
    have : S.a i ≠ 1 := fun e => by
      have := ht i
      rw [e, map_one] at this
      exact zero_ne_one (α := ZMod p) this
    obtain ⟨x, hx, -⟩ := hZ p g 0 F S _ hy this
    exact Infinite.of_injective x hx
  · exact Infinite.of_injective _ ((hU p g _ F S hy).2.2 0).1
end
theorem duality_DU_of_CZ_HB_CU_SJ_ZX : CentralisersProcyclicMalnormal → OneMeasureBoundsAll → HyperbolicSurfaceCuspLemma → InfiniteProfiniteGroupLemma → SurfaceGroupCoefficientLemma → SurfaceMeasureCocycleLemma := by
  intro hZ hH hU hS hX p _ g n F _ _ _ S j o hy ⟨om, ol, oc⟩ hc
  have := infinite_surface_group_of_hyperbolic hZ hU S hy
  have hd := (hU p g n F S hy).2.1
  let c : Fin n → F := fun i => S.c i (ofAdd 1)
  let ρ : ∀ k, F → LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) →+ _ := fun k x => (TupleTranslationRep F j (ZMod (p ^ k)) x).toAddMonoidHom
  have hρ : ∀ k x y v, ρ k (x * y) v = ρ k x (ρ k y v) := fun k x y v => by simp [ρ]
  have h1 : ∀ k v, ρ k 1 v = v := fun k v => by simp [ρ]
  have hi : ∀ k x v, ρ k x (ρ k x⁻¹ v) = v := fun k x v => by rw [← hρ, mul_inv_cancel, h1]
  let O : ∀ k, F → LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) →+ ZMod (p ^ k) := fun k x => AddMonoidHom.mk' (o x⁻¹ k) ((om _).1 k)
  have hO : ∀ k x y v, O k (x * y) v = O k y v + O k x (ρ k y v) := fun k x y v => by
    change o (x * y)⁻¹ k v = o y⁻¹ k v + o x⁻¹ k (ρ k y v)
    rw [mul_inv_rev]
    exact oc _ _ k _ _ ((Tv_one_smul_iff_translationRep _ _ _).2 (by rw [inv_inv]; rfl))
  have O1 : ∀ k v, O k 1 v = 0 := fun k v => by
    have := hO k 1 1 v
    rw [h1, mul_one] at this
    simpa using this
  obtain ⟨m, hm, hb⟩ := hH p (Fin (j + 1) → F) _ (fun _ _ => False) (fun s t => (DualGenerators S.a S.b c s)⁻¹ • t) (fun s => o (DualGenerators S.a S.b c s)⁻¹)
    (fun s => continuous_const_smul _) (fun s => om _) (by
      intro k ψ _ hψ
      have cyc : ∑ s, (ρ k (DualGenerators S.a S.b c s) (ψ s) - ψ s) = 0 := by
        ext t
        exact (map_sum (LocallyConstant.evalRingHom t) _ _).trans (hψ t)
      obtain ⟨z, zl, zc, za, zb, zw⟩ := hX p g n F S k _ (TupleTranslationRep F j (ZMod (p ^ k))) (fun i => ρ k (HandlePrefixWord S.a S.b i)⁻¹ (-ψ (.inl (.inl i))))
        (fun i => ρ k (HandlePrefixWord S.a S.b i * S.a i)⁻¹ (-ψ (.inl (.inr i))))
        (fun i => ρ k (CuspPrefixWord S.a S.b c i)⁻¹ (ρ k (DualGenerators S.a S.b c (.inr i)) (ψ (.inr i)) - ψ (.inr i))) (fun v => (isLocallyConstant_translationRep v).isOpen_fiber v) (by
          intro D _ π e a b d he ha hb hd
          have e1 : e 1 = 0 := by simpa using he 1 1
          rw [fox_cocycle_apply_surface_word (ρ k) (hρ k) π e he e1 a b d S.a S.b c (fun i => (ha i).1) (fun i => (hb i).1) (fun i => (hd i).1), ← cyc,
            Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [fun i => (ha i).2, fun i => (hb i).2, fun i => (hd i).2, hi, map_neg, neg_sub_neg])
      obtain ⟨ξ, hξ⟩ := translationRep_cocycle_isCoboundary z zl zc
      have hξ' : ∀ x, ρ k x ξ - ξ = z x := hξ
      refine surfaceMeasureCocycleLemma_key (ρ k) (hρ k) (h1 k) (O k) (hO k) S.a S.b c S.one ?_ ξ ψ (fun i => by rw [hξ', za, hi]) (fun i => by rw [hξ', zb, hi])
        (fun i => by rw [hξ', zw, hi])
      intro i v hv
      obtain ⟨a, -, ha⟩ := hc i
      change o (c i)⁻¹⁻¹ k v = 0
      rw [inv_inv, ha k v v ((Tv_one_smul_iff_translationRep _ _ _).2 hv.symm), sub_self])
  let H : Subgroup F :=
    { carrier := {x | ∀ k v, O k x v = m k (ρ k x v) - m k v}
      one_mem' := fun k v => by rw [O1, h1, sub_self]
      mul_mem' := fun {x y} hx hy k v => by rw [hO, hx, hy, hρ]; abel
      inv_mem' := fun {x} hx k v => by
        have := hO k x x⁻¹ v
        rw [mul_inv_cancel, O1, hx, hi] at this
        linear_combination -this }
  have Hc : IsClosed (H : Set F) := by
    change IsClosed {x | ∀ k v, O k x v = m k (ρ k x v) - m k v}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun v => ?_
    have h : IsLocallyConstant fun x => O k x v - (m k (ρ k x v) - m k v) :=
      ((ol k v).comp_continuous continuous_inv).sub ((isLocallyConstant_translationRep v).comp fun w => m k w - m k v)
    simpa only [sub_eq_zero] using h.isClosed_fiber 0
  obtain ⟨ga, gb, gc⟩ := generators_mem_of_modified_mem H S.a S.b c fun s k v => hb s k v _ (fun _ _ h => h.elim) fun t => rfl
  have Ht : ∀ x, x ∈ H := fun x => by
    refine closure_minimal (s := _) ?_ Hc (hd x)
    refine (Subgroup.closure_le H).2 ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [ga i, gb i, gc i]
  have un : ∀ k φ, ∃ r, ∀ m', IsPadicMeasure₂ m' ∧ (∀ x, Bd 1 (x • ·) (o x) m') → m' k φ = r := by
    intro k φ
    obtain ⟨ψ, hψ⟩ := hS p F _ (Sum.elim (Sum.elim S.a S.b) c) j k φ S.pro (by rw [Set.Sum.elim_range, Set.Sum.elim_range]; exact hd)
    refine ⟨∑ s, o (Sum.elim (Sum.elim S.a S.b) c s) k (ψ s), fun m' h => ?_⟩
    have e : φ = ∑ s, (ρ k (Sum.elim (Sum.elim S.a S.b) c s)⁻¹ (ψ s) - ψ s) := by
      ext t
      refine (hψ t).trans (Eq.trans ?_ (map_sum (LocallyConstant.evalRingHom t) _ _).symm)
      refine Finset.sum_congr rfl fun s _ => ?_
      change _ = ψ s ((Sum.elim (Sum.elim S.a S.b) c s)⁻¹⁻¹ • t) - ψ s t
      rw [inv_inv]
    have := map_sum (AddMonoidHom.mk' (m' k) (h.1.1 k)) (fun s => ρ k (Sum.elim (Sum.elim S.a S.b) c s)⁻¹ (ψ s) - ψ s) Finset.univ
    rw [← e] at this
    refine this.trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [map_sub]
    exact (h.2 _ k _ _ ((Tv_one_smul_iff_translationRep _ _ _).2 rfl)).symm
  have ex : IsPadicMeasure₂ m ∧ ∀ x, Bd 1 (x • ·) (o x) m := ⟨hm, fun x k φ ψ h => by
    have := Ht x⁻¹ k φ
    rw [(Tv_one_smul_iff_translationRep _ _ _).1 h]
    refine Eq.trans ?_ this
    change _ = o x⁻¹⁻¹ k φ
    rw [inv_inv]⟩
  refine ⟨m, ex, fun m' h => ?_⟩
  funext k φ
  obtain ⟨r, hr⟩ := un k φ
  rw [hr m' h, hr m ex]
end ProPGrothendieck.CuspidalExtension
