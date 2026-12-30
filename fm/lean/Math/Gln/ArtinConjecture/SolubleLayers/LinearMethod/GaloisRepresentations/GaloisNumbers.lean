import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Determinant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.TatePairingBases
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenSkewSymmetry
noncomputable section
namespace ArtinSoluble.L.Rep.Point
open Matrix Lines Tate Module
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [Fintype κ] [DecidableEq κ] {S T Z : Set (Place p)} {Q : ι → Marked p} {q : Marked p}
  {W : MatRep K.toSubgroup ν k} {e : Fin (2 * half K ν) → Chain K k ν} {ℓ : ι → ν → k}

omit [CA.IsCNL A] in
theorem exists_dual_line (hq : q.IsDeep K) {l : ν → k} (hl : IsLineMat 1 (W (inK K q.φ)) l 0 0) :
    ∃ l', IsLineMat 1 (W.tate A (inK K q.φ)) l' 0 0 :=
  hl.exists_fixed.imp fun _ h => by rw [Bundle.tate_φ hq]; exact hl.dual (by simp [← map_mul]) h.1 h.2

theorem finrank_localInv (hW : W.IsRep A S) (hq : q.IsDeep K) (hqS : q.w ∉ S) {l : ν → k} (hl : IsLineMat 1 (W (inK K q.φ)) l 0 0) :
    finrank k (localInv W.lin q.w) = 1 := by
  obtain ⟨e, he⟩ := hl.exists_fixed
  rw [show localInv W.lin q.w = k ∙ e from le_antisymm (fun _ hx => Submodule.mem_span_singleton.2
    ⟨_, (Bundle.eq_smul_of_fixed hl he (hx _ (Bundle.φ_smul hq))).symm⟩) ((Submodule.span_singleton_le_iff_mem _ _).2
    (Bundle.mem_localInv_of hW hq (by simp [hW.unr _ (τ_mem_inertiaOff hq hqS)]) he.2))]
  exact finrank_span_singleton fun h => by simp [h] at he

omit [CA.IsCNL A] in
theorem fixed_τ (hW : W.IsRep A S) (hq : q.IsDeep K) (hqS : q.w ∉ S) {h} (hh : h ∈ W.cocycles A T) :
    W (inK K q.φ) *ᵥ h (inK K q.τ) = h (inK K q.τ) := by
  have := Bundle.rel hq hh
  rw [hW.unr _ (τ_mem_inertiaOff hq hqS), one_mulVec] at this
  linear_combination -this

theorem trivial_line (hW : W.IsRep A S) (hq : q.IsDeep K) (hqS : q.w ∉ S) {l : ν → k} (hl : IsLineMat 1 (W (inK K q.φ)) l 0 0) {h}
    (hh : h ∈ W.cocycles A T) (hs : l ⬝ᵥ h (inK K q.τ) = 0) (hf : l ⬝ᵥ h (inK K q.φ) = 0) : loc q.w h ∈ W.localOneCoboundaries q.w := by
  obtain ⟨e, he⟩ := hl.exists_fixed
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 (hl.isUnit he.1) (h (inK K q.φ))
  have hx : h (inK K q.φ) = W (inK K q.φ) *ᵥ x - x + (l ⬝ᵥ x) • e := by simpa [add_mulVec, sub_mulVec, vecMulVec_mulVec] using hx.symm
  have h0 : l ⬝ᵥ x = 0 := by simpa [hx, dotProduct_mulVec, hl.vecMul_φ, he.1] using hf
  exact ⟨x, funext fun g => (Bundle.eq_on_D hq hh (hW.cobd x)
    (by rw [Bundle.eq_smul_of_fixed hl he (fixed_τ hW hq hqS hh), hs]; simp [hW.unr _ (τ_mem_inertiaOff hq hqS)])
    (by rw [hx, h0, zero_smul, add_zero]; rfl) (toK g) g.2.1).symm⟩

theorem pair_line' (hW : W.IsRep A S) (hS : pPlaces p ⊆ S) (hq : q.IsDeep K) (hI : q.w.I ≤ K) (hqS : q.w ∉ S) {l l' : ν → k}
    (hl : IsLineMat 1 (W (inK K q.φ)) l 0 0) (hl' : W (inK K q.φ) *ᵥ l' = l') (ψ : ℤ_[p] →+* A) {h b}
    (hh : h ∈ W.cocycles A T) (hb : b ∈ (W.tate A).cocycles A T) :
    algebraMap A k (ψ (q.w.tame q.τ)) * l ⬝ᵥ l' * pair A (loc q.w h) (loc q.w b) = D.Cond.atLine q l l' h b := by
  obtain ⟨e, he⟩ := hl.exists_fixed
  have : ψ (q.w.tame (inK K q.τ)) • pair A (loc q.w h) (loc q.w b) = md A (h (inK K q.τ)) (W.tate A (inK K q.τ) *ᵥ b (inK K q.φ)) -
      md A (h (inK K q.φ)) (W.tate A (inK K q.φ) *ᵥ b (inK K q.τ)) :=
    (hW.isTate q.w).pair_deep (loc_mem hh _) (loc_mem hb _) (τ := ⟨_, τ_mem_D hq, Subtype.prop _⟩)
      (φ := ⟨_, φ_mem_D hq, Subtype.prop _⟩) (by simpa only [coe_τ hq, coe_φ hq] using hq) hI ψ
  have d : IsLineMat 1 (W.tate A (inK K q.φ)) e 0 0 := by rw [Bundle.tate_φ hq]; exact hl.dual (by simp [← map_mul]) he.1 he.2
  have f := fixed_τ (hW.tate hS) hq hqS hb
  rw [coe_τ hq, Algebra.smul_def, md_eq_dotProduct, md_eq_dotProduct, f, Bundle.eq_smul_of_fixed hl he (fixed_τ hW hq hqS hh),
    Bundle.eq_smul_of_fixed d ⟨(dotProduct_comm _ _).trans he.1, Bundle.tate_mulVec hq (by simpa using hl.vecMul_φ)⟩ f,
    (hW.tate hS).unr _ (τ_mem_inertiaOff hq hqS)] at this
  rw [mul_right_comm, this]
  conv_rhs => rw [Bundle.eq_smul_of_fixed hl he hl']
  simp [D.Cond.atLine, dotProduct_comm _ l]; ring

theorem pair_line (hW : W.IsRep A S) (hS : pPlaces p ⊆ S) (hq : q.IsDeep K) (hI : q.w.I ≤ K) (hqS : q.w ∉ S) {l l' : ν → k}
    (hl : IsLineMat 1 (W (inK K q.φ)) l 0 0) (hl' : IsLineMat 1 (W.tate A (inK K q.φ)) l' 0 0) :
    ∃ t : k, t ≠ 0 ∧ ∀ T, ∀ h ∈ W.cocycles A T, ∀ b ∈ (W.tate A).cocycles A T,
      pair A (loc q.w h) (loc q.w b) = t * D.Cond.atLine q l l' h b := by
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hW.p_mem
  have f : W (inK K q.φ) *ᵥ l' = l' := by simpa using Bundle.tate_mulVec (A := A) (ρ := W.tate A) (l := l') hq (by simpa using hl'.vecMul_φ)
  have n := mul_ne_zero (((isUnit_tame hq hI).map ψ).map (algebraMap A k)).ne_zero fun h0 : l ⬝ᵥ l' = 0 => by
    obtain ⟨e, he⟩ := hl.exists_fixed
    obtain ⟨e', h, -⟩ := hl'.exists_fixed
    rw [Bundle.eq_smul_of_fixed hl he f, h0] at h; simp at h
  exact ⟨_, inv_ne_zero n, fun T h hh b hb => (eq_inv_mul_iff_mul_eq₀ n).2 (pair_line' hW hS hq hI hqS hl f ψ hh hb)⟩

theorem loc_trivial (hW : W.IsRep A S) {v} (hv : v ∉ pPlaces p) (inv : localInv W.lin v = ⊥ ∧ localInv (W.tate A).lin v = ⊥) :
    W.localOneCoboundaries v = W.localOneCocycles A v :=
  have : FiniteDimensional k (W.localOneCocycles A v) := (hW.isTate v).finrank_contCocycles.1
  Submodule.eq_of_le_of_finrank_eq (finrank_loc hW inv).1 (by simp [(finrank_loc hW inv).2, Dual.pDeg, hv])

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem reps_new (hQ : IsNew K S Q) (hS : IsStable K S) {v : κ → Place p} (hv : IsReps K S v) :
    IsReps K (S ∪ primes K Q) (Sum.elim v fun i => (Q i).w) :=
  Selmer.reps_sum hS Set.subset_union_left hv (by rw [Set.union_diff_cancel_left fun _ h => hQ.disjoint hS h.2 h.1]; exact hQ.isReps)

namespace TotReg
variable (r : TotReg A W S)
include r

theorem trivial : W.cocycles A T ≤ trivialOn W.lin (S \ pPlaces p) := fun _ hh v hv =>
  Exists.imp (fun _ hx g hg => (congrFun hx ⟨g, hg, g.2⟩).symm) ((loc_trivial r.rep hv.2 (r.inv v hv.1)).ge (loc_mem hh v))

theorem isDet (M : GModel A W (S ∪ T) (S \ pPlaces p) κ) : IsDet W (W.cocycles A (S ∪ T)) M.det := by
  rw [← inf_of_le_left r.trivial]
  exact Point.isDet (r.rep.mono Set.subset_union_left) (r.level.toIsPrimeSet.diff (isLevel_pPlaces _).stable) (fun w h => (r.inv w h.1).1) M

omit [CA.IsCNL A] in
theorem finrank_cobd : finrank k (LinearMap.range (cobd W.lin)) = Fintype.card ν :=
  let ⟨w, hw⟩ := Selmer.pPlaces_nonempty (p := p)
  D.Cond.finrank_cobd' (eq_bot_mono (a := localInv W.lin w) (fun _ h g _ => h g) (r.inv w (r.level.pPlaces_subset hw)).1)

theorem finrank_cocycles (hQ : IsNew K S Q) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) :
    finrank k (W.cocycles A (S ∪ primes K Q)) =
      finrank k ((W.tate A).selmerCocyclesTrivialOn A (S ∪ primes K Q) (S ∪ primes K Q)) + Fintype.card ι + half K ν := by
  obtain ⟨n, v, hv⟩ := r.level.toIsPrimeSet.exists_reps
  have : ∀ i, finrank k (localInv (W.tate A).lin (Sum.elim v (fun i => (Q i).w) i)) = Sum.elim (fun _ => 0) (fun _ => 1) i
    | .inl i => Submodule.finrank_eq_zero.2 (r.inv _ (hv.mem i)).2
    | .inr i => (exists_dual_line (hQ.deep i) (hℓ i)).elim fun _ =>
      finrank_localInv (r.rep.tate r.level.pPlaces_subset) (hQ.deep i) (hQ.not_mem i)
  rw [Selmer.finrank_cocycles r.complex (Bundle.level r.level Q) (r.rep.mono Set.subset_union_left) (reps_new hQ r.level.stable hv),
    Finset.sum_congr rfl fun i _ => this i]
  simp [half, mul_comm]

theorem dual_trivial [DecidableEq ι] (hQ : IsNew K S Q) (hℓ : ∀ i, IsLineMat 1 (W.tate A (inK K (Q i).φ)) (ℓ i) 0 0)
    (M : LModel A W S Q) {c} (hc : ∀ i, c i ∈ closed W) (h0 : M.det c ≠ 0) {b}
    (hb : b ∈ (W.tate A).selmerCocyclesTrivialOn A (S ∪ primes K Q) (pPlaces p)) (hs : sf K.toSubgroup Q ℓ b = 0) :
    b ∈ LinearMap.range (cobd (W.tate A).lin) := by
  have := Selmer.finite_cocycles r.complex (Bundle.level r.level Q) (r.rep.mono Set.subset_union_left)
  have hW := r.tate.rep.mono (Set.subset_union_left (t := primes K Q))
  have := Selmer.finite_cocycles r.complex (Bundle.level r.level Q) hW
  choose l hl using fun i => exists_dual_line (A := A) (hQ.deep i) (hℓ i)
  rw [MatRep.tate_tate] at hl
  have h1 := (Nat.add_le_add_right (Submodule.finrank_le _) _).trans' <| D.Cond.finrank_le_of_ker
    (LinearMap.pi fun i => ev (c i) ∘ₗ (W.cocycles A (S ∪ primes K Q)).subtype) (Submodule.subtype _) (LinearMap.range (cobd W.lin))
    fun h H => ⟨((r.isDet M).ne_zero_iff c hc).1 h0 h h.2 (congrFun H), fun h => Subtype.ext h⟩
  rw [r.finrank_cocycles hQ hl, r.finrank_cobd, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1
  refine (Submodule.eq_of_le_of_finrank_le (hW.range_cobd_le (S ∪ primes K Q)) (by rw [r.tate.finrank_cobd]; omega)).ge
    ⟨hb.1, fun w => Or.rec (fun h => (em _).elim (hb.2 w) fun n => r.tate.trivial hb.1 w ⟨h, n⟩) ?_⟩
  exact (mem_trivialOn_iff hb.1 hQ.isReps).2 (fun i => trivial_line r.tate.rep (hQ.deep i) (hQ.not_mem i) (hℓ i) hb.1
    (congrFun hs (.inl i)) (congrFun hs (.inr i))) w

theorem recip (he : Indep A W e) : ∃ e' : Fin (2 * half K ν) → Chain K k ν, Indep A (W.tate A) e' ∧
    ∀ (ι : Type) [Fintype ι] (Q : ι → Marked p), IsNew K S Q → ∀ h ∈ W.cocycles A (S ∪ primes K Q),
      ∀ b ∈ (W.tate A).cocycles A (S ∪ primes K Q),
        ∑ i, ev (e i) h * ev (e' i) b + ∑ i, pair A (loc (Q i).w h) (loc (Q i).w b) = 0 := by
  obtain ⟨e', n, v, he', hv, H⟩ := exists_dual r.complex r.rep (fun w h => r.inv w (r.level.pPlaces_subset h)) he
  refine ⟨e', he', fun ι _ Q hQ h hh b hb => ?_⟩
  have st := (isLevel_pPlaces K.toSubgroup).stable
  obtain ⟨m, w, hw⟩ := (r.level.toIsPrimeSet.diff st).exists_reps
  have := sum_pair r.complex (Bundle.level r.level _) (reps_new hQ r.level.stable (Selmer.reps_sum st r.level.pPlaces_subset hv hw))
    (r.rep.mono Set.subset_union_left) hh hb
  obtain ⟨F, hF⟩ : ∃ F : Place p → k, ∀ w, pair A (loc w h) (loc w b) = F w := ⟨_, fun _ => rfl⟩
  have h1 : ∀ i, F (w i) = 0 := fun i => by
    obtain ⟨x, hx⟩ := (mem_trivialOn_iff hb hw).1 (r.tate.trivial hb) i
    rw [← hF, ← hx, (r.rep.isTate _).pair_cobd' (loc_mem hh _)]
  rw [← H _ h hh b hb]
  simpa [hF, h1] using this

end TotReg
end ArtinSoluble.L.Rep.Point
