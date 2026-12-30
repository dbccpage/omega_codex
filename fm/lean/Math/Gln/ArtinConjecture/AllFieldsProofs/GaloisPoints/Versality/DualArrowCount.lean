import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.Versality.BlockDecomposition
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalRelationsReciprocity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YVersal1
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : MatRep F.G ι k} {M : MatRep F.G κ k}

theorem exists_rel_basis {V : Type} [AddCommGroup V] [Module k V] {R W : Submodule k V} [FiniteDimensional k W] (h : R ≤ W) :
    ∃ (n : ℕ) (x : Fin n → W), n + finrank k R = finrank k W ∧ ∀ c : Fin n → k, (∑ i, c i • (x i : V)) ∈ R → c = 0 := by
  let Q := W ⧸ R.comap W.subtype
  let b := Module.finBasis k Q
  choose x hx using fun i => Submodule.Quotient.mk_surjective (R.comap W.subtype) (b i)
  refine ⟨_, x, ?_, fun c hc => ?_⟩
  · rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  · have : (Submodule.Quotient.mk (∑ i, c i • x i) : Q) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (by simpa using hc)
    rw [← Submodule.mkQ_apply, map_sum] at this
    simp only [map_smul, Submodule.mkQ_apply, hx] at this
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c this)

theorem finrank_range_cobd (h : Gone M S) : finrank k (LinearMap.range (cobd M.lin)) = Fintype.card κ := by
  rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero (cobd M.lin)).2 fun x hx =>
    fix_free h x fun g => sub_eq_zero.1 (congrFun hx g))]
  exact Module.finrank_fintype_fun_eq_card k

theorem classes_eq (hM : M.IsRep A S.set) (h : Gone M S) (Z : Set (Place p)) :
    finrank k (M.SelmerClasses A S.set Z) + Fintype.card κ = finrank k (M.selmerCocyclesTrivialOn A S.set Z) := by
  have := finiteDimensional_selmerCocycles₂ hM Z
  have e := Selmer.finrank_classes M.lin (C := M.selmerCocyclesTrivialOn A S.set Z) (hM.range_cobd_le Z)
  have : M.lin.invariants = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => fix_free h x hx
  rw [this, finrank_bot, Module.finrank_fintype_fun_eq_card] at e
  simpa using e

theorem finrank_dual (hM : M.IsRep A S.set) (h : Gone M S) (h' : Gone M.dual S) :
    finrank k (M.dual.selmerCocyclesTrivialOn A S.set (S.set \ (S.set \ E.P))) = finrank k (Arr A M S) := by
  have hv : IsReps F.G (∅ : Set (Place p)) (Fin.elim0 : Fin 0 → Place p) :=
    ⟨fun i => i.elim0, fun _ h => h.elim, fun i => i.elim0⟩
  have et := tate_eq_dual (F := F) hM.p_mem M
  have e := Selmer.finrank_Sel_regular F.odd (balanced S) hM hv (Set.empty_subset _) (fun v hv => h v hv.1)
    (fun v hv => by rw [et]; exact h' v hv.1.1)
  rw [et, Fintype.sum_empty, add_zero] at e
  have e1 := classes_eq hM h (S.set \ E.P)
  have e2 := classes_eq (hM.dual) h' (S.set \ (S.set \ E.P))
  exact e2.symm.trans ((congrArg (· + Fintype.card κ) e.symm).trans e1)

theorem eps_sigma {g : F.G} (h : F.ε g = 1) : sigma F k g = 0 := by
  obtain ⟨c, -, -, e, e', -⟩ := F.exists_cyc
  rw [sigma_eq, ← e, (e' g).2 h, map_zero, map_zero]

theorem exists_free (pl : Plain ρ) : ∃ γ, F.ε γ = 1 ∧ ∀ x, ρ γ *ᵥ x = x → x = 0 := by
  obtain ⟨γ, a, hγ, hc, hs⟩ := pl.free
  refine ⟨γ, hγ, det_ne_iff.1 fun h => ?_⟩
  have e := Matrix.eval_charpoly (ρ γ) 1
  rw [hc, Polynomial.eval_prod, map_one, ← neg_sub, det_neg, h, mul_zero] at e
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 e
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact hs {i} (Finset.singleton_nonempty i) (by simp [← hi, IsOfFinOrder.one])

theorem zero_of_gamma (pl : Plain ρ) {h : F.G → ι → k} (hmul : ∀ g g', h (g * g') = h g + ρ g *ᵥ h g')
    (h0 : ∀ γ, F.ε γ = 1 → h γ = 0) (g : F.G) : h g = 0 := by
  obtain ⟨γ, hγ, hfree⟩ := exists_free pl
  have hc : F.ε (g⁻¹ * γ * g) = 1 := by simp [hγ]
  refine hfree _ ?_
  have e1 := hmul g (g⁻¹ * γ * g)
  rw [show g * (g⁻¹ * γ * g) = γ * g by group, h0 _ hc, mulVec_zero, add_zero, hmul γ g, h0 _ hγ, zero_add] at e1
  exact e1

theorem bottom_cobd (pl : Plain ρ) {v w : F.G → ι → k} (hv : ∀ g g', v (g * g') = v g + ρ g *ᵥ v g')
    (hw : ∀ g g', w (g * g') = w g + ρ g *ᵥ w g' + sigma F k g • (ρ g *ᵥ v g'))
    (h0 : ∀ γ, F.ε γ = 1 → w γ = 0) : ∃ y, ∀ g, v g = ρ g *ᵥ y - y := by
  obtain ⟨g, hg⟩ := exists_sigma_ne (F := F) (k := k)
  refine ⟨(sigma F k g)⁻¹ • w g - v g, fun h => sub_eq_zero.1 (zero_of_gamma pl
    (h := fun h => v h - (ρ h *ᵥ ((sigma F k g)⁻¹ • w g - v g) - ((sigma F k g)⁻¹ • w g - v g))) (fun a b => ?_) (fun γ hγ => ?_) h)⟩
  · simp only [hv, map_mul, ← mulVec_mulVec, mulVec_sub]
    abel
  · have hc : F.ε (g⁻¹ * γ * g) = 1 := by simp [hγ]
    have e1 := hw g (g⁻¹ * γ * g)
    have e2 := hv g (g⁻¹ * γ * g)
    rw [show g * (g⁻¹ * γ * g) = γ * g by group, h0 _ hc, mulVec_zero, add_zero, hw γ g, h0 _ hγ, eps_sigma hγ, zero_smul,
      zero_add, add_zero] at e1
    rw [show g * (g⁻¹ * γ * g) = γ * g by group, hv γ g] at e2
    ext i
    have a1 := congrFun e1 i
    have a2 := congrFun e2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mulVec_sub, mulVec_smul]
    field_simp
    linear_combination sigma F k g * a2 - a1

theorem pair_zero (hM : M.IsRep A S.set) (le : S ≤ T) {ξ : F.G → k} (hξ : ∀ g g', ξ (g * g') = ξ g + ξ g')
    {b b' : F.G → κ → k} (hb : (fun g => Sum.elim (b' g) (b g)) ∈ Arr A (thick M ξ) T) {v : F.Prime} (hv : v ∈ S.primes)
    (h0 : ∀ g ∈ Dec v, ξ g = 0) {c : F.G → κ → k} (hc : c ∈ M.dual.selmerCocyclesTrivialOn A S.set (S.set \ (S.set \ E.P))) :
    pairAt A b' c v = 0 := by
  have hvS := S.mem_primes.1 hv
  have t : Tate.IsTate A (M.loc v.place) (M.dual.loc v.place) := by
    have := hM.isTate v.place
    rwa [tate_eq_dual (F := F) hM.p_mem M] at this
  have hcont : Continuous (Tate.toK (K := F.G) (w := v.place)) := continuous_subtype_val.subtype_mk _
  have h0' : ∀ g : Tate.Loc F.G v.place, ξ (Tate.toK g) = 0 := fun g => h0 _ g.2.1
  by_cases hP : v.place ∈ E.P
  · obtain ⟨y, hy⟩ := hc.2 v.place ⟨hvS, fun h => h.2 hP⟩
    have e : Tate.loc v.place c = cobd (M.dual.loc v.place).lin y := funext fun g => hy _ g.2.1
    rw [pairAt, e]
    refine t.pair_cobd' ⟨fun g g' => ?_, IsCont.comp (IsCont.map hb.1.cont (LinearMap.funLeft A k Sum.inl)) hcont, nofun⟩ y
    show b' (Tate.toK (g * g')) = b' (Tate.toK g) + M (Tate.toK g) *ᵥ b' (Tate.toK g')
    rw [map_mul]
    have e := congrArg (· ∘ Sum.inl) (hb.1.mul (Tate.toK g) (Tate.toK g'))
    simp only [MatRep.lin_apply, thick_elim hξ, h0', zero_smul, add_zero, Sum.elim_comp_inl] at e
    rw [e]
    ext i; simp
  · obtain ⟨x, hx⟩ := hb.2 v.place ⟨le hvS, hP⟩
    have e : Tate.loc v.place b' = cobd ((M.loc v.place).tensor k) (x ∘ Sum.inl) := funext fun g => by
      show b' (Tate.toK g) = M (Tate.toK g) *ᵥ (x ∘ Sum.inl) - x ∘ Sum.inl
      have e := congrArg (· ∘ Sum.inl) (hx (Tate.toK g) g.2.1)
      simp only [MatRep.lin_apply, Sum.elim_comp_inl] at e
      rw [e]
      show (thick M ξ (Tate.toK g) *ᵥ x) ∘ Sum.inl - x ∘ Sum.inl = _
      rw [thick_inl hξ, h0', zero_smul, add_zero]
    rw [pairAt, e]
    exact t.pair_cobd _ ⟨fun g g' => by show c (Tate.toK (g * g')) = _; rw [map_mul]; exact hc.1.mul _ _, hc.1.cont.comp hcont, nofun⟩

end ArtinAllFieldsProofs.YVersal1
