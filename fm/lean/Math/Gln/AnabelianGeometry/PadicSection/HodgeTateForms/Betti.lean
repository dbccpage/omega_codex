import Gln.AnabelianGeometry.PadicSection.Basic.Places
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Unramified
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Transfer

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms.Betti
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y W : X.Cover} {g : ℕ}

theorem exists_character {G : Type} [Group G] [TopologicalSpace G] {a b : Fin g → G} {c : Fin 0 → G}
    (h : IsType a b c) (v : Fin g ⊕ Fin g → ℤ_[p]) :
    ∃ f : G → ℤ_[p], Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧
      ∀ i, f (Sum.elim a b i) = v i := by
  have H (m : ℕ) : ∃! f : G →* Multiplicative (ZMod (p ^ m)), IsLocallyConstant f ∧
      ∀ i, f (Sum.elim a b i) = .ofAdd ((v i).toZModPow m) := by
    simpa [funext_iff] using h.2 (Multiplicative (ZMod (p ^ m)))
      (fun i => .ofAdd ((v (.inl i)).toZModPow m)) (fun i => .ofAdd ((v (.inr i)).toZModPow m)) 1
      (by simp [SurfaceGroups₃.rel_comm])
  choose f hf unique using H
  have limit (x) : ∃ z : ℤ_[p], ∀ m, z.toZModPow m = (f m x).toAdd := by
    let F (m) := Polynomial.eval₂RingHom (Int.castRingHom _) (f m x).toAdd
    have hF (m n) (hmn : m ≤ n) : (ZMod.castHom (pow_dvd_pow p hmn) _).comp (F n) = F m := by
      let r := (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))).toAddMonoidHom.toMultiplicative
      have := unique m (r.comp (f n))
        ⟨(hf n).1.comp r, fun i => by simp [r, (hf n).2, PadicInt.cast_toZModPow m n hmn]⟩
      exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [F, ← this, r])
    exact ⟨PadicInt.lift hF .X, fun m =>
      (RingHom.congr_fun (PadicInt.lift_spec hF m) _).trans (Polynomial.eval₂_X _ _)⟩
  choose l hl using limit
  refine ⟨l, Metric.continuous_iff'.2 fun x ε hε => ?_,
    fun x y => PadicInt.ext_of_toZModPow.1 fun m => by simp [hl],
    fun i => PadicInt.ext_of_toZModPow.1 fun m => by simp [hl, (hf m).2]⟩
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ((hf m).1.eventually_eq x).mono fun y hy => lt_of_le_of_lt ?_ hm
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.sub_mem_ker_iff, hl, hl, hy]

theorem rank_cohomology_of_isCurve (hRE : RiemannExistenceStatement) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra K W] (hW : IsCurve K W) (hg : genus K W = g)
    (hK : ∀ {w : ValuationSubring X.Ω}, IsPlace K (w.comap (algebraMap W X.Ω)) ↔ IsPlace X.k w) :
    Module.rank ℚ_[p] (X.cohomology p W) = (2 * g : ℕ) := by
  classical
  obtain ⟨L, π, hL, hcont, hπ, -, hker⟩ := Convolution.exists_isUnr K W ∅
  have := maximal_unramified_outside_properties.galois _ _ _ _ hL
  obtain ⟨a, b, c, htype⟩ : ∃ (a b : Fin g → L ≃ₐ[W] L) (c : Fin 0 → _), IsType a b c := by
    obtain ⟨a, b, c, h, -⟩ := hRE K W g 0 Fin.elim0 ((Cardinal.mk_le_of_injective
      ((algebraMap W X.Ω).comp (algebraMap K W)).injective).trans (Convolution.card_le_continuum X))
      hW hg (Function.injective_of_subsingleton _)
    obtain ⟨e⟩ : IsUnr K W (Set.range fun j : Fin 0 => (j.elim0 : Place K W).1) L := by
      rwa [Set.range_eq_empty]
    exact ⟨_, _, _, SurfaceGroups₃.isType_congr h e.symm.autCongr (SurfaceGroups₃.continuous_autCongr _)
      (SurfaceGroups₃.continuous_autCongr e)⟩
  choose s hs using fun i => hπ (Sum.elim a b i)
  let ev := LinearMap.funLeft ℚ_[p] ℚ_[p] (fun i => (s i).1) ∘ₗ (X.cohomology p W).subtype
  suffices h : Function.Bijective ev by
    rw [(LinearEquiv.ofBijective ev h).rank_eq, rank_fun', Fintype.card_sum, Fintype.card_fin, two_mul]
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩
  · rintro ⟨χ, h₁, h₂, h₃, h₄⟩ h₀
    have hχ : Convolution.IsCharacterOn W.fixingSubgroup χ := ⟨h₁, fun h h' => h₃ _ h _ h'⟩
    have hclosed := hχ.isClosed_ker (InfiniteGalois.fixingSubgroup_isClosed W)
    have : CompactSpace W.fixingSubgroup :=
      isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed W).isCompact
    let H := hχ.ker.subgroupOf W.fixingSubgroup
    have hgen (i) : Sum.elim a b i ∈ H.map π := ⟨s i, ⟨(s i).2, congrFun h₀ i⟩, hs i⟩
    have htop := SurfaceGroups₃.eq_top htype (H.map π)
      ((hclosed.preimage continuous_subtype_val).isCompact.image hcont).isClosed
      (fun i => hgen (.inl i)) (fun i => hgen (.inr i)) fun i => i.elim0
    have hle : Convolution.unramifiedKernel K W ∅ ≤ hχ.ker :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun σ ⟨hσ, w, hw, _, h⟩ =>
        ⟨hσ, h₄ w σ (hK.1 hw) h⟩) hclosed
    have hH : H = ⊤ := by
      rw [← Subgroup.comap_map_eq_self (f := π) (H := H) fun σ h => hle ((hker σ).1 h), htop,
        Subgroup.comap_top]
    ext σ
    by_cases hσ : σ ∈ W.fixingSubgroup
    exacts [(Subgroup.subgroupOf_eq_top.1 hH hσ).2, h₂ σ hσ]
  · rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun _ _)]
    intro i
    obtain ⟨f, hf, hmul, hval⟩ := exists_character (p := p) htype (Pi.single i 1)
    obtain ⟨χ, hχ, h₀⟩ : ∃ χ : X.Galois → ℚ_[p],
        (∀ σ : W.fixingSubgroup, χ σ = f (π σ)) ∧ ∀ σ ∉ W.fixingSubgroup, χ σ = 0 :=
      ⟨fun σ => if h : σ ∈ W.fixingSubgroup then f (π ⟨σ, h⟩) else 0,
        fun σ => by simp only [σ.2, ↓reduceDIte], fun σ h => by simp only [h, ↓reduceDIte]⟩
    refine ⟨⟨χ, ?_, h₀, fun σ hσ τ hτ => ?_, fun w σ hw h => ?_⟩, funext fun j => (hχ (s j)).trans ?_⟩
    · exact continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp (hf.comp hcont)).congr fun σ => (hχ σ).symm)
    · rw [hχ ⟨σ, hσ⟩, hχ ⟨τ, hτ⟩, ← PadicInt.coe_add, ← hmul, ← map_mul, ← hχ]
      rfl
    · by_cases hσ : σ ∈ W.fixingSubgroup
      · rw [hχ ⟨σ, hσ⟩, (hker ⟨σ, hσ⟩).2 (Subgroup.le_topologicalClosure _
          (Subgroup.subset_closure ⟨hσ, w, hK.2 hw, Set.notMem_empty _, h⟩))]
        simpa using hmul 1 1
      · exact h₀ σ hσ
    · rw [hs, hval]
      by_cases h : j = i <;> simp [h]

theorem mem_normalizer {γ : X.Galois} (hγ : ∀ f ∈ Y, γ f ∈ Y) :
    γ ∈ Subgroup.normalizer (Y.fixingSubgroup : Set X.Galois) := by
  let e : Y →ₐ[X.F] Y := (γ.toAlgHom.comp Y.val).codRestrict Y.toSubalgebra fun f => hγ f f.2
  refine Subgroup.mem_normalizer_iff.2 fun σ => ?_
  change (∀ f : Y, σ f = f) ↔ ∀ f : Y, γ (σ (γ.symm f)) = f
  refine .trans (forall_congr' fun f => ?_) (Algebra.IsAlgebraic.algHom_bijective e).2.forall.symm
  change _ ↔ γ (σ (γ.symm (γ f))) = γ f
  rw [γ.symm_apply_apply, γ.injective.eq_iff]

theorem exists_quotient [FiniteDimensional X.F Y] {γ : X.Galois} (hγ : γ ∈ X.geometric.fixingSubgroup)
    (hγY : ∀ f ∈ Y, γ f ∈ Y) : ∃ B ≤ Y,
      (B ⊔ X.geometric).fixingSubgroup = .zpowers γ ⊔ (Y ⊔ X.geometric).fixingSubgroup := by
  let U := Subgroup.zpowers γ ⊔ Y.fixingSubgroup
  have hU : (IntermediateField.fixedField U).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨U, U.isClosed_of_isOpen (Subgroup.isOpen_mono le_sup_right Y.fixingSubgroup_isOpen)⟩
  refine ⟨.fixedField U, le_iff_fixingSubgroup_le.2 (le_sup_right.trans hU.ge), ?_⟩
  rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_sup, hU]
  have hz := Subgroup.zpowers_le.2 hγ
  refine le_antisymm (fun σ ⟨h, h'⟩ => ?_)
    (sup_le (le_inf le_sup_left hz) (inf_le_inf_right _ le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := (Subgroup.coe_mul_of_left_le_normalizer_right _ _
    (Subgroup.zpowers_le.2 (mem_normalizer hγY))).le h
  exact Subgroup.mul_mem_sup ha ⟨hb, (Subgroup.mul_mem_cancel_left _ (hz ha)).1 h'⟩

theorem cohomology_eq_characters (W : X.Cover) : X.cohomology p W =
    Convolution.characters p W.fixingSubgroup {σ | ∃ w, IsPlace X.k w ∧ Inertial w σ} :=
  Submodule.ext fun _ =>
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, fun h h' => h₃ _ h _ h'⟩, h₂, fun σ ⟨w, hw, h⟩ => h₄ w σ hw h⟩,
      fun ⟨h₁, h₂, h₃⟩ => ⟨h₁.1, h₂, fun _ h _ h' => h₁.2 h h', fun w σ hw h => h₃ σ ⟨w, hw, h⟩⟩⟩

theorem rank_invariants_le {B : X.Cover} (hle : B ≤ W)
    (hn : B.fixingSubgroup ≤ Subgroup.normalizer (W.fixingSubgroup : Set X.Galois))
    (hi : W.fixingSubgroup.relIndex B.fixingSubgroup ≠ 0) :
    ∀ N : Submodule ℚ_[p] (X.cohomology p W),
      (∀ c ∈ N, ∀ σ ∈ B.fixingSubgroup, ∀ τ, c.1 (σ⁻¹ * τ * σ) = c.1 τ) →
      Module.rank ℚ_[p] N ≤ Module.rank ℚ_[p] (X.cohomology p B) := by
  rw [cohomology_eq_characters W, cohomology_eq_characters B]
  obtain ⟨r, -, -, hr⟩ := Convolution.exists_restriction
    (I := {σ : X.Galois | ∃ w, IsPlace X.k w ∧ Inertial w σ}) p (le_iff_fixingSubgroup_le.1 hle)
    (fun a ha b => (Subgroup.mem_normalizer_iff.1 (hn ha) b).1) hi fun σ ⟨w, hw, h⟩ n =>
      ⟨w, hw, (inertial_iff hw).2 (Subgroup.pow_mem
        (MulAction.stabilizer X.Galois w ⊓ X.geometric.fixingSubgroup) ((inertial_iff hw).1 h) n)⟩
  exact fun N hN => (Submodule.rank_mono fun c hc => (hr c).2 (hN c hc)).trans (rank_range_le r)

end MainClauses.AnabelianReciprocity.PadicSection.Forms.Betti
