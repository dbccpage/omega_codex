import Gln.AnabelianGeometry.CoveringTowers.Algebra.CohenMacaulay
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.AuslanderGoldman
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerDefs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer

open IsLocalRing Matrix TensorProduct

variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ}

theorem exists_apply_notMem {M : Type} [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    [Module.IsTorsionFree R M] [Nontrivial M] (q : Ideal R) [q.IsPrime]
    [Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl M)] :
    ∃ (φ : M →ₗ[R] R) (v : M), φ v ∉ q := by
  let j := LocalizedModule.mkLinearMap q.primeCompl M
  have : Nontrivial (LocalizedModule q.primeCompl M) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    refine nontrivial_of_ne (j v) 0 fun h => ?_
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff q.primeCompl j).1 h
    exact smul_ne_zero (fun h : s.1 = 0 => s.2 (h ▸ q.zero_mem)) hv hs
  let b := Module.Free.chooseBasis (Localization.AtPrime q) (LocalizedModule q.primeCompl M)
  obtain ⟨i⟩ := b.index_nonempty
  obtain ⟨⟨v, t⟩, hv⟩ := IsLocalizedModule.surj q.primeCompl j (b i)
  obtain ⟨φ, s, h⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule q.primeCompl
    (Algebra.linearMap R (Localization.AtPrime q)) ((b.coord i).restrictScalars R ∘ₗ j)
  refine ⟨φ, v, (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q _).1 ?_⟩
  have h' : algebraMap R (Localization.AtPrime q) (φ v) = s.1 • b.coord i (j v) :=
    LinearMap.congr_fun h v
  rw [h', ← show t.1 • b i = j v from hv, LinearMap.map_smul_of_tower, Algebra.smul_def,
    Algebra.smul_def]
  exact (IsLocalization.map_units _ s).mul ((IsLocalization.map_units _ t).mul (by simp))

variable [IsRegularLocalRing R] [CharZero R]

theorem exists_lattice {k O : Type} [Field k] [Algebra R k] [IsFractionRing R k] [Ring O] [Algebra R O]
    [Module.Finite R O] {tr : O →ₗ[R] R} (hc : ∀ a b, tr (a * b) = tr (b * a)) (h1 : tr 1 = n)
    (hn : n ≠ 0) (ρ : O →ₐ[R] Matrix (Fin n) (Fin n) k) :
    ∃ M : Submodule R (Fin n → k), (∀ z, ∀ v ∈ M, ρ z *ᵥ v ∈ M) ∧
      ∀ q : Ideal R, q.IsPrime → ¬ goldmanIdeal tr ≤ q → ∃ l : Fin n → k,
        (∀ v ∈ M, ∃ a, l ⬝ᵥ v = algebraMap R k a) ∧ ∃ v ∈ M, ∃ a ∉ q, l ⬝ᵥ v = algebraMap R k a := by
  have := RegularLocal.uniqueFactorizationMonoid R
  obtain ⟨M, _, _, hM, he⟩ : ∃ M : Submodule R (Fin n → k), Module.Finite R M ∧
      Module.IsReflexive R M ∧ (∀ z, ∀ v ∈ M, ρ z *ᵥ v ∈ M) ∧ ∀ i, Pi.single i 1 ∈ M := by
    let c : (Fin n → O) →ₗ[R] Fin n → k :=
      { toFun := fun x => ∑ i, ρ (x i) *ᵥ Pi.single i 1
        map_add' := fun x y => by
          simp only [Pi.add_apply, map_add, add_mulVec, Finset.sum_add_distrib]
        map_smul' := fun a x => by
          simp only [Pi.smul_apply, map_smul, smul_mulVec, Finset.smul_sum, RingHom.id_apply] }
    have hc : ∀ x, c x = ∑ i, ρ (x i) *ᵥ Pi.single i 1 := fun _ => rfl
    refine ⟨ReflexiveModule.hull (LinearMap.range c),
      .of_fg (ReflexiveModule.hull_fg (Submodule.fg_range c)),
      ReflexiveModule.isReflexive_hull k (Submodule.fg_range c), fun z v hv => ?_,
      fun i => ReflexiveModule.le_hull _ ⟨Pi.single i 1, ?_⟩⟩
    · refine ReflexiveModule.map_mem_hull ((ρ z).mulVecLin.restrictScalars R) ?_ hv
      rintro _ ⟨x, rfl⟩
      exact ⟨fun i => z * x i, by
        simp only [hc, map_mul, map_sum, LinearMap.restrictScalars_apply, mulVecLin_apply,
          mulVec_mulVec]⟩
    · rw [hc, Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mulVec],
        Pi.single_eq_same, map_one, one_mulVec]
  have hloc : IsLocalizedModule (nonZeroDivisors R) M.subtype := by
    refine ⟨(isLocalizedModule_id (nonZeroDivisors R) (Fin n → k) k).map_units, fun v => ?_,
      fun h => ⟨1, by rw [M.injective_subtype h]⟩⟩
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) v
    refine ⟨⟨⟨s.1 • v, ?_⟩, s⟩, rfl⟩
    rw [← Finset.univ_sum_single (s.1 • v)]
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha⟩ := hs i
    rw [Pi.smul_apply, ← ha, Algebra.algebraMap_eq_smul_one, Pi.single_smul']
    exact M.smul_mem a (he i)
  have hb := IsLocalizedModule.isBaseChange (nonZeroDivisors R) k M.subtype
  have hr : Module.finrank R M = n := by rw [← hb.finrank_eq, Module.finrank_fin_fun]
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := R) (by omega)
  have := Module.finitePresentation_of_finite R M
  let act : O →ₐ[R] Module.End R M := .ofLinearMap
    (.mk₂ R (fun z v => ⟨ρ z *ᵥ v.1, hM z _ v.2⟩) (by simp [add_mulVec]) (by simp [smul_mulVec])
      (by simp [mulVec_add]) (by simp [mulVec_smul])) (by ext1; simp) fun _ _ => by ext1; simp
  refine ⟨M, hM, fun q _ hq => ?_⟩
  have := auslanderGoldman R O M tr act hc (by rw [hr, h1]) q hq
  obtain ⟨φ, v, hv⟩ := exists_apply_notMem (M := M) q
  obtain ⟨l, hl⟩ := (dotProductEquiv k (Fin n)).surjective (hb.lift (Algebra.linearMap R k ∘ₗ φ))
  have h : ∀ v : M, l ⬝ᵥ v.1 = algebraMap R k (φ v) := fun v =>
    (LinearMap.congr_fun hl v.1).trans (hb.lift_eq _ v)
  exact ⟨l, fun v hv => ⟨_, h ⟨v, hv⟩⟩, v, v.2, _, hv, h v⟩

theorem exists_isResidualFrame {S V O : Type} [CommRing S] [IsNoetherianRing S] [CommRing V]
    [IsLocalRing V] [Algebra S V] [Algebra S R] [Algebra R (ResidueField V)]
    [IsScalarTower S R (ResidueField V)] [IsFractionRing R (ResidueField V)] [Ring O] [Algebra S O]
    [Module.Finite S O] {tr : O →ₗ[S] S} {ρ : O →ₐ[S] Matrix (Fin n) (Fin n) V}
    (hR : Function.Surjective (algebraMap S R)) (hc : ∀ a b, tr (a * b) = tr (b * a)) (hn : n ≠ 0)
    (hρ : IsSplitting tr ρ) (h4 : 4 ≤ ((goldmanIdeal tr).map (algebraMap S R)).height) :
    ∃ (ι : Type) (f : ι → S) (w l : ι → Fin n → V),
      IsCover V f ∧ (∀ α, f α ∈ goldmanIdeal tr) ∧ IsResidualFrame ρ f w l := by
  have hinj := IsFractionRing.injective R (ResidueField V)
  have hS := IsScalarTower.algebraMap_apply S R (ResidueField V)
  have hV : ∀ s, algebraMap S (ResidueField V) s = residue V (algebraMap S V s) := fun _ => rfl
  let ρ' : R ⊗[S] O →ₐ[R] Matrix (Fin n) (Fin n) (ResidueField V) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _)
      ((IsScalarTower.toAlgHom S V (ResidueField V)).mapMatrix.comp ρ) fun _ _ => Algebra.commutes _ _
  have hρ' : ∀ z (w : Fin n → V), residue V ∘ (ρ z *ᵥ w) = ρ' (1 ⊗ₜ z) *ᵥ (residue V ∘ w) :=
    fun z w => funext fun i => by
      have h : ρ' (1 ⊗ₜ z) = algebraMap R _ 1 * (ρ z).map (residue V) := rfl
      rw [h, map_one, one_mul]
      exact (residue V).map_mulVec _ _ i
  have h1 : Module.Dual.baseChange R tr 1 = n := hinj <| by
    rw [Algebra.TensorProduct.one_def, Module.Dual.baseChange_apply_tmul,
      ← Algebra.algebraMap_eq_smul_one, ← hS, hV, ← hρ.trace]
    simp
  obtain ⟨M, hM, hq⟩ := exists_lattice (Goldman.baseChange_comm R hc) h1 hn ρ'
  let F : Set S := {s | s ∈ goldmanIdeal tr ∧ algebraMap S R s ≠ 0 ∧ ∃ w l : Fin n → V,
    residue V ∘ w ∈ M ∧ (∀ v ∈ M, ∃ a, (residue V ∘ l) ⬝ᵥ v = algebraMap R _ a) ∧
      (residue V ∘ l) ⬝ᵥ (residue V ∘ w) = algebraMap S _ s}
  have hF : 4 ≤ ((Ideal.span F).map (algebraMap S R)).height := by
    refine Height.le_height_iff.2 fun q hp hle => Height.le_height_iff.1 h4 q hp ?_
    refine Ideal.map_le_iff_le_comap.2 fun s hs => by_contra fun hsq => ?_
    obtain ⟨l, hl, v, hv, a, ha, h⟩ := hq q hp fun h => hsq (h (Goldman.algebraMap_mem R hs))
    obtain ⟨a, rfl⟩ := hR a
    obtain ⟨l, rfl⟩ := (residue_surjective (R := V)).comp_left l
    obtain ⟨w, hw⟩ := (residue_surjective (R := V)).comp_left (algebraMap S R s • v)
    dsimp only at hw h
    have hsa : algebraMap S R (s * a) ∉ q := by rw [map_mul]; exact hp.mul_notMem hsq ha
    refine hsa (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Ideal.mul_mem_right _ _ hs,
      fun h => hsa (h ▸ q.zero_mem), w, l, hw ▸ M.smul_mem _ hv, hl, ?_⟩)))
    rw [hw, dotProduct_smul, h, hS, map_mul, map_mul, Algebra.smul_def]
  obtain ⟨G, hGF, hG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := S) F).1
    (IsNoetherian.noetherian _)
  rw [show Ideal.span F = Ideal.span (Set.range fun α : G => α.1) by simpa using hG] at hF
  choose hg h0 w l hw hl hd using fun α : G => hGF α.2
  refine ⟨G, fun α => α.1, w, l, ⟨inferInstance, ?_, fun α => ?_, ?_⟩, hg, fun α => ?_, fun α β z => ?_⟩
  · by_contra h
    have := not_nonempty_iff.1 h
    rw [Set.range_eq_empty, Ideal.span_empty, Ideal.map_bot, Ideal.height_bot] at hF
    simp at hF
  · rw [← residue_ne_zero_iff_isUnit, ← hV, hS]
    exact (map_ne_zero_iff _ hinj).2 (h0 α)
  · obtain ⟨x, hx, hreg⟩ := (IsCohenMacaulay.of_isRegularLocalRing R).exists_isRegularFamily (n := 4) hF
    choose y hy hyx using fun i => (Ideal.mem_map_iff_of_surjective _ hR).1 (hx i)
    obtain rfl := funext hyx
    refine ((isRegularFamily_algebraMap_iff.1 hreg).hasDepthGE_of_mem hy (by simp)).of_linearEquiv
      ((LinearEquiv.ofInjective (IsScalarTower.toAlgHom S R (ResidueField V)).toLinearMap hinj).trans
        (.ofEq _ _ ?_))
    ext v
    simp only [Submodule.mem_one, LinearMap.mem_range, hS]
    exact hR.exists
  · rw [RingHom.map_dotProduct, hd]
  · obtain ⟨a, ha⟩ := hl α _ (hM (1 ⊗ₜ z) _ (hw β))
    obtain ⟨a, rfl⟩ := hR a
    exact ⟨a, by rw [RingHom.map_dotProduct, hρ', ha, hS]⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer
