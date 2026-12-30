import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G] {g : ℕ}
omit [Fact p.Prime] in
theorem sf_comp_mulEquiv (φ : F ≃* G) (h1 : Continuous φ) (h2 : Continuous φ.symm) {a b : Fin g → F} (h : IsProPSurfaceGroup p a b) : IsProPSurfaceGroup p (φ ∘ a) (φ ∘ b) := by
  obtain ⟨k1, k2, k3⟩ := h
  refine ⟨k1, ?_, fun P _ _ hP α β hr => ?_⟩
  · have := congrArg φ k2
    simp only [rel, map_list_prod, List.map_ofFn, map_one] at this ⊢
    rw [← this]
    congr 2
    funext i
    simp
  · obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := k3 P hP α β hr
    refine ⟨t.comp φ.symm.toMonoidHom, ⟨t1.comp_continuous h2, ?_, ?_⟩, fun u ⟨u1, u2, u3⟩ => ?_⟩
    · rw [← t2]; funext i; simp
    · rw [← t3]; funext i; simp
    · rw [← ht (u.comp φ.toMonoidHom) ⟨u1.comp_continuous h1, u2, u3⟩]
      ext x
      simp
theorem actsOnSecondHomologyBy_of_mulEquiv (φ : F ≃* G) (h1 : Continuous φ) {a b : Fin g → F} {a' b' : Fin g → G} (ha : ∀ i, a' i = φ (a i)) (hb : ∀ i, b' i = φ (b i))
    {κ : F ≃* F} {κ' : G ≃* G} (hκ : ∀ x, κ' (φ x) = φ (κ x)) {u : ℤ_[p]} (h : ActsOnSecondHomologyBy p (tp a) (tp b) κ u) : ActsOnSecondHomologyBy p (tp a') (tp b') κ' u := by
  intro l l' hl hl'
  have k : ∀ m : G → ℤ_[p], IsHom p ⊤ m → IsHom p ⊤ fun x => m (φ x) := fun m hm =>
    ⟨hm.1.comp h1.continuousOn fun _ _ => trivial, fun x _ y _ => by simp only [map_mul]; exact hm.2 _ trivial _ trivial⟩
  have := h _ _ (k l hl) (k l' hl')
  simpa only [SecondMomentModules.om, ha, hb, hκ] using this
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y)
theorem exists_openSubgroup_kappa_mem (O : OpenSubgroup Y.Q) : ∃ U : OpenSubgroup Z.E, ∀ e ∈ U, ∀ u ∈ O, Z.κ e u ∈ O := by
  obtain ⟨W, hW, e⟩ := (Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.isOpen_iff.1 O.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (by
    have : (1 : Y.Q) ∈ Z.j ⁻¹' W := e ▸ O.one_mem
    simpa using this)
  refine ⟨N.toOpenSubgroup, fun x hx u hu => ?_⟩
  have k : Z.κ x u * u⁻¹ ∈ Z.j ⁻¹' W := hN (by
    have := N.toSubgroup.mul_mem hx (N.isNormal'.conj_mem _ (N.toSubgroup.inv_mem hx) (Z.j u))
    rw [map_mul, (Z.inn x u).1, map_inv]
    show _ ∈ N.toSubgroup
    simpa [mul_assoc] using this)
  rw [e] at k
  simpa using O.mul_mem k hu
theorem mem_wk_top_zero_of_eq_zero (O : OpenSubgroup Y.Q) (l : Y.Q → ℂ_[p]) (h : ∀ u ∈ O, l u = 0) : l ∈ Z.WeightHomSpan₂ ⊤ O 0 := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_kappa_mem Z O
  refine Submodule.subset_span ⟨⟨continuousOn_const, continuousOn_const.congr h, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
    U, fun e _ he u hu => ⟨hU e he u hu, ?_⟩⟩
  · rw [h a ha, h b hb, h _ (O.mul_mem ha hb)]; simp
  · rw [h u hu, h _ (hU e he u hu), pow_zero, one_mul]
    exact (map_zero (galoisExtendCompletion (Z.pr e))).symm
theorem chi_eq_zC_padicCyclotomicChar (σ : padicAbsGaloisGroup p) : L0.chi p σ = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) := rfl
theorem chi_pow_smul_conj_condition (φ : Y.Q ≃* Z.pr.rangeRestrict.ker) (hφ : ∀ q, (φ q : Z.E) = Z.j q) (h1 : Continuous φ) (h2 : Continuous φ.symm)
    (O : OpenSubgroup Y.Q) (V : Subgroup Z.pr.rangeRestrict.ker) (hV : ∀ q, φ q ∈ V ↔ q ∈ O) :
    Z.HasWeightsZeroOneOn ⊤ O ↔ ∀ φ : V → ℂ_[p], FreeProPHodgeTateWeights.isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
    {ψ : V → ℂ_[p] | FreeProPHodgeTateWeights.isContinuousHomToCp p V ψ ∧ ∃ (k : ℤ) (U : Subgroup Z.E), (k = 0 ∨ k = 1) ∧ IsOpen (U : Set Z.E) ∧
      ∀ e ∈ U, ∀ (u : V) (y : Z.pr.rangeRestrict.ker), (y : Z.E) = e * ((u : Z.pr.rangeRestrict.ker) : Z.E) * e⁻¹ →
        ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = L0.chi p (Z.pr.rangeRestrict e) ^ k * (Z.pr.rangeRestrict e : padicAbsGaloisGroup p) • ψ u} := by
  classical
  let r : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) := LinearMap.funLeft _ _ fun v => φ.symm v
  have hr : ∀ l (v : V), r l v = l (φ.symm v) := fun _ _ => rfl
  have hO : ∀ v : V, φ.symm v ∈ O := fun v => (hV _).1 (by simp)
  have hk : ∀ e u, (φ (Z.κ e u) : Z.E) = e * φ u * e⁻¹ := fun e u => by rw [hφ, hφ, (Z.inn e u).1]
  have a1 : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → FreeProPHodgeTateWeights.isContinuousHomToCp p V (r l) := fun l hl =>
    ⟨hl.2.1.comp_continuous (h2.comp continuous_subtype_val) hO, fun u v => by
      have := (hl.2.2.2 _ (hO u) _ (hO v)).2
      simpa [hr] using this⟩
  have a2 : ∀ ψ, FreeProPHodgeTateWeights.isContinuousHomToCp p V ψ → ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ r l = ψ := fun ψ hψ => by
    have e : ∀ u (h : u ∈ O), (fun u => if h : φ u ∈ V then ψ ⟨_, h⟩ else 0) u = ψ ⟨φ u, (hV u).2 h⟩ := fun u h => dif_pos _
    refine ⟨fun u => if h : φ u ∈ V then ψ ⟨_, h⟩ else 0, ⟨continuousOn_const, ?_, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hψ.1.comp ((h1.comp continuous_subtype_val).subtype_mk fun u : O.toSubgroup => (hV u).2 u.2)).congr fun u => (e u u.2).symm
    · rw [e a ha, e b hb, e _ (O.mul_mem ha hb), Pi.one_apply, one_mul, ← hψ.2]
      congr 1
      exact Subtype.ext (map_mul φ a b)
    · funext v
      refine (e _ (hO v)).trans ?_
      simp
  constructor
  · intro h ψ hψ
    obtain ⟨l, hl, rfl⟩ := a2 ψ hψ
    refine Submodule.mem_comap.1 ((sup_le ?_ ?_ : _ ≤ Submodule.comap r _) (h l hl)) <;>
    · refine Submodule.span_le.2 fun m ⟨hm, U, hU⟩ => Submodule.subset_span ⟨a1 m hm, ?_⟩
      have : ∀ k : ℕ, (∀ e ∈ (⊤ : Subgroup Z.E), e ∈ U → ∀ u ∈ O.toSubgroup, Z.κ e u ∈ O.toSubgroup ∧ m (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k * Z.pr e • m u) →
          ∀ e ∈ U.toSubgroup, ∀ (u : V) (y : Z.pr.rangeRestrict.ker), (y : Z.E) = e * ((u : Z.pr.rangeRestrict.ker) : Z.E) * e⁻¹ →
          ∃ hy : y ∈ V, r m ⟨y, hy⟩ = L0.chi p (Z.pr.rangeRestrict e) ^ (k : ℤ) * (Z.pr.rangeRestrict e : padicAbsGaloisGroup p) • r m u := fun k hU e he u y hy => by
        obtain rfl : y = φ (Z.κ e (φ.symm u)) := Subtype.ext (by rw [hk, hy]; simp)
        obtain ⟨b1, b2⟩ := hU e trivial he _ (hO u)
        refine ⟨(hV _).2 b1, ?_⟩
        rw [hr, hr, zpow_natCast, chi_eq_zC_padicCyclotomicChar]
        simpa using b2
      exact ⟨_, U.toSubgroup, by simp, U.isOpen, this _ hU⟩
  · intro h l hl
    have b : r l ∈ (Z.WeightHomSpan₂ ⊤ O 0 ⊔ Z.WeightHomSpan₂ ⊤ O 1).map r := by
      refine (Submodule.span_le.2 ?_ : _ ≤ Submodule.map r _) (h _ (a1 l hl))
      rintro ψ ⟨hψ, k, U, hk', hU, H⟩
      obtain ⟨m, hm, rfl⟩ := a2 ψ hψ
      have : ∀ n : ℕ, k = n → m ∈ Z.WeightHomSpan₂ ⊤ O n := by
        rintro n rfl
        refine Submodule.subset_span ⟨hm, ⟨U, hU⟩, fun e _ he u hu => ?_⟩
        obtain ⟨b1, b2⟩ := H e he ⟨φ u, (hV u).2 hu⟩ _ (hk e u)
        refine ⟨(hV _).1 b1, ?_⟩
        rw [hr, hr, zpow_natCast, chi_eq_zC_padicCyclotomicChar] at b2
        simpa using b2
      refine ⟨m, ?_, rfl⟩
      rcases hk' with e | e
      · exact Submodule.mem_sup_left (this 0 e)
      · exact Submodule.mem_sup_right (this 1 e)
    obtain ⟨m, hm, e⟩ := b
    have c := mem_wk_top_zero_of_eq_zero Z O (l - m) fun u hu => by
      have := congrFun e ⟨φ u, (hV u).2 hu⟩
      rw [hr, hr] at this
      simpa [sub_eq_zero] using this.symm
    simpa using Submodule.add_mem _ (Submodule.mem_sup_left c) hm
end
theorem extensionDictionary_holds : ExtensionDictionary := by
  intro p _ Y Z φ _ hφ
  have h1 : Continuous φ := continuous_induced_rng.2 (Z.con.1.congr fun q => (hφ q).symm)
  have h2 : Continuous φ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) h1
  have hk : ∀ e u, MulAut.conjNormal e (φ u) = φ (Z.κ e u) := fun e u => Subtype.ext (by
    rw [MulAut.conjNormal_apply, hφ, hφ, (Z.inn e u).1])
  refine ⟨h1, h2, fun N hN _ => ?_, isProPSurfaceGroup_surfaceSystem_top (sf_comp_mulEquiv φ h1 h2 Y.sf), ⟨fun h V hV => ?_, fun h O => ?_⟩, fun e => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨n, hn⟩ := Y.pro ⟨N.comap φ.toMonoidHom, hN.preimage h1⟩
    exact ⟨n, (Subgroup.index_comap_of_surjective N (f := φ.toMonoidHom) φ.surjective).symm.trans hn⟩
  · exact (chi_pow_smul_conj_condition Z φ hφ h1 h2 ⟨V.comap φ.toMonoidHom, hV.preimage h1⟩ V fun _ => Iff.rfl).1 (h _)
  · exact (chi_pow_smul_conj_condition Z φ hφ h1 h2 O (O.toSubgroup.comap φ.symm.toMonoidHom) fun q => by simp).2 (h _ (O.isOpen.preimage h2))
  · exact actsOnSecondHomologyBy_of_mulEquiv φ h1 (fun _ => rfl) (fun _ => rfl) (hk e) h
  · refine actsOnSecondHomologyBy_of_mulEquiv φ.symm h2 (fun _ => by simp) (fun _ => by simp) (fun x => ?_) h
    obtain ⟨u, rfl⟩ := φ.surjective x
    rw [hk]
    simp
end ProPGrothendieck.SurfaceActionWeightCriterion
