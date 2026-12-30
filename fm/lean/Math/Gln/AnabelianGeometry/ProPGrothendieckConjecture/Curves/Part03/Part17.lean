import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Module Module.End ProPGrothendieck.IR
section
variable {K V W : Type} [NormedField K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
theorem not_hasEigenvalue_iff_surjective_sub_smul (A : End K V) (c : K) : ¬ A.HasEigenvalue c ↔ ∀ v, ∃ u, A u - c • u = v := by
  rw [hasEigenvalue_iff, not_not, eigenspace_def, LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
  rfl
theorem finiteDimensional_linearMap_space : FiniteDimensional K (V →ₗ[K] W) := inferInstance
theorem hasEigenvalue_of_hasEigenvalue_quotient (A : End K V) (B : End K W) (q : V →ₗ[K] W) (s : Function.Surjective q) (e : ∀ v, B (q v) = q (A v)) {c : K} (h : B.HasEigenvalue c) : A.HasEigenvalue c := by
  by_contra n
  refine (not_hasEigenvalue_iff_surjective_sub_smul B c).2 (fun w => ?_) h
  obtain ⟨v, rfl⟩ := s w
  obtain ⟨u, rfl⟩ := (not_hasEigenvalue_iff_surjective_sub_smul A c).1 n v
  exact ⟨q u, by rw [e, map_sub, map_smul]⟩
theorem norm_eigenvalue_sub_one_lt_one_on_linearMap [IsUltrametricDist K] [IsAlgClosed K] (A : End K V) (B : End K W) (T : End K (V →ₗ[K] W)) (e : ∀ f v, T f v = B (f (A v))) (hA : ∀ c, A.HasEigenvalue c → ‖c - 1‖ < 1)
    (hB : ∀ c, B.HasEigenvalue c → ‖c - 1‖ < 1) (c : K) (h : T.HasEigenvalue c) : ‖c - 1‖ < 1 := by
  have : Nontrivial (T.eigenspace c) := Submodule.nontrivial_iff_ne_bot.2 (hasEigenvalue_iff.1 h)
  have k : ∀ f ∈ T.eigenspace c, ∀ v, B (f (A v)) = c • f v := fun f m v => (e f v).symm.trans (DFunLike.congr_fun (mem_eigenspace_iff.1 m) v)
  have hL : ∀ f ∈ T.eigenspace c, LinearMap.llcomp K V W W B f ∈ T.eigenspace c := fun f m => mem_eigenspace_iff.2 (LinearMap.ext fun v => by
    rw [e]
    show B (B (f (A v))) = c • B (f v)
    rw [k f m, map_smul])
  obtain ⟨β, hβ⟩ := exists_eigenvalue ((LinearMap.llcomp K V W W B).restrict hL)
  obtain ⟨⟨f, hf⟩, h1⟩ := hβ.exists_hasEigenvector
  have e1 : ∀ v, B (f v) = β • f v := DFunLike.congr_fun (congrArg Subtype.val h1.apply_eq_smul)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := not_forall.1 fun z => h1.2 (Subtype.ext (LinearMap.ext z))
  have b := hB β (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 (e1 v), hv⟩)
  have b0 : β ≠ 0 := by
    rintro rfl
    simp at b
  have a := hA (c / β) (by_contra fun n => by
    obtain ⟨u, rfl⟩ := (not_hasEigenvalue_iff_surjective_sub_smul A _).1 n v
    refine hv (smul_right_injective W b0 ?_)
    simp only [map_sub, map_smul, smul_sub, smul_smul, smul_zero]
    rw [← e1, k f hf, mul_div_cancel₀ _ b0, sub_self])
  rw [show c - 1 = (c / β - 1) * (β - 1) + ((c / β - 1) + (β - 1)) by field_simp; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)))
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a b.le
end
section
variable {R Q V N : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Group Q] [TopologicalSpace Q] [Group V] [TopologicalSpace V] [Group N]
theorem comp_mem_Zc_of_mulHomClass {F : Type} [FunLike F V Q] [MulHomClass F V Q] {ψ : Q →* R} {ψ' : V →* R} (k : F) (ck : Continuous k) (e : ∀ y, ψ (k y) = ψ' y) {c : Q → R} (m : c ∈ ContinuousTwistedCocycles ψ) : c ∘ k ∈ ContinuousTwistedCocycles ψ' :=
  Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp ck, fun u v => by simp only [Function.comp, map_mul, (continuous_and_cocycle_of_mem_Zc₂ m).2, e]⟩
def cocycleRepresentation (φ : N →* MulAut Q) (ψ : Q →* R) (cφ : ∀ n, Continuous (φ n)) (e : ∀ n y, ψ (φ n y) = ψ y) : Representation R N (ContinuousTwistedCocycles ψ) where
  toFun n := (LinearMap.funLeft R R (φ n⁻¹)).restrict fun _ => comp_mem_Zc_of_mulHomClass _ (cφ _) (e _)
  map_one' := by ext c y; simp
  map_mul' u v := by ext c y; simp
omit [TopologicalSpace Q] in
theorem mulAut_mem_commutator (k : MulAut Q) {y : Q} (m : y ∈ commutator Q) : k y ∈ commutator Q :=
  (Subgroup.characteristic_iff_le_comap.1 inferInstance k) m
end
section
variable {p : ℕ} [Fact p.Prime] {Q N : Type} [Group Q] [TopologicalSpace Q] [Group N]
def cocycleEigenvaluesNearOne (φ : N →* MulAut Q) (r : ℕ) (ψ : Q →* ℂ_[p]) : Prop := FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles ψ) ≤ r ∧ (∀ n y, ψ (φ n y) = ψ y) ∧
  ∀ n, ∀ c ∈ ContinuousTwistedCocycles ψ, c ≠ 0 → ∀ t : ℂ_[p], c ∘ φ n = t • c → ‖t - 1‖ < 1
theorem exists_action_eigenvalue_near_one_fixed_iff_key {r : ℕ} (φ : N →* MulAut Q) (cφ : ∀ n, Continuous (φ n)) {ψ ψ' : Q →* ℂ_[p]} (g : cocycleEigenvaluesNearOne φ r ψ) (g' : cocycleEigenvaluesNearOne φ r ψ') (κ : MulAut Q) (cκ : Continuous κ) (e : ∀ y, ψ (κ y) = ψ' y) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ_[p] W) (_ : FiniteDimensional ℂ_[p] W) (τ : N →* End ℂ_[p] W) (w : W), finrank ℂ_[p] W ≤ r * r ∧ (∀ u c, (τ u).HasEigenvalue c → ‖c - 1‖ < 1) ∧
      ∀ u, τ u w = w ↔ ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator Q, c (κ (φ u y)) = c (φ u (κ y)) := by
  have ev : ∀ {ψ : Q →* ℂ_[p]} (g : cocycleEigenvaluesNearOne φ r ψ) u c, HasEigenvalue (cocycleRepresentation φ ψ cφ g.2.2.1 u) c → ‖c - 1‖ < 1 := fun g u c h => by
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact g.2.2.2 u⁻¹ v v.2 (fun z => hv.2 (Subtype.ext z)) c (congrArg Subtype.val hv.apply_eq_smul)
  have := g.1
  have := g'.1
  let S : Submodule ℂ_[p] (ContinuousTwistedCocycles ψ') :=
    { carrier := {c | ∀ y ∈ commutator Q, c.1 y = 0}
      add_mem' := fun a b y m => by simp [a y m, b y m]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ a y m => by simp [a y m] }
  let σ := (cocycleRepresentation φ ψ' cφ g'.2.2.1).quotient S fun n c a y m => a _ (mulAut_mem_commutator _ m)
  refine ⟨ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ' ⧸ S, inferInstance, inferInstance, finiteDimensional_linearMap_space, (cocycleRepresentation φ ψ cφ g.2.2.1).linHom σ,
    S.mkQ ∘ₗ (LinearMap.funLeft _ _ κ).restrict fun _ => comp_mem_Zc_of_mulHomClass _ cκ e, ?_, fun u => norm_eigenvalue_sub_one_lt_one_on_linearMap _ (σ u) _ (fun _ _ => rfl) (ev g u⁻¹) fun c h => ev g' u c (hasEigenvalue_of_hasEigenvalue_quotient _ _ S.mkQ S.mkQ_surjective (fun _ => rfl) h), fun u => ?_⟩
  · rw [finrank_linearMap]
    exact Nat.mul_le_mul g.2.1 (S.finrank_quotient_le.trans g'.2.1)
  · rw [LinearMap.ext_iff, Subtype.forall]
    refine forall₂_congr fun c m => (Submodule.Quotient.eq S).trans ?_
    show (∀ y ∈ commutator Q, c (φ u⁻¹⁻¹ (κ (φ u⁻¹ y))) - c (κ y) = 0) ↔ _
    refine ⟨fun h y m => ?_, fun h y m => ?_⟩
    · simpa using (sub_eq_zero.1 (h _ (mulAut_mem_commutator (φ u) m))).symm
    · exact sub_eq_zero.2 (by simpa using (h _ (mulAut_mem_commutator (φ u⁻¹) m)).symm)
end
open Filter Topology MvPowerSeries ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology
theorem exists_continuous_hom_of_trivial_cocycle {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} (e : ∀ y, ψ y = 1) {c : V → R} (m : c ∈ ContinuousTwistedCocycles ψ) :
    ∃ l : V →* Multiplicative R, Continuous l ∧ ∀ y, (l y).toAdd = c y :=
  ⟨.mk' (fun y => .ofAdd (c y)) fun u v => by rw [(continuous_and_cocycle_of_mem_Zc₂ m).2, e, one_mul, ofAdd_add], (continuous_and_cocycle_of_mem_Zc₂ m).1, fun _ => rfl⟩
theorem mu_eq_sum_elim_mul {R : Type} [CommRing R] {h : ℕ} (Y w : Fin h ⊕ Fin h → R) : SurfaceGroupOuterActions.mu Y w = ∑ j, j.elim (fun i => -Y (.inr i)) (fun i => Y (.inl i)) * w j := by
  simp only [SurfaceGroupOuterActions.mu, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem exists_continuous_ringHom_comp_eq_character : ForallSurfaceLayer fun p _ _ _ _ _ O h _ χ => ∀ ψ : O →* ℂ_[p], Continuous ψ → ∃ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ev.toMonoidHom.comp χ = ψ := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ cr u ψ c
  obtain ⟨ev, k, e⟩ := (foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u).2.2.1 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp c)
  exact ⟨(TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev, TrivSqZeroExt.continuous_fst.comp k, MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e y)⟩
theorem cocycle_ext_generators_and_eigenvalue_near_one : ForallSurfaceLayer fun p _ _ _ _ _ O _ x _ => ∀ ψ : O →* ℂ_[p], Continuous ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, (c ∘ x = 0 → c = 0) ∧ ∀ (z : _ → O) t,
    (∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (z i) = l (x i)) → (∀ i, c (z i) = t * c (x i)) → c ≠ 0 → ‖t - 1‖ < 1 := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ cr u ψ cψ c m
  classical
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨ev, k, rfl⟩ := exists_continuous_ringHom_comp_eq_character p Q g a b G hp pp sf inn hG O h x χ cr u ψ cψ
  have a1 : c ∘ x = 0 → c = 0 := fun e => funext fun y => by
    obtain ⟨α, hα, -⟩ := f1 y
    rw [hα _ ev k c m]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun e i)
  refine ⟨a1, fun z t hl e c0 => ?_⟩
  obtain ⟨j₀, n0⟩ := Function.ne_iff.1 (mt a1 c0)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c (x i)‖) ⟨j₀, Finset.mem_univ _⟩
  have po : 0 < ‖c (x i)‖ := (norm_pos_iff.2 n0).trans_le (hi j₀ (Finset.mem_univ _))
  obtain ⟨α, hα, -⟩ := f1 (z i)
  have cc := WithPiTopology.continuous_constantCoeff (σ := Fin h ⊕ Fin h) (R := ℤ_[p])
  have a2 : ∀ j, constantCoeff (α j - if i = j then 1 else 0) = 0 := fun j => by
    obtain ⟨d, md, ed⟩ := (f2 _ constantCoeff cc (Pi.single j 1)).1 (by simp [SurfaceGroupOuterActions.mu])
    obtain ⟨l, cl, el⟩ := exists_continuous_hom_of_trivial_cocycle (fun y => by
      obtain ⟨β, -, hβ⟩ := f1 y
      have := congrArg constantCoeff hβ
      simp only [map_sum, map_mul, constantCoeff_X, mul_zero, Finset.sum_const_zero, map_sub, map_one] at this
      exact (sub_eq_zero.1 this.symm)) md
    have ed' : ∀ i, d (x i) = if i = j then 1 else 0 := fun i => (congrFun ed i).trans (Pi.single_apply _ _ _)
    have := hα _ constantCoeff cc d md
    rw [← el, hl l cl, el] at this
    simp only [ed', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [map_sub, ← this]
    split_ifs <;> simp
  have a3 : (t - 1) * c (x i) = ∑ j, ev (α j - if i = j then 1 else 0) * c (x j) := by
    rw [sub_mul, ← e, hα _ ev k c m]
    simp [sub_mul, apply_ite ev, -Fintype.sum_sum_type]
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j => ev (α j - if i = j then 1 else 0) * c (x j)
  have a4 : ‖ev (α j - if i = j then 1 else 0)‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map k (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (a2 j)))
  rw [← a3, norm_mul, norm_mul] at hj
  exact (le_of_mul_le_mul_right (hj.trans (mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _))) po).trans_lt a4
theorem cocycle_eq_of_forall_character_in_ball (dn : CharacterBallsDense) : ForallSurfaceLayer fun p _ _ _ _ _ O _ _ _ => ∀ R, ContainsCharacterBall p R → ∀ z z' : O, (∀ l : O →* Multiplicative ℂ_[p], l z = l z') → (∀ ψ : O →* ℂ_[p], Continuous ψ → R ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, c z = c z') →
    ∀ ψ : O →* ℂ_[p], Continuous ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, c z = c z' := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ cr u R bl z z' hl hR ψ cψ c m
  classical
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨ev, k, rfl⟩ := exists_continuous_ringHom_comp_eq_character p Q g a b G hp pp sf inn hG O h x χ cr u ψ cψ
  obtain ⟨α, hα, -⟩ := f1 z
  obtain ⟨α', hα', -⟩ := f1 z'
  let ν : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h := Sum.elim (fun i => -X (.inr i)) fun i => X (.inl i)
  have hν : ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) w, SurfaceGroupOuterActions.mu (ev ∘ X) w = ∑ j, ev (ν j) * w j := fun ev w => (mu_eq_sum_elim_mul _ _).trans (Finset.sum_congr rfl fun j _ => by cases j <;> simp [ν])
  have df : ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c z - c z' = ∑ i, ev (α i - α' i) * c (x i) := fun ev k c m => by
    rw [hα _ ev k c m, hα' _ ev k c m]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  have ko : ∀ i j, (α i - α' i) * ν j - (α j - α' j) * ν i = 0 := fun i j => dn p Q g a b G hp pp sf inn hG O h x χ cr u R _ bl fun ev k r _ => by
    have s : ∀ f : _ → ℂ_[p], ∑ s, f s * (Pi.single i (ev (ν j)) - Pi.single j (ev (ν i)) : _ → ℂ_[p]) s = f i * ev (ν j) - f j * ev (ν i) := fun f => by
      simp [mul_sub, Pi.single_apply, -Fintype.sum_sum_type]
    obtain ⟨d, md, ed⟩ := (f2 _ ev k _).1 ((hν ev _).trans ((s _).trans (by ring)))
    have := df ev k d md
    rw [hR _ (k.comp u.2.2.1) r d md, sub_self] at this
    rw [map_sub, map_mul, map_mul, ← s fun i => ev (α i - α' i), ← ed]
    exact this.symm
  by_cases n : ∀ j, ev (ν j) = 0
  · obtain ⟨l, -, el⟩ := exists_continuous_hom_of_trivial_cocycle (fun y => by
      obtain ⟨β, -, hβ⟩ := f1 y
      have X0 : ∀ j, ev (X j) = 0 := by
        rintro (j | j)
        exacts [n (.inr j), by simpa [ν] using n (.inl j)]
      have := congrArg ev hβ
      simp only [map_sum, map_mul, X0, mul_zero, Finset.sum_const_zero, map_sub, map_one] at this
      exact (sub_eq_zero.1 this.symm)) m
    rw [← el, hl, el]
  · obtain ⟨j, hj⟩ := not_forall.1 n
    have z0 := (hν ev _).symm.trans ((f2 _ ev k _).2 ⟨c, m, rfl⟩)
    refine sub_eq_zero.1 ((mul_eq_zero_iff_left hj).1 ?_)
    rw [df ev k c m, ← mul_zero (ev (α j - α' j)), ← z0, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg ev (ko i j)
    rw [map_sub, map_mul, map_mul, map_zero] at this
    simp only [Function.comp]
    linear_combination c (x i) * this
theorem smoothCharacterLemma_of_smoothVectorsLemma (dn : CharacterBallsDense) (sv : SmoothVectorsLemma) : SmoothCharacterLemma := by
  intro p _ Y A D _ _ _ _ _ _ _ ρ ρ' i cρ cρ' ci e _ bl
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  have hG : ∀ k ∈ (MulAut.conj : Y.Q →* _).range, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨q, rfl⟩
    exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
  obtain ⟨h, x, χ, uv⟩ := universalStatement_holds p Y.Q Y.g Y.a Y.b _ Y.odd pp Y.sf le_rfl hG ⊤ isOpen_univ
  have cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup (⊤ : Subgroup Y.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  have fa := cocycle_ext_generators_and_eigenvalue_near_one p Y.Q Y.g Y.a Y.b _ Y.odd pp Y.sf le_rfl hG ⊤ h x χ cr uv
  have fb := cocycle_eq_of_forall_character_in_ball dn p Y.Q Y.g Y.a Y.b _ Y.odd pp Y.sf le_rfl hG ⊤ h x χ cr uv
  have c1 : ∀ a, Continuous (ρ a) := fun a => cρ.comp (Continuous.prodMk_right a)
  have c2 : ∀ a, Continuous (ρ' a) := fun a => cρ'.comp (Continuous.prodMk_right a)
  let ε : Y.Q →* (⊤ : Subgroup Y.Q) := (MonoidHom.id _).codRestrict ⊤ fun _ => trivial
  have cε : Continuous ε := continuous_id.subtype_mk _
  let N : Subgroup D :=
    { carrier := {d | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (ρ (i d) y) = l y}
      one_mem' := fun _ _ _ => by simp
      mul_mem' := fun u v l c y => by rw [map_mul, map_mul, MulAut.mul_apply, u l c, v l c]
      inv_mem' := fun u l c y => by rw [← u l c]; simp }
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_of_closure_subset fun d hd l c y => closure_minimal (s := N) (t := {d | l (ρ (i d) y) = l y}) (fun _ n => n l c y)
    (isClosed_eq (c.comp (cρ.comp (ci.prodMk continuous_const))) continuous_const) hd))
  let φ : N →* MulAut Y.Q := (ρ.comp i).comp N.subtype
  have gd : ∀ ψ : Y.Q →* ℂ_[p], Continuous ψ → (∀ n y, ψ (φ n y) = ψ y) → cocycleEigenvaluesNearOne φ (Fintype.card (Fin h ⊕ Fin h)) ψ := fun ψ cψ s => by
    have f := fun c (m : c ∈ ContinuousTwistedCocycles ψ) => fa (ψ.comp (Subgroup.subtype ⊤)) (cψ.comp continuous_subtype_val) _ (comp_mem_Zc_of_mulHomClass (Subgroup.subtype ⊤) continuous_subtype_val (fun _ => rfl) m)
    have j : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun j => (x j : Y.Q)) ∘ₗ (ContinuousTwistedCocycles ψ).subtype) :=
      (injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (funext fun y => congrFun ((f c c.2).1 z) (ε y))
    exact ⟨.of_injective _ j, (LinearMap.finrank_le_finrank_of_injective j).trans_eq (Module.finrank_fintype_fun_eq_card _), s, fun n c m c0 t k =>
      (f c m).2 (fun j => ε (φ n (x j))) t (fun l cl j => n.2 (l.comp ε) (cl.comp cε) _) (fun j => congrFun k _) fun z => c0 (funext fun y => congrFun z (ε y))⟩
  obtain ⟨m, m0, hm⟩ := sv p (Fintype.card (Fin h ⊕ Fin h) * Fintype.card (Fin h ⊕ Fin h))
  refine ⟨m, m0, fun P hP u hu a κ hκ ψ cψ c mc y my => ?_⟩
  obtain ⟨v, hv, rfl⟩ : u ∈ Subgroup.map φ ⁅Subgroup.closure (Set.range fun u : N => u ^ m), Subgroup.closure (Set.range fun u : N => u ^ m)⁆ := by
    have : P ≤ (Subgroup.closure (Set.range fun u : N => u ^ m)).map φ := by
      rw [hP, MonoidHom.map_closure]
      refine Subgroup.closure_mono ?_
      rintro _ ⟨_, ⟨⟨d, rfl⟩, k⟩, rfl⟩
      exact ⟨_, ⟨⟨d, k⟩, rfl⟩, map_pow φ _ _⟩
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono this this hu
  let t : (⊤ : Subgroup Y.Q) →* Y.Q := (ρ a).toMonoidHom.comp (Subgroup.subtype ⊤)
  have ct : Continuous t := (c1 a).comp continuous_subtype_val
  let s : Y.Q →* (⊤ : Subgroup Y.Q) := ε.comp (ρ a⁻¹).toMonoidHom
  let s' : Y.Q →* (⊤ : Subgroup Y.Q) := ε.comp (ρ' a⁻¹).toMonoidHom
  have cs : Continuous s := cε.comp (c1 _)
  have cs' : Continuous s' := cε.comp (c2 _)
  have ts : ∀ y, t (s y) = y := fun y => show ρ a (ρ a⁻¹ y) = y by simp
  have st : ∀ y, s (t y) = y := fun y => Subtype.ext (show ρ a⁻¹ (ρ a y) = y by simp)
  rw [← ts (κ _), ← ts (φ v (κ y))]
  refine fb (fun θ => ActionPairRelation ⊤ θ ρ ρ' ∧ ∃ l : _ →* Multiplicative ℤ_[p], Continuous l ∧ ∀ y z, l y = l z → θ y = θ z) ?_ _ _ (fun l => ?_) (fun θ cθ ⟨ak, l, cl, hl⟩ d md => ?_)
    (ψ.comp t) (cψ.comp ct) _ (comp_mem_Zc_of_mulHomClass t ct (fun _ => rfl) mc)
  · obtain ⟨l₀, k, c0, b⟩ := bl
    exact ⟨l₀, k, c0, fun l cl n => (b l cl n).mono fun _ ⟨θ, ψ, b1, b2, b3⟩ => ⟨θ, ψ, b1, b2, b3, l, cl, fun y z q => by rw [b2, b2, q]⟩⟩
  · exact (Abelianization.commutator_subset_ker (l.comp s) (mulAut_mem_commutator _ (mulAut_mem_commutator _ my))).trans (Abelianization.commutator_subset_ker (l.comp s) (mulAut_mem_commutator _ (mulAut_mem_commutator _ my))).symm
  have cκ : Continuous κ := by
    rw [hκ, ← map_inv]
    exact (c1 a).comp (c2 _)
  obtain ⟨W, _, _, _, τ, w, w1, w2, w3⟩ := exists_action_eigenvalue_near_one_fixed_iff_key φ (fun _ => c1 _) (gd (θ.comp s) (cθ.comp cs) fun n y => hl _ _ (n.2 (l.comp s) (cl.comp cs) y))
    (gd (θ.comp s') (cθ.comp cs') fun n y => hl _ _ (n.2 (l.comp s') (cl.comp cs') y)) κ cκ fun y => congrArg θ (Subtype.ext (show ρ a⁻¹ (κ y) = ρ' a⁻¹ y by simp [hκ]))
  let U : Subgroup N :=
    { carrier := {u | τ u w = w}
      one_mem' := by simp
      mul_mem' := fun {u v} (a : τ u w = w) (b : τ v w = w) => show τ (u * v) w = w by rw [map_mul, Module.End.mul_apply, b, a]
      inv_mem' := fun {u} (a : τ u w = w) => show τ u⁻¹ w = w by rw [← congrArg (τ u⁻¹) a, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have o : (U : Set N) ∈ 𝓝 1 := by
    have k : Tendsto (fun n : N => a⁻¹ * i n * a) (𝓝 1) (𝓝 1) := (show Continuous fun n : N => a⁻¹ * i n * a by fun_prop).tendsto' _ _ (by simp)
    filter_upwards [k.eventually ak] with n q
    refine (w3 n).2 fun c mc y my => ?_
    have en : ρ' (i n) = φ n := (DFunLike.congr_fun e n.1).symm
    rw [← ts (κ _), ← ts (φ n (κ y))]
    refine (q _ (comp_mem_Zc_of_mulHomClass t ct (fun y => congrArg θ (st y)) mc) (s' y) _ _ ?_ ?_ ?_).symm
    · show ρ a⁻¹ (ρ (i n) (κ y)) = ρ _ (ρ' a⁻¹ y)
      simp [hκ]
    · show ρ a⁻¹ (κ (φ n y)) = ρ' _ (ρ' a⁻¹ y)
      simp [hκ, en]
    · exact congrArg Units.val (Abelianization.commutator_subset_ker (θ.comp s).toHomUnits (mulAut_mem_commutator _ (mulAut_mem_commutator _ my)))
  have := U.quotient_finite_of_isOpen (U.isOpen_of_mem_nhds o)
  exact (w3 v).1 (hm N W τ U w w1 U.finiteIndex_of_finite_quotient.1 (fun _ => id) w2 _ rfl v hv) _ (comp_mem_Zc_of_mulHomClass s cs (fun _ => rfl) md) y my
end ProPGrothendieck.CurveTowers
