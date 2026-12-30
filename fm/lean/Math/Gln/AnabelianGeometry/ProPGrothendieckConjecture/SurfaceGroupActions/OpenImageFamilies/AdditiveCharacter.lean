import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.SymplecticAdjoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.OpenSubgroupLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.ContinuousExtension

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SeriesGrowthTranscendence
open scoped Matrix
theorem finrank_range_le_one_of_columns_dependent {C ι : Type} [Field C] [Fintype ι] [DecidableEq ι] (N : Matrix ι ι C) (h : ∀ j k, ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ i, u * N i j + v * N i k = 0) :
    Module.finrank C (Matrix.toLin' N).range ≤ 1 := by
  by_cases h0 : N = 0
  · rw [h0, map_zero, LinearMap.range_zero, finrank_bot]; exact zero_le_one
  obtain ⟨i, j, hj⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! h1
    exact h0 (Matrix.ext h1)
  refine (Submodule.finrank_mono (t := Submodule.span C {N.col j}) ?_).trans (finrank_span_singleton fun e => hj (congrFun e i)).le
  rw [Matrix.range_toLin', Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨u, v, h1, h2⟩ := h j k
  have hv : v ≠ 0 := by
    rintro rfl
    simpa [hj, h1.resolve_right (by simp)] using h2 i
  refine Submodule.mem_span_singleton.2 ⟨-u / v, funext fun l => ?_⟩
  change -u / v * N l j = N l k
  field_simp
  linear_combination -h2 l
section
variable {R : Type} [CommRing R] {g : ℕ}
theorem symplecticForm_smul_left (a : R) (u v : Ix g → R) : sy (a • u) v = a * sy u v := by simp [sy_eq_neg_dotProduct_J_mulVec]
theorem symplecticForm_smul_right (a : R) (u v : Ix g → R) : sy u (a • v) = a * sy u v := by simp [sy_eq_neg_dotProduct_J_mulVec, Matrix.mulVec_smul]
theorem symplecticForm_self (u : Ix g → R) : sy u u = 0 := by simp [sy, mul_comm]
end
theorem mem_span_square_zero_of_symplectic_lie (h1 : ProPGrothendieck.SurfaceActionWeightCriterion.T1) (h2 : ProPGrothendieck.SurfaceActionWeightCriterion.T2) {p g : ℕ} [Fact p.Prime] {H : Type} [Group H] (ρ : H →* Matrix (Ix g) (Ix g) ℤ_[p])
    (hs : ∀ a v w, sy (ρ a *ᵥ v) (ρ a *ᵥ w) = sy v w) (e : Fin (2 * g + 1) → H) (ε : Fin (2 * g + 1) → ℤˣ) (hε : ∏ i, ε i = -1) (he : ρ (List.ofFn e).prod = 1)
    (hr : ∀ n j k, ∃ u v : ℤ_[p], (u ≠ 0 ∨ v ≠ 0) ∧ ∀ i, u * ((ε n : ℤ) • ρ (e n) - 1) i j + v * ((ε n : ℤ) • ρ (e n) - 1) i k = 0)
    (A : Matrix (Ix g) (Ix g) ℚ_[p]) (hA : ∀ v w, sy (A *ᵥ v) w + sy v (A *ᵥ w) = 0) :
    A ∈ Submodule.span ℚ_[p] {N | ∃ N₀ : Matrix (Ix g) (Ix g) ℤ_[p], N₀ * N₀ = 0 ∧ 1 + N₀ ∈ MonoidHom.mrange ρ ∧ N = N₀.map (↑)} := by
  let f : Matrix (Ix g) (Ix g) ℤ_[p] →+* Matrix (Ix g) (Ix g) ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
  have fi : Function.Injective f := Matrix.map_injective Subtype.val_injective
  let F : Matrix (Ix g) (Ix g) ℤ_[p] →+* Module.End ℚ_[p] (Ix g → ℚ_[p]) := (Matrix.toLinAlgEquiv' (R := ℚ_[p])).toRingEquiv.toRingHom.comp f
  have hF : ∀ B v, F B v = f B *ᵥ v := fun _ _ => rfl
  have hq : ∀ a v w, sy (F (ρ a) v) (F (ρ a) w) = sy v w := fun a => preserves_symplecticForm_iff_adjoint_mul_eq_one.2 (by
    have := congrArg f (preserves_symplecticForm_iff_adjoint_mul_eq_one.1 (hs a))
    rw [map_mul, map_one] at this
    exact (congrArg (· * _) (symplecticAdjoint_map _ _)).trans this)
  let τ : ℤˣ × H →* Module.End ℚ_[p] (Ix g → ℚ_[p]) := ⟨⟨fun a => ((a.1 : ℤ) : ℚ_[p]) • F (ρ a.2), by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩
  have hτ : ∀ a v, τ a v = ((a.1 : ℤ) : ℚ_[p]) • F (ρ a.2) v := fun _ _ => rfl
  have e2 : ∀ a : ℤˣ, ((a : ℤ) : ℚ_[p]) * ((a : ℤ) : ℚ_[p]) = 1 := fun a => by rcases Int.units_eq_one_or a with rfl | rfl <;> simp
  have ht : ∀ a v w, sy (τ a v) (τ a w) = sy v w := fun a v w => by rw [hτ, hτ, symplecticForm_smul_left, symplecticForm_smul_right, ← mul_assoc, e2, one_mul, hq]
  obtain ⟨δ, c, k1, k2, k3⟩ := h1 ℚ_[p] g (fun i => τ (ε i, e i)) (fun i => ht _) (fun n => by
    have : τ (ε n, e n) - 1 = Matrix.toLin' (f ((ε n : ℤ) • ρ (e n) - 1)) := by
      change _ = F _
      rw [map_sub, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ_[p]]; rfl
    rw [this]
    refine finrank_range_le_one_of_columns_dependent _ fun j k => ?_
    obtain ⟨u, v, a1, a2⟩ := hr n j k
    exact ⟨u, v, by simpa using a1, fun i => congrArg Subtype.val (a2 i)⟩) (by
    have : (List.ofFn fun i => (ε i, e i)).prod = (-1, (List.ofFn e).prod) := Prod.ext
      (by rw [← hε, ← Fin.prod_ofFn]; exact (map_list_prod (MonoidHom.fst ℤˣ H) _).trans (by rw [List.map_ofFn]; rfl))
      ((map_list_prod (MonoidHom.snd ℤˣ H) _).trans (by rw [List.map_ofFn]; rfl))
    have h3 := map_list_prod τ (List.ofFn fun i => (ε i, e i))
    rw [List.map_ofFn, this] at h3
    refine h3.symm.trans (LinearMap.ext fun v => ?_)
    rw [hτ, he]; simp)
  refine Submodule.span_le.2 ?_ (h2 ℚ_[p] _ g δ c {u | ∃ (b : ℚ_[p]) (a : H), b ≠ 0 ∧ ∀ v, τ (1, a) v = v + (b * sy u v) • u} (fun i => ⟨(k1 i).1, ?_, ?_⟩) k2 k3 A hA)
  · rintro N ⟨u, ⟨b, a, hb, ha⟩, hN⟩
    have k : f (ρ a - 1) = b • N := Matrix.toLin'.injective (LinearMap.ext fun v => by
      have := ha v
      rw [hτ, hF] at this
      simp only [Matrix.toLin'_apply, map_sub, map_one, Matrix.smul_mulVec, hN, smul_smul]
      simpa [sub_eq_iff_eq_add'] using this)
    have k0 : N * N = 0 := Matrix.toLin'.injective (LinearMap.ext fun v => by simp [-Matrix.mulVec_mulVec, hN, symplecticForm_self])
    have : N = b⁻¹ • f (ρ a - 1) := by rw [k, inv_smul_smul₀ hb]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ a - 1, fi (by rw [map_mul, k]; simp [k0]), ⟨a, by simp⟩, rfl⟩)
  · refine ⟨2 * c i, e i * e i, mul_ne_zero two_ne_zero (k1 i).1, fun v => ?_⟩
    rw [← Int.units_mul_self (ε i), ← Prod.mk_mul_mk, map_mul, Module.End.mul_apply, (k1 i).2, (k1 i).2, symplecticForm_add_right, symplecticForm_smul_right, symplecticForm_self]
    module
  · rintro u ⟨b, a, hb, ha⟩
    refine ⟨b, e i * a * (e i)⁻¹, hb, fun v => ?_⟩
    have : ((1, e i * a * (e i)⁻¹) : ℤˣ × H) = (ε i, e i) * (1, a) * (ε i, e i)⁻¹ := by simp
    have h4 : τ (ε i, e i) (τ (ε i, e i)⁻¹ v) = v := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← (k1 i).2, this, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, map_add, map_smul, ← ht (ε i, e i), h4]
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
def surfaceCharacterOfAdditive (l : Y.Q → ℤ_[p]) (h : IsHom p ⊤ l) : Y.ContinuousPadicHom := ⟨MonoidHom.mk' (fun q => .ofAdd (l q)) fun a b => h.2 a trivial b trivial, continuous_ofAdd.comp (continuousOn_univ.1 h.1)⟩
theorem isHom_toAdd_character (l : Y.ContinuousPadicHom) : IsHom p ⊤ fun q => (l.1 q).toAdd := ⟨(continuous_toAdd.comp l.2).continuousOn, fun a _ b _ => by simp⟩
theorem exists_dual_basis_additive_characters (Y : ClosedProPSurfaceGroup p) : ∃ π : Ix Y.g → Y.Q → ℤ_[p], (∀ j, IsHom p ⊤ (π j)) ∧ (∀ i j, π j (Sum.elim Y.a Y.b i) = (1 : Matrix _ _ ℤ_[p]) i j) ∧
    (∀ v : Ix Y.g → ℤ_[p], IsHom p ⊤ fun q => ∑ j, π j q * v j) ∧ ∀ l, IsHom p ⊤ l → ∀ q, l q = ∑ j, π j q * l (Sum.elim Y.a Y.b j) := by
  obtain ⟨π, hπ, he⟩ := ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  have h1 : ∀ i j, π j (Sum.elim Y.a Y.b i) = (1 : Matrix _ _ ℤ_[p]) i j := fun i j => by
    rw [Matrix.one_apply]
    convert he j i
    cases i <;> rfl
  have h2 : ∀ v : Ix Y.g → ℤ_[p], IsHom p ⊤ fun q => ∑ j, π j q * v j := fun v =>
    ⟨continuousOn_finsetSum _ fun j _ => (hπ j).1.mul continuousOn_const, fun a ha b hb => by simp only [(hπ _).2 a ha b hb, add_mul, Finset.sum_add_distrib]⟩
  refine ⟨π, hπ, h1, h2, fun l hl q => ?_⟩
  refine congrFun (Continuous.ext_on (ProPGrothendieck.PadicSimpsonCocycles.dense_closure_of_isProPSurfaceGroup (Sum.elim Y.a Y.b) Y.pro Y.sf) (surfaceCharacterOfAdditive l hl).2 (surfaceCharacterOfAdditive _ (h2 _)).2 (MonoidHom.eqOn_closure ?_)) q
  rintro _ ⟨i, rfl⟩
  change l _ = ∑ j, π j _ * _
  simp [h1, Matrix.one_apply, -Fintype.sum_sum_type]
theorem openness_of_openOfUnipotentElements : ProPGrothendieck.SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → ProPGrothendieck.SurfaceActionWeightCriterion.T1 → ProPGrothendieck.SurfaceActionWeightCriterion.T2 → ProPGrothendieck.SurfaceActionWeightCriterion.OpenOfUnipotentElements → ProPGrothendieck.SurfaceActionWeightCriterion.OO := by
  intro _ h1 h2 h3 p _ Y Z e ε hH hε he hD
  obtain ⟨π, p1, p2, p3, p4⟩ := exists_dual_basis_additive_characters Y
  set x := Sum.elim Y.a Y.b with hx
  have hk : ∀ a l, IsHom p ⊤ l → IsHom p ⊤ fun q => l (Z.κ a q) := fun a l hl =>
    ⟨((continuousOn_univ.1 hl.1).comp ((continuous_kappa_uncurry Z).comp (Continuous.prodMk_right a))).continuousOn, fun a _ b _ => by simp only [map_mul]; exact hl.2 _ trivial _ trivial⟩
  have p5 : ∀ (v : Ix Y.g → ℤ_[p]) i, ∑ j, π j (x i) * v j = v i := fun v i => by simp [p2, Matrix.one_apply, -Fintype.sum_sum_type]
  let ρ : Z.pr.ker →* Matrix (Ix Y.g) (Ix Y.g) ℤ_[p] := ⟨⟨fun a => .of fun i j => π j (Z.κ a.1⁻¹ (x i)), Matrix.ext fun i j => by simp [p2]⟩,
    fun a b => Matrix.ext fun i j => by simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using p4 _ (hk b.1⁻¹ _ (p1 j)) (Z.κ a.1⁻¹ (x i))⟩
  have hρ : ∀ a i j, ρ a i j = π j (Z.κ a.1⁻¹ (x i)) := fun _ _ _ => rfl
  have hs : ∀ a v w, sy (ρ a *ᵥ v) (ρ a *ᵥ w) = sy v w := fun a v w => by
    have := hH a.1⁻¹ _ _ (p3 v) (p3 w)
    rw [MonoidHom.mem_ker.1 (inv_mem a.2), map_one, Units.val_one, one_mul] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← p5 v (.inl i), ← p5 v (.inr i), ← p5 w (.inl i), ← p5 w (.inr i)]; rfl
  have : CompactSpace Z.pr.ker := isCompact_iff_compactSpace.1 (isClosed_eq Z.con.2.2 continuous_const).isCompact
  have hc : Continuous ρ := continuous_pi fun i => continuous_pi fun j => (continuousOn_univ.1 (p1 j).1).comp
    ((continuous_kappa_uncurry Z).comp (continuous_subtype_val.inv.prodMk continuous_const))
  obtain ⟨n, hn⟩ := h3 p Y.g (MonoidHom.mrange ρ) Y.odd (isCompact_range hc).isClosed (by rintro _ ⟨a, rfl⟩; exact hs a)
    (mem_span_square_zero_of_symplectic_lie h1 h2 ρ hs (fun i => ⟨e i, (hD i).1⟩) ε hε (Matrix.ext fun i j => by
      have : ((List.ofFn fun i => (⟨e i, (hD i).1⟩ : Z.pr.ker)).prod : Z.pr.ker).1 = (List.ofFn e).prod :=
        (map_list_prod Z.pr.ker.subtype _).trans (by rw [List.map_ofFn]; rfl)
      rw [hρ, this, ← p2]
      refine (he (surfaceCharacterOfAdditive _ (p1 j)) _).symm.trans ?_
      simp only [map_inv, MulAut.apply_inv_self]; rfl) fun n j k => by
    obtain ⟨D, d1, d2⟩ := (hD n).2
    have q1 : ∀ j, IsHom p ⊤ fun q => (ε n : ℤ) • π j (Z.κ (e n)⁻¹ q) - π j q := fun j =>
      ⟨((hk _ _ (p1 j)).1.zsmul _).sub (p1 j).1, fun a ha b hb => by
        simp only [map_mul, (p1 j).2 _ trivial _ trivial, smul_add]; ring⟩
    have q2 : ∀ j, ∀ d ∈ D, (surfaceCharacterOfAdditive _ (q1 j)).1 d = 1 := fun j d hd => by
      have : π j (Z.κ (e n)⁻¹ (Z.κ (e n) d)) = (ε n : ℤ) • π j (Z.κ (e n)⁻¹ d) := d2 (surfaceCharacterOfAdditive _ (hk (e n)⁻¹ _ (p1 j))) d hd
      change _ - _ = (0 : ℤ_[p])
      rw [← this]; simp
    obtain ⟨u, v, a1, a2⟩ := d1 _ _ fun d hd => ⟨q2 j d hd, q2 k d hd⟩
    refine ⟨u, v, a1, fun i => ?_⟩
    rw [Matrix.sub_apply, Matrix.sub_apply, ← p2, ← p2]
    exact a2 (x i))
  refine ⟨n, fun u v b1 b2 => ?_⟩
  obtain ⟨a, ha⟩ := hn (.of fun i j => π j (Sum.elim u v i)) (fun v w => by
    refine (b1 (surfaceCharacterOfAdditive _ (p3 v)) (surfaceCharacterOfAdditive _ (p3 w))).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← p5 v (.inl i), ← p5 v (.inr i), ← p5 w (.inl i), ← p5 w (.inr i)]; rfl) fun i j => by
    rw [Matrix.sub_apply, ← p2]
    have := b2 (surfaceCharacterOfAdditive _ (p1 j))
    simp only [map_div, toAdd_div] at this
    rcases i with i | i
    exacts [(this i).1, (this i).2]
  have k : ∀ (l : Y.ContinuousPadicHom) i, l.1 (Z.κ a.1⁻¹ (x i)) = l.1 (Sum.elim u v i) := fun l i =>
    (p4 _ (isHom_toAdd_character l) _).trans ((Finset.sum_congr rfl fun j _ => by rw [← hρ, ha]; rfl).trans (p4 _ (isHom_toAdd_character l) _).symm)
  exact ⟨a.1⁻¹, inv_mem a.2, fun l i => ⟨k l (.inl i), k l (.inr i)⟩⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
