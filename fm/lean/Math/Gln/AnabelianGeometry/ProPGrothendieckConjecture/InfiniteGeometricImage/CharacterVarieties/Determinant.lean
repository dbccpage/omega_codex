import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part06

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule Module
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem l1_cm {h : ℕ} {D : DerivationFamily p h} {g σ ι Q} (P : IsPureInducedAutomorphism ι g σ Q) (d : IsInvariantDerivation D) (x f) : D x (σ f) = σ (D (x ∘ₗ g.toLinearMap) f) := by
  have s : ∀ (r : ℤ_[p]) f, σ (r • f) = r • σ f := fun r f => PadicInt.denseRange_natCast.induction_on r (by
    simp only [smul_eq_C_mul]; exact isClosed_eq (P.1.comp (WithPiTopology.continuous_C.mul continuous_const)) (WithPiTopology.continuous_C.mul continuous_const)) fun n => by simp [Nat.cast_smul_eq_nsmul]
  let S : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] padicIntMvPowerSeries p h := ⟨σ, s⟩
  exact (eq_top_of_isClosed_of_groupElement_mem (LinearMap.eqLocus ((D x).toLinearMap ∘ₗ S) (S ∘ₗ (D (x ∘ₗ g.toLinearMap)).toLinearMap)) (isClosed_eq ((d _).1.comp P.1) (P.1.comp (d _).1)) fun a =>
    show D x (σ _) = σ (D _ _) by rw [P.2.1, (d _).2, (d _).2, s, P.2.1]; rfl).ge (mem_top (x := f))
theorem det_eval_map_eq_det_mul_det {K S : Type} [Field K] {W : Submodule K (S → K)} {n : ℕ} (F : End K W) (b : Fin (n + 1) → W) (y : Fin (n + 1) → S) (o : Matrix.det (.of fun i j => (b i).1 (y j)) ≠ 0) (r : finrank K W = n + 1) :
    Matrix.det (.of fun i j => (F (b i)).1 (y j)) = Matrix.det (.of fun i j => (b i).1 (y j)) * LinearMap.det F := by
  let E : W →ₗ[K] Fin (n + 1) → K := LinearMap.funLeft _ _ y ∘ₗ Submodule.subtype _
  obtain ⟨β, rfl⟩ : ∃ β : Basis (Fin (n + 1)) K W, ⇑β = b := ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank (LinearIndependent.of_comp E (Matrix.linearIndependent_rows_of_det_ne_zero o)) ((Fintype.card_fin _).trans r.symm)⟩
  have := DFunLike.congr_fun ((Matrix.detRowAlternating.compLinearMap E).eq_smul_basis_det β) (F ∘ β)
  rwa [AlternatingMap.smul_apply, β.det_comp, β.det_self, mul_one] at this
variable {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} {X : LayerWithAutomorphism p U} {δ : (Fin (X.r + 1) → U) → padicIntMvPowerSeries p X.h} {c : padicIntMvPowerSeries p X.h} {ev : padicIntMvPowerSeries p X.h →+* ℂ_[p]}
theorem l1_det (L : X.IsPrimitiveVectorWithMultiplier δ c) {z : Fin (X.r + 1) → ContinuousTwistedCocycles X.χ} {a} (k : ∀ y, (Matrix.of fun i j => (z i).1 (y j)).det = a * δ y) {n} (lv : IsPointOfLevel ev n) {y} (o : ev (a * δ y) ≠ 0) (r : finrank ℂ_[p] (ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ)) = X.r + 1) :
    ∃ F : End ℂ_[p] (ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ)), (∀ c, (F c).1 = c.1 ∘ ⇑(X.t ^ p ^ n)) ∧ LinearMap.det F = cb ev X.σ c n := by
  have fx := fun f => DFunLike.congr_fun (eval_comp_pow_prime_pow_eq_self X.pg lv) f
  have ct : ∀ j : ℕ, Continuous ⇑(X.t ^ j) := fun j => j.rec continuous_id fun j i => by rw [pow_succ]; exact i.comp X.ct
  let F : End ℂ_[p] (ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ)) := (LinearMap.funLeft _ _ ⇑(X.t ^ p ^ n)).restrict fun c m => subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp (ct _), fun u v => by
    simp only [LinearMap.funLeft_apply, map_mul (X.t ^ _), (continuous_and_cocycle_of_mem_Zc₂ m).2]
    exact congrArg (_ + · * _) ((congrArg ev (chi_pow_apply _ _)).trans (fx _))⟩
  let b : Fin (X.r + 1) → ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ) := fun i => ⟨ev ∘ (z i).1, subset_span ⟨lv.1.comp (continuous_and_cocycle_of_mem_Zc₂ (z i).2).1, fun u v => by simp [(continuous_and_cocycle_of_mem_Zc₂ (z i).2).2]⟩⟩
  have e : ∀ y, Matrix.det (.of fun i j => (b i).1 (y j)) = ev (a * δ y) := fun y => by rw [← k, RingHom.map_det]; rfl
  refine ⟨F, fun _ => rfl, mul_left_cancel₀ o (.trans (congrArg (· * _) (e y).symm) ((det_eval_map_eq_det_mul_det F b y ((e y).trans_ne o) r).symm.trans ((e (⇑(X.t ^ p ^ n) ∘ y)).trans ?_)))⟩
  rw [delta_pow_comp_eq_prod_mul L, map_mul, map_mul, map_mul, show ev ((X.σ ^ p ^ n) _) = _ from fx _, cb]; ring
theorem l1_of (jt' : JetsDetectFlat) (om : WeightIsUniform) (fb : TorsionPointFibres) (ct : LayerRankCount) (lw : VanishingOrdersAndWeights) : L1 := by
  intro p hp G _ _ _ t₀ pp dn U X δ c D L d
  obtain ⟨r1, rh, -⟩ := ct p G t₀ pp dn U X
  obtain ⟨f, f0, _, fb⟩ := fb p G t₀ pp dn U X
  replace lw := fun B ev n => lw p G t₀ pp dn U X δ c D B ev n L d
  have J := fun B ev => (jt' p X.h).2 D B ev d
  obtain ⟨z, a, a0, -, k⟩ := L.2.2.2.2
  obtain ⟨y₁, n₁⟩ : ∃ y, δ y ≠ 0 := by_contra fun o => not_isUnit_zero (L.2.1 0 fun y => zero_dvd_iff.2 (by_contra fun w => o ⟨y, w⟩))
  have s0 : IsPSaturated (⊥ : Submodule ℤ_[p] (Fin X.h → ℤ_[p])) := fun a m => (smul_eq_zero.1 m).resolve_left (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have q1 : ∀ n : ℕ, (1 : ℝ) < X.Q ^ p ^ n := fun n => one_lt_pow₀ (by exact_mod_cast X.pg.2.2.2.1) (pow_ne_zero _ hp.out.ne_zero)
  have W := om p _ X.ι X.g X.σ X.Q c (f * (a * δ y₁) * .X ⟨0, by omega⟩) (X.Q ^ X.r) (Set.range δ) X.pg (by omega) L.2.2.1 (mul_ne_zero (mul_ne_zero f0 (mul_ne_zero a0 n₁)) (fun e => by simpa using congrArg (coeff (.single ⟨0, by omega⟩ 1)) e))
    (pow_pos (one_pos.trans X.pg.2.2.2.1) _) (fun P w => L.2.1 P fun y => w _ ⟨y, rfl⟩) fun ev n lv => ⟨fun o => by
      rw [map_mul, map_mul] at o
      have r := (fb ev _ ⟨n, lv⟩ rfl).2.2 (left_ne_zero_of_mul (left_ne_zero_of_mul o))
      obtain ⟨F, u, v⟩ := l1_det L k lv (right_ne_zero_of_mul (left_ne_zero_of_mul o)) r
      have := (X.pu ev n _ (fun k => ⟨(X.t ^ p ^ n) k, by rw [MonoidHom.mem_ker, chi_pow_apply, MonoidHom.mem_ker.1 k.2, map_one]⟩) lv rfl fun _ => rfl).2.2
        (fun e => right_ne_zero_of_mul o (by simpa [groupElement_single_eq_one_add_X] using ((level_zero_iff_comp_character_eq_one lv.1).2 e).2 (Pi.single _ 1))) F u
      rw [r, v] at this
      simpa using this, fun o ⟨_, ⟨y, e⟩, w⟩ => by
      simpa [o, pow_right_comm (X.Q : ℝ) X.r] using lw ⊥ ev n s0 lv (by simp) [] y (by simp) (by rwa [jt_single_one, e]) (by simp)⟩
  have M : ∀ B ev n, IsPSaturated B → IsPointOfLevel ev n → (∀ b ∈ B, X.g b ∈ B) → (∀ l y, (∀ x ∈ l, B ≤ LinearMap.ker x) → l.length = (if IsPointOfLevel ev 0 then 1 else 0) → jt ev D l (.single (δ y) 1) = 0) →
      ∀ i l y, (∀ x ∈ l, B ≤ LinearMap.ker x) → l.length = i → jt ev D l (.single (δ y) 1) = 0 := fun B ev n s lv st H i => by
    induction i using Nat.strong_induction_on with | _ i ih
    refine fun l y m e => by_contra fun o => o (H l y m ?_)
    have := lw B ev n s lv st l y m o fun l' y' m' lt => ih _ (e ▸ lt) l' y' m' rfl
    rw [W ev n lv, Rat.cast_pow, pow_right_comm, ← pow_add] at this
    exact add_left_cancel (pow_right_injective₀ (one_pos.trans (q1 n)) (q1 n).ne' this)
  let e₀ : padicIntMvPowerSeries p X.h →+* ℂ_[p] := (zC p).comp constantCoeff
  have l₀ : IsPointOfLevel e₀ 0 := lv_of_one_add_X_pow_eq_one ((AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous.comp (WithPiTopology.continuous_constantCoeff _)) fun i => by simp [e₀]
  have z₀ : ∀ f, e₀ f = 0 ↔ constantCoeff f = 0 := fun f => map_eq_zero_iff _ padicInt_to_padicComplex_injective
  have c₀ : ∀ y, e₀ (δ y) = 0 := fun y => by_contra fun o => by
    have := lw ⊥ e₀ 0 s0 l₀ (by simp) [] y (by simp) (by rwa [jt_single_one]) (by simp)
    rw [W _ _ l₀, Rat.cast_pow, pow_right_comm, ← pow_add, if_pos l₀] at this
    simpa using pow_right_injective₀ (one_pos.trans (q1 0)) (q1 0).ne' this
  refine ⟨fun y => (z₀ _).1 (c₀ y), fun x x0 => by_contra fun o => ?_⟩
  let Y : Set (Dual ℤ_[p] (Fin X.h → ℤ_[p])) := {x | ∀ y, constantCoeff (D x (δ y)) = 0}
  let B := ⨅ x ∈ Y, LinearMap.ker x
  have hB : ∀ a, a ∈ B ↔ ∀ x ∈ Y, x a = 0 := fun a => by simp [B]
  have s : IsPSaturated B := fun a m => (hB _).2 fun x u => by simpa [hp.out.ne_zero] using (hB _).1 m x u
  have fx : ∀ f, e₀ (X.σ f) = e₀ f := fun f => by simpa using DFunLike.congr_fun (eval_comp_pow_prime_pow_eq_self X.pg l₀) f
  have v : ∀ (x : Dual ℤ_[p] (Fin X.h → ℤ_[p])) f, constantCoeff (D x f) = x fun i => constantCoeff (D (.proj i) f) := fun x f => by
    let T : Dual ℤ_[p] (Fin X.h → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] := ⟨⟨fun x => constantCoeff (D x f), by simp⟩, by simp⟩
    refine (congrArg T (show x = ∑ i, x (Pi.single i 1) • LinearMap.proj i from LinearMap.pi_ext' fun i => LinearMap.ext_ring (by simp [Pi.single_apply]))).trans ?_
    rw [map_sum, ← Finset.univ_sum_single (fun i => constantCoeff (D (.proj i) f)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]; rfl
  have := M B e₀ 0 s l₀ (fun b m => (hB _).2 fun x u => (hB _).1 m (x ∘ₗ X.g.toLinearMap) fun y => (z₀ _).1 (by
      have := (z₀ _).2 (u (X.t ∘ y))
      rw [L.2.2.2.1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, fx, c₀, zero_mul, add_zero, l1_cm X.pg d, fx] at this
      exact (mul_eq_zero.1 this).resolve_left (L.2.2.1.map _).ne_zero)) fun l y m e => by
    obtain ⟨x', rfl⟩ := List.length_eq_one_iff.1 (e.trans (if_pos l₀))
    rw [jt_single_one]
    exact (z₀ _).2 ((v _ _).trans (m x' (by simp) ((hB _).2 fun x u => (v _ _).symm.trans (u y))))
  obtain ⟨a, na⟩ := DFunLike.ne_iff.1 x0
  obtain ⟨ev, f, ne⟩ := (J B e₀ s ⟨0, l₀⟩).1 {a} (by simpa using fun m => na ((hB _).1 m x fun y => by_contra fun w => o ⟨y, w⟩))
  obtain ⟨n, lv⟩ := f.1
  refine n₁ ((iwasawaAlgebraBasics_holds p _).2.2.1 _ fun ev' t => (jt_single_one [] _).symm.trans (((J ⊥ ev s0 f.1).2 _).1.1 (fun l m => M ⊥ ev n s0 lv (by simp) (fun l y _ e => ?_) _ l y₁ m rfl) ev' ⟨t, fun b m => by simp [(mem_bot _).1 m, groupElement_zero]⟩))
  obtain rfl := List.length_eq_zero_iff.1 (e.trans (if_neg fun w => ne a (by simp) (by simpa using w.2 a)))
  exact ((J B e₀ s ⟨0, l₀⟩).2 _).1.1 (fun l m => this _ l y m rfl) ev f
end ProPGrothendieck.CharacterVariety
