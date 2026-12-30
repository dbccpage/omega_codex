import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Determinant

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule Module Matrix
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {D : DerivationFamily p h} {g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])} {σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h} {ι : ℂ_[p] →+* ℂ} {Q : ℚ}
theorem foldr_derivation_mul_sub_mem_span (u : padicIntMvPowerSeries p h) (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) : (fun f => l.foldr (D ·) (u * f) - u * l.foldr (D ·) f) ∈ span (padicIntMvPowerSeries p h) {g | ∃ l', l' ⊆ l ∧ l'.length < l.length ∧ g = fun f => l'.foldr (D ·) f} := by
  induction l with
  | nil => simp only [List.foldr_nil, sub_self]; exact Submodule.zero_mem _
  | cons x l i =>
  have k : ∀ r ∈ span (padicIntMvPowerSeries p h) {g | ∃ l', l' ⊆ l ∧ l'.length < l.length ∧ g = fun f => l'.foldr (D ·) f}, ∀ I, I = span (padicIntMvPowerSeries p h) {g | ∃ l', l' ⊆ x :: l ∧ l'.length < (x :: l).length ∧ g = fun f => l'.foldr (D ·) f} → r ∈ I ∧ D x ∘ r ∈ I := fun r m I e => by
    induction m using span_induction with
    | mem r m => obtain ⟨l', a, b, rfl⟩ := m; exact e ▸ ⟨subset_span ⟨l', List.subset_cons_of_subset _ a, b.trans (Nat.lt_succ_self _), rfl⟩, subset_span ⟨x :: l', List.cons_subset_cons _ a, Nat.succ_lt_succ b, rfl⟩⟩
    | zero => exact ⟨I.zero_mem, by convert I.zero_mem; exact funext fun _ => map_zero _⟩
    | add _ _ _ _ a b => exact ⟨I.add_mem a.1 b.1, by convert I.add_mem a.2 b.2; exact funext fun _ => map_add _ _ _⟩
    | smul c _ _ a => exact ⟨I.smul_mem _ a.1, by convert I.add_mem (I.smul_mem c a.2) (I.smul_mem (D x c) a.1); exact funext fun _ => by simp [mul_comm]⟩
  convert Submodule.add_mem _ (k _ i _ rfl).2 (smul_mem _ (D x u) (subset_span ⟨l, List.subset_cons_self _ _, Nat.lt_succ_self _, rfl⟩)) using 1
  funext f
  simp only [List.foldr_cons, map_sub, Derivation.leibniz, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Function.comp_apply]; ring
theorem jt_mapDomain (φ l) (F : padicIntMvPowerSeries p h →₀ ℂ_[p]) : jt ev D l (F.mapDomain φ) = F.sum fun f c => c * ev (l.foldr (D ·) (φ f)) := Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_mul _ _ _
theorem jet_mapDomain_mul_eq (u : padicIntMvPowerSeries p h) {F} {l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))} (z : ∀ l', l' ⊆ l → l'.length < l.length → jt ev D l' F = 0) : jt ev D l (F.mapDomain (u * ·)) = ev u * jt ev D l F := by
  have : ∀ r ∈ span (padicIntMvPowerSeries p h) {g | ∃ l', l' ⊆ l ∧ l'.length < l.length ∧ g = fun f => l'.foldr (D ·) f}, (F.sum fun f c => c * ev (r f)) = 0 := fun r m => by
    induction m using span_induction with
    | mem r m => obtain ⟨l', a, b, rfl⟩ := m; exact z l' a b
    | zero => simp
    | add _ _ _ _ a b => simp [mul_add, Finsupp.sum_add, a, b]
    | smul c _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (ev c), ← Finsupp.mul_sum, a, mul_zero]
  simpa only [jt_mapDomain, map_sub, mul_sub, Finsupp.sum_sub, map_mul, mul_left_comm _ (ev u), ← Finsupp.mul_sum, sub_eq_zero] using! this _ (foldr_derivation_mul_sub_mem_span u l)
theorem foldr_derivation_pow_comm (P : IsPureInducedAutomorphism ι g σ Q) (d : IsInvariantDerivation D) (j : ℕ) (f) (l : List _) : l.foldr (D ·) ((σ ^ j) f) = (σ ^ j) ((l.map (· ∘ₗ (g ^ j).toLinearMap)).foldr (D ·) f) := by
  have k : ∀ x f, D x ((σ ^ j) f) = (σ ^ j) (D (x ∘ₗ (g ^ j).toLinearMap) f) := j.rec (fun _ _ => rfl) fun j i x f => by
    rw [pow_succ, pow_succ]; exact (i _ _).trans (congrArg _ (l1_cm P d _ _))
  exact l.rec rfl fun x l i => by rw [List.foldr_cons, i, k]; rfl
theorem dual_eq_sum_smul_proj (x : Dual ℤ_[p] (Fin h → ℤ_[p])) : x = ∑ i, x (Pi.single i 1) • LinearMap.proj i := LinearMap.pi_ext' fun i => LinearMap.ext_ring (by simp [Pi.single_apply])
theorem characterVarietyRange_sl (f) : ∀ (i : ℕ) (x : Fin i → Dual ℤ_[p] (Fin h → ℤ_[p])) j s, (List.ofFn (Function.update x j s)).foldr (D ·) f = ∑ m, s (Pi.single m 1) • (List.ofFn (Function.update x j (.proj m))).foldr (D ·) f
  | 0, _, j, _ => j.elim0
  | i + 1, x, j, s => by
    rw [← Fin.cons_self_tail x]
    refine j.cases ?_ fun j => ?_
    · simp only [Fin.update_cons_zero, List.ofFn_cons, List.foldr_cons]
      generalize List.foldr _ _ _ = f
      let T : Dual ℤ_[p] (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] padicIntMvPowerSeries p h := ⟨⟨fun x => D x f, by simp⟩, by simp⟩
      exact (congrArg T (dual_eq_sum_smul_proj s)).trans (by simp only [map_sum, map_smul]; rfl)
    · simp only [← Fin.cons_update, List.ofFn_cons, List.foldr_cons]
      rw [characterVarietyRange_sl f i, map_sum]; simp
theorem wg_symm_range_mulVecLin (P : IsPureInducedAutomorphism ι g σ Q) {N : ℕ} (n0 : 0 < N) {Y : Type} (κ : Y → Dual ℤ_[p] (Fin h → ℤ_[p])) (ρ : Y ≃ Y) (e : ∀ x, κ (ρ x) = κ x ∘ₗ (g ^ N).toLinearMap) :
    IsWeightFunctionSpace ι ρ.symm (Q ^ N)⁻¹ (LinearMap.range (Matrix.of fun x m => zC p (κ x (Pi.single m 1))).mulVecLin) := by
  generalize hA : (Matrix.of fun x m => zC p (κ x (Pi.single m 1))) = A
  obtain ⟨M, hM⟩ : ∃ M, M = (LinearMap.toMatrix' g.toLinearMap).map (zC p) := ⟨_, rfl⟩
  have k : ∀ w, (A *ᵥ w) ∘ ρ = A *ᵥ (M ^ N *ᵥ w) := fun w => by
    have : M ^ N = (LinearMap.toMatrix' (g ^ N).toLinearMap).map (zC p) := by
      rw [hM, ← RingHom.mapMatrix_apply, ← map_pow]; exact congrArg _ ((map_pow LinearMap.toMatrixAlgEquiv' _ _).symm.trans (congrArg _ (map_pow LinearEquiv.automorphismGroup.toLinearMapMonoidHom g N).symm))
    rw [mulVec_mulVec, this, ← hA]
    refine funext fun x => congrArg (· ⬝ᵥ w) (funext fun m => ?_)
    simp only [of_apply, mul_apply, map_apply, e, ← map_mul, ← map_sum, LinearMap.toMatrix'_apply]
    exact congrArg _ ((DFunLike.congr_fun (dual_eq_sum_smul_proj (κ x)) _).trans (by simp))
  have u : IsUnit M := hM ▸ ((Group.isUnit g).map LinearEquiv.automorphismGroup.toLinearMapMonoidHom |>.map LinearMap.toMatrixAlgEquiv').map (zC p).mapMatrix
  refine ⟨inferInstance, ?_, ?_⟩ <;> rintro _ ⟨w, rfl⟩
  · obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (u.pow N) w
    exact ⟨w, funext fun x => by simpa using congrFun (k w) (ρ.symm x)⟩
  intro α o q
  have a0 : α ≠ 0 := fun z => o (funext fun x => by simpa [z] using congrFun q (ρ x))
  have : α⁻¹ ∈ spectrum ℂ_[p] (M ^ N) := fun U => o (by
    have r : ∀ w, A *ᵥ ((algebraMap _ _ α⁻¹ - M ^ N) *ᵥ w) = α⁻¹ • A *ᵥ w - (A *ᵥ w) ∘ ρ := fun w => by rw [sub_mulVec, mulVec_sub, k, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
    have j := mulVec_injective_iff_isUnit.2 U
    obtain ⟨w', z⟩ := LinearMap.surjective_of_injective (f := (algebraMap _ _ α⁻¹ - M ^ N).mulVecLin.restrict (p := LinearMap.ker A.mulVecLin) fun w m => (r w).trans (by rw [show A *ᵥ w = 0 from m]; simp))
      (fun _ _ z => Subtype.ext (j (congrArg Subtype.val z))) ⟨_, (r w).trans (funext fun x => by
        have : (A *ᵥ w) x = α * (A *ᵥ w) (ρ x) := by simpa using congrFun q (ρ x)
        simp [this, a0])⟩
    exact (show w'.1 = w from j (congrArg Subtype.val z)) ▸ w'.2)
  obtain ⟨β, m, b⟩ := (spectrum.map_pow_of_pos M n0).le this
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hM, charpoly_map, ← LinearMap.toMatrix_eq_toMatrix', LinearMap.charpoly_toMatrix] at m
  rw [← P.2.2.2.2 β m, ← inv_inv α, ← b, map_inv₀, norm_inv, map_pow, norm_pow, inv_pow, pow_right_comm]
theorem lowestForms_of_weightsMultiply (jt' : JetsDetectFlat) (wt : WeightsMultiply) : LowestForms := by
  intro p hp h ι g σ Q D B ev k i n S τ a V δ u v P d s lv st w v0 re H l y m li o
  simp only [← LinearEquiv.coe_pow] at st
  have st' : ∀ b, (g ^ p ^ n) b ∈ B → b ∈ B := fun b m => (Quotient.mk_eq_zero B).1 ((injective_iff_map_eq_zero _).1 (OrzechProperty.injective_of_surjective_endomorphism (B.mapQ B (g ^ p ^ n).toLinearMap st)
    (B.mkQ_surjective.forall.2 fun c => ⟨B.mkQ ((g ^ p ^ n).symm c), by simp⟩)) _ ((Quotient.mk_eq_zero B).2 m))
  let Y := {x : Dual ℤ_[p] (Fin h → ℤ_[p]) // B ≤ LinearMap.ker x}
  let ρ : Y ≃ Y := ⟨fun x => ⟨x.1 ∘ₗ (g ^ p ^ n).toLinearMap, fun b m => x.2 (st b m)⟩, fun x => ⟨x.1 ∘ₗ (g ^ p ^ n).symm.toLinearMap, fun b m => x.2 (st' _ (by simpa))⟩, fun x => Subtype.ext (LinearMap.ext (by simp)),
    fun x => Subtype.ext (LinearMap.ext (by simp))⟩
  have c : ∀ l F, jt ev D l (F.mapDomain ⇑(σ ^ p ^ n)) = jt ev D (l.map (· ∘ₗ (g ^ p ^ n).toLinearMap)) F := fun l F => by
    rw [jt_mapDomain]; simp only [foldr_derivation_pow_comm P d, show ∀ f, ev ((σ ^ p ^ n) f) = ev f from DFunLike.congr_fun (eval_comp_pow_prime_pow_eq_self P lv), jt]
  have sb : ∀ ev l F F', jt ev D l (F - F') = jt ev D l F - jt ev D l F' := fun _ _ _ _ => Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _
  have K : ∀ l y, (∀ x ∈ l, B ≤ LinearMap.ker x) → l.length = i → ev u * jt ev D (l.map (· ∘ₗ (g ^ p ^ n).toLinearMap)) (δ y) = ev v * jt ev D l (δ (τ ∘ y)) := fun l y m e => by
    rw [← c, ← jet_mapDomain_mul_eq u fun l' a b => (c _ _).trans ((H _ y (List.forall_mem_map.2 fun x q => (ρ ⟨x, m x (a q)⟩).2)).1 (by simpa [← e])), ← jet_mapDomain_mul_eq v fun l' a b => (H _ _ fun x q => m x (a q)).1 (e ▸ b), ← sub_eq_zero, ← sb]
    refine (((jt' p h).2 D B ev d s ⟨n, lv⟩).2 _).1.2 (fun ev' f => ?_) l m
    rw [sb, jet_mapDomain_mul_eq _ (by simp), jet_mapDomain_mul_eq _ (by simp), ← re ev' y f, jt_mapDomain, sub_eq_zero]; rfl
  have := wt p 0 ι (Fin i ⊕ Fin k) (Sum.rec (fun _ => Y) fun _ => S) (Sum.rec (fun _ => ρ.symm) fun _ => τ) (Sum.elim (fun _ => (Q ^ p ^ n)⁻¹) fun _ => a) (Sum.rec (fun _ => _) fun _ => V)
    (fun z => jt ev D (.ofFn fun j => (z (.inl j)).1) (δ fun j => z (.inr j))) (ev u / ev v) (Sum.rec (fun j => ⟨wg_symm_range_mulVecLin P (pow_pos hp.out.pos n) Subtype.val ρ fun _ => rfl, fun z =>
      ⟨fun m => jt ev D (.ofFn (Function.update (fun j => (z (.inl j)).1) j (.proj m))) (δ fun j => z (.inr j)), funext fun x : Y => by
        refine .trans ?_ (congrArg (fun x => jt ev D (.ofFn x) _) (show Function.update (fun j => (z (.inl j)).1) j x.1 = _ from funext fun j' => by
          by_cases q : j' = j
          · subst q; simp
          · simp [q]))
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, jt, characterVarietyRange_sl _ _ _ _ x.1, map_sum, continuous_eval_smul lv.1, mulVecLin_apply, mulVec, dotProduct, of_apply, Finsupp.sum, Finset.mul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)⟩⟩) fun j => ⟨w, fun z => by
        convert (H (.ofFn fun j => (z (.inl j)).1) (fun j => z (.inr j)) (List.forall_mem_ofFn_iff.2 fun j => (z (.inl j)).2)).2 (by simp) j using 4 with x x
        · simp
        funext j'
        by_cases q : j' = j
        · subst q; simp
        · simp [q]⟩) (fun z => o (by subst li; simpa using congrFun z (Sum.rec (fun j => ⟨l.get j, m _ (l.get_mem j)⟩) y))) fun z => by
      have := K (.ofFn fun j => (ρ.symm (z (.inl j))).1) (fun j => z (.inr j)) (List.forall_mem_ofFn_iff.2 fun j => (ρ.symm (z (.inl j))).2) (by simp)
      rw [List.map_ofFn, show (· ∘ₗ (g ^ p ^ n).toLinearMap) ∘ (fun j => (ρ.symm (z (.inl j))).1) = fun j => (z (.inl j)).1 from funext fun j => congrArg Subtype.val (ρ.apply_symm_apply _)] at this
      rw [div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ v0]; rfl
  have q : (Q : ℝ) ≠ 0 := by exact_mod_cast (one_pos.trans P.2.2.2.1).ne'
  rw [this, Fintype.prod_sum_type]
  simp [mul_right_comm _ (a ^ k), q]
end ProPGrothendieck.CharacterVariety
