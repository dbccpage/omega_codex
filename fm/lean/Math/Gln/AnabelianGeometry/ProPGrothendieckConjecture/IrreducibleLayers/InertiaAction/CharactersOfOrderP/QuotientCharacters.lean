import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Part01

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix MvPowerSeries Module
open scoped MvPowerSeries.WithPiTopology
section
variable {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h}
  {A R : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [CommRing R]
theorem eq_sum_fox_of_mem_cocycleImageSpan {ι : A →+* R} {ev : FreePowerSeriesRing p h →+* A} (c : Continuous ev) {f : O → R} (m : f ∈ cocycleImageSpan ι (ev.toMonoidHom.comp χ)) {y α} (a : IsFreeFoxVector x χ y α) : f y = ∑ i, ι (ev (α i)) * f (x i) := by
  induction m using Submodule.span_induction with
  | mem _ h => obtain ⟨b, m, rfl⟩ := h; simp only [Function.comp, a _ ev c b m, map_sum, map_mul]
  | zero => simp
  | add _ _ _ _ a b => simp only [Pi.add_apply, a, b, mul_add, Finset.sum_add_distrib]
  | smul r _ _ a => simp only [Pi.smul_apply, smul_eq_mul, a, Finset.mul_sum, mul_left_comm]
variable (u : IsUniversalFreeCharacter x χ) (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α) (f2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w)
include f2 in
theorem exists_mem_cocycleImageSpan_comp_eq {e : FreePowerSeriesRing p h →+* R} (w) : ∃ f ∈ cocycleImageSpan e χ, f ∘ x = w := by
  choose c m v using fun l => f2 (Pi.single l 1)
  refine ⟨∑ l, w l • e ∘ c l, Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m l, rfl⟩), funext fun j => ?_⟩
  simp [show ∀ l, c l (x j) = _ from fun l => congrFun (v l) j, Pi.single_apply, apply_ite e]
include f1 f2
theorem cocycleImageSpan_comp {ι : A →+* R} {ev : FreePowerSeriesRing p h →+* A} (c : Continuous ev) : cocycleImageSpan (ι.comp ev) χ = cocycleImageSpan ι (ev.toMonoidHom.comp χ) := by
  have le : cocycleImageSpan (ι.comp ev) χ ≤ cocycleImageSpan ι (ev.toMonoidHom.comp χ) := Submodule.span_mono (by
    rintro _ ⟨b, m, rfl⟩
    exact ⟨ev ∘ b, mem_Zc_iff_continuous_cocycle.2 ⟨c.comp (mem_Zc_iff_continuous_cocycle.1 m).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩, rfl⟩)
  refine le_antisymm le fun f m => ?_
  obtain ⟨g, a, b⟩ := exists_mem_cocycleImageSpan_comp_eq f2 (e := ι.comp ev) (f ∘ x)
  have : g = f := funext fun y => by
    obtain ⟨α, t⟩ := f1 y
    rw [eq_sum_fox_of_mem_cocycleImageSpan c m t, eq_sum_fox_of_mem_cocycleImageSpan c (le a) t]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (congrFun b l)
  exact this ▸ a
include u in
theorem cocycleImageSpan_rank_trace {L F : Type} [Field L] [AddCommGroup F] [Module L F] {e : FreePowerSeriesRing p h →+* L} {i} (n : e (X i) ≠ 0) (r : (O → L) →ₗ[L] F)
    (hr : ∀ f ∈ cocycleImageSpan e χ, r f = 0 ↔ ∃ s : L, f = s • fun y => e (χ y) - 1) : FiniteDimensional L ((cocycleImageSpan e χ).map r) ∧ finrank L ((cocycleImageSpan e χ).map r) = h ∧
    ∀ k J t δ, IsFreeFoxMatrix x χ k J t δ → (∀ y, χ (k y) = χ y) → ∀ (I : Type) [Fintype I] (b : I → O → L) (M : Matrix I I L), (∀ a, b a ∈ cocycleImageSpan e χ ∧ b a ∘ k ∈ cocycleImageSpan e χ) →
      LinearIndependent L (fun a => r (b a)) → Fintype.card I = h → (∀ a, r (b a ∘ k) = ∑ c, M a c • r (b c)) → M.trace = e t := by
  classical
  have fx : ∀ f ∈ cocycleImageSpan e χ, ∀ y α, IsFreeFoxVector x χ y α → f y = ∑ i, e (α i) * f (x i) := fun f m y α a => eq_sum_fox_of_mem_cocycleImageSpan (ev := .id _) continuous_id m a
  have vx : ((fun y => e (χ y) - 1) ∘ x) = e ∘ X := funext fun i => by simp [u.2.2.2]
  have mb : (fun y => e (χ y) - 1) ∈ cocycleImageSpan e χ := Submodule.subset_span ⟨_, character_sub_one_mem_Zc u.2.2.1, funext fun y => by simp⟩
  let v : cocycleImageSpan e χ →ₗ[L] FreeGeneratorIndex h → L := (LinearMap.funLeft L L x).domRestrict _
  let φ : cocycleImageSpan e χ →ₗ[L] QuotientBySpanVector (e ∘ X) := Submodule.mkQ _ ∘ₗ v
  have s : Function.Surjective φ := (Submodule.mkQ_surjective _).comp fun w => by
    obtain ⟨c, m, t⟩ := exists_mem_cocycleImageSpan_comp_eq f2 (e := e) w
    exact ⟨⟨c, m⟩, t⟩
  have k : ∀ f : cocycleImageSpan e χ, φ f = 0 ↔ r f = 0 := fun f => by
    rw [hr _ f.2]
    refine (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_span_singleton.trans (exists_congr fun a => ⟨fun t => funext fun y => ?_, fun t => ?_⟩))
    · obtain ⟨α, w⟩ := f1 y
      rw [fx _ f.2 y α w, fx _ (Submodule.smul_mem _ a mb) y α w]
      exact Finset.sum_congr rfl fun l _ => congrArg _ ((congrFun t l).symm.trans (congrArg (a * ·) (congrFun vx l).symm))
    · exact (congrArg (a • ·) vx).symm.trans (congrArg (· ∘ x) t).symm
  obtain ⟨⟨B⟩, hA⟩ := exists_quotient_map_trace_det L h (e ∘ X) ⟨i, n.isUnit⟩
  have := Module.Finite.of_basis B
  have d : finrank L (QuotientBySpanVector (e ∘ X)) = h := by rw [finrank_eq_card_basis B, Fintype.card_fin]
  let E : QuotientBySpanVector (e ∘ X) ≃ₗ[L] (cocycleImageSpan e χ).map r := (φ.quotKerEquivOfSurjective s).symm ≪≫ₗ Submodule.quotEquivOfEq _ (LinearMap.ker (r.domRestrict (cocycleImageSpan e χ))) (Submodule.ext k) ≪≫ₗ (r.domRestrict _).quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _)
  refine ⟨E.finiteDimensional, E.finrank_eq ▸ d, ?_⟩
  rintro κ J _ δ ⟨j1, -, rfl, -⟩ kχ I _ b M hb li cd hM
  have jk : ∀ c ∈ cocycleImageSpan e χ, (c ∘ κ) ∘ x = J.map e *ᵥ (c ∘ x) := fun c m => funext fun i => fx c m _ _ (j1 i)
  obtain ⟨T, A1, A2, -⟩ := hA (J.map e) (by rw [← vx, ← jk _ mb]; exact funext fun i => by simp [kχ])
  let b' : I → cocycleImageSpan e χ := fun a => ⟨_, (hb a).1⟩
  have l' : LinearIndependent L fun a => φ (b' a) := Fintype.linearIndependent_iff.2 fun g z => Fintype.linearIndependent_iff.1 li g (by
    simpa [b'] using (k (∑ a, g a • b' a)).1 (by simpa using z))
  let β := basisOfLinearIndependentOfCardEqFinrank' _ l' (cd.trans d.symm)
  have hβ : ∀ a, β a = φ (b' a) := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _)
  have t : ∀ a, T (β a) = ∑ c, M a c • β c := fun a => by
    have := (k (⟨_, (hb a).2⟩ - ∑ c, M a c • b' c)).2 (by simp [b', hM])
    simp only [map_sub, map_sum, map_smul, sub_eq_zero, ← hβ] at this
    rw [← this, hβ]
    exact (A1 (v (b' a))).trans (congrArg Submodule.Quotient.mk (jk _ (hb a).1).symm)
  rw [map_sub, map_one, AddMonoidHom.map_trace e, ← A2, LinearMap.trace_eq_matrix_trace L β]
  exact Finset.sum_congr rfl fun a _ => by simp [LinearMap.toMatrix_apply, t, Finsupp.single_apply]
end
end ProPGrothendieck.IR.LogKillsPowerClasses
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Module Submodule PowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h}
  (u : IsUniversalFreeCharacter x χ) (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α) (f2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w)
include u f1
theorem exists_map_X_ne_zero {R : Type} [CommRing R] {e : FreePowerSeriesRing p h →+* R} {y : O} (n : e (χ y) ≠ 1) : ∃ i, e (MvPowerSeries.X i) ≠ 0 := by
  by_contra! z
  obtain ⟨α, a⟩ := f1 y
  have := congrArg e (a _ (.id _) continuous_id _ (character_sub_one_mem_Zc u.2.2.1))
  exact n (by simpa [u.2.2.2, z, sub_eq_zero] using this)
include f2 in
theorem exists_freeFoxMatrix_gram_det_ne_zero (bk : LinkedBlocksStatement) {K N I : Type} [Field K] [Group N] [Fintype I] (a : N →* MulAut O) (ca : ∀ g, Continuous (a g)) (aχ : ∀ g y, χ (a g y) = χ y) (jm : ∀ g, ∃ J t δ, IsFreeFoxMatrix x χ (a g) J t δ)
    (e : FreePowerSeriesRing p h →+* K⟦X⟧) {y0 : O} (h0 : constantCoeff (e (χ y0)) ≠ 1) {r : ℕ} (b : Fin r × I → O → K) (b1 : ∀ q, b q ∈ cocycleImageSpan (constantCoeff.comp e) χ) (li : LinearIndependent K fun q => commutatorValues K (.id O) (b q))
    (b3 : (cocycleImageSpan (constantCoeff.comp e) χ).map (commutatorValues K (.id O)) = span K (Set.range fun q => commutatorValues K (.id O) (b q))) (σ : N → I → Matrix (Fin r) (Fin r) K)
    (σ1 : ∀ g i c, g3π K (a g) (commutatorValues K (.id O) (b (c, i))) = ∑ d, σ g i c d • commutatorValues K (.id O) (b (d, i))) (σ2 : span K (Set.range σ) = ⊤)
    (lk : ∀ i l, Relation.ReflTransGen (fun i l => ∀ s : Fin r → O → K⟦X⟧, (∀ c, s c ∈ cocycleImageSpan e χ ∧ constantCoeff ∘ s c = b (c, i)) → ∃ g c, g3π K (a g) (commutatorValues K (.id O) fun y => coeff 1 (s c y)) -
      ∑ d, σ g i c d • commutatorValues K (.id O) (fun y => coeff 1 (s d y)) ∉ span K ((fun q => commutatorValues K (.id O) (b q)) '' {q | q.2 ≠ l})) i l) :
    ∃ (k : Fin (h ^ 2) → N) (t : Matrix _ _ (FreePowerSeriesRing p h)), (∀ i j, ∃ J δ, IsFreeFoxMatrix x χ (a (k i) ∘ a (k j)) J (t i j) δ) ∧ t.det ≠ 0 := by
  classical
  let L := FractionRing K⟦X⟧
  let ι := algebraMap K⟦X⟧ L
  have inj := IsFractionRing.injective K⟦X⟧ L
  have nj : (MonoidHom.id O).range.Normal := by rw [MonoidHom.range_eq_top.2 Function.surjective_id]; infer_instance
  obtain ⟨i0, n0⟩ := exists_map_X_ne_zero u f1 (e := constantCoeff.comp e) h0
  have cd : Fintype.card (Fin r × I) = h := by
    rw [← finrank_span_eq_card li, ← b3]
    exact (cocycleImageSpan_rank_trace u f1 f2 n0 _ fun f m => commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan m) nj h0).2.1
  obtain ⟨t1, t2, t3⟩ := cocycleImageSpan_rank_trace u f1 f2 (e := ι.comp e) (i := i0) (fun z => n0 (by rw [RingHom.comp_apply, show e _ = 0 from inj (z.trans (map_zero _).symm), map_zero])) (commutatorValues L (.id O))
    fun f m => commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan m) nj (y := y0) fun z => h0 (by rw [show e (χ y0) = 1 from inj (z.trans (map_one _).symm), map_one])
  choose B B1 B2 using fun q => exists_lift_cocycleImageSpan_of_surjective constantCoeff_surj (b1 q)
  have az : ∀ g q, B q ∘ a g ∈ cocycleImageSpan e χ := fun g q => comp_mem_cocycleImageSpan (a g).toMonoidHom (ca g) (aχ g) (B1 q)
  have pi := fun (R : Type) [CommRing R] g => action_commutatorValues (R := R) (j := .id O) (k' := a g) (a g) fun _ => rfl
  obtain ⟨l1, l2, l3⟩ := mem_span_powerSeries_of_mem_span_comp ι inj (fun q => commutatorValues _ (.id O) (B q)) (by simp only [← B2] at li; exact li)
  have sp : span L (Set.range fun q => ι ∘ commutatorValues _ (.id O) (B q)) = (cocycleImageSpan (ι.comp e) χ).map (commutatorValues L (.id O)) := eq_of_le_of_finrank_eq (span_le.2 (by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ringHom_comp_mem_cocycleImageSpan ι (B1 q), rfl⟩)) (by rw [finrank_span_eq_card l1, cd, t2])
  obtain ⟨ρ, hρ⟩ := exists_matrix_rep_of_right_action l2 (fun g => g3π _ (a g)) (fun f => by rw [map_one]; rfl) (fun g g' f => by rw [map_mul]; rfl) fun g q => l3 _ (sp.ge ⟨_, ringHom_comp_mem_cocycleImageSpan ι (az g q), by rw [pi]; rfl⟩)
  have ρ0 : ∀ g, (ρ g).map constantCoeff = Matrix.blockDiagonal (σ g) := fun g => Matrix.ext fun q => Fintype.linearIndependent_iffₛ.1 li _ _ (by
    refine Eq.trans (funext fun w => ?_) ((σ1 g q.2 q.1).trans (by simp [Fintype.sum_prod_type, Matrix.blockDiagonal_apply]))
    simpa [← B2, commutatorValues, g3π, LinearMap.funLeft_apply] using (congrArg constantCoeff (congrFun (hρ g q) w)).symm)
  have top := bk K L N I r ρ σ ρ0 σ2 fun i l => by
    refine Relation.ReflTransGen.mono ?_ _ _ (lk i l)
    intro i l k Z
    by_contra! z
    obtain ⟨g, c, k⟩ := k (fun c => B (c, i) - ∑ d, (X * C (Z c d) : K⟦X⟧) • B (d, l)) fun c => ⟨sub_mem (B1 _) (sum_mem fun d _ => smul_mem _ _ (B1 _)), funext fun y => by simp [← B2]⟩
    have s : ∀ c, (fun y => coeff 1 ((B (c, i) - ∑ d, (X * C (Z c d) : K⟦X⟧) • B (d, l)) y)) = (fun y => coeff 1 (B (c, i) y)) - ∑ d, Z c d • b (d, l) := fun c => funext fun y => by simp [← B2, powerSeries_coeff_one_mul₃]
    have s1 : g3π K (a g) (commutatorValues K (.id O) fun y => coeff 1 (B (c, i) y)) = ∑ q, Matrix.blockDiagonal (σ g) (c, i) q • commutatorValues K (.id O) (fun y => coeff 1 (B q y)) + ∑ q, coeff 1 (ρ g (c, i) q) • commutatorValues K (.id O) (b q) :=
      funext fun w => by simpa [← B2, ← ρ0, powerSeries_coeff_one_mul₃, Finset.sum_add_distrib, commutatorValues, g3π, LinearMap.funLeft_apply] using congrArg (coeff 1) (congrFun (hρ g (c, i)) w)
    have s2 : ∀ d, coeff 1 (ρ g (c, i) (d, l)) = ∑ f, Z c f * σ g l f d - ∑ f, σ g i c f * Z f d := fun d => congrFun (congrFun (z g) c) d
    refine k ?_
    convert sum_mem (t := Finset.univ.erase l) fun m t => sum_mem (t := Finset.univ) fun d _ => smul_mem _ (coeff 1 (ρ g (c, i) (d, m))) (subset_span (R := K)
      (Set.mem_image_of_mem (fun q => commutatorValues K (.id O) (b q)) (show (d, m) ∈ {q : Fin r × I | q.2 ≠ l} from Finset.ne_of_mem_erase t))) using 1
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ l)]
    simp only [s, map_sub, s1, map_sum, map_smul, σ1, s2, sub_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul, Fintype.sum_prod_type_right (fun q => coeff 1 (ρ g (c, i) q) • _)]
    rw [Finset.sum_comm (f := fun d f => (Z c f * σ g l f d) • _), Finset.sum_comm (f := fun d f => (σ g i c f * Z f d) • _)]
    simp [Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
    abel
  obtain ⟨T, T1, T2⟩ := (span_top_iff_trace_gram_det_ne_zero (S := Set.range fun g => Matrix.toLin' ((ρ g).map ι)) ((finrank_fintype_fun_eq_card L).trans cd)).1 (by
    have := congrArg (Submodule.map (Matrix.toLin' (R := L) (m := Fin r × I) (n := Fin r × I)).toLinearMap) top
    rwa [map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this)
  choose k hk using T1
  choose J t δ j using jm
  refine ⟨k, .of fun i j => t (k i * k j), fun i l => ⟨_, _, by have := j (k i * k l); rwa [map_mul] at this⟩, fun z => T2 ?_⟩
  rw [← map_zero (ι.comp e), ← z, RingHom.map_det]
  congr 1
  ext i l
  have := t3 _ _ _ _ (j (k i * k l)) (aχ _) _ (fun q => ι ∘ B q) ((ρ (k i * k l)).map ι) (fun q => ⟨ringHom_comp_mem_cocycleImageSpan ι (B1 q), ringHom_comp_mem_cocycleImageSpan ι (az _ q)⟩) l1 cd fun q => funext fun w => by
    have := congrArg ι (congrFun (hρ (k i * k l) q) w)
    rw [pi] at this
    simpa [-map_mul, map_mul ι, commutatorValues, LinearMap.funLeft_apply] using this
  rw [Matrix.of_apply, ← hk, ← hk, End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, Matrix.trace_mul_comm, ← Matrix.map_mul, ← map_mul, this]
  rfl
end ProPGrothendieck.IR.LogKillsPowerClasses
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open MvPowerSeries Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
theorem functionStabilizer_on_layer : ForallFreeGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (O : Subgroup Q) h (x : _ → O) (χ : O →* FreePowerSeriesRing p h), IsOpenAndStable (cs G) O → IsUniversalFreeCharacter x χ → (∀ y, ∃ α, IsFreeFoxVector x χ y α) ∧ (∀ w, ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w) ∧ (∀ y, constantCoeff (χ y) = 1) ∧
    (∀ (R : Type) [Monoid R] [TopologicalSpace R] [T2Space R] (f f' : O →* R), Continuous f → Continuous f' → (∀ i, f (x i) = f' (x i)) → f = f') ∧
    (∃ l : _ → O →* Multiplicative ℤ_[p], ∀ i, Continuous (l i) ∧ ∀ k, l i (x k) = ofAdd (if i = k then 1 else 0)) ∧ ∃ a : G →* MulAut O, (functionStabilizer a χ).Normal ∧ ∀ g, (∀ y, a g y = g.1 y) ∧ Continuous (a g) ∧
      (g ∈ functionStabilizer a χ ↔ ⇑(a g) ∈ HomologyTrivialStabilizer₂ p (cs G) O) ∧ ((∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ g.1 = l) → g ∈ functionStabilizer a χ) := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG O h x χ cr u
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ cr u
  obtain ⟨-, k, -⟩ := freeFoxMatrixProducts_of foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ cr u
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  have q : ∀ y z, χ y = χ z ↔ χ (y * z⁻¹) = 1 := fun y z => ⟨fun e => by rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one], fun e => by rw [← inv_mul_cancel_right y z, map_mul, e, one_mul]⟩
  have q' : ∀ y z, χ y = χ z ↔ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l y = l z := fun y z => by rw [q, (k _).2.1]; simp only [map_mul, map_inv, mul_inv_eq_one]
  have m : ∀ (g : G) (y : O), g.1 y ∈ O := fun g y => cr.2 _ ⟨_, g.2, rfl⟩ _ y.2
  let A : G →* MulAut O := .mk' (fun g => ⟨⟨fun y => ⟨_, m g y⟩, fun y => ⟨_, m g⁻¹ y⟩, fun y => Subtype.ext (g.1.symm_apply_apply _), fun y => Subtype.ext (g.1.apply_symm_apply _)⟩,
    fun y z => Subtype.ext (map_mul g.1 y.1 z.1)⟩) fun _ _ => rfl
  have c : ∀ g, Continuous (A g) := fun g => ((hG _ g.2).comp continuous_subtype_val).subtype_mk _
  refine ⟨fun y => (f1 y).imp fun _ => And.left, f2 _ (.id _) continuous_id, fun y => ?_, fun R _ _ _ f f' c c' e => MonoidHom.ext (mk_dense (proP_of_isOpen_subgroup₅ pp cr.1) u.2.1
    (f.eqLocus f') (isClosed_eq c c') e), ?_, A, ⟨fun n s g y => ?_⟩, fun g => ⟨fun _ => rfl, c g,
      ⟨fun s => ⟨⟨_, ⟨_, g.2, rfl⟩, fun _ => rfl⟩, fun l t y => (q' _ _).1 (s y) l t⟩, fun s y => (q' _ _).2 fun l t => s.2 l t y⟩, fun s y => (q _ _).2 ((k _).2.2.2 fun l t => ?_)⟩⟩
  · obtain ⟨α, -, e⟩ := f1 y
    simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff e
  · choose l cl h1 using fun i : FreeGeneratorIndex h => exists_padic_coordinate_hom (proP_of_isOpen_subgroup₅ pp cr.1) u.2.1 fun k => if i = k then 1 else 0
    exact ⟨l, fun i => ⟨cl i, h1 i⟩⟩
  · refine (q' _ _).2 fun l t => ?_
    simpa using (q' _ _).1 (s (A g⁻¹ y)) (l.comp (A g).toMonoidHom) (t.comp (c g))
  · have := t.2.2 _ (A g y * y⁻¹).2 _ y.2
    rw [← Subgroup.coe_mul, inv_mul_cancel_right, show l (A g y) = l y from congrFun (s l t) y] at this
    simpa using this
theorem finite_continuousTwistedCocycles {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h} (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α)
    {R : Type} [CommRing R] [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {e : FreePowerSeriesRing p h →+* R} (c : Continuous e) : Module.Finite R (ContinuousTwistedCocycles (e.toMonoidHom.comp χ)) :=
  .of_injective ((LinearMap.funLeft R R x).domRestrict _) fun v w t => Subtype.ext (funext fun y => by
    obtain ⟨α, a⟩ := f1 y
    rw [a _ e c _ v.2, a _ e c _ w.2]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun t i))
theorem exists_quotient_characters_sum {p n : ℕ} [Fact p.Prime] {Q J : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Fintype J] [DecidableEq J] {O O' : Subgroup Q} (o : IsOpen (O : Set Q)) (cr : IsOpen (O' : Set Q) ∧ O'.Normal)
    (mem : ∀ y, y ∈ O' ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) (x : J → O) (dn : ∀ f f' : O →* ℂ_[p], Continuous f → Continuous f' → (∀ i, f (x i) = f' (x i)) → f = f')
    (l : J → O →* Multiplicative ℤ_[p]) (hl : ∀ i, Continuous (l i) ∧ ∀ k, l i (x k) = ofAdd (if i = k then 1 else 0)) : (O'.subgroupOf O).Normal ∧ (O'.subgroupOf O).index ≠ 0 ∧ (∀ y : O, y.1 ^ p ^ n ∈ O') ∧
    ∃ (I : Type) (_ : CommGroup I) (_ : Fintype I) (ψ : I →* O →* ℂ_[p]) (z : I →* J → rootsOfUnity (p ^ n) ℂ_[p]), Function.Injective ψ ∧ Function.Bijective z ∧
      (∀ i, ψ i ^ p ^ n = 1 ∧ Continuous (ψ i) ∧ O'.subgroupOf O ≤ (ψ i).ker ∧ ∀ k, ψ i (x k) = (z i k).1) ∧
      ∀ y, (y ∈ O'.subgroupOf O → ∑ i, ψ i y = (O'.subgroupOf O).index) ∧ (y ∉ O'.subgroupOf O → ∑ i, ψ i y = 0) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have nm := cr.2.subgroupOf O
  have op : IsOpen (O'.subgroupOf O : Set O) := cr.1.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ op
  have fi : (O'.subgroupOf O).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have k : ∀ y : O, (∀ t : O →* Multiplicative (ZMod (p ^ n)), t y = 1) → y.1 ∈ O' := fun y t => (mem _).2 ⟨y.2, fun f s =>
    t (.mk' (fun x => ofAdd (f x)) fun u v => congrArg ofAdd (s.2.2 _ u.2 _ v.2))⟩
  have pw : ∀ y : O, y.1 ^ p ^ n ∈ O' := fun y => k (y ^ p ^ n) fun t => by
    rw [map_pow, ← ofAdd_toAdd (t y), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  obtain ⟨I, _, _, ψ, i, s, t⟩ := exists_characters_of_finite_abelian_quotient (F := ℂ_[p]) (O'.subgroupOf O) fun a b => k (a * b * a⁻¹ * b⁻¹) fun t => by simp
  have e : ∀ i y, ψ i y ^ p ^ n = 1 := fun i y => (map_pow _ _ _).symm.trans ((s _).1 ⟨i, rfl⟩ (pw y))
  have c : ∀ i, Continuous (ψ i) := fun i => ((IsLocallyConstant.iff_exists_open _).2 fun y => ⟨_, op.preimage (continuous_const_mul y⁻¹), by simp, fun w m => by
    rw [← mul_inv_cancel_left y w, map_mul, show ψ i (y⁻¹ * w) = 1 from (s _).1 ⟨i, rfl⟩ m, mul_one]⟩).continuous
  let z : I →* J → rootsOfUnity (p ^ n) ℂ_[p] := .mk' (fun i k => rootsOfUnity.mkOfPowEq _ (e i (x k))) fun a b => funext fun k => Subtype.ext (Units.ext (by simp))
  refine ⟨nm, fi.1, pw, I, inferInstance, inferInstance, ψ, z, i, ⟨fun a b w => i (dn _ _ (c a) (c b) fun k => congrArg (·.1.1) (congrFun w k)), fun w => ?_⟩,
    fun i => ⟨MonoidHom.ext (e i), c i, (s _).1 ⟨i, rfl⟩, fun _ => rfl⟩, t⟩
  have w1 : ∀ k, (w k).1.1 ^ p ^ n = 1 := fun k => (mem_rootsOfUnity' _ _).1 (w k).2
  obtain ⟨a, r⟩ := (s ⟨⟨fun y => ∏ k, (w k).1.1 ^ (PadicInt.toZModPow n (l k y).toAdd).val, by simp⟩, fun u v => by
    simp only [map_mul, toAdd_mul, map_add, ZMod.val_add, ← pow_eq_pow_mod _ (w1 _), pow_add, Finset.prod_mul_distrib]⟩).2 fun y m => Finset.prod_eq_one fun k _ => by
      obtain ⟨f, f1, f2⟩ := exists_extension_of_continuous_additive₂ o (f := fun y => PadicInt.toZModPow n (l k y).toAdd) ((FinitelyGeneratedFields.et_cont_iff _).1 (continuous_toAdd.comp (hl k).1) n).continuous fun u v => by simp
      rw [← f2, ((mem y).1 m).2 f f1, ZMod.val_zero, pow_zero]
  refine ⟨a, funext fun k => Subtype.ext (Units.ext ((DFunLike.congr_fun r (x k)).trans ((Finset.prod_eq_single k (fun i _ d => by simp [(hl i).2, d]) (by simp)).trans ?_)))⟩
  rw [(hl k).2, if_pos rfl, toAdd_ofAdd, map_one, ← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ (w1 _), pow_one]
end ProPGrothendieck.IR.LogKillsPowerClasses
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open MvPowerSeries Multiplicative Module Submodule
open scoped MvPowerSeries.WithPiTopology
set_option maxHeartbeats 800000 in
theorem g3_of (f3 : F3) (ni : FreeTranslateGramDetStatement) : G3 := by
  intro p _ Q _ _ _ _ _ _ g a₀ G hp pp sf inn hG E _ _ _ _ κ _ τ M O O' h x χ cτ ck eG cr cr' le u hM ir n mem nt _ cl
  classical
  obtain ⟨h', x', χ', u'⟩ := universalStatement_holds p Q g a₀ G hp pp sf inn hG O' cr'.1
  refine (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a₀ G hp pp sf inn hG O' h' x' χ' cr' u').2 ?_
  obtain ⟨f1, f2, c0, dn, ⟨l₀, hl₀⟩, a, -, ha⟩ := functionStabilizer_on_layer p Q g a₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨f1', f2', -, dn', ⟨l, hl⟩, a', nN, ha'⟩ := functionStabilizer_on_layer p Q g a₀ G hp pp sf inn hG O' h' x' χ' cr' u'
  obtain ⟨nU, iU, pw, I, _, _, ψ, z, ψ0, z0, ψ1, ψ2⟩ := exists_quotient_characters_sum cr.1 ⟨cr'.1, ⟨fun y m q => cr'.2 _ ⟨_, inn ⟨q, rfl⟩, rfl⟩ y m⟩⟩ mem x (dn _) l₀ hl₀
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a₀ G hp pp sf inn hG O' h' x' χ' cr' u'
  replace f3 := f3 p Q g a₀ G hp pp sf inn hG O h x χ cr u
  replace ni := ni p Q g a₀ G hp pp sf inn hG E κ _ τ M O O' h x χ cτ ck eG cr cr' le u hM ir nt I ψ
  set P := SurfaceGroupOuterActions.PS p (FreeGeneratorIndex h)
  have : IsDomain P := NoZeroDivisors.to_isDomain _
  let K := FractionRing P
  let A := algebraMap P K
  have i0 := IsFractionRing.injective P K
  have : CharZero K := charZero_of_injective_ringHom (A.comp C).injective
  let j := Subgroup.inclusion le
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have nj : j.range.Normal := Subgroup.inclusion_range le ▸ nU
  let Γ := functionStabilizer a χ
  let N := (functionStabilizer a' χ').subgroupOf Γ
  have ej : ∀ g y, j (a' g y) = a g (j y) := fun g y => Subtype.ext (((ha' g).1 y).trans ((ha g).1 (j y)).symm)
  have cC : Continuous (C : ℂ_[p] → P) := WithPiTopology.continuous_C
  let χ0 : O →* P := (map (zC p)).toMonoidHom.comp χ
  have cχ0 : Continuous χ0 := (continuous_map_of_continuous_ringHom continuous_padicInt_to_padicComplex₃).comp u.2.2.1
  let φ : I → O →* P := fun i => (C : ℂ_[p] →+* P).toMonoidHom.comp (ψ i)
  have cφ : ∀ i, Continuous (φ i) := fun i => cC.comp (ψ1 i).2.1
  have pψ : ∀ i y, ψ i y ^ p ^ n = 1 := fun i y => DFunLike.congr_fun (ψ1 i).1 y
  choose ev cev hev using fun i => exists_translated_substitution (fun k => ψ i (x k)) (fun k => pψ i _) X fun _ => constantCoeff_X _
  choose e₂ ce₂ he₂ using fun i => exists_translated_substitution (J := FreeGeneratorIndex h) (fun k => ψ i (x k)) (fun k => pψ i _) 0 fun _ => map_zero _
  have q1 : ∀ i, (ev i).toMonoidHom.comp χ = χ0 * φ i := fun i => dn _ _ _ ((cev i).comp u.2.2.1) (cχ0.mul (cφ i)) fun k => by simp [u.2.2.2, hev, χ0, φ, mul_comm]
  have q2 : ∀ i, (e₂ i).toMonoidHom.comp χ = φ i := fun i => dn _ _ _ ((ce₂ i).comp u.2.2.1) (cφ i) fun k => by simp [u.2.2.2, he₂, φ]
  have φ1 : ∀ i y, φ i (j y) = 1 := fun i y => (congrArg C ((ψ1 i).2.2.1 (show j y ∈ O'.subgroupOf O from y.2))).trans (map_one _)
  let θ := χ0.comp j
  have hθ : ∀ i y, (χ0 * φ i) (j y) = θ y := fun i y => by rw [MonoidHom.mul_apply, φ1, mul_one]; rfl
  let k0 : FreeGeneratorIndex h := 0
  let y0 : O' := ⟨_, pw (x k0)⟩
  have t0 : θ y0 = (1 + X k0) ^ p ^ n := by
    rw [show θ y0 = χ0 (x k0 ^ p ^ n) from rfl, map_pow]; simp [χ0, u.2.2.2]
  have h0 : θ y0 ≠ 1 := fun w => by
    have := mul_geom_sum (1 + X k0 : P) (p ^ n)
    rw [← t0, w, sub_self, add_sub_cancel_left, mul_eq_zero] at this
    rcases this with w | w
    · simpa using congrArg (coeff (.single k0 1)) w
    · simpa [(Fact.out : p.Prime).ne_zero] using congrArg constantCoeff w
  have h1 : ∀ i, A ((χ0 * φ i) (j y0)) ≠ 1 := fun i w => h0 (i0 (by rw [← hθ i, w, map_one]))
  have h1' : ∀ i, A.comp (ev i) (χ (j y0)) ≠ 1 := fun i => by have := h1 i; rwa [← q1] at this
  choose k₁ w₁ using fun i => exists_map_X_ne_zero u f1 (h1' i)
  have tr := fun i => And.intro (show cocycleImageSpan (A.comp (ev i)) χ = cocycleImageSpan A (χ0 * φ i) from q1 i ▸ cocycleImageSpan_comp (ι := A) f1 f2 (cev i))
    (cocycleImageSpan_rank_trace u f1 f2 (w₁ i) (commutatorValues K j) fun f m => commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan m) nj (y := y0) (h1' i))
  obtain ⟨b, b1, li, b2, b3⟩ := exists_block_basis_commutatorValues (K := K) (ρ := h) cj nj hθ (fun i k w => ψ0 (MonoidHom.ext fun y => C_injective (σ := FreeGeneratorIndex h) ((Group.isUnit y).map χ0 |>.mul_left_cancel (DFunLike.congr_fun w y))))
    (fun i => (tr i).1 ▸ ⟨(tr i).2.1, (tr i).2.2.1⟩) fun c m => by
      obtain ⟨w, hw⟩ : IsUnit ((O'.subgroupOf O).index : P) := by simpa using (Ne.isUnit (Nat.cast_ne_zero.2 iU)).map (C : ℂ_[p] →+* P)
      obtain ⟨f, s, r, t⟩ := sh_holds O P (O'.subgroupOf O) I χ0 φ w (cr'.1.preimage continuous_subtype_val) cχ0 hw iU (fun i y m => φ1 i ⟨y, m⟩)
        (fun y => ⟨fun m => by simpa [hw, φ] using congrArg (C : ℂ_[p] → P) ((ψ2 y).1 m), fun m => by simpa [φ] using congrArg (C : ℂ_[p] → P) ((ψ2 y).2 m)⟩) (fun y => c ⟨y, y.2⟩)
        (mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun v w => (mem_Zc_iff_continuous_cocycle.1 m).2 ⟨v, v.2⟩ ⟨w, w.2⟩⟩)
      exact ⟨f, s, r, fun y => t ⟨j y, y.2⟩⟩
  have aχ : ∀ i (g : Γ) y, (χ0 * φ i) (a g y) = (χ0 * φ i) y := fun i g y => q1 i ▸ congrArg (ev i) (g.2 y)
  have az : ∀ (g : Γ) q, b q ∘ a g ∈ cocycleImageSpan A (χ0 * φ q.2) := fun g q => comp_mem_cocycleImageSpan (a g).toMonoidHom (ha _).2.1 (aχ _ g) (b1 q)
  have pi := fun g => action_commutatorValues (R := K) (a' g) (ej g)
  let aN := a'.comp (Γ.subtype.comp N.subtype)
  have li' := fun i => li.comp (·, i) (Prod.mk_left_injective i)
  choose σ σ1 using fun i => exists_matrix_rep_of_right_action (li' i) (fun g => g3π K (aN g)) (fun f => by rw [map_one]; rfl) (fun g g' f => by rw [map_mul]; rfl) fun g c => (b2 i).le ⟨_, az g (c, i), (pi _ _).symm⟩
  have σ1' : ∀ (g : N) i c, g3π K (a' g.1.1) (commutatorValues K j (b (c, i))) = ∑ d, σ i g c d • commutatorValues K j (b (d, i)) := fun g i => σ1 i g
  have σ2 : span K (Set.range fun g i => σ i g) = ⊤ := by
    obtain ⟨k, t, k1, k2, k3⟩ := ni ev n ψ0 fun i => ⟨(ψ1 i).1, (ψ1 i).2.1, cev i, fun k => by simp [hev]⟩
    have : ∀ m, ∃ g : N, a g = k m := fun m => by
      obtain ⟨⟨_, ⟨c, hc, rfl⟩, s⟩, r⟩ := k1 m
      obtain ⟨⟨e₀, -, e₁⟩, c2⟩ := (hM c).1 (Subgroup.commutator_le_self M hc)
      have c1 : c ∈ G := eG ▸ ⟨e₀, e₁⟩
      have w : a ⟨c, c1⟩ = k m := funext fun y => Subtype.ext (((ha _).1 y).trans (s y).symm)
      exact ⟨⟨⟨⟨c, c1⟩, (ha _).2.2.1.2 (w ▸ ⟨⟨_, ⟨c, c1, rfl⟩, s⟩, r⟩)⟩, (ha' _).2.2.2 c2⟩, w⟩
    choose γ w using this
    refine top_unique ((span_eq_top_of_gram_det_ne_zero (∑ i, Matrix.traceLinearMap _ K K ∘ₗ LinearMap.proj i) (by simp [finrank_pi_fintype, finrank_matrix, sq]) (fun m i => σ i (γ m)) fun v => k3 (i0 ?_)).ge.trans
      (span_mono (Set.range_comp_subset_range γ fun g i => σ i g)))
    rw [map_zero, ← v, RingHom.map_det]
    congr 1
    ext c d
    obtain ⟨J, δ, s⟩ := k2 c d
    have s' : IsFreeFoxMatrix x χ (a (γ c * γ d).1) J (t c d) δ := by rwa [← w, ← w, ← MulAut.coe_mul, ← map_mul] at s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.of_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Eq.symm ((congrArg Matrix.trace (map_mul (σ i) (γ c) (γ d)).symm).trans ((tr i).2.2.2 (a (γ c * γ d).1) J _ δ s' (γ c * γ d).1.2 _ (fun c => b (c, i)) _ (fun c => (tr i).1 ▸ ⟨b1 (c, i), az _ (c, i)⟩) (li' i) (by simp) fun f => ?_))
    exact (pi (γ c * γ d).1.1 (b (f, i))).symm.trans (σ1' (γ c * γ d) i f)
  let lP : _ → O' → P := fun m y => C (zC p (l m y).toAdd)
  have sp : ∀ v : O' → P, Continuous v → (∀ s t, v (s * t) = v s + v t) → A ∘ v = ∑ m, A (v (x' m)) • A ∘ lP m := fun v c w => funext fun y => by
    have : T2Space (Multiplicative P) := inferInstanceAs (T2Space P)
    have : v y = ∑ m, v (x' m) * lP m y := DFunLike.congr_fun (dn' (Multiplicative P) (.mk' (fun y => ofAdd (v y)) w)
      (.mk' (fun y => ofAdd (∑ m, v (x' m) * lP m y)) fun s t => by simp [lP, mul_add, Finset.prod_mul_distrib])
      c (show Continuous fun y => ∑ m, v (x' m) * lP m y from continuous_finsetSum _ fun m _ => continuous_const.mul (cC.comp (continuous_padicInt_to_padicComplex₃.comp (hl m).1))) fun k => congrArg ofAdd (by
        simp [lP, (hl _).2, apply_ite])) y
    simp [this]
  let W := fun i k => splitDirections P j (A.toMonoidHom.comp θ) (cocycleImageSpan A (χ0 * φ i)) (span K ((fun q => commutatorValues K j (b q)) '' {q | q.2 ≠ k})) ((fun g => g3π K (a'.comp Γ.subtype g)) '' N)
  obtain ⟨d, hd⟩ := exists_int_combination_not_mem_submodules (fun q : {q : I × I // ∃ m, A ∘ lP m ∉ W q.1 q.2} => W q.1.1 q.1.2) _ fun q => q.2
  obtain ⟨e, ce, he⟩ := exists_deformed_substitution (fun m => χ (j (x' m))) (fun _ => c0 _) d
  have cθ : Continuous θ := cχ0.comp cj
  have c1 : Continuous (PowerSeries.constantCoeff.comp e) := (ce 0).congr fun f => PowerSeries.coeff_zero_eq_constantCoeff_apply _
  have q3 : (PowerSeries.constantCoeff.comp e).toMonoidHom.comp χ' = θ := dn' _ _ _ (c1.comp u'.2.2.1) cθ fun m => (congrArg PowerSeries.constantCoeff ((congrArg e (u'.2.2.2 m)).trans (he m))).trans (by simp [θ, χ0])
  have q4 : ∀ y, PowerSeries.constantCoeff (e (χ' y)) = θ y := DFunLike.congr_fun q3
  have h2 : A (PowerSeries.constantCoeff (e (χ' y0))) ≠ 1 := by rw [q4, ← hθ 1]; exact h1 1
  have q5 : cocycleImageSpan (PowerSeries.constantCoeff.comp ((PowerSeries.map A).comp e)) χ' = cocycleImageSpan A θ := by
    rw [← q3, ← cocycleImageSpan_comp (ι := A) f1' f2' c1]
    exact congrArg (cocycleImageSpan · χ') (RingHom.ext fun f => powerSeries_constantCoeff_map A (e f))
  let v : O' → P := fun y => PowerSeries.coeff 1 (e (χ' y)) * θ y⁻¹
  have iv : ∀ y, θ y * θ y⁻¹ = 1 := fun y => by rw [← map_mul, mul_inv_cancel, map_one]
  have cv : Continuous v := ((ce 1).comp u'.2.2.1).mul (cθ.comp continuous_inv)
  have v1 : ∀ y, PowerSeries.coeff 1 (e (χ' y)) = v y * θ y := fun y => by rw [mul_assoc, mul_comm _ (θ y), iv, mul_one]
  have hv : ∀ s t, v (s * t) = v s + v t := fun s t => ((Group.isUnit (s * t)).map θ).mul_right_cancel (by rw [← v1, map_mul, map_mul, powerSeries_coeff_one_mul₃, v1, v1, q4, q4, map_mul]; ring)
  have v2 : ∀ m, v (x' m) = d m := fun m => ((Group.isUnit (x' m)).map θ).mul_right_cancel (by rw [← v1, u'.2.2.2, he]; simp [θ, χ0, mul_comm, PowerSeries.coeff_one, -zsmul_eq_mul])
  obtain ⟨k, t, k1, k2⟩ := exists_freeFoxMatrix_gram_det_ne_zero u' f1' f2' linkedBlocks_holds aN (fun g => (ha' _).2.1) (fun g => g.2) (fun g => (jm _ ((ha' _).2.2.1.1 g.2)).1) ((PowerSeries.map A).comp e) ((powerSeries_constantCoeff_map A _).trans_ne h2) (fun q => b q ∘ j)
    (fun q => q5.ge (comp_mem_cocycleImageSpan j cj (hθ _) (b1 q))) li (by rw [q5]; exact b3) (fun g i => σ i g) σ1' σ2 (reflTransGen_of_closure_eq_top z0 cl fun r m r1 i s hs => by
      by_contra! w
      have w1 : A ∘ v ∈ W i (r * i) := mem_splitDirections_of_basis nj hθ h0 b1 li b2 cθ cv hv i (fun c y => PowerSeries.coeff 1 (s c y)) (fun c => ⟨(coeff_zero_one_mem_continuousWithDenominator ce (hs c).1).2, fun y y' => by
        have := congrArg (PowerSeries.coeff 1) (twisted_cocycle_of_mem_cocycleImageSpan (hs c).1 y y')
        rw [map_add, powerSeries_coeff_one_mul₃, show PowerSeries.constantCoeff (s c y') = _ from congrFun (hs c).2 y', ← add_assoc] at this
        simpa [powerSeries_constantCoeff_map, q4, v1] using this⟩) (by
          rintro _ ⟨g, o, rfl⟩
          exact ⟨_, fun c => ⟨σ1' ⟨g, o⟩ i c, w ⟨g, o⟩ c⟩⟩)
      have w2 : ∀ m, A ∘ lP m ∈ W i (r * i) := by
        by_contra! o
        refine hd ⟨(i, r * i), o⟩ ?_
        have v3 : ∀ m, A (v (x' m)) = d m := fun m => (congrArg A (v2 m)).trans (map_intCast A _)
        simpa only [sp v cv hv, v3, Int.cast_smul_eq_zsmul] using w1
      have : Module.Finite P (ContinuousTwistedCocycles (χ0 * φ i)) := q1 i ▸ finite_continuousTwistedCocycles f1 (cev i)
      have : Module.Finite P (ContinuousTwistedCocycles (φ r)) := q2 r ▸ finite_continuousTwistedCocycles f1 (ce₂ r)
      have il : φ r * (χ0 * φ i) = χ0 * φ (r * i) := MonoidHom.ext fun y => by simp [φ, mul_left_comm]
      refine m (ψ i) (χ0 * φ i) (φ r) (cχ0.mul (cφ i)) (cφ r) (ψ1 i).1 (fun k => ⟨by simp [χ0, φ, u.2.2.2, mul_comm], congrArg C ((ψ1 r).2.2.2 k)⟩)
        (hasInvariantCupProductPrimitives_of_basis cj nj hθ h0 b1 li b2 N (a.comp Γ.subtype) (a'.comp Γ.subtype) (fun g => ej g) (fun g => (ha _).2.1) (fun g => (ha' _).2.1) b3 (fun o => r1 (by simpa using o)) (cχ0.mul (cφ i)) (cφ r) (φ1 r) il aχ
          (fun g y => q2 r ▸ congrArg (e₂ r) (g.2 y)) (fun g i => σ i g) σ1' σ2 (fun v' m' c m => ?_) (fun v' m' => ?_) ?_)
      · obtain ⟨e', ce', he'⟩ := exists_translated_substitution (I := (FreeGeneratorIndex h) × Bool) (fun k => ψ (bif k.2 then i else r) (x k.1)) (fun k => pψ _ _) (fun k => bif k.2 then X k.1 else 0) (by rintro ⟨k, _ | _⟩ <;> simp)
        have o1 : ∀ y, ev i (χ y) = (χ0 * φ i) y := DFunLike.congr_fun (q1 i)
        have o2 : ∀ y, e₂ r (χ y) = φ r y := DFunLike.congr_fun (q2 r)
        obtain ⟨B, B1, B2, -⟩ := (f3 P e' (ev i) (e₂ r) _ c 0 ce' (cev i) (ce₂ r) (fun k => ⟨(he' _).trans (hev i k).symm, (he' _).trans (he₂ r k).symm⟩) (q1 i ▸ m)
          (smul_mem _ (φ r (x k0) * (χ0 * φ i) (x k0) - 1) (show v' ∈ ContinuousTwistedCocycles ((e₂ r).toMonoidHom.comp χ) from q2 r ▸ m')))
        refine ⟨φ r (x k0) * (χ0 * φ i) (x k0) - 1, fun o => h0 ?_, B, B1, fun s t => by rw [B2, o1, o2]; rfl⟩
        rw [← hθ (r * i), ← il, show j y0 = x k0 ^ p ^ n from rfl, map_pow, MonoidHom.mul_apply, sub_eq_zero.1 o, one_pow]
      · rw [Function.comp_assoc, sp _ ((mem_Zc_iff_continuous_cocycle.1 m').1.comp cj) fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 m').2, φ1]]
        exact sum_mem fun m _ => smul_mem _ _ (w2 m)
      · rintro k ⟨⟨_, ⟨c, c1, rfl⟩, s⟩, o⟩
        have w : a ⟨c, c1⟩ = k := funext fun y => Subtype.ext (((ha _).1 y).trans (s y).symm)
        exact ⟨⟨⟨c, c1⟩, (ha _).2.2.1.2 (w ▸ ⟨⟨_, ⟨c, c1, rfl⟩, s⟩, o⟩)⟩, w.symm⟩)
  exact ⟨fun i => aN (k i), t, fun i => (ha' _).2.2.1.1 (k i).2, k1, k2⟩
end ProPGrothendieck.IR.LogKillsPowerClasses
