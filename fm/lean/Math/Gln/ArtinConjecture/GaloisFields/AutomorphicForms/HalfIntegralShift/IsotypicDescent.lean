import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.MinusculeEigenvectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin L.N) L.K) M)
  {U U' : Subgroup (FiniteAdelicGL₁₂ L)} {Uw Uw' : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}

theorem comm_pow {X : Type*} [AddCommGroup X] [Module ℂ X] {T T' : Module.End ℂ X}
    (h : ∀ x, T (T' x) = T' (T x)) (c : ℂ) (k : ℕ) (x : X) : T (((T' - c • 1) ^ k) x) = ((T' - c • 1) ^ k) (T x) :=
  map_sub_smul_one_pow_of_intertwining (F := T) h c k x

theorem GE_stable (hL : Lev L U Uw S) {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ} {T : Module.End ℂ (HcV L U σ i)}
    (h : ∀ w, w ∉ S → ∀ g : GL' L w, ∀ x, T (InducedCohomologyMap (hop σ hL (loc w g)) i x) = InducedCohomologyMap (hop σ hL (loc w g)) i (T x))
    {x : HcV L U σ i} (hx : x ∈ GeneralisedEigenspace L U σ S A i) : T x ∈ GeneralisedEigenspace L U σ S A i := by
  rw [mem_GE σ hL] at hx ⊢
  intro w hw j ϖ hϖ t ht
  obtain ⟨k, hk⟩ := hx w hw j ϖ hϖ t ht
  refine ⟨k, ?_⟩
  rw [← comm_pow (fun y => by rw [eq_local_diagonal_of_isLoc ht]; exact h w hw _ y), hk, map_zero]

theorem part (l0 : Finset (RamanujanSelberg.Pl L.K)) (u : FiniteAdelicGL₁₂ L) :
    ∃ l : FiniteAdelicGL₁₂ L, (∀ v ∈ l0, at' v l = at' v u) ∧ ∀ v ∉ l0, at' v l = 1 := by
  induction l0 using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ => map_one _⟩
  | insert w s hw ih =>
    obtain ⟨l, la, lb⟩ := ih
    refine ⟨loc w (at' w u) * l, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases e : v = w
      · subst e; rw [map_mul, at_loc, lb v hw, mul_one]
      · rw [map_mul, at_loc_ne e, one_mul, la v ((Finset.mem_insert.1 hv).resolve_left e)]
    · rw [Finset.mem_insert, not_or] at hv
      rw [map_mul, at_loc_ne hv.1, one_mul, lb v hv.2]

theorem comp_one {t : FiniteAdelicGL₁₂ L} {w : RamanujanSelberg.Pl L.K} : comp L t w = 1 ↔ at' w t = 1 :=
  ⟨fun h => Units.ext h, fun h => by rw [comp_eq, h]; rfl⟩

variable (hL : Lev L U Uw S)

theorem cohomologyMap_local_heckeOperators_comm {w : RamanujanSelberg.Pl L.K} (hw : Uw w = K₀ L w) (g : GL' L w) (v : RamanujanSelberg.Pl L.K) (g' : GL' L v) (i : ℕ)
    (x : HcV L U σ i) : InducedCohomologyMap (hop σ hL (loc w g)) i (InducedCohomologyMap (hop σ hL (loc v g')) i x) =
      InducedCohomologyMap (hop σ hL (loc v g')) i (InducedCohomologyMap (hop σ hL (loc w g)) i x) := by
  rw [← inducedCohomologyMap_comp, ← inducedCohomologyMap_comp]
  by_cases e : w = v
  · subst e; rw [local_heckeOperators_commute σ hL hw]
  · rw [heckeOperator_comm_local_of_trivial_component σ hL g (loc v g') (at_loc_ne e g')]

theorem stable_all {i : ℕ} (W : Submodule ℂ (HcV L U σ i)) (P : Finset (RamanujanSelberg.Pl L.K))
    (hW : ∀ T, HkS L U σ S i T → ∀ x ∈ W, T x ∈ W)
    (hP : ∀ w ∈ P, ∀ g : GL' L w, ∀ x ∈ W, InducedCohomologyMap (hop σ hL (loc w g)) i x ∈ W) :
    ∀ t : FiniteAdelicGL₁₂ L, (∀ v, v ∉ S → v ∉ P → at' v t = 1) → ∀ x ∈ W, InducedCohomologyMap (hop σ hL t) i x ∈ W := by
  induction P using Finset.induction_on with
  | empty =>
    intro t ht x hx
    exact hW _ ⟨t, _, fun w hw => comp_one.2 (ht w hw (by simp)), isHk_heckeOperator σ hL t, rfl⟩ x hx
  | insert w P hw ih =>
    intro t ht x hx
    let a := loc w (at' w t)
    have h1 : ∀ v, v ≠ w → at' v a = 1 := fun v hv => at_loc_ne hv _
    have h2 : at' w (a⁻¹ * t) = 1 := by rw [map_mul, map_inv, at_loc, inv_mul_cancel]
    have e := heckeOperator_comp_of_disjoint_places₂ σ hL w a (a⁻¹ * t) h1 h2
    rw [mul_inv_cancel_left] at e
    rw [← e, inducedCohomologyMap_comp]
    refine hP w (Finset.mem_insert_self w P) _ _ (ih (fun v hv => hP v (Finset.mem_insert_of_mem hv)) _
      (fun v hS hv => ?_) x hx)
    by_cases evw : v = w
    · subst evw; exact h2
    · rw [map_mul, map_inv, h1 v evw, inv_one, one_mul]
      exact ht v hS (by simp [hv, evw])

def CommonHeckeEigenspace (P : Finset (RamanujanSelberg.Pl L.K)) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (i : ℕ) : Submodule ℂ (HcV L U σ i) :=
  GeneralisedEigenspace L U σ S A i ⊓ ⨅ (w : RamanujanSelberg.Pl L.K) (_ : w ∈ P) (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ) (_ : RamanujanSelberg.Unif w ϖ),
    LinearMap.ker (InducedCohomologyMap (hop σ hL (loc w (RamanujanSelberg.blockScalarDiagonal (j : ℕ) ϖ))) i - ev L w j (A w) • 1)

theorem mem_heckeEigenspace_iff {P : Finset (RamanujanSelberg.Pl L.K)} {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ} {x : HcV L U σ i} :
    x ∈ CommonHeckeEigenspace σ hL P A i ↔ x ∈ GeneralisedEigenspace L U σ S A i ∧ ∀ w ∈ P, ∀ (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ),
      RamanujanSelberg.Unif w ϖ → InducedCohomologyMap (hop σ hL (loc w (RamanujanSelberg.blockScalarDiagonal (j : ℕ) ϖ))) i x = ev L w j (A w) • x := by
  simp [CommonHeckeEigenspace, Submodule.mem_iInf, sub_eq_zero]

theorem eig_P {P : Finset (RamanujanSelberg.Pl L.K)} (hK : ∀ w ∈ P, Uw w = K₀ L w) {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ}
    {x : HcV L U σ i} (hx : x ∈ CommonHeckeEigenspace σ hL P A i) {w : RamanujanSelberg.Pl L.K} (hw : w ∈ P) (g : GL' L w) :
    ∃ a : ℂ, InducedCohomologyMap (hop σ hL (loc w g)) i x = a • x := by
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : (w.adicCompletion L.K)ˣ, RamanujanSelberg.Unif w ϖ := ⟨SymplecticTransfer.unif w, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif⟩
  exact eigen_all σ hL (hK w hw) hϖ (fun j => ev L w j (A w)) (fun j hj =>
    ((mem_heckeEigenspace_iff σ hL).1 hx).2 w hw ⟨j, Nat.lt_succ_iff.2 hj⟩ ϖ hϖ) g

theorem Zs_stable_under_hecke {P : Finset (RamanujanSelberg.Pl L.K)} (hK : ∀ w ∈ P, Uw w = K₀ L w) (hd : ∀ w ∈ P, w ∉ S)
    {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ} {T : Module.End ℂ (HcV L U σ i)} (hT : HkS L U σ S i T) :
    ∀ x ∈ CommonHeckeEigenspace σ hL P A i, T x ∈ CommonHeckeEigenspace σ hL P A i := by
  intro x hx
  obtain ⟨t, φ, ht, hφ, rfl⟩ := hT
  rw [hk_eq σ hL hφ, cohomologyEnd_eq_inducedCohomologyMap]
  have c : ∀ w, w ∉ S → ∀ g : GL' L w, ∀ y, InducedCohomologyMap (hop σ hL t) i (InducedCohomologyMap (hop σ hL (loc w g)) i y) =
      InducedCohomologyMap (hop σ hL (loc w g)) i (InducedCohomologyMap (hop σ hL t) i y) := fun w hw g y => by
    rw [← inducedCohomologyMap_comp, ← inducedCohomologyMap_comp, heckeOperator_comm_local_of_trivial_component σ hL g t (comp_one.1 (ht w hw))]
  rw [mem_heckeEigenspace_iff] at hx ⊢
  exact ⟨GE_stable σ hL c hx.1, fun w hw j ϖ hϖ => by rw [← c w (hd w hw), hx.2 w hw j ϖ hϖ, map_smul]⟩

theorem Zs_ne_bot_of_GE_ne_bot {P : Finset (RamanujanSelberg.Pl L.K)} (hK : ∀ w ∈ P, Uw w = K₀ L w) (hd : ∀ w ∈ P, w ∉ S)
    {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ} (h : GeneralisedEigenspace L U σ S A i ≠ ⊥) : CommonHeckeEigenspace σ hL P A i ≠ ⊥ := by
  obtain ⟨x0, hx0, hxZeroNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  suffices H : ∀ P0 : Finset (Σ w : RamanujanSelberg.Pl L.K, Fin (L.N + 1)), (∀ q ∈ P0, q.1 ∈ P) →
      ∃ x, x ∈ GeneralisedEigenspace L U σ S A i ∧ x ≠ 0 ∧ ∀ q ∈ P0,
        InducedCohomologyMap (hop σ hL (loc q.1 (RamanujanSelberg.blockScalarDiagonal (q.2 : ℕ) (SymplecticTransfer.unif q.1)))) i x = ev L q.1 q.2 (A q.1) • x by
    obtain ⟨x, hx, xne, hP0⟩ := H (P.sigma fun _ => Finset.univ) fun q hq => (Finset.mem_sigma.1 hq).1
    refine (Submodule.ne_bot_iff _).2 ⟨x, (mem_heckeEigenspace_iff σ hL).2 ⟨hx, fun w hw j ϖ hϖ => ?_⟩, xne⟩
    obtain ⟨k1, k2, J, h1, h2, e, -⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := L.N) ϖ hϖ j (Nat.lt_succ_iff.1 j.2)
    obtain ⟨m1, m2, J', g1, g2, e', -⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := L.N) (SymplecticTransfer.unif w) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif j (Nat.lt_succ_iff.1 j.2)
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h1 h2 g1 g2
    have := hP0 ⟨w, j⟩ (Finset.mem_sigma.2 ⟨hw, Finset.mem_univ j⟩)
    rwa [e', heckeOperator_doubleCoset σ hL (hK w hw) _ g1 g2, ← heckeOperator_doubleCoset σ hL (hK w hw) _ h1 h2, ← e] at this
  intro P0
  induction P0 using Finset.induction_on with
  | empty => exact fun _ => ⟨x0, hx0, hxZeroNe, by simp⟩
  | insert q s hq ih =>
    intro hs
    obtain ⟨x, hx, xne, hxs⟩ := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    obtain ⟨w, j⟩ := q
    have hw : w ∈ P := hs ⟨w, j⟩ (Finset.mem_insert_self _ _)
    set T := InducedCohomologyMap (hop σ hL (loc w (RamanujanSelberg.blockScalarDiagonal (j : ℕ) (SymplecticTransfer.unif w)))) i with hT
    set c := ev L w j (A w)
    have hex : GEv T c x := (mem_GE σ hL).1 hx w (hd w hw) j (SymplecticTransfer.unif w) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif _ (isLoc_loc j _)
    have hk : Nat.find hex ≠ 0 := fun h0 => xne (by simpa [h0] using Nat.find_spec hex)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have s1 := Nat.find_spec hex
    rw [hk, pow_succ', Module.End.mul_apply] at s1
    refine ⟨((T - c • 1) ^ k) x, ?_, Nat.find_min hex (by omega), fun r hr => ?_⟩
    · clear s1 hk
      induction k with
      | zero => simpa using hx
      | succ m ihm =>
        rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        exact sub_mem (GE_stable σ hL (fun v _ g y => cohomologyMap_local_heckeOperators_comm σ hL (hK w hw) _ v g i y) ihm)
          (Submodule.smul_mem _ _ ihm)
    · rcases Finset.mem_insert.1 hr with rfl | hr'
      · exact sub_eq_zero.1 (by simpa using s1)
      · rw [comm_pow (fun y => cohomologyMap_local_heckeOperators_comm σ hL (hK r.1 (hs r (Finset.mem_insert_of_mem hr'))) _ w _ i y), hxs r hr',
          map_smul]

include hL in
theorem descend (P : Finset (RamanujanSelberg.Pl L.K)) (hL' : Lev L U' Uw' (S ∪ ↑P)) (hN : Nice U U') (hK : ∀ w ∈ P, Uw w = K₀ L w)
    (hd : ∀ w ∈ P, w ∉ S) (hoff : ∀ w ∉ S ∪ ↑P, Uw' w = Uw w) {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ}
    (hirr : ∀ W : Submodule ℂ (HcV L U' σ i), W ≤ GeneralisedEigenspace L U' σ (S ∪ ↑P) A i →
      (∀ T, HkS L U' σ (S ∪ ↑P) i T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = GeneralisedEigenspace L U' σ (S ∪ ↑P) A i)
    (hX : GeneralisedEigenspace L U σ S A i ≠ ⊥) :
    Module.finrank ℂ (GeneralisedEigenspace L U σ S A i) = Module.finrank ℂ (GeneralisedEigenspace L U' σ (S ∪ ↑P) A i) ∧
      ∀ W : Submodule ℂ (HcV L U σ i), W ≤ GeneralisedEigenspace L U σ S A i →
        (∀ T, HkS L U σ S i T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = GeneralisedEigenspace L U σ S A i := by
  set r := InducedCohomologyMap (incl σ hN.1) i with hr
  set M' := GeneralisedEigenspace L U' σ (S ∪ ↑P) A i
  have hinj : Function.Injective r := cohomologyMap_inclusion_injective σ hL hL' hN.1 i
  have hle : (GeneralisedEigenspace L U σ S A i).map r ≤ M' := Submodule.map_le_iff_le_comap.2 fun x hx =>
    GE_incl σ hL hL' hN Set.subset_union_left hoff hx
  have key : ∀ W : Submodule ℂ (HcV L U σ i), W ≤ CommonHeckeEigenspace σ hL P A i →
      (∀ T, HkS L U σ S i T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W.map r = M' := by
    intro W hWZ hW
    refine (hirr (W.map r) ((Submodule.map_mono (hWZ.trans inf_le_left)).trans hle) ?_).imp (fun h => ?_) id
    rotate_left
    · exact (Submodule.eq_bot_iff _).2 fun x hx => hinj ((Submodule.mem_bot ℂ).1
        (h ▸ Submodule.mem_map_of_mem hx) |>.trans (map_zero r).symm)
    rintro T ⟨t, φ, ht, hφ, rfl⟩ _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := exists_cohomologyMap_heckeOperator_inclusion_eq_smul σ hL hL' hN t i
    rw [hk_eq σ hL' hφ, cohomologyEnd_eq_inducedCohomologyMap, hk]
    refine Submodule.mem_map_of_mem (W.smul_mem _ (stable_all σ hL W P hW (fun w hw g y hy => ?_) t
      (fun v h1 h2 => comp_one.1 (ht v (by simp [h1, h2]))) x hx))
    obtain ⟨a, ha⟩ := eig_P σ hL hK (hWZ hy) hw g
    rw [ha]; exact W.smul_mem a hy
  have hZ : (CommonHeckeEigenspace σ hL P A i).map r = M' :=
    (key _ le_rfl fun T hT => Zs_stable_under_hecke σ hL hK hd hT).resolve_left (Zs_ne_bot_of_GE_ne_bot σ hL hK hd hX)
  have eX : GeneralisedEigenspace L U σ S A i = CommonHeckeEigenspace σ hL P A i := le_antisymm
    ((Submodule.map_le_map_iff_of_injective hinj _ _).1 (hle.trans_eq hZ.symm)) inf_le_left
  refine ⟨?_, fun W hWX hW => (key W (eX ▸ hWX) hW).imp_right fun h => ?_⟩
  · rw [eX, ← hZ]
    exact (Submodule.equivMapOfInjective r hinj _).finrank_eq
  · rw [eX]; exact Submodule.map_injective_of_injective hinj (h.trans hZ.symm)

end ArtinGaloisProofs.HalfIntegralShiftReduction
