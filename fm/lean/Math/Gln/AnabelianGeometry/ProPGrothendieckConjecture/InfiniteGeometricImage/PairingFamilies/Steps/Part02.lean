import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem ti_and_pd_image {V : Type} [Group V] [TopologicalSpace V] {ω ω' : Pt p V → Pt p V} (e : ∀ ψ, ω' (ω ψ) = ψ) (e' : ∀ ψ, ω (ω' ψ) = ψ) (c : ∀ ψ : Pt p V, Continuous ψ → Continuous (ω ψ) ∧ Continuous (ω' ψ))
    (b : ∀ φ ∈ BoundedCharacterFunctions p V, φ ∘ ω ∈ BoundedCharacterFunctions p V ∧ φ ∘ ω' ∈ BoundedCharacterFunctions p V) (S) : (∀ R R' : _ → Prop, (∀ ψ, R ψ → R' (ω ψ)) → HoldsOffThinSubset S R → HoldsOffThinSubset (ω '' S) R') ∧ (IsPrimeDivisorOfDisc S → IsPrimeDivisorOfDisc (ω '' S)) := by
  refine ⟨fun R R' i ⟨φ, f, ⟨ψ, m, u, v⟩, w⟩ => ⟨_, (b φ f).2, ⟨_, ⟨ψ, m, rfl⟩, (c ψ u).1, by simpa [e] using v⟩, by
    rintro _ ⟨ψ, m, rfl⟩ u v; exact i _ (w ψ m (e ψ ▸ (c _ u).2) (by simpa [e] using v))⟩, ?_⟩
  rintro ⟨⟨φ, f, rfl⟩, ne, ⟨g, -, ⟨θ, -, t1, t2⟩, t3⟩, pr⟩
  refine ⟨⟨_, (b φ f).2, Set.ext fun ψ => ⟨?_, fun o => ⟨_, ⟨(c _ o.1).2, o.2⟩, e' ψ⟩⟩⟩, ne.image _, ⟨_, (b φ f).2, ⟨ω θ, trivial, (c _ t1).1, fun o => t3 θ trivial t1 t2 ⟨t1, e θ ▸ o⟩⟩, ?_⟩,
    fun a u d v o => by simpa only [Set.forall_mem_image, Function.comp_apply] using pr _ (b a u).1 _ (b d v).1 fun ψ w => o _ ⟨ψ, w, rfl⟩⟩
  · rintro ⟨ψ, o, rfl⟩
    exact ⟨(c _ o.1).1, (congrArg φ (e ψ)).trans o.2⟩
  · rintro _ - - o ⟨ψ, w, rfl⟩
    exact o ((congrArg φ (e ψ)).trans w.2)
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {F U : Subgroup Y.Q} {k : MulAut Y.Q} (n : k ∈ Subgroup.normalizer (G : Set (MulAut Y.Q)))
include n
theorem map_conj_le_and_relIndex_ne_zero {S : Subgroup (MulAut Y.Q)} (le : S ≤ G) : S.map (conj k).toMonoidHom ≤ G ∧ ∀ T : Subgroup _, T.relIndex G ≠ 0 → (T.map (conj k).toMonoidHom).relIndex G ≠ 0 := by
  have e : G.map (conj k).toMonoidHom = G := Subgroup.ext fun u => Subgroup.mem_map_equiv.trans (by simpa using (Subgroup.mem_normalizer_iff''.1 n u).symm)
  exact ⟨(Subgroup.map_mono le).trans e.le, fun T o => by rwa [← e, Subgroup.relIndex_map_map_of_injective _ _ (conj k).injective]⟩
theorem vertex_map_mulAut (v : IsVertexSubgroup G F) : IsVertexSubgroup G (F.map k.toMonoidHom) := by
  obtain ⟨S, le, i, f, a, u, b, w, c⟩ := v
  refine ⟨_, (map_conj_le_and_relIndex_ne_zero n le).1, mt (Subgroup.relIndex_eq_zero_of_le_left ((Subgroup.map_sup _ _ _).trans_le (sup_le_sup_left ?_ _))) ((map_conj_le_and_relIndex_ne_zero n le).2 _ i), k.surjective.forall.2 fun y => ?_, _, ⟨a, u, rfl⟩, _, ⟨b, w, rfl⟩,
    fun z => c (z.of_map k.injective)⟩
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨k q, MulEquiv.ext fun y => by simp⟩
  refine (Subgroup.mem_map_iff_mem k.injective).trans ((f y).trans ((Set.finite_image_iff k.injective.injOn).symm.trans (iff_of_eq (congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)))))
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨⟨_, s, s.2, rfl⟩, show k (s.1 (k⁻¹ (k y))) = k (s.1 y) by simp⟩
  · rintro ⟨⟨_, s, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨s, m⟩, rfl⟩, show k (s y) = k (s (k⁻¹ (k y))) by simp⟩
theorem nd_apply_of_continuous (c : Continuous k) {x} (h : HoldsForPowersOnAllLayers p G x) : HoldsForPowersOnAllLayers p G (k x) := ⟨fun z => h.1 (k.map_eq_one_iff.1 z), fun O i cr m => by
  have e := Ke_of_Cr cr c
  rw [← map_pow] at m ⊢
  obtain ⟨S, le, a, b⟩ := h.2 O i cr ((e.2 _).1 m)
  refine ⟨_, (map_conj_le_and_relIndex_ne_zero n le).1, (map_conj_le_and_relIndex_ne_zero n le).2 _ a, ?_⟩
  rintro _ ⟨s, u, rfl⟩
  exact ⟨((e.mul ⟨cr.1, (b s u).1⟩).mul e.inv).2, fun l l' v w => by simpa using (b s u).2 _ _ (isForm_comp_of_isOpenInvariant v c e) (isForm_comp_of_isOpenInvariant w c e)⟩⟩
theorem yt_le_comap_funLeft {κ : U →* U} (c : Continuous κ) (e : ∀ y, (κ y).1 = k y) {ψ : Pt p U} : VertexKilledCocycles G U ψ ≤ (VertexKilledCocycles G U (ψ.comp κ)).comap (LinearMap.funLeft _ _ κ) := fun d m => ⟨comp_mem_zc_comp c m.1, (Submodule.mem_iInf _).2 fun F => (Submodule.mem_iInf _).2 fun v =>
  (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft _ _ κ) (Kf F U (ψ.comp κ)))).2 (by exact fun d ⟨a, s, b⟩ => Submodule.subset_span ⟨comp_mem_zc_comp c a, s, fun y w => b _ ⟨y, w, (e y).symm⟩⟩)
    ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 _) (vertex_map_mulAut n v))⟩
theorem iInf_perp_vertexKilledCocycles_le_comap_funLeft (κ : U ≃* U) (c : Continuous κ) (c' : Continuous κ.symm) (e : ∀ y, (κ.symm y).1 = k y) {ψ ψ' : Pt p U} (q : ψ' = ψ.comp κ.toMonoidHom) :
    (⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (VertexKilledCocycles G U χ)) ≤ (⨅ χ, ⨅ _ : χ * ψ' = 1, pq ψ' (VertexKilledCocycles G U χ)).comap (LinearMap.funLeft _ _ κ) := fun d m => (Submodule.mem_iInf _).2 fun χ => (Submodule.mem_iInf _).2 fun z => by
  subst q
  have z' : χ.comp κ.symm.toMonoidHom * ψ = 1 := MonoidHom.ext fun y => by simpa using DFunLike.congr_fun z (κ.symm y)
  obtain ⟨a, b⟩ := (mem_pq_iff z').1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m _) z')
  refine (mem_pq_iff z).2 ⟨comp_mem_zc_comp (k := κ.toMonoidHom) c a, fun v w => ?_⟩
  obtain ⟨b, u⟩ := b _ (yt_le_comap_funLeft n (κ := κ.symm.toMonoidHom) c' e w)
  exact ⟨b ∘ κ, u.1.comp c, fun s t => by simpa [LinearMap.funLeft_apply] using u.2 (κ s) (κ t)⟩
theorem image_comp_mem_jv (o : IsOpen (U : Set Y.Q)) (c : Continuous k) {κ : U →* U} (e : ∀ y, (κ y).1 = k y) {S} (m : S ∈ RankJumpSets G U) : (·.comp κ) '' S ∈ RankJumpSets G U := by
  have := U.quotient_finite_of_isOpen o
  have i := Subgroup.relIndex_mul_index (show U.map k.toMonoidHom ≤ U by rintro _ ⟨y, w, rfl⟩; exact (e ⟨y, w⟩ ▸ (κ _).2 :))
  rw [Subgroup.index_map_of_bijective k.bijective, mul_eq_right₀ Subgroup.index_ne_zero_of_finite, Subgroup.relIndex_eq_one] at i
  obtain ⟨κ, rfl⟩ : ∃ τ : U ≃* U, κ = τ.toMonoidHom := ⟨.ofBijective κ ⟨fun a b z => Subtype.ext (k.injective (by rw [← e, ← e, z])), fun y => let ⟨z, a, b⟩ := i y.2; ⟨⟨z, a⟩, Subtype.ext ((e _).trans b)⟩⟩, rfl⟩
  have e' : ∀ y, (κ.symm y).1 = k⁻¹ y := fun y => k.eq_symm_apply.2 ((e _).symm.trans (by simp))
  have c1 : Continuous κ := continuous_induced_rng.2 ((c.comp continuous_subtype_val).congr fun y => (e y).symm)
  have c2 : Continuous κ.symm := continuous_induced_rng.2 (((continuous_inv_mulAut_of_t2 c).comp continuous_subtype_val).congr fun y => (e' y).symm)
  have i1 : ∀ ψ : Pt p U, (ψ.comp κ.toMonoidHom).comp κ.symm.toMonoidHom = ψ := fun ψ => MonoidHom.ext (by simp)
  have i2 : ∀ ψ : Pt p U, (ψ.comp κ.symm.toMonoidHom).comp κ.toMonoidHom = ψ := fun ψ => MonoidHom.ext (by simp)
  let T := LinearEquiv.funCongrLeft ℂ_[p] ℂ_[p] κ.toEquiv
  have mp : ∀ {A B : Submodule ℂ_[p] (U → ℂ_[p])}, A ≤ B.comap (LinearMap.funLeft _ _ κ) → B ≤ A.comap (LinearMap.funLeft _ _ κ.symm) → A.map T.toLinearMap = B := fun a b =>
    (Submodule.map_le_iff_le_comap.2 a).antisymm fun d w => ⟨_, b w, T.apply_symm_apply d⟩
  have r : ∀ ψ : Pt p U, rk G (ψ.comp κ.toMonoidHom) = rk G ψ := fun ψ => by
    rw [rk, rk, ← mp (iInf_perp_vertexKilledCocycles_le_comap_funLeft (inv_mem n) κ c1 c2 e' rfl) (iInf_perp_vertexKilledCocycles_le_comap_funLeft n κ.symm c2 c1 e (i1 ψ).symm), ← (Submodule.Quotient.equiv _ _ T (mp (yt_le_comap_funLeft n (ψ := ψ) c1 e) (by
      have := yt_le_comap_funLeft (inv_mem n) (κ := κ.symm.toMonoidHom) (ψ := ψ.comp κ.toMonoidHom) c2 e'; rwa [i1] at this))).finrank_map_eq, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  have fv := (u_as' kf_holds Y U U o o).1
  have := fv.1
  have pb := fun (j : U →* U) c => (boundedRingNoetherianFactorial_holds p U fv).2.2.2.2.2 U j (·.comp j) 1 (.const 1) c fun _ _ => (mul_one _).symm
  have t := ti_and_pd_image (ω := (·.comp κ.toMonoidHom)) (ω' := (·.comp κ.symm.toMonoidHom)) i1 i2 (fun ψ a => ⟨a.comp c1, a.comp c2⟩) (fun φ f => ⟨pb _ c1 φ f, pb _ c2 φ f⟩) S
  exact ⟨t.2 m.1, t.1 _ _ (fun ψ a => by rwa [r]) m.2⟩
omit n
theorem fix_of (pa : IntersectionNumbers) (kf : OrthogonalFamiliesFinite) (v1 : V1) (v4 : V4) (x0 : X0) (e1 : E1) (e4 : E4) (e5 : E5) (ni : VirtuallySolubleAction.NoIdempotentAtTrivialCharacter) (oc : TranslateCount) (ks : SaturatedFamilies₂) : NormalSubgroupNodeGivesNode := by
  intro p _ Y G P cG ⟨iP, E, _, _, _, _, κ, cκ, eP⟩ _ nP inf fo x nx
  have cP : ∀ k ∈ P, Continuous k := by rintro _ m; obtain ⟨e, rfl⟩ := eP.le m; exact cκ.comp (continuous_const.prodMk continuous_id)
  by_cases nr : ∀ a, HoldsForPowersOnAllLayers p G a → ∃ b, HoldsForPowersOnAllLayers p G b ∧ ¬ Og a b
  · obtain ⟨U, lo⟩ := (v4 p Y G cG inf fo nr).2
    obtain ⟨U, -, lo, xz⟩ := x0 p Y G cG inf fo nr U lo
    refine u_as' oc Y P iP cP U (RankJumpSets G) (VertexPerpPointSets G) lo.1 (fun O le o => let ⟨a, b, c⟩ := e1 p Y G cG inf fo nr U lo xz O le o; ⟨a, fun S m => ⟨m.1, fun _ ⟨k, u, v⟩ => image_comp_mem_jv (nP u) o (cP k u) v m⟩, b, c,
      (e4 p Y G cG inf fo nr U lo xz O le o).1, e5 p Y G cG inf fo nr U lo xz O le o⟩) ?_
    obtain ⟨b, nb, z⟩ := nr x nx
    simp only [Og, not_forall] at z
    obtain ⟨O, cr, g, i, z⟩ := z
    have pw : ∀ {y}, HoldsForPowersOnAllLayers p G y → y ^ i ≠ 1 → HoldsForPowersOnAllLayers p G (y ^ i) := fun {y} a b => ⟨b, fun O j c => pow_mul y i j ▸ a.2 O _ c⟩
    obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
    obtain ⟨-, -, F, v, -⟩ := v1 p Y G cG inf fo O _ _ cr.1 (pw nx fun e => z ((pairing_zero_iff h cr.1).2 (u_cm h cr.1 (e ▸ .one_left _)))) (nd_apply_of_continuous (k := conj g) (nP (iP ⟨g, rfl⟩)) (hasMultiplier_conj_one g).1
      (pw nb fun e => z ((pairing_zero_iff h cr.1).2 (u_cm h cr.1 (by simp [e]))))) z
    exact (u_as' ni Y Y.Q conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop) (fun g => ⟨(hasMultiplier_conj_one g).1, by simp, fun u _ => ⟨1, trivial, fun l a => by
      have := fun s t => (a.2.2.2 s trivial t trivial).2
      have t := this g g⁻¹
      have s := this 1 1
      simp only [MulAut.conj_apply, this, Pi.one_apply, one_mul, mul_inv_cancel] at s t ⊢
      linear_combination (p - 1 : ℂ_[p]) * s - t⟩⟩) U le_rfl lo.1 U le_rfl lo.1.1 _ (u_as' ks Y U (uc p U) _ lo.1.1 (fun _ _ => rfl) fun ψ c => le_iInf₂ fun χ z => bc_le_pq z c
        (sup_le (bc_le_zc (continuous_of_mul_eq_one z c)) (Submodule.span_le.2 (by rintro _ ⟨s, -, a, -, rfl⟩; exact a χ (continuous_of_mul_eq_one z c))))).1 ((e4 p Y G cG inf fo nr U lo xz U le_rfl lo.1.1).2 F v)).imp fun S w => ⟨⟨F, v, w.1⟩, w.2⟩
  push Not at nr
  obtain ⟨x, nx, z⟩ := nr
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  obtain ⟨T, hT⟩ := kf p Y {a | ∃ k ∈ P, k x = a} (by
    rintro _ ⟨k, u, rfl⟩ _ ⟨k', v, rfl⟩ O cr g i
    obtain ⟨q, w⟩ := exists_hasMultiplier_of_continuous h (cP k u)
    have m := mul_mem (inv_mem u) v
    simpa [pairing_zero_iff h cr.1] using ((h O cr.1).2.2.1 k q w (Ke_of_Cr cr w.1) _ _).trans (mul_eq_zero_of_right _ ((pairing_zero_iff h cr.1).1 (z _ (nd_apply_of_continuous (nP m) (cP _ m) nx) O cr (k⁻¹ g) i))))
  refine ⟨x, nx.1, fun O i cr m => ?_⟩
  have := O.quotient_finite_of_isOpen cr.1
  have := normal_of_Cr cr
  let A := fun y => {z | ∀ l l' : Y.Q → ℤ_[p], IsZeroExtendedHom O l → IsZeroExtendedHom O l' → l y * l' z = l z * l' y}
  have a1 : ∀ k ∈ P, ∀ y z, z ∈ A y → k z ∈ A (k y) := fun k u y z w l l' a b => w _ _ (isForm_comp_of_isOpenInvariant a (cP k u) (Ke_of_Cr cr (cP k u))) (isForm_comp_of_isOpenInvariant b (cP k u) (Ke_of_Cr cr (cP k u)))
  refine ⟨(stabilizer P (A (x ^ i))).map P.subtype, Subgroup.map_subtype_le _, ?_, by
    rintro _ ⟨k, w, rfl⟩; exact ⟨(Ke_of_Cr cr (cP _ k.2)).2, (show k • A _ = A _ from w).le ⟨_, fun _ _ _ _ => rfl, rfl⟩⟩⟩
  rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective P.subtype_injective, index_stabilizer]
  refine Set.ncard_ne_zero_of_mem (mem_orbit_self _) (((Set.finite_range fun w : T × (Y.Q ⧸ O) => A (w.2.out⁻¹ * w.1.1 ^ O.index * w.2.out)).insert (A 1)).subset ?_)
  rintro _ ⟨k, rfl⟩
  obtain ⟨t, u, q, v⟩ := hT _ ⟨_, k.2, rfl⟩
  obtain ⟨e, ce, rfl, r, -⟩ := (AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.1 t
  obtain ⟨s, hs⟩ := r.ge (pow_mem v i)
  rw [conj_pow, ← map_pow] at hs
  show k • A _ ∈ _
  rw [show k • A (x ^ i) = A (k.1 (x ^ i)) from Set.ext fun y => Set.mem_smul_set_iff_inv_smul_mem.trans ⟨fun w => k.1.apply_symm_apply y ▸ a1 _ k.2 _ _ w, fun w => k.1.symm_apply_apply (x ^ i) ▸ a1 _ k⁻¹.2 _ _ w⟩]
  replace m := cr.2 _ (cP _ k.2) _ m
  generalize k.1 (x ^ i) = y at *
  refine (em (s = 1)).imp (fun w => congrArg A (by simpa [w, eq_comm] using hs)) fun w => ⟨(⟨_, u⟩, q), ?_⟩
  obtain ⟨o, d⟩ := QuotientGroup.mk_out_eq_mul O q
  have : ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom O l → s.toAdd * l ((q : Y.Q ⧸ O).out⁻¹ * e (ofAdd 1) ^ O.index * (q : Y.Q ⧸ O).out) = O.index * l y := fun l a => by
    obtain ⟨f, hf⟩ := exists_monoidHom_eq_form a
    let j := ((conj q⁻¹).toMonoidHom.comp (e.comp (powMonoidHom O.index))).codRestrict O fun z => by simpa using this.conj_mem' _ (O.pow_index_mem (e z)) q
    have := map_ofAdd_mul_eq_of_eq (f := .id _) (g := f.comp j) continuous_id ((a.1.comp ((hasMultiplier_conj_one q⁻¹).1.comp (ce.comp (continuous_pow _)))).congr fun z => hf (j z)) (a := (f (j (ofAdd 1))).toAdd) (b := 1) rfl s.toAdd
    rw [← nsmul_eq_mul, ← u_n a m, ← congrFun (form_comp_conj a o.2), d]
    simpa [← hf, j, show e s ^ O.index = q * y ^ O.index * q⁻¹ by rw [hs, conj_pow], mul_assoc] using congrArg toAdd this
  have i0 := Nat.cast_ne_zero (R := ℤ_[p]).2 (Subgroup.index_ne_zero_of_finite (H := O))
  exact Set.ext fun z => forall₄_congr fun l l' a b => ⟨fun u => mul_left_cancel₀ i0 (by linear_combination s.toAdd * u - l' z * this l a + l z * this l' b),
    fun u => mul_left_cancel₀ (show s.toAdd ≠ 0 from w) (by linear_combination (O.index : ℤ_[p]) * u + l' z * this l a - l z * this l' b)⟩
end ProPGrothendieck.SO.U
