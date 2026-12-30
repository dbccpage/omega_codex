import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField Multiplicative ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Field F] [Algebra (Qb p) F] [Field F'] [Algebra (Qb p) F'] {ε : F →ₐ[Qb p] F'} {L : IntermediateField (Qb p) F} {W V : ValuationSubring F}
  {W' V' : ValuationSubring F'} {v : AbsoluteValue F ℝ} {v' : AbsoluteValue F' ℝ} {D : Derivation (Qb p) F F} {D' : Derivation (Qb p) F' F'} {x a s : F}
theorem map_mem_localRing_map (h : ∀ a, ε a ∈ W' ↔ a ∈ W) (m : a ∈ ModelLocalRing L x W) : ε a ∈ ModelLocalRing (L.map ε) (ε x) W' := by
  obtain ⟨y, y1, y2, b, b1, b2, b3⟩ := m
  exact ⟨ε y, (h y).2 y1, y2.imp (congrArg ε) fun e => by rw [e, map_inv₀], ε b, map_mem_Ch_iff.2 b1, (compatibility₄ h).eq_one_iff_eq_one.2 b2, map_mul ε a b ▸ map_mem_Ch_iff.2 b3⟩
theorem towerFrame_sz (h : ∀ a, ε a ∈ W' ↔ a ∈ W) (k : ∀ a, ε a ∈ V' ↔ a ∈ V) (pl : IsPlaceTrivialOnConstants (Qb p) V) (s : PlaceLiesInResidueDisc (L.map ε) (ε x) W' V') : PlaceLiesInResidueDisc L x W V := ⟨pl, fun a m => by
  obtain ⟨c, c1, c2⟩ := s.2 _ (map_mem_localRing_map h m)
  exact ⟨c, by rwa [← ε.commutes, ← map_sub, valuation_map_lt_one_iff k] at c1, fun o => c2 ((valuation_map_lt_one_iff h).2 o)⟩⟩
theorem isParameterAt_map_field (h : ∀ a, ε a ∈ W' ↔ a ∈ W) (u : IsParameterAt L W s) : IsParameterAt (L.map ε) W' (ε s) := ⟨apply_mem_map_intermediateField_iff₂.2 u.1, (valuation_map_lt_one_iff h).2 u.2.1, by
  rintro _ ⟨a, m, rfl⟩ o
  exact (compatibility₄ h _ _).2 (u.2.2 a m ((valuation_map_lt_one_iff h).1 o))⟩
theorem Rg_of_Rg_map (hv : ∀ a, v' (ε a) = v a) (hD : ∀ a, ε (D a) = D' (ε a)) (na : IsNonarchimedean v') {ξ : F} (r : ReducesToRegularForm v' D' (L.map ε) (ε ξ)) : ReducesToRegularForm v D L ξ := ⟨apply_mem_map_intermediateField_iff₂.1 r.1, fun W s w u => by
  obtain ⟨W', w', l⟩ := exists_Pt_extension hv na w
  have := r.2 W' _ w' (isParameterAt_map_field l u)
  rwa [← hD, ← map_div₀, l] at this⟩
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
theorem cusp_index_eq_of_range_conj {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (b : 2 < 2 * g + n) {i j : Fin n} {q : Q} (e : Set.range (S.c j) = (fun y => q * y * q⁻¹) '' Set.range (S.c i)) : j = i := by
  have cu := CuspidalExtension.unitriangular_CU_holds p g n Q S b
  obtain ⟨_, ⟨t, rfl⟩, e1⟩ : S.c j (ofAdd 1) ∈ (fun y => q * y * q⁻¹) '' Set.range (S.c i) := e ▸ ⟨_, rfl⟩
  obtain ⟨t', e2⟩ : q * S.c i (ofAdd 1) * q⁻¹ ∈ Set.range (S.c j) := e.symm ▸ ⟨_, ⟨_, rfl⟩, rfl⟩
  have k := DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one ((MulAut.conj q).toMonoidHom.comp (S.c i).toMonoidHom) ((S.c j).toMonoidHom.comp (AddMonoidHom.mulLeft t'.toAdd).toMultiplicative)
    ((continuous_const.mul (S.c i).continuous).mul continuous_const) ((S.c j).continuous.comp (continuous_ofAdd.comp ((continuous_const.mul continuous_id).comp continuous_toAdd))) (by simpa using e2.symm)) t
  have k' : t'.toAdd * t.toAdd = 1 := Multiplicative.ofAdd.injective ((cu.2.2 j).1 (k.symm.trans e1))
  exact ((cu.2.2 j).2.2 i (Units.mkOfMulEqOne _ _ ((mul_comm _ _).trans k')) (isConj_iff.2 ⟨q, e1⟩)).1.symm
theorem not_free_closed_surface_of_commutator_ne_one {r g : ℕ} {x : Fin (r + 2) → Q} (fe : A.IsFreeProPOn₂ p x) (S : CuspidalExtension.ProPSurfaceGroup p g 0 Q) {u v : Q} (ne : u * v * u⁻¹ * v⁻¹ ≠ 1) : False := by
  classical
  have g2 := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm S ne
  have rl : ∀ (D : Type) [Group D] (t : Q →* D), CuspidalExtension.rel (t ∘ S.a) (t ∘ S.b) (Fin.elim0 : Fin 0 → D) = 1 := fun D _ t => by
    have := congrArg t S.one
    simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def] using this
  have h1 : 2 * g ≤ r + 2 := by
    have hD : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card, ZMod.card])
    have r1 : ∀ a b : Fin g → Multiplicative (ZMod p), CuspidalExtension.rel a b (Fin.elim0 : Fin 0 → Multiplicative (ZMod p)) = 1 := fun a b => by
      simp [CuspidalExtension.rel]
    choose t ht using fun ab : (Fin g → Multiplicative (ZMod p)) × (Fin g → Multiplicative (ZMod p)) => (S.univ _ hD ab.1 ab.2 _ (r1 ab.1 ab.2)).exists
    have ij : Function.Injective fun ab => t ab ∘ x := fun α β e => by
      have := (fe.2 _ hD (t α ∘ x)).unique ⟨(ht α).1, rfl⟩ ⟨(ht β).1, e.symm⟩
      exact Prod.ext (funext fun i => by rw [← (ht α).2.1 i, this, (ht β).2.1 i]) (funext fun i => by rw [← (ht α).2.2.1 i, this, (ht β).2.2.1 i])
    have := Fintype.card_le_of_injective _ ij
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_multiplicative, ZMod.card, ← pow_add] at this
    have := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 this
    omega
  obtain ⟨N, hN⟩ := CuspidalExtension.exists_openNormalSubgroup_coset_subset_nhds (isOpen_compl_singleton.mem_nhds (show u * v * u⁻¹ * v⁻¹ ∈ ({1} : Set Q)ᶜ from ne))
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Q ⧸ N.toSubgroup)
  have hD : IsPGroup p (Q ⧸ N.toSubgroup) := (S.pro N.toOpenSubgroup).elim fun e he => IsPGroup.of_card he
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  choose t ht using fun α => (fe.2 (Q ⧸ N.toSubgroup) hD α).exists
  have ij : Function.Injective fun α => (t α ∘ S.a, t α ∘ S.b) := fun α β e => by
    have := (S.univ _ hD _ _ _ (rl _ (t α))).unique ⟨(ht α).1, fun _ => rfl, fun _ => rfl, (·.elim0)⟩
      ⟨(ht β).1, fun i => (congrFun (congrArg Prod.fst e) i).symm, fun i => (congrFun (congrArg Prod.snd e) i).symm, (·.elim0)⟩
    rw [← (ht α).2, this, (ht β).2]
  have := Fintype.card_lt_of_injective_not_surjective _ ij fun s => by
    obtain ⟨α, e⟩ := s (Fin.cons (QuotientGroup.mk' N.toSubgroup u) fun _ => 1, Fin.cons (QuotientGroup.mk' N.toSubgroup v) fun _ => 1)
    have o := rl _ (t α)
    rw [show ⇑(t α) ∘ S.a = _ from congrArg Prod.fst e, show ⇑(t α) ∘ S.b = _ from congrArg Prod.snd e] at o
    exact hN 1 (by simpa [CuspidalExtension.rel, List.ofFn_succ] using o) rfl
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add] at this
  exact this.not_ge (Nat.pow_le_pow_right Fintype.card_pos (by omega))
omit [TopologicalSpace Q] [Pf Q] in
theorem eq_image_conj_of_image_conj_eq {A B : Set Q} {a b : Q} (e : (fun y => a * y * a⁻¹) '' A = (fun y => b * y * b⁻¹) '' B) : A = (fun y => a⁻¹ * b * y * (a⁻¹ * b)⁻¹) '' B := by
  have : A = (fun y => a⁻¹ * y * a) '' ((fun y => a * y * a⁻¹) '' A) := by rw [Set.image_image]; simp [mul_assoc]
  rw [this, e, Set.image_image]
  simp [mul_assoc]
theorem exists_cusp_pow_mem_closed_subgroup {γ n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ n Q) {K : Subgroup Q} (c : IsClosed (K : Set Q)) {i : Fin n} {o : Q} {t : Multiplicative ℤ_[p]} {a : ℕ} (w : (o * S.c i t * o⁻¹) ^ p ^ a ∈ K)
    (n1 : (o * S.c i t * o⁻¹) ^ p ^ a ≠ 1) : ∃ b : ℕ, ∀ t, (o * S.c i t * o⁻¹) ^ p ^ b ∈ K := by
  obtain ⟨g, hg⟩ : ∃ g : Multiplicative ℤ_[p] →* Q, ∀ t, g t = o * S.c i t * o⁻¹ := ⟨(MulAut.conj o).toMonoidHom.comp (S.c i).toMonoidHom, fun _ => rfl⟩
  have gc : Continuous g := (funext hg : ⇑g = _) ▸ (continuous_const.mul (S.c i).continuous).mul continuous_const
  simp only [← hg, ← map_pow] at w n1 ⊢
  generalize t ^ p ^ a = T at w n1
  have s0 : T.toAdd ≠ 0 := fun e => n1 (by rw [show T = 1 from toAdd_eq_zero.1 e, map_one])
  have all : ∀ z : ℤ_[p], g (ofAdd (z * T.toAdd)) ∈ K := fun z => PadicInt.denseRange_natCast.induction_on (p := fun z => g (ofAdd (z * T.toAdd)) ∈ K) z
    (c.preimage (gc.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))) fun k => by
      rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]; exact pow_mem w k
  have sp := PadicInt.unitCoeff_spec s0
  generalize PadicInt.unitCoeff s0 = u at sp
  refine ⟨T.toAdd.valuation, fun t' => ?_⟩
  rw [show t' ^ p ^ T.toAdd.valuation = ofAdd (t'.toAdd * (u⁻¹ : ℤ_[p]ˣ) * T.toAdd) from Multiplicative.toAdd.injective ?_]
  · exact all _
  · rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_pow]
    conv_rhs => rw [sp]
    rw [mul_assoc, Units.inv_mul_cancel_left, mul_comm]
variable {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q}
omit [Pf Q] in
theorem mem_inertia_iff_conj_cusp {γ n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ n Q} {V} (m : brM h S V) (U i) (s : Ge M) (o : ∀ z, s.1 z ∈ U ↔ z ∈ V i) (y) : y ∈ AbsoluteGenusZero.InertiaImage h U ↔ ∃ t, h s * S.c i t * (h s)⁻¹ = y := by
  rw [iv_eq_conj_image s o, (m.1 i).2.1, ← Set.range_comp]; rfl
variable [IsAlgClosed Ω]
theorem exists_places_for_surfaceWord (G : HyperbolicCurves.IsProPCurveGroup p C h) {g₀ n₀ : ℕ} {S₀ : CuspidalExtension.ProPSurfaceGroup p g₀ n₀ Q} {V₀} (m₀ : brM h S₀ V₀) (b₀ : 2 < 2 * g₀ + n₀) {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Q) (b : 2 < 2 * γ + (r + 1))
    (hS : ∀ H : Set Q, ((∃ U, IsPlaceTrivialOnConstants (Qb p) U ∧ H = AbsoluteGenusZero.InertiaImage h U) ∧ H ≠ {1}) ↔ ∃ i q, H = MulAut.conj q '' Set.range (S.c i)) {V : ValuationSubring Ω} (pv : IsPlaceTrivialOnConstants (Qb p) V)
    (hV : AbsoluteGenusZero.InertiaImage h V = Set.range (S.c 0)) : ∃ V', V' 0 = V ∧ brM h S V' := by
  have := G.1.2.2.2.1
  have ex : ∀ i, ∃ U, IsPlaceTrivialOnConstants (Qb p) U ∧ AbsoluteGenusZero.InertiaImage h U = Set.range (S.c i) ∧ (i = 0 → U = V) := fun i => by
    by_cases o : i = 0
    · exact ⟨V, pv, o ▸ hV, fun _ => rfl⟩
    · obtain ⟨⟨U, u, e⟩, -⟩ := (hS _).2 ⟨i, 1, rfl⟩
      exact ⟨U, u, e.symm.trans (by simp), fun a => (o a).elim⟩
  choose V' v1 v2 v3 using ex
  have key : ∀ U U', IsPlaceTrivialOnConstants (Qb p) U → IsPlaceTrivialOnConstants (Qb p) U' → AbsoluteGenusZero.InertiaImage h U ≠ {1} → AbsoluteGenusZero.InertiaImage h U' = AbsoluteGenusZero.InertiaImage h U → ∃ s : Ge M, ∀ z, s.1 z ∈ U' ↔ z ∈ U := fun U U' u u' n e => by
    obtain ⟨i, s, o⟩ := (m₀.2 U u).resolve_left n
    obtain ⟨i', s', o'⟩ := (m₀.2 U' u').resolve_left (e ▸ n)
    have a := iv_eq_conj_image (h := h) s o
    have a' := iv_eq_conj_image (h := h) s' o'
    rw [(m₀.1 _).2.1] at a a'
    obtain rfl : i' = i := cusp_index_eq_of_range_conj S₀ b₀ (eq_image_conj_of_image_conj_eq (a'.symm.trans (e.trans a)))
    exact ⟨s' * s⁻¹, fun z => (o' (s.1.symm z)).trans ((o _).symm.trans (iff_of_eq (congrArg (· ∈ U) (s.1.apply_symm_apply z))))⟩
  refine ⟨V', v3 0 rfl, fun i => ⟨v1 i, v2 i, fun j o => ?_⟩, fun U u => ?_⟩
  · obtain ⟨s, -, l⟩ := ((place_comap_and_exists_conj ⊤ isClosed_univ M.val forall_top_fixed_iff_mem_range_val).2 (V' i) (v1 i)).2 (V' j) (v1 j) fun a => o a a.2
    exact cusp_index_eq_of_range_conj S b (q := h s) (by rw [← v2, ← v2]; exact iv_eq_conj_image s l)
  · by_cases n : AbsoluteGenusZero.InertiaImage h U = {1}
    · exact .inl n
    obtain ⟨i, q, e⟩ := (hS _).1 ⟨⟨U, u, rfl⟩, n⟩
    obtain ⟨s, rfl⟩ := G.2.2.1 q
    obtain ⟨W, w, o⟩ := exists_place_apply_mem_iff (v1 i) s
    have f : AbsoluteGenusZero.InertiaImage h W = AbsoluteGenusZero.InertiaImage h U := (iv_eq_conj_image s o).trans (by rw [v2, e]; rfl)
    obtain ⟨σ, l⟩ := key W U w u (f ▸ n) f.symm
    exact .inr ⟨i, σ * s, fun z => (l _).trans (o z)⟩
end ProPGrothendieck.CurveTowers.W
