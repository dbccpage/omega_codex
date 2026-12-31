import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FramedElementsOpen
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.MovedCharacter

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters HasOpenSymplecticImage₂ MarkedGroupWithDouble D1 HasPointPushes)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)
theorem Fz_handles_and_marks : IsFreeProPOn₄ p (Sum.elim (Sum.elim M.a M.b) (M.x ∘ Fin.succ)) := fun P _ _ o ξ => by
  have r := M.mk'.2.2.1
  rw [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, List.prod_cons, mul_eq_one_iff_inv_eq, ← mul_inv_eq_iff_eq_mul] at r
  refine (existsUnique_congr fun t => and_congr_right' ⟨fun u => funext ?_, fun u => ⟨fun i => congrFun u (.inl (.inl i)), fun i => congrFun u (.inl (.inr i)), Fin.cases ?_ fun i => congrFun u (.inr i)⟩⟩).1
    (M.mk'.2.2.2 P o (ξ ∘ .inl ∘ .inl) (ξ ∘ .inl ∘ .inr) (Fin.cons ((CuspedSurfaceGroupWeights.rel (n := 0) (ξ ∘ .inl ∘ .inl) (ξ ∘ .inl ∘ .inr) Fin.elim0)⁻¹ * (List.ofFn (ξ ∘ .inr)).prod⁻¹) (ξ ∘ .inr)) (by simp [CuspedSurfaceGroupWeights.rel, Function.comp_def]))
  · rintro ((i | i) | i)
    exacts [u.1 i, u.2.1 i, u.2.2 i.succ]
  · simp [← r, CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, ← u, Function.comp_def]
theorem exists_character_with_values (α β : Fin M.g → ℤ_[p]) (ξ : Fin (M.n + 1) → ℤ_[p]) (h : ∑ c, ξ c = 0) : ∃ l : M.Q →* Multiplicative ℤ_[p], Continuous l ∧ (∀ i, l (M.a i) = .ofAdd (α i)) ∧
    (∀ i, l (M.b i) = .ofAdd (β i)) ∧ ∀ c, l (M.x c) = .ofAdd (ξ c) :=
  CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_markLim p _ _ _ M.mk' _ (CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p) _ _ _ (by simp only [CuspedSurfaceGroupWeights.rel, List.prod_ofFn, ← ofAdd_sum, h]; simp)
variable {M}
theorem conjugator_mem_procyclic_mark {c : Fin (M.n + 1)} {t z : M.Q} (h : z ∈ Cyc (M.x c)) (e : M.x c = t * z * t⁻¹) : t ∈ Cyc (M.x c) := by
  obtain ⟨h1, -, h3⟩ := CuspedSurfaceGroupWeights.CuspGroups₂.cusp_main_of p (CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) M.Y.odd M.Q _ _ _ _ _ M.pro M.mk'
  exact (h3 c c t z (fun o => (h1 c).1 (by simp [e, o])) h (e ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))).2
theorem character_eq_one_of_mem_cyc {y z : M.Q} {l : M.Q →* Multiplicative ℤ_[p]} (cl : Continuous l) (o : l y = 1) (h : z ∈ Cyc y) : l z = 1 :=
  Subgroup.topologicalClosure_minimal (t := l.ker) _ (Subgroup.zpowers_le.2 o) (isClosed_eq cl continuous_const) h
theorem not_Mo_inner : ¬ MarkedSurfaceGroups.MovesEnough p M.a M.b M.x (Set.range fun q => MulAut.conj q) := by
  rintro (⟨-, h3, ps⟩ | ⟨h1, ⟨N, hN⟩, -⟩)
  · let i : Fin (M.n + 1) := ⟨1, by omega⟩
    let j : Fin (M.n + 1) := ⟨2, by omega⟩
    have n0 : (0 : Fin (M.n + 1)) ≠ .last _ := by simp [Fin.ext_iff]; omega
    have n1 : i ≠ .last _ := by simp [Fin.ext_iff, i]; omega
    have n2 : Fin.last _ ≠ j := by simp [Fin.ext_iff, j]; omega
    have n3 : i ≠ j := by simp [i, j]
    have n4 : 0 ≠ j := by simp [Fin.ext_iff, j]
    have n5 : i ≠ 0 := by simp [Fin.ext_iff, i]
    obtain ⟨_, ⟨q, rfl⟩, t, s, s0, h⟩ := ps 0 n0
    obtain ⟨l, cl, -, -, lx⟩ := exists_character_with_values M 0 0 (Pi.single (.last _) 1 - Pi.single j 1) (by simp)
    have k c (o : l (M.x c) = 1) : l (t c) = l q := by
      have := character_eq_one_of_mem_cyc cl o (conjugator_mem_procyclic_mark (t := q⁻¹ * t c) (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) (by
        have := (h c).1
        simp only [MulAut.conj_apply] at this
        calc _ = q⁻¹ * (q * M.x c * q⁻¹) * q := by group
          _ = _ := by rw [this]; group))
      rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
    have a := (h 0).2 l cl
    have b := (h i).2 l cl
    rw [k _ (by simp [*])] at a b
    simp [*] at a b
  · obtain ⟨_, ⟨q, rfl⟩, h⟩ := hN M.a (fun i => M.b i * M.a i ^ p ^ N) (fun l _ m _ => Finset.sum_congr rfl fun i _ => by simp; ring) fun l _ i => by simp
    obtain ⟨l, cl, la, -, lx⟩ := exists_character_with_values M 1 0 0 (by simp)
    have := congrArg Multiplicative.toAdd (h l ⟨cl, by simpa using lx⟩ ⟨0, h1⟩).2
    simp [la, (Fact.out : p.Prime).ne_zero] at this
theorem exists_pow_apply_eq_conj {Q A : Type} [Group Q] [CommGroup A] {k : MulAut Q} {y t : Q} (h : k y = t * y * t⁻¹) (m : ℕ) :
    ∃ t', (k ^ m) y = t' * y * t'⁻¹ ∧ ∀ l : Q →* A, (∀ z, l (k z) = l z) → l t' = l t ^ m := by
  induction m with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, a, b⟩ := ih
    exact ⟨k s * t, by rw [pow_succ', MulAut.mul_apply, a, map_mul, map_mul, h, map_inv]; group, fun l e => by rw [map_mul, e, b l e, pow_succ]⟩
theorem invariant_pow_of_invariant {Q A : Type} [Group Q] {k : MulAut Q} {l : Q → A} (e : ∀ z, l (k z) = l z) (m : ℕ) (z : Q) : l ((k ^ m) z) = l z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', MulAut.mul_apply, e, ih]
variable {E : Type} [Group E] {κ : E →* MulAut M.Q} {χ : E → ℤ_[p]ˣ} (hb : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (χ e) τ)
include hb in
theorem comp_mem_Hb {l} (h : l ∈ ClosedSurfaceCharacters p M.x) (e : E) : l.comp (κ e).toMonoidHom ∈ ClosedSurfaceCharacters p M.x := by
  obtain ⟨τ, c, b⟩ := hb e
  exact ⟨h.1.comp c, fun c => by simp [b, character_eq_one_of_mem_cyc h.1 (h.2 c) (MarkedSurfaceGroups.loop_power_mem_cyclic c _)]⟩
def sameCharacterActionSubgroup (H : Subgroup E) : Subgroup E where
  carrier := {e | ∃ h ∈ H, ∀ l ∈ ClosedSurfaceCharacters p M.x, ∀ q, l (κ h q) = l (κ e q)}
  one_mem' := ⟨1, H.one_mem, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro e f ⟨h, hh, a⟩ ⟨k, hk, b⟩
    refine ⟨h * k, H.mul_mem hh hk, fun l m q => ?_⟩
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ← a l m]
    exact b _ (comp_mem_Hb hb m h) q
  inv_mem' := by
    rintro e ⟨h, hh, a⟩
    refine ⟨h⁻¹, H.inv_mem hh, fun l m q => ?_⟩
    simpa using (a _ (comp_mem_Hb hb m h⁻¹) (κ e⁻¹ q)).symm
variable [TopologicalSpace E] [IsTopologicalGroup E] (hc : Continuous fun x : E × M.Q => κ x.1 x.2)
include hb hc
theorem Ob_of_relIndex_ne_zero [CompactSpace E] {G H : Subgroup E} (hG : IsClosed (G : Set E)) (hH : IsClosed (H : Set E)) (hi : H.relIndex G ≠ 0) :
    HasOpenSymplecticImage₂ p M.a M.b M.x ((κ ·) '' G) → HasOpenSymplecticImage₂ p M.a M.b M.x ((κ ·) '' H) := by
  intro ⟨N, hN⟩
  have he : ∀ q, Continuous fun e => κ e q := fun q => hc.comp (Continuous.prodMk_left q)
  let φ : E → ClosedSurfaceCharacters p M.x → M.Q → Multiplicative ℤ_[p] := fun e l q => l.1 (κ e q)
  have φc : Continuous φ := continuous_pi fun l => continuous_pi fun q => l.2.1.comp (he q)
  have Sc : IsClosed (sameCharacterActionSubgroup hb H : Set E) := by
    have : (sameCharacterActionSubgroup hb H : Set E) = φ ⁻¹' (φ '' H) := Set.ext fun e =>
      exists_congr fun h => and_congr_right fun _ => ⟨fun a => funext fun l => funext (a l l.2), fun a l m q => congrFun (congrFun a ⟨l, m⟩) q⟩
    rw [this]
    exact (hH.isCompact.image φc).isClosed.preimage φc
  have : (H.subgroupOf G).FiniteIndex := ⟨hi⟩
  have : ((sameCharacterActionSubgroup hb H).subgroupOf G).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := H.subgroupOf G) fun e a => ⟨e.1, a, fun _ _ _ => rfl⟩
  have So := Subgroup.isOpen_of_isClosed_of_finiteIndex ((sameCharacterActionSubgroup hb H).subgroupOf G) (Sc.preimage continuous_subtype_val)
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG.isCompact
  let B : ℕ → Set G := fun n => {e | ∀ (l : ClosedSurfaceCharacters p M.x) i, (p : ℤ_[p]) ^ n ∣ (l.1 (κ e (Sum.elim M.a M.b i) / Sum.elim M.a M.b i)).toAdd}
  have Bc : ∀ n, IsClosed (B n) := fun n => by
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun i => (OpenSubgroupCriterionFirstCase.isClosed_setOf_prime_pow_dvd n).preimage
      (continuous_toAdd.comp (l.2.1.comp (((he _).comp continuous_subtype_val).div' continuous_const)))
  have Ba : Antitone B := fun m n a e b l i => (pow_dvd_pow _ a).trans (b l i)
  obtain ⟨n, hn⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (So.isClosed_compl.isCompact) B Bc (by
    refine Set.eq_empty_of_forall_notMem fun e ⟨a, b⟩ => a ⟨1, H.one_mem, fun l m q => ?_⟩
    refine continuous_hom_ext_free_generators₂ M.pro (Fz_handles_and_marks M) (comp_mem_Hb hb m 1).1 (comp_mem_Hb hb m e).1 ?_ q
    rintro (i | i)
    · have := OpenSubgroupCriterionFirstCase.eq_zero_of_forall_prime_pow_dvd₂ _ fun n => Set.mem_iInter.1 b n ⟨l, m⟩ i
      rw [toAdd_eq_zero, map_div, div_eq_one] at this
      simpa using this.symm
    · exact ((comp_mem_Hb hb m 1).2 _).trans ((comp_mem_Hb hb m e).2 _).symm) Ba.directed_ge
  refine ⟨N + n, fun u v a b => ?_⟩
  obtain ⟨_, ⟨e, eG, rfl⟩, c⟩ := hN u v a fun l m i => (b l m i).imp (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (pow_dvd_pow _ (Nat.le_add_right _ _)).trans
  have eB : (⟨e, eG⟩ : G) ∈ B n := by
    rintro ⟨l, m⟩ (i | i)
    · have := (b l m i).1
      rw [map_div, ← (c l m i).1, ← map_div] at this
      exact (pow_dvd_pow _ (Nat.le_add_left _ _)).trans this
    · have := (b l m i).2
      rw [map_div, ← (c l m i).2, ← map_div] at this
      exact (pow_dvd_pow _ (Nat.le_add_left _ _)).trans this
  obtain ⟨h, hh, d⟩ : e ∈ sameCharacterActionSubgroup hb H := by
    by_contra x
    exact Set.eq_empty_iff_forall_notMem.1 hn ⟨e, eG⟩ ⟨x, eB⟩
  exact ⟨_, ⟨h, hh, rfl⟩, fun l m i => ⟨(d l m _).trans (c l m i).1, (d l m _).trans (c l m i).2⟩⟩
theorem memOpenCone_of_relIndex_ne_zero [CompactSpace E] {G H : Subgroup E} (hG : IsClosed (G : Set E)) (hH : IsClosed (H : Set E)) (hi : H.relIndex G ≠ 0) :
    MarkedSurfaceGroups.MovesEnough p M.a M.b M.x ((κ ·) '' G) → MarkedSurfaceGroups.MovesEnough p M.a M.b M.x ((κ ·) '' H) := by
  rintro (⟨h0, h3, ps⟩ | ⟨h1, ob, d1⟩)
  · refine .inl ⟨h0, h3, fun i n => ?_⟩
    obtain ⟨_, ⟨e, eG, rfl⟩, t, s, s0, h⟩ := ps i n
    obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hi eG
    choose t' a b using fun c => exists_pow_apply_eq_conj (A := Multiplicative ℤ_[p]) (h c).1 m
    refine ⟨_, ⟨_, hm.1, rfl⟩, t', m * s, mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') s0, fun c => ⟨by simpa only [map_pow] using a c, fun l cl => ?_⟩⟩
    rw [b c l (continuous_hom_ext_free_generators₂ M.pro (Fz_handles_and_marks M) (a := l.comp (κ e).toMonoidHom) (cl.comp (hc.comp (.prodMk_right e))) cl ?_), toAdd_pow, (h c).2 l cl]
    · simp [mul_assoc]
    · rintro ((i | i) | i)
      · exact (h0 ▸ i).elim0
      · exact (h0 ▸ i).elim0
      · simp [show κ e _ = _ from (h _).1]
  · refine .inr ⟨h1, Ob_of_relIndex_ne_zero hb hc hG hH hi ob, fun c c' n => ?_⟩
    obtain ⟨_, ⟨e, eG, rfl⟩, t, t', f, a, a', l, hl, o⟩ := d1 c c' n
    obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hi eG
    obtain ⟨s, b, d⟩ := exists_pow_apply_eq_conj (A := Multiplicative ℤ_[p]) a m
    obtain ⟨s', b', d'⟩ := exists_pow_apply_eq_conj (A := Multiplicative ℤ_[p]) a' m
    refine ⟨_, ⟨_, hm.1, rfl⟩, s, s', fun l k y => ?_, by simpa only [map_pow] using b, by simpa only [map_pow] using b', l, hl, fun k => o ?_⟩
    · simpa only [map_pow] using invariant_pow_of_invariant (f l k) m y
    · rw [d l (f l hl), d' l (f l hl)] at k
      simpa [m0.ne'] using congrArg Multiplicative.toAdd k
omit hb hc in
variable (κ) in
def smallElementSubgroup : Subgroup E where
  carrier := {e | ∃ v q σ, M.RaisesMarksToPower (κ e) v σ ∧ ∀ c (l : M.Q →* Multiplicative ℤ_[p]), Continuous l → (p : ℤ_[p]) ∣ (l (σ c)).toAdd - (l q).toAdd}
  one_mem' := ⟨1, 1, 1, ⟨by simpa using continuous_id, fun c => by simp [(M.lop c).2]⟩, by simp⟩
  mul_mem' := by
    rintro e f ⟨v, q, σ, b, h⟩ ⟨v', q', σ', b', h'⟩
    refine ⟨_, κ e q' * q, _, map_mul κ e f ▸ MarkedSurfaceGroups.actsOnSecondHomologyBy_mul b b', fun c l cl => ?_⟩
    convert dvd_add (h c l cl) (h' c (l.comp (κ e).toMonoidHom) (cl.comp b.1)) using 1
    simp; ring
  inv_mem' := by
    rintro e ⟨v, q, σ, b, h⟩
    have b' := MarkedSurfaceGroups.actsOnSecondHomologyBy_inv b
    refine ⟨_, (κ e)⁻¹ q⁻¹, _, map_inv κ e ▸ b', fun c l cl => ?_⟩
    convert dvd_neg.2 (h c (l.comp (κ e)⁻¹.toMonoidHom) (cl.comp b'.1)) using 1
    simp; ring
omit [TopologicalSpace E] [IsTopologicalGroup E] hc in
theorem trivialModP_inf_smallElement_normal : (C.trivialModPSubgroup p κ ⊓ smallElementSubgroup κ).Normal := ⟨by
  rintro e ⟨s, v, q, σ, b, h⟩ f
  obtain ⟨τ, d⟩ := hb f
  refine ⟨fun l cl y => ?_, _, κ f q, _, by simpa only [map_mul, map_inv κ, mul_assoc] using MarkedSurfaceGroups.actsOnSecondHomologyBy_mul d (MarkedSurfaceGroups.actsOnSecondHomologyBy_mul b (MarkedSurfaceGroups.actsOnSecondHomologyBy_inv d)), fun c l cl => ?_⟩
  · simpa using s (l.comp (κ f).toMonoidHom) (cl.comp d.1) ((κ f)⁻¹ y)
  · convert dvd_add (s (l.comp (κ f).toMonoidHom) (cl.comp d.1) ((κ f)⁻¹ (τ c)⁻¹)) (h c (l.comp (κ f).toMonoidHom) (cl.comp d.1)) using 1
    simp; ring⟩
theorem isOpen_smallElementSubgroup : IsOpen (smallElementSubgroup κ : Set E) := by
  obtain ⟨V, sV, oV, V1⟩ := mem_nhds_iff.1 (eventually_prime_dvd_character M.pro (Fz_handles_and_marks M))
  have k c : ∀ᶠ e in 𝓝 (1 : E), ∀ s t, κ e (M.x c) = t * M.u c s * t⁻¹ → ∃ w ∈ Cyc (M.x c), t * w⁻¹ ∈ V := by
    have cu := (M.lop c).1
    have ce : Continuous fun e => κ e (M.x c) := hc.comp (.prodMk_left _)
    have : IsClosed {z : E × Multiplicative ℤ_[p] × M.Q | κ z.1 (M.x c) = z.2.2 * M.u c z.2.1 * z.2.2⁻¹ ∧ ∀ w ∈ Cyc (M.x c), z.2.2 * w⁻¹ ∉ V} := by
      refine (isClosed_eq (ce.comp continuous_fst) (by fun_prop)).and ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun w => isClosed_iInter fun _ => oV.isClosed_compl.preimage (by fun_prop)
    filter_upwards [(isClosedMap_fst_of_compactSpace _ this).isOpen_compl.mem_nhds (by
      rintro ⟨⟨_, s, t⟩, ⟨a, b⟩, rfl⟩
      exact b t (conjugator_mem_procyclic_mark (MarkedSurfaceGroups.loop_power_mem_cyclic c s) (by simpa using a)) (by simpa using V1))] with e n s t a
    by_contra! b
    exact n ⟨⟨e, s, t⟩, ⟨a, b⟩, rfl⟩
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ((eventually_all.2 k).mono fun e h => ?_)
  obtain ⟨τ, d⟩ := hb e
  choose w a b using fun c => h c _ _ (d.2 c)
  refine ⟨χ e, 1, fun c => τ c * (w c)⁻¹, ⟨d.1, fun c => ?_⟩, fun c l cl => by simpa only [map_one, toAdd_one, sub_zero] using sV (b c) l cl⟩
  have : w c ∈ Subgroup.centralizer {M.u c (.ofAdd (χ e))} := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 (by
    rw [← (M.lop c).2, ← map_mul, mul_comm, map_mul]))) (Set.isClosed_centralizer _) (a c)
  rw [d.2, mul_inv_rev, inv_inv, mul_assoc (_ * _), ← mul_assoc _ (w c), ← Subgroup.mem_centralizer_singleton_iff.1 this]
  group
omit hb hc in
theorem motionFiniteIndexNotInner_holds : MotionFiniteIndexNotInner := fun p _ M => ⟨not_Mo_inner, fun E _ _ _ _ κ χ hc hb => ⟨fun _ _ hG hH _ hi => memOpenCone_of_relIndex_ne_zero hb hc hG hH hi,
  ⟨⟨_, (isOpen_trivialModPSubgroup₂ M.pro (Fz_handles_and_marks M) hc).inter (isOpen_smallElementSubgroup hb hc)⟩, trivialModP_inf_smallElement_normal hb⟩, fun e => and_congr_right' ⟨by
    rintro ⟨v, q, σ, b, h⟩
    obtain ⟨τ, d⟩ := hb e
    obtain rfl := MarkedSurfaceGroups.actsOnSecondHomologyBy_scalar_unique d b
    exact ⟨q, fun c => q⁻¹ * σ c, by simpa using b, fun c l cl => by simpa [neg_add_eq_sub] using h c l cl⟩,
    fun ⟨q, τ, b, h⟩ => ⟨_, q, _, b, fun c l cl => by simpa using h c l cl⟩⟩⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
