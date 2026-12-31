import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.UnitaryIsobaricSums
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section loc
variable {x : Pt} {a c : Cl x} {M N : Multiset (Cl x × ℕ)}
theorem isUnlinkedSegmentProduct_sg₂ (h : ∃ M, IsUnlinkedSegmentProduct a M) : IsUnlinkedSegmentProduct a (sg a) := Classical.epsilon_spec h
theorem sg_eq_of_isUnlinkedSegmentProduct₂ (h : IsUnlinkedSegmentProduct a M) : sg a = M := h.uniq (isUnlinkedSegmentProduct_sg₂ ⟨M, h⟩)
theorem isUnlinkedSegmentProduct_singleton_of_cu (h : Cu c) : IsUnlinkedSegmentProduct c {(c, 0)} := by simpa [segmentClass_zero h] using isUnlinkedSegmentProduct_qs_singleton (p := (c, 0)) h
theorem string_length_zero (a : Cl x) : str (a, 0) = {a} := by simp [str, tw_nu_zero]
theorem unlinked_multisegment_eq_of_support (hc : CuspidalMultisegment M) (hc' : CuspidalMultisegment N) (u : IsUnlinked M) (u' : IsUnlinked N) (e : M.bind str = N.bind str) : M = N := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  induction M using Quotient.inductionOn with | h l =>
  obtain ⟨φ, w, s⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient G (List.forall_mem_map.2 fun p m => dm_qs_pos (hc p m)) (gp_of_mem_map_qs G hc)
  have e' := sq_supp hc s
  exact ((isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, hc', u', e'.trans e⟩).uniq ((isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, hc, u, e'⟩)
theorem bind_string_eq_map_fst (h : ∀ p ∈ M, p.2 = 0) : M.bind str = M.map Prod.fst := by
  rw [← Multiset.bind_singleton]
  exact Multiset.bind_congr fun p m => by rw [show p = (p.1, 0) from Prod.ext rfl (h p m), string_length_zero]
theorem cgM_singleton_of_length_zero (h : ∀ p ∈ M, p.2 = 0) : cgM M {(c, 0)} = M.map fun p => (tw (cc p.1) c, 0) := by
  simp only [cgM, Multiset.singleton_bind]
  rw [← Multiset.bind_singleton]
  exact Multiset.bind_congr fun p m => by simp [cg1, h p m]
theorem clebschGordan_singleton_bind_string (h : ∀ p ∈ M, p.2 = 0) : (cgM M {(c, 0)}).bind str = (M.bind str).map fun a => tw (cc a) c := by
  rw [cgM_singleton_of_length_zero h, bind_string_eq_map_fst h, Multiset.bind_map, Multiset.map_map, ← Multiset.bind_singleton]
  exact Multiset.bind_congr fun p m => string_length_zero _
end loc
section
variable {k : Fld} [NumberField k]
theorem isUnlinkedSegmentProduct_localComponentClass (I : In) (π : CF k) (v : AutomorphicTensorProduct.Pl k) : IsUnlinkedSegmentProduct (localComponentClass π.f v) (sg (localComponentClass π.f v)) :=
  let ⟨_, _, G, d, gp, _⟩ := I.glob k _ π.f v π.2
  isUnlinkedSegmentProduct_sg₂ (exists_isUnlinkedSegmentProduct G (d.symm ▸ π.2) gp)
theorem isobaricSegments_singleton (π : CF k) (v : AutomorphicTensorProduct.Pl k) : isobaricSegments {π} v = sg (localComponentClass π.f v) := by simp [isobaricSegments, isobaricLocalClasses]
theorem small_segments_localComponentClass (I : In) {π : CF k} (v : AutomorphicTensorProduct.Pl k) (u : π.f.Unitary) : Sm (sg (localComponentClass π.f v)) :=
  let ⟨_, s, m⟩ := segment_global_statement_of_inputs I k π v u
  (sg_eq_of_isUnlinkedSegmentProduct₂ s) ▸ m
theorem support_eq_isobaricSegments_bind (I : In) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport A v = (isobaricSegments A v).bind str := by
  induction A using Multiset.induction_on with
  | empty => simp [isobaricSupport, isobaricSegments, isobaricLocalClasses]
  | cons π A ih =>
    simp only [isobaricSupport, isobaricSegments, isobaricLocalClasses, Multiset.cons_bind, Multiset.map_cons, Multiset.add_bind] at ih ⊢
    rw [ih, (isUnlinkedSegmentProduct_localComponentClass I π v).supp]
theorem sm_segI_of_unit (I : In) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) : Sm (isobaricSegments A v) := fun p m => by
  obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 m
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 ha
  exact small_segments_localComponentClass I v (u π hπ) p hp
theorem unramified_support_of_spherical (I : In) {π : CF k} {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) : UnrS (supp (localComponentClass π.f v)) := fun a m => by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := I.glob k _ π.f v π.2
  obtain ⟨-, Z, -, e⟩ := h s
  rw [e] at m
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
  exact ⟨z, rfl⟩
theorem principalSeries_of_spherical (I : In) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (s : SphI A v) : PS (isobaricSupport A v) := fun a m => by
  obtain ⟨π, hπ, h⟩ := Multiset.mem_bind.1 m
  obtain ⟨z, rfl⟩ := unramified_support_of_spherical I (s π hπ) a h
  exact dim_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z)
theorem principalSeries_support_mono {A B : Isob k} {v : AutomorphicTensorProduct.Pl k} (h : A ≤ B) (p : PS (isobaricSupport B v)) : PS (isobaricSupport A v) := fun a m =>
  p a (Multiset.mem_of_le (isobaric_support_mono h v) m)
theorem segment_length_zero_of_spherical (I : In) {π : CF k} {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) : ∀ p ∈ sg (localComponentClass π.f v), p.2 = 0 := by
  obtain ⟨g, w, G, -⟩ := I.glob k _ π.f v π.2
  obtain ⟨M, h, z⟩ := spherical_segments_are_points (x := ptV k v) G π.2 g w s
  exact (sg_eq_of_isUnlinkedSegmentProduct₂ h) ▸ z
end
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem exists_isClebschGordanTensor_of_cuspidal_family (I : In) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
    {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {S : Finset (AutomorphicTensorProduct.Pl k)} (hS : S ⊆ T.S) {X : Isob k} {q : CF k} (uX : AutomorphicTensorProduct.Unit X) (uq : AutomorphicTensorProduct.Unit {q})
    (tn : ∀ A, IsTypeTensorFamily T l {q} A → ArchimedeanGammaIndependent T l X {q} A → ∃ B, IsClebschGordanTensor T.S X {q} B)
    (h : ∀ τ, Tw T l τ → ∃ σ : CF k, σ.f.Unitary ∧ IsClebschGordanTensor S {q} {cfT τ} {σ}) : ∃ B, IsClebschGordanTensor T.S X {q} B := by
  by_cases ex : ∃ τ, Tw T l τ
  swap
  · exact tn (fun _ => 0) (fun τ t => (ex ⟨_, t⟩).elim) fun _ _ => ⟨0, fun τ t => (ex ⟨_, t⟩).elim⟩
  have hr : 0 < q.rk * (2 * n + 1) := Nat.mul_pos q.2 (Nat.succ_pos _)
  have e1 : ∀ τ, Tw T l τ → ∃ σ : Cusp k (Fin (q.rk * (2 * n + 1))), σ.Unitary ∧ IsClebschGordanTensor S {q} {cfT τ} {cf σ hr} := fun τ t => by
    obtain ⟨σ, uσ, hA⟩ := h τ t
    obtain ⟨σ', rfl⟩ := exists_cusp_cast_cf_eq σ hr (by simpa [AutomorphicTensorProduct.rank_one] using hA.1)
    exact ⟨σ', uσ, hA⟩
  have e2 : ∀ τ, ∃ σ : Cusp k (Fin (q.rk * (2 * n + 1))), Tw T l τ → σ.Unitary ∧ IsClebschGordanTensor S {q} {cfT τ} {cf σ hr} := fun τ => by
    by_cases t : Tw T l τ
    · exact (e1 τ t).imp fun _ h _ => h
    · exact (e1 _ ex.choose_spec).imp fun _ _ h => (t h).elim
  choose σ hσ using e2
  refine tn (fun τ => {cf (σ τ) hr}) (fun τ t => ⟨unit_one.2 (hσ τ t).1, by simp [AutomorphicTensorProduct.rank_one], (hσ τ t).2.2.1, fun v hv =>
      (((hσ τ t).2.2.2 v fun m => hv (hS m)).2 (unit_one.2 (hσ τ t).1)).2⟩)
    (archimedean_jpss_data_exists_arch_factor_unique I k n _ hr T l _ _ σ uX uq fun τ t => ⟨(hσ τ t).1, fun τ' t' => ?_⟩)
  obtain ⟨y, ty⟩ := t
  obtain ⟨y', ty'⟩ := t'
  exact sameType_of I k _ _ (Nat.succ_pos _) hr {q} τ τ' _ _ uq ty.1 ty'.1 (hσ τ ⟨y, ty⟩).1 (hσ τ' ⟨y', ty'⟩).1
    (I.twC k _ T l τ y τ' y' ty ty').1 (hσ τ ⟨y, ty⟩).2.2.1 (hσ τ' ⟨y', ty'⟩).2.2.1
theorem exists_split_finset_spherical_outside (I : In) {k : Fld} [NumberField k] [IsCMField k] (X : Isob k) {bad : Finset (AutomorphicTensorProduct.Pl k)} (cb : CSt bad)
    {u : AutomorphicTensorProduct.Pl k} (su : Split u) (ub : u ∉ bad) (s : ∀ v, Split v ∨ SphI X v) :
    ∃ U : Finset (AutomorphicTensorProduct.Pl k), (∀ v ∈ U, Split v) ∧ CSt U ∧ u ∈ U ∧ Disjoint U bad ∧ ∀ v ∉ U, v ∉ bad → SphI X v := by
  have fin : {v | ¬ SphI X v}.Finite := sph_ev I X
  let G := insert u (fin.toFinset \ bad)
  have mem : ∀ v, v ∈ G ↔ v = u ∨ (¬ SphI X v ∧ v ∉ bad) := fun v => by simp [G]
  refine ⟨hull G, split_hull fun v m => ?_, cst_hull _, mem_hull.2 (.inl ((mem u).2 (.inl rfl))), ?_, fun v h b => ?_⟩
  · rcases (mem v).1 m with rfl | m
    exacts [su, (s v).resolve_right m.1]
  · refine Finset.disjoint_left.2 fun v m b => ?_
    have nb : ∀ w ∈ G, w ∉ bad := fun w m => by
      rcases (mem w).1 m with rfl | m
      exacts [ub, m.2]
    rcases mem_hull.1 m with m | m
    exacts [nb _ m b, nb _ m (cb v b)]
  · by_contra m; exact h (mem_hull.2 (.inl ((mem v).2 (.inr ⟨m, b⟩))))
theorem segment_property_of_character_support (C : Core) (w2 : W2I) (tn : TensorCharacterSupport) : SmP := fun k _ _ B π₁ π₂ D v u₁ u₂ uD wt s p p' => by
  have I := C.gl
  let bad : Finset (AutomorphicTensorProduct.Pl k) := {v, cv v}
  have cb : CSt bad := fun w m => by
    simp only [bad, Finset.mem_insert, Finset.mem_singleton] at m ⊢
    rcases m with rfl | rfl
    · exact .inr rfl
    · exact .inl (conjPlace_conjPlace₂ _)
  obtain ⟨u, su, hu⟩ := (split_infinite k).exists_notMem_finset bad
  obtain ⟨U, c1, c2, c3, c4, c5⟩ := exists_split_finset_spherical_outside I {π₁, π₂} cb su hu s
  obtain ⟨n, a1, a2, a3, w2⟩ := w2 (π₁.rk * π₂.rk) π₂.rk
  obtain ⟨T, t1, t2, t3, t4, w2⟩ := w2 k U bad u B c1 c2 c3 c4 cb
  have out : ∀ w ∉ T.S, w ∉ bad → SphI {π₁, π₂} w := fun w h b => c5 w (fun m => h (t1 m)) b
  have ps : ∀ w ∉ T.S, PS (isobaricSupport {π₁, π₂} w) := fun w h => by
    by_cases b : w ∈ bad
    · simp only [bad, Finset.mem_insert, Finset.mem_singleton] at b
      rcases b with rfl | rfl
      exacts [p, p']
    · exact principalSeries_of_spherical I (out w h b)
  have l₁ : ({π₁} : Isob k) ≤ {π₁, π₂} := Multiset.singleton_le.2 (by simp)
  have l₂ : ({π₂} : Isob k) ≤ {π₁, π₂} := Multiset.singleton_le.2 (by simp)
  obtain ⟨u', su', nu'⟩ := (split_infinite k).exists_notMem_finset (T.S ∪ bad)
  have nS : u' ∉ T.S := fun m => nu' (Finset.mem_union_left _ m)
  have nb : u' ∉ bad := fun m => nu' (Finset.mem_union_right _ m)
  obtain ⟨b, b1, b2, b3⟩ := types k u' (2 * n + 1) (Nat.succ_pos _)
  let T' := T.add {u'} (Function.update (fun _ => ch 1) u' b) (fun w h => by
      rw [Finset.mem_singleton] at h ⊢; exact h ▸ su') (fun w h => Finset.mem_singleton.1 h ▸ nS) fun w h => by
    obtain rfl := Finset.mem_singleton.1 h; rw [Function.update_self]; exact ⟨b1, b2⟩
  have sub : T.S ⊆ T'.S := fun v h => Types.mem_S.2 ((Types.mem_S.1 h).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
  have nT : ∀ w ∈ bad, w ∉ T'.S := fun w m h => by
    have e : ∀ y ∈ bad, y ∉ T'.S1 := fun y my hy => (Finset.mem_union.1 hy).elim
      (fun h => Finset.disjoint_left.1 t4 (Types.mem_S.2 (.inl h)) my) fun h => nb (Finset.mem_singleton.1 h ▸ my)
    exact (Types.mem_S.1 h).elim (e w m) (e _ (cb w m))
  obtain ⟨κ, tn⟩ := tn k n T' B.1 a3
  obtain ⟨l, hl, w2⟩ := w2 κ
  have p₁ := unit_one.2 u₁
  have p₂ := unit_one.2 u₂
  have key : ∃ B', IsClebschGordanTensor T'.S {π₁} {π₂} B' := by
    refine exists_isClebschGordanTensor_of_cuspidal_family I sub p₁ p₂ (fun A => tn l (fun φ => (hl φ).2) {π₁} {π₂} A p₁ p₂ (by simp) (by simp)
      (by rw [AutomorphicTensorProduct.rank_one, AutomorphicTensorProduct.rank_one]; exact a1) fun w h => principalSeries_support_mono l₁ (ps w fun m => h (sub m))) fun τ t' => ?_
    obtain ⟨y, t⟩ := Types.add_tw t'
    obtain ⟨A, hA⟩ := w2 {π₂} p₂ (by simp) (by rw [AutomorphicTensorProduct.rank_one]) (fun w h => principalSeries_support_mono l₂ (ps w h)) τ ⟨y, t⟩
    obtain ⟨y', t''⟩ := t'
    have e : localComponentClass τ u' = tw (nu _ (y' u')) b := by
      have := t''.2.2.2 u' (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      simpa only [T', Types.add, Finset.mem_singleton, if_true, Function.update_self] using this
    have cu : Cu (localComponentClass τ u') := e ▸ b1.tw (nu_cont _)
    have s2 : (π₂.f.loc u').Sph := (out u' nS nb) π₂ (by simp)
    obtain ⟨σ, uσ, rfl⟩ := tensorCuspidalOfNoSelfTwist_of_core C k u u' _ _ π₂ (cfT τ) A _ B a3 (by omega) su t3 u₂ t.1 (t.2.2.2 u t2) s2 cu
      (fun z h => b3 z (tw_inj (nu _ (y' u')) (by rw [tw_comm]; exact e ▸ h))) (by
        have s0 : isobaricSegments {cfT τ} u' = {(localComponentClass τ u', 0)} := by rw [isobaricSegments_singleton]; exact sg_eq_of_isUnlinkedSegmentProduct₂ (isUnlinkedSegmentProduct_singleton_of_cu cu)
        rw [(hA.2.2 u' nS).1, s0, support_eq_isobaricSegments_bind I, isobaricSegments_singleton]
        exact clebschGordan_singleton_bind_string (segment_length_zero_of_spherical I s2)) hA.2.1
    exact ⟨σ, uσ, hA⟩
  obtain ⟨B', hB⟩ := key
  obtain rfl : B' = D := strongMultiplicityOneNonunitary_holds I k _ _ ((hB.2.1.and wt).mono fun v h => h.1.trans h.2.symm)
  exact ((hB.2.2 v (nT v (by simp [bad]))).2 uD).1
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx nx_twc_eq_add)
section loc
variable {x : Pt}
theorem dim_eq_one_of_principalSeries {M : Multiset (Cl x × ℕ)} (h : PS (M.bind str)) {p : Cl x × ℕ} (m : p ∈ M) : dm p.1 = 1 := by
  have m0 : ∃ c, c ∈ str p ∧ dm c = dm p.1 := ⟨_, Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩, rank_class_twist (nu_cont _) _⟩
  obtain ⟨c, mc, e⟩ := m0
  exact e ▸ h c (Multiset.mem_bind.2 ⟨p, m, mc⟩)
theorem nx_tw_eq_add {a b : Cl x} (ha : dm a = 1) (hb : dm b = 1) : nx (tw (cc a) b) = nx a + nx b := by
  obtain ⟨χ, kχ, rfl⟩ := exists_charClass_of_dim_eq_one ha
  obtain ⟨μ, kμ, rfl⟩ := exists_charClass_of_dim_eq_one hb
  have k : Continuous (χ * μ) := kχ.mul kμ
  have e1 := hasCentralExponent_of_cuspidal (cuspidal_charClass kχ)
  have e2 := hasCentralExponent_of_cuspidal (cuspidal_charClass kμ)
  rw [centralChar_charClass kχ, twist_charClass]
  refine Ex.nx (by rw [dim_charClass (by exact k)]; exact one_pos) fun u => ?_
  have h1 := e1 u
  have h2 := e2 u
  rw [centralChar_charClass kχ, dim_charClass kχ] at h1
  rw [centralChar_charClass kμ, dim_charClass kμ] at h2
  rw [centralChar_charClass (by exact k), dim_charClass (by exact k)]
  simp only [Nat.cast_one, one_mul] at h1 h2 ⊢
  rw [Real.rpow_add (norm_pos_iff.2 u.ne_zero), ← h1, ← h2]
  simp
end loc
section
variable {K : Fld} [NumberField K] [IsCMField K]
omit [IsCMField K] in
theorem satake_cuspidal_singleton (π : CF K) (v : AutomorphicTensorProduct.Pl K) : satI ({π} : Isob K) v = sat (π.f.loc v) := by simp [satI]
def SpG (w : AutomorphicTensorProduct.Pl K) (ρ : CF K) : Prop := ρ.f.Unitary ∧ IsTemperedAlmostEverywhere₃ {ρ} ∧ (∀ u, Split u ∨ SphI {ρ} u) ∧ PS (isobaricSupport {ρ} w) ∧
  PS (isobaricSupport {ρ} (cv w))
omit [IsCMField K] in
theorem principalSeries_support_pair {a b : CF K} {v : AutomorphicTensorProduct.Pl K} (h : PS (isobaricSupport {a} v)) (h' : PS (isobaricSupport {b} v)) : PS (isobaricSupport {a, b} v) := fun c m => by
  obtain ⟨π, hπ, hc⟩ := Multiset.mem_bind.1 m
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hπ
  rcases hπ with rfl | rfl
  · exact h c (Multiset.mem_bind.2 ⟨_, Multiset.mem_singleton_self _, hc⟩)
  · exact h' c (Multiset.mem_bind.2 ⟨_, Multiset.mem_singleton_self _, hc⟩)
omit [IsCMField K] in
theorem tp_singleton_of_mem {D : Isob K} {ρ : CF K} {u : AutomorphicTensorProduct.Pl K} (m : ρ ∈ D) (h : Tp D u) : Tp {ρ} u :=
  ⟨fun π e => Multiset.mem_singleton.1 e ▸ h.1 ρ m, fun α a => h.2 α (by
    rw [satake_cuspidal_singleton] at a; exact Multiset.mem_bind.2 ⟨ρ, m, a⟩)⟩
theorem exists_segment_exponent_double (I : In) (t : AutomorphicTensorProduct.T1) (smp : SmP) (B : Base K) {w : AutomorphicTensorProduct.Pl K} {ρ : CF K} (g : SpG w ρ)
    {p : Cl (ptV K w) × ℕ} (m : p ∈ sg (localComponentClass ρ.f w)) :
    ∃ (ρ₁ : CF K) (p₁ : Cl (ptV K w) × ℕ), SpG w ρ₁ ∧ p₁ ∈ sg (localComponentClass ρ₁.f w) ∧ nx p₁.1 = 2 * nx p.1 := by
  obtain ⟨uρ, tρ, sρ, p1, p2⟩ := g
  let ρ' : CF K := cf ρ.f.dual ρ.2
  have ud : ρ'.f.Unitary := (AutomorphicRepresentationsGL.cusps K _ ρ.f).2.2.2.2.2.1 uρ
  have dS : ∀ {u : AutomorphicTensorProduct.Pl K}, SphI {ρ} u → SphI {ρ'} u ∧ satI {ρ'} u = (satI {ρ} u).map (·⁻¹) := fun s => by
    have := sat_dual I.glob I.exp ρ.2 uρ (isobaric_spherical_singleton_iff.1 s)
    exact ⟨isobaric_spherical_singleton_iff.2 this.1, by rw [satake_cuspidal_singleton, satake_cuspidal_singleton]; exact this.2⟩
  have dT : ∀ {u : AutomorphicTensorProduct.Pl K}, Tp {ρ} u → Tp {ρ'} u := fun h => ⟨(dS h.1).1, fun α a => by
    rw [(dS h.1).2] at a
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 a
    rw [norm_inv, h.2 β hβ, inv_one]⟩
  have dP : ∀ {u : AutomorphicTensorProduct.Pl K}, PS (isobaricSupport {ρ} u) → PS (isobaricSupport {ρ'} u) := fun {u} h c a => by
    obtain ⟨-, -, -, d, -, hd, -⟩ := I.glob K _ ρ.f u ρ.2
    rw [AutomorphicTensorProduct.support_singleton_eq_local_support, show localComponentClass ρ'.f u = mirrorClass (localComponentClass ρ.f u) from hd, support_classDual (d.symm ▸ ρ.2)] at a
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 a
    rw [rank_classDual]; exact h b (by rw [AutomorphicTensorProduct.support_singleton_eq_local_support]; exact hb)
  have vρ := unit_one.2 uρ
  have vρ' := unit_one.2 ud
  obtain ⟨D, -, hs, hc⟩ := t K {ρ} {ρ'} B vρ vρ'
  have key : ∀ u, SphI {ρ} u → SphI {ρ} (cv u) → SphI D u ∧ satI D u = tens (satI {ρ} u) (satI {ρ'} u) := fun u a b =>
    hs u (fun π m => (Multiset.mem_add.1 m).elim (b π) ((dS b).1 π)) a (dS a).1
  have cvE : ∀ {P : AutomorphicTensorProduct.Pl K → Prop}, (∀ᶠ u in cofinite, P u) → ∀ᶠ u in cofinite, P (cv u) := fun h =>
    (Function.Involutive.injective conjPlace_conjPlace₂).tendsto_cofinite.eventually h
  have W : IsWeakTensorProduct₂ {ρ} {ρ'} D := by
    filter_upwards [sph_ev I {ρ}, cvE (sph_ev I {ρ})] with u a b
    exact (key u a b).2
  obtain ⟨u₀, -, h₀⟩ : ∃ u₀, Split u₀ ∧ Tp {ρ} u₀ := by
    have f := Filter.eventually_cofinite.1 tρ
    obtain ⟨u, su, nu⟩ := (split_infinite K).exists_notMem_finset f.toFinset
    exact ⟨u, su, by_contra fun c => nu (f.mem_toFinset.2 c)⟩
  obtain ⟨uD, -⟩ := b70 I K u₀ {ρ} {ρ'} D vρ vρ' (unitarySupport_isobaric_of_satake_norm_one I.glob h₀.1 h₀.2) (unitarySupport_isobaric_of_satake_norm_one I.glob (dT h₀).1 (dT h₀).2) W
  have sp2 : ∀ u, Split u ∨ SphI {ρ, ρ'} u := fun u => (sρ u).imp_right fun a π m => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
    rcases m with rfl | rfl
    exacts [a _ (Multiset.mem_singleton_self _), (dS a).1 _ (Multiset.mem_singleton_self _)]
  have E := smp K B ρ ρ' D w uρ ud uD W sp2 (principalSeries_support_pair p1 (dP p1)) (principalSeries_support_pair p2 (dP p2))
  have psD : ∀ {u : AutomorphicTensorProduct.Pl K}, PS (isobaricSupport {ρ} u) → PS (isobaricSupport D u) := fun {u} a c mc => by
    rw [hc u a (dP a)] at mc
    obtain ⟨c', m', h'⟩ := Multiset.mem_bind.1 mc
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 h'
    rw [rank_class_twist (cc_cont (mem_sup' I m'))]
    exact dP a b mb
  have s := isUnlinkedSegmentProduct_localComponentClass I ρ w
  obtain ⟨g, -, -, d, -, hd, -⟩ := I.glob K _ ρ.f w ρ.2
  have pos : 0 < dm (localComponentClass ρ.f w) := d.symm ▸ ρ.2
  have du := isDual_conj_of_unitary (x := ptV K w) g (LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc uρ (LocalHarmonicAnalysis.locAll.1 K _ ρ.f w).1)
  have m2 := hermitian_segments_symmetric ρ.2 g du s m
  have cp := s.cu p m
  have d1 : dm p.1 = 1 := dim_eq_one_of_principalSeries (by rw [← s.supp, ← AutomorphicTensorProduct.support_singleton_eq_local_support]; exact p1) m
  have mq : (mirrorClass (tw (nu _ (-(2 * nx p.1 : ℝ))) p.1), p.2) ∈ sg (localComponentClass ρ'.f w) := by
    rw [show localComponentClass ρ'.f w = mirrorClass (localComponentClass ρ.f w) from hd, sg_eq_of_isUnlinkedSegmentProduct₂ (s.isUnlinkedSegmentProduct_dual_class pos)]
    exact Multiset.mem_map.2 ⟨_, m2, rfl⟩
  have mem : (tw (cc p.1) (mirrorClass (tw (nu _ (-(2 * nx p.1 : ℝ))) p.1)), p.2 + p.2 - 2 * 0) ∈ isobaricSegments D w := by
    rw [E]
    refine Multiset.mem_bind.2 ⟨p, by rw [isobaricSegments_singleton]; exact m, Multiset.mem_bind.2 ⟨_, by rw [isobaricSegments_singleton]; exact mq, ?_⟩⟩
    exact Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩
  obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 mem
  obtain ⟨ρ₁, m₁, rfl⟩ := Multiset.mem_map.1 ha
  have l₁ : ({ρ₁} : Isob K) ≤ D := Multiset.singleton_le.2 m₁
  refine ⟨ρ₁, _, ⟨uD ρ₁ m₁, ?_, fun u => ?_, principalSeries_support_mono l₁ (psD p1), principalSeries_support_mono l₁ (psD p2)⟩, hp, ?_⟩
  · filter_upwards [tρ, cvE tρ] with u a b
    refine tp_singleton_of_mem m₁ ⟨(key u a.1 b.1).1, fun α e => ?_⟩
    rw [(key u a.1 b.1).2] at e
    obtain ⟨c, mc, e'⟩ := Multiset.mem_bind.1 e
    obtain ⟨c', mc', rfl⟩ := Multiset.mem_map.1 e'
    rw [norm_mul, a.2 c mc, (dT a).2 c' mc', one_mul]
  · by_cases su : Split u
    · exact .inl su
    · have e : cv u = u := not_not.1 su
      have a := (sρ u).resolve_left su
      exact .inr (isobaric_spherical_singleton_iff.2 ((key u a (e.symm ▸ a)).1 ρ₁ m₁))
  · have e1 : dm (mirrorClass (tw (nu _ (-(2 * nx p.1 : ℝ))) p.1)) = 1 := by rw [rank_classDual, rank_class_twist (nu_cont _)]; exact d1
    have cu2 : Cu (tw (nu _ (-(2 * nx p.1 : ℝ))) p.1) := cp.tw (nu_cont _)
    show nx (tw (cc p.1) _) = _
    rw [nx_tw_eq_add d1 e1, nx_thc_eq_neg cu2, ← Complex.ofReal_neg, tw_re, nx_twc_eq_add cp.pos]
    ring
theorem two_pow_mul_abs_exponent_lt_half (I : In) (t : AutomorphicTensorProduct.T1) (smp : SmP) (B : Base K) {w : AutomorphicTensorProduct.Pl K} (i : ℕ) : ∀ ρ : CF K, SpG w ρ →
    ∀ p ∈ sg (localComponentClass ρ.f w), 2 ^ i * |nx p.1| < 1 / 2 := by
  induction i with
  | zero => exact fun ρ g p m => by simpa using (small_iff_abs_exponent_lt_half.1 (small_segments_localComponentClass I w g.1) p m).2
  | succ i ih =>
    intro ρ g p m
    obtain ⟨ρ₁, p₁, g₁, m₁, e⟩ := exists_segment_exponent_double I t smp B g m
    have := ih ρ₁ g₁ p₁ m₁
    rw [e, abs_mul, abs_two] at this
    rw [pow_succ]; linarith
theorem segment_exponent_zero (I : In) (t : AutomorphicTensorProduct.T1) (smp : SmP) (B : Base K) {w : AutomorphicTensorProduct.Pl K} {ρ : CF K} (g : SpG w ρ)
    {p : Cl (ptV K w) × ℕ} (m : p ∈ sg (localComponentClass ρ.f w)) : Ex p.1 0 := by
  have z : nx p.1 = 0 := by
    by_contra n
    have y : 0 < |nx p.1| := abs_pos.2 n
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / |nx p.1|) (one_lt_two (α := ℝ))
    have := two_pow_mul_abs_exponent_lt_half I t smp B i ρ g p m
    rw [div_lt_iff₀ y] at hi
    linarith
  exact z ▸ hasCentralExponent_of_cuspidal ((isUnlinkedSegmentProduct_localComponentClass I ρ w).cu p m)
end
theorem t4f (C : Core) (smp : SmP) (smd : SmallnessDescent) (h90 : PrincipalSeriesOverTower) : TensorProductLocalParameters.T4f := fun k _ _ b π uπ tπ v => by
  have I := C.gl
  have O := own C
  have t := finalT1 C
  have fin : {v | ¬ SphI {π} v}.Finite := sph_ev I {π}
  let R : Finset (AutomorphicTensorProduct.Pl k) := hull (insert v fin.toFinset)
  have vπ := unit_one.2 uπ
  obtain ⟨k', _, _, h, A', bK, tow, uA, wb, hR⟩ := h90 k b {π} R vπ
  obtain ⟨w, e⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h v
  have mR : und h w ∈ R := by rw [e]; exact mem_hull.2 (.inl (Finset.mem_insert_self _ _))
  have mR' : und h (cv w) ∈ R := by rw [placeBelow_conjPlace]; exact cst_hull _ _ mR
  have tA : IsTemperedAlmostEverywhere₃ A' := by
    filter_upwards [sph_ev I A', wb, BaseChangeAndInduction.eventually_placeUnder (h := h) tπ] with u a c d
    refine ⟨a, fun α m => ?_⟩
    rw [c] at m
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 m
    rw [norm_pow, d.2 β hβ, one_pow]
  have sA : ∀ u, Split u ∨ SphI A' u := fun u => by
    by_cases m : und h u ∈ R
    · exact .inl (hR u m).1
    · refine .inr ((O.bct.2 k b.1 _ k' h {π} A' u tow vπ uA wb).2.2.1 ?_)
      by_contra c
      exact m (mem_hull.2 (.inl (Finset.mem_insert_of_mem (fin.mem_toFinset.2 c))))
  have pA : ∀ u, und h u ∈ R → PS (isobaricSupport A' u) := fun u m c mc => by
    obtain ⟨z, rfl⟩ := (hR u m).2 c mc
    exact dim_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z)
  have good : ∀ ρ ∈ A', SpG w ρ := fun ρ m => by
    have l : ({ρ} : Isob k') ≤ A' := Multiset.singleton_le.2 m
    exact ⟨uA ρ m, tA.mono fun u a => tp_singleton_of_mem m a, fun u => (sA u).imp_right fun a => isobaric_spherical_singleton_iff.2 (a ρ m),
      principalSeries_support_mono l (pA w mR), principalSeries_support_mono l (pA _ mR')⟩
  have all : ∀ p ∈ isobaricSegments A' w, Ex p.1 0 := fun p m => by
    obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 m
    obtain ⟨ρ, mρ, rfl⟩ := Multiset.mem_map.1 ha
    exact segment_exponent_zero I t smp bK (good ρ mρ) hp
  have := (smd k b.1 _ k' h {π} {π} A' A' w tow vπ vπ uA uA wb wb).2 all
  rw [e, isobaricSegments_singleton] at this
  exact ⟨_, isUnlinkedSegmentProduct_localComponentClass I π v, this⟩
end CMBaseChange
end
end
