import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.TwoLevelNodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.FamilyTree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.NormVanishing

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology MulAction Multiplicative Subgroup AbsoluteGrothendieck.ProcyclicUniformWeights ProPGrothendieck.SO.V
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U]
variable (p U) in
def hasSurfaceQuotient : Prop := ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (q : U →* Y.Q), Continuous q ∧ Function.Surjective q ∧ ∀ N : OpenNormalSubgroup U, q.ker ≤ N ↔ ∃ n, N.toSubgroup.index = p ^ n
variable (p U) in
abbrev continuousModPCharacter := {χ : U →* Multiplicative (ZMod p) // Continuous χ}
variable (p) in
def wF (O : Subgroup U) : Subgroup U := (⨅ χ : continuousModPCharacter p O, χ.1.ker).map O.subtype
theorem wf_m {O : Subgroup U} {u : O} : u.1 ∈ wF p O ↔ ∀ χ : continuousModPCharacter p O, χ.1 u = 1 := (mem_map_iff_mem O.subtype_injective).trans Subgroup.mem_iInf
theorem map_mem_of_continuous_of_mapsTo {O : Subgroup U} (k : MulAut U) (c : Continuous k) (h : ∀ u ∈ O, k u ∈ O) : ∀ u ∈ wF p O, k u ∈ wF p O := fun u m => (wf_m (u := ⟨_, h u (map_subtype_le _ m)⟩)).2 fun χ =>
  (wf_m (u := ⟨u, map_subtype_le _ m⟩)).1 m ⟨χ.1.comp ((k.toMonoidHom.comp O.subtype).codRestrict O fun u => h u u.2), χ.2.comp ((c.comp continuous_subtype_val).subtype_mk _)⟩
theorem multiplicative_zmod_pow_prime₂ (a : Multiplicative (ZMod p)) : a ^ p = 1 := toAdd.injective (by simp)
variable [MeasureValuedCocycles.Pf U]
theorem two_le_genus_and_existsUnique_character (h : hasSurfaceQuotient p U) : ∃ (g : ℕ) (a b : Fin g → U), 2 ≤ g ∧ (∀ N : Subgroup U, N.Normal → IsOpen (N : Set U) → (∀ u, ∃ k, u ^ p ^ k ∈ N) → rel a b ∈ N) ∧ ∀ α β, ∃! χ : continuousModPCharacter p U, χ.1 ∘ a = α ∧ χ.1 ∘ b = β := by
  obtain ⟨Y, q, c, s, H⟩ := h
  obtain ⟨σ, e⟩ := s.hasRightInverse
  have K : ∀ N : Subgroup U, N.Normal → IsOpen (N : Set U) → (∀ u, ∃ k, u ^ p ^ k ∈ N) → q.ker ≤ N := fun N n o k => have := N.quotient_finite_of_isOpen o
    (H ⟨⟨N, o⟩, n⟩).2 (IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun u => (k u).imp fun _ => (QuotientGroup.eq_one_iff _).2))
  refine ⟨_, σ ∘ Y.a, σ ∘ Y.b, Y.sf.1, fun N n o k => K N n o k ((ProSigmaSurfaceGroups.rel_comp_map q _ _).symm.trans (by simpa only [← Function.comp_assoc, e.id, Function.id_comp] using Y.sf.2.1)), fun α β => ?_⟩
  obtain ⟨t, ⟨l, m⟩, u⟩ := Y.sf.2.2 _ (fun a => ⟨1, (pow_one p).symm ▸ multiplicative_zmod_pow_prime₂ a⟩) α β (by simp [rel])
  refine ⟨⟨t.comp q, l.continuous.comp c⟩, by simpa only [Function.comp_def, MonoidHom.comp_apply, e _] using m, fun χ r => ?_⟩
  obtain ⟨f, a, b⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift q χ.1 c s χ.2 (K χ.1.ker inferInstance ((isOpen_discrete {1}).preimage χ.2) fun u => ⟨1, (map_pow ..).trans ((pow_one p).symm ▸ multiplicative_zmod_pow_prime₂ _)⟩)
  exact Subtype.ext (MonoidHom.ext fun x => by rw [← b, u f ⟨(IsLocallyConstant.iff_continuous _).2 a, by simpa only [Function.comp_def, ← b, e _] using r⟩]; rfl)
theorem finite_characters₂ (h : hasSurfaceQuotient p U) : Finite (continuousModPCharacter p U) := let ⟨_, a, b, _, _, k⟩ := two_le_genus_and_existsUnique_character h; .of_injective (fun χ => (χ.1 ∘ a, χ.1 ∘ b)) fun _ _ e => (k _ _).unique (Prod.ext_iff.1 e) ⟨rfl, rfl⟩
theorem wf_o {O : Subgroup U} (o : IsOpen (O : Set U)) (h : hasSurfaceQuotient p O) : IsOpen (wF p O : Set U) := by
  have := profinite_of_isClosed₃ (isClosed_of_isOpen O o)
  have := finite_characters₂ h
  exact o.isOpenMap_subtype_val _ (coe_iInf (S := fun χ : continuousModPCharacter p O => χ.1.ker) ▸ isOpen_iInter_of_finite fun χ => (isOpen_discrete {1}).preimage χ.2)
theorem eq_one_of_forall_product_coboundary (h : hasSurfaceQuotient p U) (χ : continuousModPCharacter p U) (H : ∀ ψ : continuousModPCharacter p U, ∃ y : U → ZMod p, (∀ᶠ w in 𝓝 1, y w = 0) ∧ ∀ g k, y (g * k) = y g + y k + (ψ.1 g).toAdd * (χ.1 k).toAdd) : χ.1 = 1 := by
  obtain ⟨g, a, b, -, r, k⟩ := two_le_genus_and_existsUnique_character h
  have : ∀ ψ : continuousModPCharacter p U, ∑ i, ((ψ.1 (a i)).toAdd * (χ.1 (b i)).toAdd - (ψ.1 (b i)).toAdd * (χ.1 (a i)).toAdd) = 0 := fun ψ => by
    obtain ⟨y, y0, y1⟩ := H ψ
    have y2 : ∀ g, y g⁻¹ = (ψ.1 g).toAdd * (χ.1 g).toAdd - y g := fun g => by have := y1 g g⁻¹; simp [y0.self_of_nhds] at this; linear_combination -this
    let f : ↥(ψ.1.ker ⊓ χ.1.ker) →* Multiplicative (ZMod p) := .mk' (fun g => ofAdd (y g)) fun g k => (y1 g k).trans (by rw [show ψ.1 g = 1 from g.2.1]; simp; rfl)
    obtain ⟨z, z0, z1⟩ := r (f.ker.map (Subgroup.subtype _)) ⟨by
      rintro _ ⟨n, m, rfl⟩ u
      exact ⟨⟨_, Normal.conj_mem inferInstance _ n.2 u⟩, show y _ = 0 by simp [y1, y2, show y n = 0 from m, show ψ.1 n = 1 from n.2.1, show χ.1 n = 1 from n.2.2], rfl⟩⟩
      (isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (y0.and ((((isOpen_discrete {1}).preimage ψ.2).inter ((isOpen_discrete {1}).preimage χ.2)).mem_nhds (by simp))) fun w m => ⟨⟨w, m.2⟩, m.1, rfl⟩))
      fun u => ⟨2, ⟨u ^ p, by simp [multiplicative_zmod_pow_prime₂]⟩ ^ p, (map_pow ..).trans (multiplicative_zmod_pow_prime₂ _), by rw [sq, pow_mul]; rfl⟩
    rw [show z = (List.ofFn fun i => ⟨a i * b i * (a i)⁻¹ * (b i)⁻¹, by simp⟩).prod from Subtype.ext (z1.trans (by simp [rel, Function.comp_def]))] at z0
    replace z0 := congrArg toAdd ((map_list_prod f _).symm.trans z0)
    rw [List.map_ofFn, List.prod_ofFn, toAdd_prod] at z0
    exact (Finset.sum_congr rfl fun i _ => show _ = y _ by simp [y1, y2]; ring).trans z0
  refine congrArg Subtype.val ((k 1 1).unique (y₂ := ⟨1, continuous_const⟩) ⟨funext fun i => ?_, funext fun i => ?_⟩ ⟨rfl, rfl⟩)
  · obtain ⟨ψ, u, v⟩ := (k 1 (Pi.mulSingle i (ofAdd 1))).exists
    simpa [show ∀ j, ψ.1 (a j) = _ from congrFun u, show ∀ j, ψ.1 (b j) = _ from congrFun v, Pi.mulSingle_apply, apply_ite toAdd] using this ψ
  · obtain ⟨ψ, u, v⟩ := (k (Pi.mulSingle i (ofAdd 1)) 1).exists
    simpa [show ∀ j, ψ.1 (a j) = _ from congrFun u, show ∀ j, ψ.1 (b j) = _ from congrFun v, Pi.mulSingle_apply, apply_ite toAdd] using this ψ
theorem exists_two_independent_characters_eq_one (h : hasSurfaceQuotient p U) (s : U) : ∃ χ : Fin 2 → continuousModPCharacter p U, (LinearIndependent (ZMod p) fun i a => ((χ i).1 a).toAdd) ∧ ∀ i, (χ i).1 s = 1 := by
  obtain ⟨g, a, b, g2, -, k⟩ := two_le_genus_and_existsUnique_character h
  choose χ e u using fun z : (Fin g → ZMod p) × (Fin g → ZMod p) => k (ofAdd ∘ z.1) (ofAdd ∘ z.2)
  let L : ((Fin g → ZMod p) × (Fin g → ZMod p)) →ₗ[ZMod p] U → ZMod p := AddMonoidHom.toZModLinearMap p (.mk' (fun z a => ((χ z).1 a).toAdd) fun z w => by
    rw [← u (z + w) ⟨(χ z).1 * (χ w).1, (χ z).2.mul (χ w).2⟩ ⟨congrArg₂ (· * ·) (e z).1 (e w).1, congrArg₂ (· * ·) (e z).2 (e w).2⟩]; rfl)
  have r := (LinearMap.proj s ∘ₗ L).finrank_range_add_finrank_ker
  have := (LinearMap.proj s ∘ₗ L).range.finrank_le
  obtain ⟨z, i⟩ := exists_linearIndependent_of_le_finrank (R := ZMod p) (M := (LinearMap.proj s ∘ₗ L).ker) (n := 2) (by simp at r this; omega)
  exact ⟨fun i => χ (z i), (i.map' _ (Submodule.ker_subtype _)).map' L (LinearMap.ker_eq_bot'.2 fun z o => Prod.ext (funext fun i => (congrFun (e z).1 i).symm.trans (congrFun o _)) (funext fun i => (congrFun (e z).2 i).symm.trans (congrFun o _))), fun i => (z i).2⟩
theorem exists_cyclic_sylow_at_level (lu : ∀ O : OpenSubgroup U, hasSurfaceQuotient p O.toSubgroup) (l : UnmarkedLevel p U) (S : Subgroup U) {c} (h : ∀ u : l.O.toSubgroup, u.1 ∈ S → l.q u ∈ Cyc c) : ∃ s ∈ S, (∃ n, s ^ p ^ n ∈ l.O) ∧
    (∀ y ∈ S, (∃ n, y ^ p ^ n ∈ l.O) → ∃ q ∈ S, ∃ k : ℤ, (q * s ^ k * q⁻¹)⁻¹ * y ∈ l.O) ∧ ∀ W ≥ S, ∀ χ : W →* Multiplicative (ZMod p), (∀ u : W, u.1 ∈ l.O ∨ u = s → χ u = 1) → ∀ u : W, u.1 ∈ S → χ u = 1 := by
  have := l.O.isNormal'
  have := l.O.toSubgroup.quotient_finite_of_isOpen l.O.isOpen
  have := QuotientGroup.discreteTopology l.O.isOpen
  let π := QuotientGroup.mk' l.O.toSubgroup
  obtain ⟨P⟩ : Nonempty (Sylow p (S.map π)) := inferInstance
  let P' := P.toSubgroup.map (Subgroup.subtype _)
  have le : l.O.toSubgroup ≤ P'.comap π := fun u m => show π u ∈ P' by rw [show π u = 1 from (QuotientGroup.eq_one_iff u).2 m]; exact one_mem _
  obtain ⟨Y, q, cq, sq, H⟩ := lu ⟨P'.comap π, isOpen_mono le l.O.isOpen⟩
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ (isOpen_mono le l.O.isOpen))
  have := profinite_of_isClosed₃ l.O.isClosed
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨m1, m2, m3, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  obtain ⟨ρ, cρ, eρ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift q (π.comp (Subgroup.subtype _)) cq sq (QuotientGroup.continuous_mk.comp continuous_subtype_val) fun u m => (H ⟨⟨(π.comp (Subgroup.subtype _)).ker, (isOpen_discrete {1}).preimage (QuotientGroup.continuous_mk.comp continuous_subtype_val)⟩, inferInstance⟩).2
    (by rw [index_ker]; exact IsPGroup.iff_card.1 ((P.isPGroup'.map _).to_le (by rintro _ ⟨u, rfl⟩; exact u.2))) m
  obtain ⟨ι, cι, eι⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q (q.comp (inclusion le)) l.con l.sur (cq.comp (continuous_inclusion le)) fun u m => by_contra fun n => by
    obtain ⟨N, o, _, k⟩ := exists_open_normal_subset₂ isOpen_ne (Ne.symm n)
    obtain ⟨e, r⟩ := Y.pro ⟨N, o⟩
    exact k (Subgroup.mem_sInf.1 (klA (J := {1}) (q.comp (inclusion le)) (cq.comp (continuous_inclusion le)) (by rintro y ⟨_, rfl, m⟩; rw [show y = 1 from Subtype.ext m]; exact map_one _) (l.ker.le m)) N
      ⟨‹_›, o, fun a b d => (Nat.prime_dvd_prime_iff_eq b hp.out).1 (b.dvd_of_dvd_pow (r ▸ d)), by simp⟩) rfl
  obtain ⟨m, hm⟩ : ∃ m, ∀ u, u.1 ∈ S → q u ∈ Cyc m := by
    by_cases z : ∀ u : l.O.toSubgroup, u.1 ∈ S → q (inclusion le u) = 1
    · refine ⟨1, fun u a => by_contra fun n => ?_⟩
      obtain ⟨ε, -, e, -, i⟩ := m3 (q u)
      have := i (fun o => n (Set.mem_of_eq_of_mem o (one_mem _))) ((map_pow ε _ _).trans (e ▸ (map_pow q u _).symm.trans ((z ⟨_, pow_index_mem _ u.1⟩ (pow_mem a _)).trans ε.map_one.symm)))
      simpa [index_ne_zero_of_finite] using congrArg toAdd this
    push Not at z
    obtain ⟨d, a, n⟩ := z
    have k : ∀ u : l.O.toSubgroup, u.1 ∈ S → q (inclusion le u) ∈ Cyc (ι c) := fun u a => Set.mem_of_eq_of_mem (eι u).symm (topologicalClosure_minimal _ (t := (Cyc (ι c)).comap ι) (zpowers_le.2 (UniformWeights₂.self_mem_cyc₃ _)) ((isClosed_topologicalClosure _).preimage cι) (h u a))
    obtain ⟨m, b, e⟩ := m1 (ι c) fun o => n (by simpa [o, Cyc, ← SetLike.mem_coe] using k d a)
    have t : Cyc (ι c) ≤ Cyc m := topologicalClosure_minimal _ (zpowers_le.2 e) (isClosed_topologicalClosure _)
    exact ⟨m, fun u r => m2 m _ _ b n (t (k d a)) (by rw [← map_inv, ← map_mul, ← map_mul]; exact t (k ⟨_, Normal.conj_mem inferInstance _ d.2 u.1⟩ (mul_mem (mul_mem r a) (inv_mem r))))⟩
  obtain ⟨n, e⟩ := (le_zpowers_iff (ρ m) P').1 (by
    rintro _ ⟨⟨_, y, a, rfl⟩, b, rfl⟩
    exact Set.mem_of_eq_of_mem (eρ ⟨y, _, b, rfl⟩).symm (topologicalClosure_minimal _ (t := (zpowers (ρ m)).comap ρ) (zpowers_le.2 (mem_zpowers _)) ((isClosed_discrete (zpowers (ρ m) : Set (U ⧸ l.O.toSubgroup))).preimage cρ) (hm ⟨y, _, b, rfl⟩ a)))
  obtain ⟨⟨_, s, a, rfl⟩, b, r⟩ := e.ge (mem_zpowers _)
  rw [← r] at e
  refine ⟨s, a, (P.isPGroup' ⟨_, b⟩).imp fun n o => (QuotientGroup.eq_one_iff _).1 (congrArg (·.1.1) o), (fun z => ⟨z, fun W i χ k u x => ?_⟩ : _ → _ ∧ _) fun y x ⟨n, o⟩ => ?_⟩
  · obtain ⟨n, d, nd, f⟩ := Nat.exists_eq_pow_mul_and_not_dvd (index_ne_zero_of_finite (H := l.O.toSubgroup)) p hp.out.ne_one
    obtain ⟨g, v, j, w⟩ := z _ (pow_mem x d) ⟨n, by rw [← pow_mul, mul_comm, ← f]; exact pow_index_mem l.O.toSubgroup _⟩
    have := k ((⟨g, i v⟩ * ⟨s, i a⟩ ^ j * ⟨g, i v⟩⁻¹)⁻¹ * u ^ d) (.inl w)
    simp only [map_mul, map_inv, map_zpow, map_pow, k ⟨s, i a⟩ (.inr rfl), one_zpow, mul_one, mul_inv_cancel, inv_one, one_mul] at this
    simpa [ZMod.natCast_eq_zero_iff, nd] using congrArg toAdd this
  obtain ⟨R, i⟩ := IsPGroup.exists_le_sylow (p := p) (P := zpowers (⟨π y, y, x, rfl⟩ : S.map π)) (by
    rintro ⟨_, k, rfl⟩; exact ⟨n, Subtype.ext (Subtype.ext (show (π y ^ k) ^ p ^ n = 1 by rw [← zpow_natCast, zpow_comm, zpow_natCast, ← map_pow, show π _ = 1 from (QuotientGroup.eq_one_iff _).2 o, one_zpow]))⟩)
  obtain ⟨⟨_, g, v, rfl⟩, rfl⟩ := exists_smul_eq (S.map π) P R
  obtain ⟨w, u, t⟩ := i (mem_zpowers _)
  obtain ⟨k, z⟩ := e.le ⟨w, u, rfl⟩
  exact ⟨g, v, k, QuotientGroup.eq.1 ((congrArg (π g * · * (π g)⁻¹) z).trans (congrArg Subtype.val t))⟩
theorem exists_invariant_class_limit {I : Type} (κ : I → U → U) (c : ∀ e, Continuous (κ e)) {K : Set U} (k : IsClosed K) (h : ∀ N : OpenNormalSubgroup U, ∃ s ∈ K, (∃ n, s ^ p ^ n ∈ N) ∧ ∀ e, ∃ q, ∃ k : ℤ, (q * s ^ k * q⁻¹)⁻¹ * κ e s ∈ N) :
    ∃ s ∈ K, Tendsto (fun n : ℕ => s ^ p ^ n) atTop (𝓝 1) ∧ ∀ e, ∃ q, κ e s ∈ Cyc (q * s * q⁻¹) := by
  have cl : ∀ N : OpenNormalSubgroup U, IsClosed {s ∈ K | (∃ n, s ^ p ^ n ∈ N) ∧ ∀ e, ∃ q, ∃ k : ℤ, (q * s ^ k * q⁻¹)⁻¹ * κ e s ∈ N} := fun N => by
    have := N.isNormal'
    have := QuotientGroup.discreteTopology N.isOpen
    convert k.inter (((isClosed_discrete {x : U ⧸ N.toSubgroup | ∃ n, x ^ p ^ n = 1}).preimage QuotientGroup.continuous_mk).inter (isClosed_iInter fun e =>
      (isClosed_discrete {x : (U ⧸ N.toSubgroup) × U ⧸ N.toSubgroup | ∃ q : U, ∃ k : ℤ, q * x.1 ^ k * (q : U ⧸ N.toSubgroup)⁻¹ = x.2}).preimage (QuotientGroup.continuous_mk.prodMk (QuotientGroup.continuous_mk.comp (c e))))) using 1
    exact Set.ext fun s => and_congr_right' (and_congr (exists_congr fun _ => (QuotientGroup.eq_one_iff _).symm) (by rw [Set.mem_iInter]; exact forall_congr' fun e => exists₂_congr fun q k => (QuotientGroup.eq (a := q * s ^ k * q⁻¹)).symm))
  have : Nonempty (OpenNormalSubgroup U) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup U).Normal⟩⟩
  obtain ⟨s, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun N : OpenNormalSubgroup U => {s ∈ K | (∃ n, s ^ p ^ n ∈ N) ∧ ∀ e, ∃ q, ∃ k : ℤ, (q * s ^ k * q⁻¹)⁻¹ * κ e s ∈ N}) (directed_of_isDirected_ge fun a b l s m => ⟨m.1, m.2.1.imp fun _ o => SetLike.le_def.1 l o, fun e => (m.2.2 e).imp fun _ => .imp fun _ o => SetLike.le_def.1 l o⟩) h (fun N => (cl N).isCompact) cl
  replace m := Set.mem_iInter.1 m
  refine ⟨s, (m this.some).1, tendsto_nhds.2 fun W o w => ?_, fun e => ?_⟩
  · obtain ⟨N, a, b, d⟩ := exists_open_normal_subset₂ o w
    obtain ⟨n, r⟩ := (m ⟨⟨N, a⟩, b⟩).2.1
    exact (eventually_ge_atTop n).mono fun i l => d (by beta_reduce; rw [← Nat.add_sub_cancel' l, pow_add, pow_mul]; exact pow_mem r _)
  have := profinite_t2Space (B := U)
  obtain ⟨z, a, b⟩ := ((isCompact_univ.prod (isClosed_topologicalClosure (zpowers s)).isCompact).image (f := fun z : U × U => z.1 * z.2 * z.1⁻¹) (by fun_prop)).isClosed.closure_subset (_root_.mem_closure_iff.2 fun W o (w : κ e s ∈ W) => by
    obtain ⟨N, a, b, d⟩ := exists_open_normal_subset₂ (o.preimage (continuous_const_mul (κ e s))) (by simpa using w)
    obtain ⟨q, i, r⟩ := (m ⟨⟨N, a⟩, b⟩).2.2 e
    exact ⟨_, by simpa using d (inv_mem r), (q, s ^ i), ⟨trivial, le_topologicalClosure _ ⟨i, rfl⟩⟩, rfl⟩)
  exact ⟨z.1, b ▸ UniformWeights₂.conj_mem_cyc_conj_of_mem₂ z.1 a.2⟩
end ProPGrothendieck.SO.W
