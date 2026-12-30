import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Mathlib.GroupTheory.RegularWreathProduct

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem prod_ofFn_eq_prod_ofFn_comp_strictMono {D : Type} [Group D] {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (w : Fin n → D) (h : ∀ i ∉ Set.range f, w i = 1) : (List.ofFn w).prod = (List.ofFn fun j => w (f j)).prod := by
  classical
  have k : ∀ l : List (Fin n), (l.map w).prod = ((l.filter fun i => i ∈ Set.range f).map w).prod := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases o : a ∈ Set.range f
      · rw [List.filter_cons_of_pos (by simpa using o), List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using o), List.map_cons, List.prod_cons, h a o, one_mul, ih]
  have e : ((List.finRange n).filter fun i => i ∈ Set.range f) = List.ofFn f :=
    List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.sortedLT_finRange n).pairwise.filter _) (List.pairwise_ofFn.2 fun _ _ o => hf o) fun a => by simp [List.mem_ofFn]
  rw [List.ofFn_eq_map, k, e, List.map_ofFn]
  rfl
theorem c0_p1 {D : Type} [Group D] {n : ℕ} (w : Fin n → D) (i) (h : ∀ j ≠ i, w j = 1) : (List.ofFn w).prod = w i := by
  rw [prod_ofFn_eq_prod_ofFn_comp_strictMono (f := fun _ : Fin 1 => i) (Subsingleton.strictMono _) w fun j o => h j fun e => o ⟨0, e.symm⟩]
  simp
variable {p : ℕ} [hp : Fact p.Prime] {g n k : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q]
theorem mem_sUnion_cuspGroups_iff (S : CuspidalExtension.ProPSurfaceGroup p g n Q) {y : Q} : y ∈ ⋃₀ CuspGroups₄ S ↔ y = 1 ∨ ∃ i q t, y = q * S.c i t * q⁻¹ :=
  ⟨by rintro ⟨_, rfl | ⟨i, q, rfl⟩, m⟩; exacts [.inl m, let ⟨t, e⟩ := m; .inr ⟨i, q, t, e.symm⟩],
    by rintro (rfl | ⟨i, q, t, rfl⟩); exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr ⟨i, q, rfl⟩, t, rfl⟩]⟩
theorem c0_ps (S : CuspidalExtension.ProPSurfaceGroup p 1 n Q) (i) : ∃ H : Subgroup Q, H.Normal ∧ IsClopen (H : Set Q) ∧ S.c i (ofAdd 1) ∉ H ∧ ∀ j ≠ i, S.c j (ofAdd 1) ∈ H := by
  classical
  obtain ⟨W, _, _, w, x, y, o⟩ : ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P ∧ ∃ x y : P, x * y ≠ y * x := by
    refine ⟨RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)), inferInstance, inferInstance,
      IsPGroup.of_card (n := p + 1) (by simp [RegularWreathProduct.card, pow_succ]), ⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩, ⟨1, .ofAdd 1⟩, fun e => ?_⟩
    simpa [Pi.mulSingle_apply] using congrFun (congrArg RegularWreathProduct.left e) 1
  obtain ⟨t, ⟨c, -, -, e⟩, -⟩ := S.univ W w (fun _ => x) (fun _ => y) (fun j => if j = i then (x * y * x⁻¹ * y⁻¹)⁻¹ else 1) (by
    rw [CuspidalExtension.rel, c0_p1 (fun j => if j = i then (x * y * x⁻¹ * y⁻¹)⁻¹ else 1) i fun j h => if_neg h]
    simp [mul_assoc])
  refine ⟨t.ker, inferInstance, c.isClopen_fiber 1, fun h => o ?_, fun j h => (e j).trans (if_neg h)⟩
  have := (e i).symm.trans h
  rw [if_pos rfl, inv_eq_one, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  exact this
variable [Pf Q]
omit hp in
theorem c0_kl {H : Subgroup Q} (o : H.Normal) (c : IsClosed (H : Set Q)) {a b d : Q} (e : Cyc a = Cyc (d * b * d⁻¹)) : a ∈ H ↔ b ∈ H :=
  ⟨fun m => by simpa [mul_assoc] using o.conj_mem _ (cyc_le_of_isClosed_of_mem c m (e ▸ self_mem_cyc₇ _ : d * b * d⁻¹ ∈ Cyc a)) d⁻¹, fun m => cyc_le_of_isClosed_of_mem c (o.conj_mem _ m d) (e ▸ self_mem_cyc₇ a)⟩
theorem c0_act {B E : Type} [Group B] [TopologicalSpace B] [Group E] [TopologicalSpace E] [Pf E] {χ : B →* ℤ_[p]ˣ} (X : Mx χ 1 n Q E) : ∃ κ : E →* MulAut Q, (∀ e q, X.j (κ e q) = e * X.j q * e⁻¹) ∧ (∀ e, Continuous (κ e)) ∧
    ∀ᶠ e in 𝓝 1, ∀ i, IsConj (X.S.c i (ofAdd (χ (X.π e) : ℤ_[p]))) (κ e (X.S.c i (ofAdd 1))) := by
  obtain ⟨κ, h⟩ := exists_mulAut_hom_of_conj_stable X.j.toMonoidHom X.inj (MonoidHom.id E) fun e q => (X.ex (e * X.j q * e⁻¹)).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  replace h : ∀ e q, X.j (κ e q) = e * X.j q * e⁻¹ := h
  have c : Continuous fun x : E × Q => κ x.1 x.2 := (X.j.continuous.isClosedEmbedding X.inj).isEmbedding.continuous_iff.2 (by
    show Continuous fun x : E × Q => X.j (κ x.1 x.2)
    simp only [h]; fun_prop)
  refine ⟨κ, h, fun e => c.comp (Continuous.prodMk_right e), eventually_all.2 fun i => ?_⟩
  obtain ⟨H, o, cl, a, b⟩ := c0_ps X.S i
  filter_upwards [(cl.1.isOpen_compl.preimage (c.comp (Continuous.prodMk_left (X.S.c i (ofAdd 1))))).mem_nhds (x := 1) (by simpa using a)] with e m
  obtain ⟨j, u⟩ := (X.mark e _ (h e)).1 i
  by_cases s : j = i
  · exact s ▸ u
  obtain ⟨q, u⟩ := isConj_iff.1 u
  exact (m (show κ e _ ∈ H from u ▸ o.conj_mem _ (padicLine_mem_closed_of_generator_mem _ H cl.1 (b j s) _) q)).elim
variable {x : Fin n → Q} (G : CuspidalGraphOfGroups Q k n)
theorem flags_mem_closed_normal_iff (s : G.Str p x) {H : Subgroup Q} (o : H.Normal) (c : IsClosed (H : Set Q)) : (∀ b : Fin k × Bool, G.c b.1 ∈ H → G.y (.inl b) ∈ H) ∧ (∀ j, G.y (.inr j) ∈ H ↔ x j ∈ H) ∧
    ∀ v j, (G.z v j).1 ∈ H ↔ G.y (G.ev v j).1 ∈ H := by
  refine ⟨?_, fun j => ?_, fun v j => ?_⟩
  · rintro ⟨e, _ | _⟩ m
    · have := o.conj_mem _ (inv_mem m) (G.t e)⁻¹
      rw [CuspidalGraphOfGroups.c, ← eq_inv_of_mul_eq_one_left (s.2.1 e)] at this
      simpa [mul_assoc] using this
    · exact m
  · obtain ⟨t, e⟩ := s.2.2 j
    exact c0_kl o c e
  · obtain ⟨d, -, e⟩ := (s.1 v).2.2 j
    exact c0_kl o c e
theorem c0_cyc (S : CuspidalExtension.ProPSurfaceGroup p 1 n Q) (h : G.Good p (fun i => S.c i (ofAdd 1)) 1) (z : ∀ v, G.gv v = 0) :
    ∃ (e : _) (t : Q →* Multiplicative (ZMod p)), IsLocallyConstant t ∧ t (G.c e) ≠ 1 ∧ ∀ x ∈ ⋃₀ CuspGroups₄ S, t x = 1 := by
  by_contra! N
  obtain ⟨s, -, cn, ct, -⟩ := h
  have pg : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by rw [pow_one]; exact Nat.card_zmod p)
  choose t lc ta tb tc using fun u : ZMod p × ZMod p => (S.univ _ pg (fun _ => ofAdd u.1) (fun _ => ofAdd u.2) (fun _ => 1) (by simp [CuspidalExtension.rel])).exists
  have kd : ∀ u v, ∀ d ∈ G.D v, t u d = 1 := fun u v d m => by
    have cl := (lc u).isClosed_fiber 1
    obtain ⟨f1, f2, f3⟩ := flags_mem_closed_normal_iff G s (t u).normal_ker cl
    have ke : ∀ e, t u (G.c e) = 1 := fun e => by_contra fun o => by
      obtain ⟨y, my, ny⟩ := N e (t u) (lc u) o
      obtain rfl | ⟨i, q, a, rfl⟩ := (mem_sUnion_cuspGroups_iff S).1 my
      exacts [ny (map_one _), ny ((t u).normal_ker.conj_mem _ (padicLine_mem_closed_of_generator_mem _ _ cl (tc u i) a) q)]
    have := ((s.1 v).2.1.2.2.2 _ pg (fun _ => 1) (fun _ => 1) (fun _ => 1) (by simp [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel])).unique (y₁ := (t u).comp (G.D v).subtype) (y₂ := 1)
      ⟨(lc u).comp_continuous continuous_subtype_val, fun i => (i.cast (z v)).elim0, fun i => (i.cast (z v)).elim0, fun j => (f3 v j).2 (by
        rcases (G.ev v j).1 with b | i
        exacts [f1 b (ke _), (f2 i).2 (tc u i)])⟩ ⟨.const _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact DFunLike.congr_fun this ⟨d, m⟩
  have ij : Injective fun w : (ZMod p × ZMod p) × (Fin (G.r + 1) → ZMod p) => (fun e => (t w.1 (G.t e)).toAdd + w.2 (G.vo e) - w.2 (G.vt e), w.2 0) := by
    rintro ⟨u, β⟩ ⟨u', β'⟩ e
    have e1 := congrFun (congrArg Prod.fst e)
    have e2 : β 0 = β' 0 := congrArg Prod.snd e
    have := cn (fun v f => (t u f).toAdd - (t u' f).toAdd + (β v - β' v)) (fun v => ((lc u).prodMk (lc u')).comp fun a => a.1.toAdd - a.2.toAdd + (β v - β' v))
      (fun v f d m => by simp [kd _ v d m]) fun i f => by
        have := e1 i
        simp only [map_mul, toAdd_mul] at this ⊢
        linear_combination this
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun v => ?_)
    · simpa [ta, sub_eq_zero] using this 0 0 (S.a 0) 1
    · simpa [tb, sub_eq_zero] using this 0 0 (S.b 0) 1
    · simpa [e2, sub_eq_zero] using this v 0 1 1
  have := Fintype.card_le_of_injective _ ij
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  rw [← pow_succ, ← sq, ← pow_add, Nat.pow_le_pow_iff_right hp.1.one_lt] at this
  simp only [CuspidalGraphOfGroups.Cnt, z, Finset.sum_const_zero] at ct
  omega
theorem c0_tail (h : G.Good p x 1) (k0 : k ≠ 0) (z : ¬ ∀ v, G.gv v = 0) : ∃ e i i', i < i' ∧ ∀ l, l = i ∨ l = i' → ∀ H : Subgroup Q, H.Normal → IsClosed (H : Set Q) → (∀ j ≠ l, x j ∈ H) → G.c e ∈ H → x l ∈ H := by
  obtain ⟨s, -, cn, ct, -⟩ := h
  have le := vertices_le_edges_of_connected G cn
  have ct' : (∑ v, G.gv v) + k = 1 + G.r := ct
  have s0 : ∑ v, G.gv v ≠ 0 := fun o => z fun v => Finset.sum_eq_zero_iff.1 o v (Finset.mem_univ v)
  obtain ⟨v, g0, dv⟩ : ∃ v, G.gv v = 0 ∧ halfEdgeDegree G v = 1 := by
    obtain ⟨v, v', ne, a, b⟩ := exists_two_leaves_of_tree G cn (by omega) (by omega)
    have := Finset.add_le_sum (f := G.gv) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v) (Finset.mem_univ v') ne
    by_cases o : G.gv v = 0
    exacts [⟨v, o, a⟩, ⟨v', by omega, b⟩]
  obtain ⟨b, hb⟩ := Fintype.card_eq_one_iff.1 dv
  have h3 := (s.1 v).2.1.2.1
  have hc : G.nv v = halfEdgeDegree G v + Fintype.card {j : Fin n // G.vx (.inr j) = v} := by
    have := Fintype.card_congr ((G.ev v).trans Equiv.subtypeSum)
    rwa [Fintype.card_fin, Fintype.card_sum] at this
  have K : ∀ l, G.vx (.inr l) = v → ∀ H : Subgroup Q, H.Normal → IsClosed (H : Set Q) → (∀ j ≠ l, x j ∈ H) → G.c b.1.1 ∈ H → x l ∈ H := fun l vl H o c a m => by
    obtain ⟨f1, f2, f3⟩ := flags_mem_closed_normal_iff G s o c
    let φ := (QuotientGroup.mk' H).comp (G.D v).subtype
    have r := congrArg φ (s.1 v).2.1.2.2.1
    rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, List.eq_nil_of_length_eq_zero (List.length_ofFn.trans g0), List.prod_nil, one_mul, map_list_prod, List.map_ofFn, map_one,
      c0_p1 (φ ∘ G.z v) ((G.ev v).symm ⟨.inr l, vl⟩) fun j ne => (QuotientGroup.eq_one_iff _).2 ((f3 v j).2 ?_)] at r
    · have := (f3 v _).1 ((QuotientGroup.eq_one_iff _).1 r)
      rw [Equiv.apply_symm_apply] at this
      exact (f2 l).1 this
    rw [Ne, Equiv.eq_symm_apply] at ne
    generalize G.ev v j = w at ne
    obtain ⟨w | w, u⟩ := w
    · exact f1 w (by rw [show w = b.1 from congrArg Subtype.val (hb ⟨w, u⟩)]; exact m)
    · exact (f2 w).2 (a w fun e => ne (by subst e; rfl))
  obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩, ne⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card {j : Fin n // G.vx (.inr j) = v})
  obtain lt | lt := lt_or_gt_of_ne fun e : i = i' => ne (Subtype.ext e)
  · exact ⟨_, i, i', lt, by rintro _ (rfl | rfl); exacts [K _ hi, K _ hi']⟩
  · exact ⟨_, i', i, lt, by rintro _ (rfl | rfl); exacts [K _ hi', K _ hi]⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
