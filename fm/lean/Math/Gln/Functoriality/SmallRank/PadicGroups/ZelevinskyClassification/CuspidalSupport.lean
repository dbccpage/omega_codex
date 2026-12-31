import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.IsomorphismClasses
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SquareIntegrable
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.LinkedSegments
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {L M : List (Cl x)} {φ φ' : Cl x}
def Cu (c : Cl x) : Prop := ∃ (n : ℕ) (σ : Rp (GLv (Fin n) x.v)), SC σ ∧ cl σ = c
theorem Cu.pos {c : Cl x} : Cu c → 0 < dm c := fun ⟨n, σ, h, e⟩ => by rw [← e, dm_class_eq_card h.2.1, Fintype.card_fin]; exact h.1
theorem Cu.sc [LinearOrder ι] {ρ : Rp (GLv ι x.v)} : Cu (cl ρ) → SCusp ρ := fun ⟨_, _, h, e⟩ =>
  let ⟨f, k⟩ := cl_eq.1 e; AutomorphicRepresentationsGL.ZelevinskyClassification.sc_iso k (AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_reidx f h.2.2)
theorem isSupercuspidalClass_of_supercuspidal [LinearOrder ι] {ρ : Rp (GLv ι x.v)} (ne : Nonempty ι) (g : ρ.Good) (h : SCusp ρ) : Cu (cl ρ) :=
  ⟨_, reindexToFin ρ, ⟨Fintype.card_pos, good_reidx _ g, AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_reidx _ h⟩, class_reindex _ g⟩
theorem Dat.mem (d : Dat β π L) (i) : cl (π i) ∈ L := d.2 ▸ List.mem_ofFn.2 ⟨i, rfl⟩
theorem Dat.cusp (d : Dat β π L) (c : ∀ a ∈ L, Cu a) (i) : SCusp (π i) := (c _ (d.mem i)).sc
theorem rep (h : 0 < dm φ) : ∃ ρ : Rp (GLv (Fin (dm φ)) x.v), ρ.Good ∧ cl ρ = φ := cl_surj _ φ h (by simp)
theorem cs (h : 0 < dm φ) : ∃ M, (∀ c ∈ M, Cu c) ∧ ClassEmbedsInProduct φ M := by
  obtain ⟨ρ, g, e⟩ := rep h
  obtain ⟨β, σ, c0, em⟩ := emb_cusp g
  have c : ∀ i, (σ i).Good ∧ SCusp (σ i) := fun i => ⟨(c0 i).1, fun c ⟨b, hb⟩ y =>
    ((c0 i).2 (fun a => if a ≤ c then 1 else 0) trivial fun e => by
      simpa [hb.not_ge] using e c b trivial).ge (Submodule.mem_top (x := y))⟩
  exact ⟨_, List.forall_mem_ofFn_iff.2 fun i => isSupercuspidalClass_of_supercuspidal (ne_B β i) (c i).1 (c i).2, _, ρ, β, σ, g, e, ⟨fun i => (c i).1, rfl⟩, em⟩
theorem cuspidal_multiset_unique_of_SQ {M' : List (Cl x)} (c : ∀ a ∈ M, Cu a) (c' : ∀ a ∈ M', Cu a) : ClassSubquotientOfProduct φ M → ClassSubquotientOfProduct φ M' → (M : Multiset (Cl x)) = M' := by
  rintro ⟨n, ρ, β, σ, g, rfl, d, s⟩ ⟨n', ρ', β', σ', g', e, d', s'⟩
  obtain rfl : n' = n := by simpa [e, dm_class_eq_card g] using (dm_class_eq_card g').symm
  obtain ⟨o, ho⟩ := AutomorphicRepresentationsGL.bernsteinZelevinsky_cuspidal_support x _ ρ β β' σ σ' g (fun i => ⟨d.1 i, d.cusp c i⟩) (fun i => ⟨d'.1 i, d'.cusp c' i⟩) s
    (subquotient_of_iso s' (iso_of_class_eq₂ g' g e))
  rw [← d.2, ← d'.2, ← Fin.univ_val_map, ← Fin.univ_val_map, ← Finset.map_univ_equiv o, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => cl_eq.2 (ho i)
open Classical in
def supp (φ : Cl x) : Multiset (Cl x) :=
  if h : ∃ M : List (Cl x), (∀ c ∈ M, Cu c) ∧ ClassSubquotientOfProduct φ M then (h.choose : Multiset (Cl x)) else 0
theorem ClassSubquotientOfProduct.supp_eq_of_subquotient_supercuspidal (h : ClassSubquotientOfProduct φ M) (c : ∀ a ∈ M, Cu a) : supp φ = M := by
  have k : ∃ M : List (Cl x), (∀ c ∈ M, Cu c) ∧ ClassSubquotientOfProduct φ M := ⟨M, c, h⟩
  rw [supp, dif_pos k]; exact cuspidal_multiset_unique_of_SQ k.choose_spec.1 c k.choose_spec.2 h
theorem flat (h : ∀ a ∈ L, 0 < dm a) :
    ∃ Ms, List.Forall₂ ClassEmbedsInProduct L Ms ∧ (∀ c ∈ Ms.flatten, Cu c) ∧ (Ms.flatten : Multiset (Cl x)) = (L.map supp).sum := by
  induction L with
  | nil => exact ⟨[], .nil, by simp, rfl⟩
  | cons a L ih =>
    obtain ⟨M, a1, a2⟩ := cs (h a (by simp))
    obtain ⟨Ms, b1, b2, b3⟩ := ih fun b hb => h b (by simp [hb])
    exact ⟨M :: Ms, .cons a2 b1, List.forall_mem_append.2 ⟨a1, b2⟩, by
      rw [List.map_cons, List.sum_cons, a2.sq.supp_eq_of_subquotient_supercuspidal a1, ← b3, List.flatten_cons, Multiset.coe_add]⟩
theorem ClassSubquotientOfProduct.supp (h : ClassSubquotientOfProduct φ L) : supp φ = (L.map supp).sum :=
  let ⟨_, a, b, c⟩ := flat h.dim.2; ((h.stage a).supp_eq_of_subquotient_supercuspidal b).trans c
theorem Cu.supp {c : Cl x} (h : Cu c) : supp c = {c} := (self_aux h.pos).1.sq.supp_eq_of_subquotient_supercuspidal (by simpa)
theorem isSupercuspidalClass_of_mem_supp (h : 0 < dm φ) : ∀ c ∈ supp φ, Cu c := let ⟨_, a, b⟩ := cs h; by rw [b.sq.supp_eq_of_subquotient_supercuspidal a]; exact a
theorem centralExponent_unique {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {e e'} (h : IsCentralExponent ρ e) (h' : IsCentralExponent ρ e') : e = e' := by
  obtain ⟨ω, a, b⟩ := h 1
  obtain ⟨ω', a', b'⟩ := h' 1
  obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
  obtain rfl : ω = ω' := smul_left_injective ℂ hy ((a y).symm.trans (a' y))
  simpa using (Real.rpow_right_inj (residueCard_pos₃ x.v) (one_lt_residueCard₇ x.v).ne').1 (b.symm.trans b')
def ex (φ : Cl x) : ℝ := Classical.epsilon fun e => IsCentralExponent φ.out.2 e
theorem centralExponent_ex {ρ : Rp (GLv ι x.v)} (g : ρ.Good) : IsCentralExponent ρ (ex (cl ρ)) :=
  let ⟨f, k⟩ := cl_eq.1 (cl_out (cl ρ))
  ((Classical.epsilon_spec (BernsteinZelevinskyTheory.exists_isCentralExponent (good_cl (cl_out (cl ρ)).symm g))).rx f).iso k
theorem ex_eq {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {e} (h : IsCentralExponent ρ e) : ex (cl ρ) = e := centralExponent_unique g (centralExponent_ex g) h
theorem card_ne (β : Blocks n) (i) : (Fintype.card (β.B i) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 (ne_B β i)).ne'
theorem centralExponent_subquotient_induced {e : Fin β.r → ℝ} (h : ∀ i, IsCentralExponent (π i) (e i)) {ρ : Rp (GLv (Fin n) x.v)} (s : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ) :
    IsCentralExponent ρ (∑ i, e i) := fun z => by
  obtain ⟨c, c1, c2⟩ := SquareIntegrableExponents.exists_ten_lt_eq_smul_one (σ := π) (x := fun _ => z) (e := fun i => e i / Fintype.card (β.B i))
    (fun i => by rw [mul_div_cancel₀ _ (card_ne β i)]; exact AutomorphicRepresentationsGL.ZelevinskyClassification.continuousLocalEmbedding_of (h i)) fun _ _ _ => rfl
  obtain ⟨c', d1, d2⟩ := SquareIntegrableExponents.act_t (σ := π) (x := fun _ => z)
  obtain ⟨A, a, -, T, t1, t2⟩ := s
  refine ⟨c' * c, fun y => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := t1.ge (Submodule.mem_top (x := y))
    rw [← t2 _ f hf, ← map_smul]
    refine congrArg T (funext fun g => ?_)
    have := (mem_I.1 (a hf)).2 _ _ g (β.hasLeviComponent_levi (SquareIntegrableExponents.lt β x.v fun _ => z))
    rw [SquareIntegrableExponents.lt_levi, d2, c2, ← SquareIntegrableExponents.gl_t, (glD x.v _).t_cen trivial fun _ _ _ => rfl, SquareIntegrableExponents.gl_t] at this
    simpa [rt, mul_smul] using this
  · rw [norm_mul, c1, d1, ← SquareIntegrableExponents.sum_blk (x := fun _ => z) fun i => e i / Fintype.card (β.B i)]
    simp only [SquareIntegrableExponents.S, sub_self, ite_self, Finset.sum_const_zero, Int.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul,
      Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have := card_ne β i
    simp; field_simp
theorem ClassSubquotientOfProduct.ex : ClassSubquotientOfProduct φ L → ex φ = (L.map ex).sum := by
  rintro ⟨n, ρ, β, π, g, rfl, ⟨d, rfl⟩, s⟩
  rw [ex_eq g (centralExponent_subquotient_induced (fun i => centralExponent_ex (d i)) s), List.map_ofFn, List.sum_ofFn]; rfl
theorem ex_supp (h : 0 < dm φ) : ex φ = ((supp φ).map ex).sum ∧ dm φ = ((supp φ).map dm).sum :=
  let ⟨_, a, b⟩ := cs h; by rw [b.sq.supp_eq_of_subquotient_supercuspidal a]; exact ⟨by simpa using b.sq.ex, by simpa using b.dim.1⟩
variable {ψ : AddChar x.K Circle}
def IsGenericClass (ψ : AddChar x.K Circle) (φ : Cl x) : Prop := ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), ρ.Good ∧ cl ρ = φ ∧ IsGenericRepresentation ψ ρ.π
theorem generic_iff_isGenericClass [LinearOrder ι] {ρ : Rp (GLv ι x.v)} (g : ρ.Good) : IsGenericRepresentation ψ ρ.π ↔ IsGenericClass ψ (cl ρ) := by
  let e := monoEquivOfFin ι rfl
  refine ⟨fun ⟨l, a, b⟩ => ⟨_, _, good_reidx e.toEquiv g, class_reindex _ g, l, a, fun u hu y =>
    (b _ ((LocalHarmonicAnalysis.GelfandKazhdan.rI_unitriangular_iff_uniT e u).2 hu) y).trans (by rw [LocalHarmonicAnalysis.GelfandKazhdan.supA_rI]; rfl)⟩, ?_⟩
  rintro ⟨n, ρ', g', h, l, a, b⟩
  obtain rfl : n = Fintype.card ι := by simpa [h, dm_class_eq_card g] using (dm_class_eq_card g').symm
  obtain ⟨T, hT⟩ := iso_of_class_eq₂ (good_reidx e.toEquiv g) g' ((class_reindex _ g).trans h.symm)
  refine ⟨l ∘ₗ T.toLinearMap, fun z => a (LinearMap.ext fun y => (congrArg l (T.apply_symm_apply y)).symm.trans (LinearMap.congr_fun z (T.symm y))), fun u hu y => ?_⟩
  obtain ⟨u, rfl⟩ := (LocalHarmonicAnalysis.GelfandKazhdan.rI x.v e.toEquiv).surjective u
  rw [LocalHarmonicAnalysis.GelfandKazhdan.supA_rI]
  exact (congrArg l (hT u y)).trans (b u ((LocalHarmonicAnalysis.GelfandKazhdan.rI_unitriangular_iff_uniT e u).1 hu) _)
variable (G : GoodPsi x ψ)
include G
theorem ClassSubquotientOfProduct.gp : ClassSubquotientOfProduct φ L → IsGenericClass ψ φ → ∀ a ∈ L, IsGenericClass ψ a := by
  rintro ⟨n, ρ, β, π, g, rfl, ⟨d, rfl⟩, s⟩ h
  obtain ⟨l, a, b⟩ := ((generic_iff_isGenericClass g).2 h).generic_of_generic_subquotient G.1 smooth_induced_rep ((sq_iff (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 s)
  exact List.forall_mem_ofFn_iff.2 fun i => (generic_iff_isGenericClass (d i)).1 (BernsteinZelevinskyTheory.exists_whittakerFunctional_factor_of_blockInduced G.1 G.2 d b a i)
theorem Dat.gn (d : Dat β π L) (h : ∀ a ∈ L, IsGenericClass ψ a) : IsGenericRepresentation ψ (BlockInducedRepresentation π) :=
  BernsteinZelevinskyTheory.exists_whittakerFunctional_blockInduced G.1 G.2 d.1 fun i => (generic_iff_isGenericClass (d.1 i)).2 (h _ (d.2 ▸ List.mem_ofFn.2 ⟨i, rfl⟩))
theorem exists_isGenericClass_subquotient (p : ∀ a ∈ L, 0 < dm a) (h : ∀ a ∈ L, IsGenericClass ψ a) : ∃ φ, IsGenericClass ψ φ ∧ ClassSubquotientOfProduct φ L :=
  let ⟨β, π, d⟩ := exists_dat p rfl
  let ⟨ρ, a, b, c⟩ := BernsteinZelevinskyTheory.gen_sq (BernsteinZelevinskyTheory.admissible_IX_of_good d.1) (d.gn G h)
  ⟨_, ⟨_, ρ, a, rfl, b⟩, _, ρ, β, π, a, rfl, d, (sq_iff _).2 c⟩
theorem Dat.w1 (d : Dat β π L) : W1 ψ (BlockInducedRepresentation π) := by
  obtain ⟨Ms, a, b, -⟩ := flat d.pos
  obtain ⟨γ, σ, d', l⟩ := d.stage a
  obtain ⟨S, s1, s2⟩ := le_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) l
  exact W1.inj G.1 smooth_induced_rep s1 s2 fun l l' => BernsteinZelevinskyTheory.whittakerFunctional_blockInduced_unique G.1 G.2 d'.1 fun i =>
    (BernsteinZelevinskyTheory.w1_cusp G.1 G.2 (d'.1 i) (cusp_of (d'.cusp b i))).1
theorem isGenericClass_embedding_unique (h : ClassEmbedsInProduct φ L) (h' : ClassEmbedsInProduct φ' L) (a : IsGenericClass ψ φ) (a' : IsGenericClass ψ φ') : φ = φ' := by
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := h
  obtain ⟨m, ρ', β', π', g', rfl, d', e'⟩ := id h'
  obtain rfl : m = n := (d'.sum).symm.trans (d.sum)
  obtain ⟨T, t1, t2⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 e
  obtain ⟨T', t1', t2'⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 (h'.any g' d)
  exact cl_eq_of_rIso g (BernsteinZelevinskyTheory.gen_uniq G.1 smooth_induced_rep (d.w1 G) g g' ((generic_iff_isGenericClass g).2 a) ((generic_iff_isGenericClass g').2 a') t1 t1' t2 t2')
theorem comp_ne {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} (d : Dat β π L) {ρ ρ' : Rp (GLv (Fin n) x.v)} (a : IsGenericRepresentation ψ ρ.π)
    (a' : IsGenericRepresentation ψ ρ'.π) {T T'} (t1 : EqOn ρ.π (BlockInducedRepresentation π) ⊤ T) (t2 : Function.Injective T) (e : EqOn (BlockInducedRepresentation π) ρ'.π ⊤ T')
    (t3 : (⊤ : Submodule ℂ _).map T' = ⊤) : T' ∘ₗ T ≠ 0 := fun z => by
  obtain ⟨l, l0, hl⟩ := a
  obtain ⟨l', l0', hl'⟩ := a'
  obtain ⟨Λ, a1, a2⟩ := BernsteinZelevinskyTheory.exists_whittakerFunctional_extend_of_injective G.1 smooth_induced_rep t1 t2 hl
  obtain ⟨c, rfl⟩ := d.w1 G _ _ (hl'.comp e) a1 fun z => l0' (LinearMap.ext fun y => by
    obtain ⟨f, -, rfl⟩ := t3.ge (Submodule.mem_top (x := y)); exact LinearMap.congr_fun z f)
  refine l0 (LinearMap.ext fun y => ?_)
  rw [← a2, LinearMap.smul_apply, LinearMap.comp_apply, ← LinearMap.comp_apply _ T, z]; simp
theorem sub_quo (h' : IsQuotientOfProduct₂ φ' L) (h : ClassEmbedsInProduct φ L) (a : IsGenericClass ψ φ) (a' : IsGenericClass ψ φ') : φ = φ' := by
  obtain ⟨n, ρ', β, π, g', rfl, d, T', t3, t4⟩ := h'
  obtain ⟨m, ρ, β', π', g, rfl, d', -⟩ := id h
  obtain rfl : m = n := (d'.sum).symm.trans (d.sum)
  obtain ⟨T, t1, t2⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 (h.any g d)
  have e : EqOn (BlockInducedRepresentation π) ρ'.π ⊤ (T' ∘ₗ Submodule.subtype _) := fun g f _ => t4 g f.1 f.2
  exact cl_eq_of_rIso g (repIso_of_intertwiner_ne_zero g g' (fun k y _ => (congrArg _ (t1 k y trivial)).trans (e k _ trivial))
    (comp_ne G d ((generic_iff_isGenericClass g).2 a) ((generic_iff_isGenericClass g').2 a') t1 t2 e (by rw [Submodule.map_comp]; simpa using t3)))
theorem Cu.gp {c : Cl x} : Cu c → IsGenericClass ψ c := fun ⟨n, σ, h, e⟩ => ⟨n, σ, h.2.1, e, (BernsteinZelevinskyTheory.w1_cusp G.1 G.2 h.2.1 (cusp_fin h.2.2)).2⟩
end LocalHarmonicAnalysis.LinkedSegments
