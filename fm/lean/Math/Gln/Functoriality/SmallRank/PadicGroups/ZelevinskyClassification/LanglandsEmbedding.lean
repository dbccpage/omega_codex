import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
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
def sl (φ : Cl x) : ℝ := ex φ / dm φ
theorem exists_min (h : 0 < dm φ) : ∃ α B, ClassEmbedsInProduct φ (α :: B) ∧ ∀ α' B', ClassEmbedsInProduct φ (α' :: B') →
    sl α ≤ sl α' ∧ (sl α = sl α' → dm α ≤ dm α') := by
  classical
  let f : Multiset (Cl x) → ℝ ×ₗ ℕ := fun S => toLex ((S.map ex).sum / ((S.map dm).sum : ℕ), (S.map dm).sum)
  have hf : ∀ {α B}, ClassEmbedsInProduct φ (α :: B) → f (supp α) = toLex (sl α, dm α) := fun {α B} e => by
    have := ex_supp (e.dim.2 α (by simp))
    simp only [f, sl, ← this.1, ← this.2]
  obtain ⟨_, ⟨α, B, e, rfl⟩, m⟩ := Set.exists_min_image {S | ∃ α B, ClassEmbedsInProduct φ (α :: B) ∧ supp α = S} f
    ((Set.finite_Iic (supp φ)).subset (by
      rintro _ ⟨α, B, e, rfl⟩
      rw [e.sq.supp]; simp)) ⟨_, φ, [], (self_aux h).1, rfl⟩
  refine ⟨α, B, e, fun α' B' e' => ?_⟩
  have := m _ ⟨α', B', e', rfl⟩
  rw [hf e, hf e', Prod.Lex.toLex_le_toLex] at this
  rcases this with k | ⟨k, k'⟩
  exacts [⟨k.le, fun z => (k.ne z).elim⟩, ⟨k.le, fun _ => k'⟩]
theorem S_eps (c : SquareIntegrableExponents.NonMaximalIndex n) : (SquareIntegrableExponents.S (SquareIntegrableExponents.ε c) (SquareIntegrableExponents.ε c) : ℝ) = (c.1.val + 1 : ℕ) * (n - (c.1.val + 1 : ℕ)) ∧
    ((∑ a, SquareIntegrableExponents.ε c a : ℤ) : ℝ) = (c.1.val + 1 : ℕ) := by
  have e : ∑ a, SquareIntegrableExponents.ε c a = (c.1.val + 1 : ℕ) := by
    simp only [SquareIntegrableExponents.ε, Finset.sum_boole]
    rw [show Finset.univ.filter (· ≤ c.1) = Finset.Iic c.1 from by ext; simp, Fin.card_Iic]
  refine ⟨?_, by rw [e]; simp⟩
  have : SquareIntegrableExponents.S (SquareIntegrableExponents.ε c) (SquareIntegrableExponents.ε c) = (∑ a, SquareIntegrableExponents.ε c a) * ∑ b, (1 - SquareIntegrableExponents.ε c b) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp only [SquareIntegrableExponents.ε]; split_ifs <;> simp_all
  rw [this, Finset.sum_sub_distrib, e]; simp
theorem casselman_criterion_embeddings {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good)
    (h : ∀ α B, B ≠ [] → ClassEmbedsInProduct (cl ρ) (α :: B) → sl (cl ρ) < sl α) : InD ρ (sl (cl ρ)) := by
  set s := sl (cl ρ) with hs
  have nr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
  have ce : IsCentralExponent (ρ.tw ((-s : ℝ) : ℂ)) 0 := by
    have := (centralExponent_ex g).tw (-s)
    rwa [hs, sl, dm_class_eq_card g, Fintype.card_fin, mul_neg, mul_div_cancel₀ _ nr, add_neg_cancel,
      show ex (cl ρ) / n = s by rw [hs, sl, dm_class_eq_card g, Fintype.card_fin]] at this
  obtain ⟨δ, e⟩ := SquareIntegrableExponents.conv n0 (good_tw g ((-s : ℝ) : ℂ)) (fun μ _ c => by
    obtain ⟨ω, a, b⟩ := ce (μ ⟨0, n0⟩)
    refine ⟨ω, by simpa using b, ?_⟩
    rw [SquareIntegrableExponents.gl_t, show μ = fun _ => μ ⟨0, n0⟩ from funext fun a => c _ _ trivial]; exact LinearMap.ext a) fun c z q => by
      have n1 : (‖(tG x.v (SquareIntegrableExponents.ε c)).val.det‖ : ℂ) ^ ((-s : ℝ) : ℂ) ≠ 0 := fun e => norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1
      have q' := q.comp (ρ := ρ.π) (U' := unipotentRadicalGL (SquareIntegrableExponents.ε c) _) (t' := tG x.v (SquareIntegrableExponents.ε c))
        (c := ((‖(tG x.v (SquareIntegrableExponents.ε c)).val.det‖ : ℂ) ^ ((-s : ℝ) : ℂ))⁻¹) LinearMap.id
        Function.surjective_id (fun u hu => ⟨u, hu, fun y => by simp [Rp.tw, (mem_unipotentRadicalGL.1 hu).det]⟩) fun y => by
          simp only [Rp.tw, LinearMap.id_apply, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, smul_smul,
            inv_mul_cancel₀ n1, one_smul]
      obtain ⟨b, hb⟩ := c.2
      let c' : Fin n := ⟨c.1 + 1, (Nat.succ_le_of_lt hb).trans_lt b.2⟩
      have eo : om n c' = SquareIntegrableExponents.ε c := funext fun a => by simp [om, SquareIntegrableExponents.ε, c', Nat.lt_succ_iff]
      obtain ⟨α, gα, em, c1, nz⟩ := BernsteinZelevinskyTheory.ex_emb g (c := c') (Nat.le_add_left _ _) (l := _) (by
        rw [BernsteinZelevinskyTheory.Ex, eo, show tμ n x.v (SquareIntegrableExponents.ε c) = tG x.v (SquareIntegrableExponents.ε c) from Units.ext rfl]; exact q')
      have lt := h (cl (α (0 : Fin 2))) [cl (α (1 : Fin 2))] (by simp) ⟨n, ρ, _, α, g, rfl, ⟨gα, rfl⟩, em⟩
      have nz := nz _ (centralExponent_ex (gα _))
      rw [norm_mul, norm_inv, SquareIntegrableExponents.norm_norm_det_torus_cpow, inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos (residueCard_pos₃ x.v) _).ne',
        ← Real.rpow_add (residueCard_pos₃ x.v), (S_eps c).2] at nz
      rw [nz, (S_eps c).1, ← Real.rpow_natCast, ← Real.rpow_mul (residueCard_pos₃ x.v).le, Real.rpow_lt_rpow_left_iff (one_lt_residueCard₇ x.v)]
      rw [sl, dm_class_eq_card (gα _), lt_div_iff₀ (by exact_mod_cast Fintype.card_pos_iff.2 (ne_B _ _))] at lt
      erw [c1] at lt
      simp only [c', Complex.ofReal_re] at lt ⊢
      push_cast at lt ⊢; linarith
  exact ⟨δ, tr (DescendingProductExponents.iso_twist_neg_twist ρ s) (iso_tw _ (by simpa using e))⟩
theorem essentiallySquareIntegrable_of_iso (f : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} (i : AutomorphicRepresentationsGL.IsIsomorphicRep (reidx f ρ) ρ') {e} : InD ρ e → InD ρ' e :=
  fun ⟨δ, k⟩ => let ⟨δ', k'⟩ := SquareIntegrableExponents.sq_reidx f δ
    ⟨δ', tr (sy i) (tr (iso_reidx_of_iso f k) (tr (reidx_twist_iso ..) (iso_tw _ k')))⟩
def IsEssSquareIntegrableClass (φ : Cl x) (e : ℝ) : Prop := ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), cl ρ = φ ∧ InD ρ e
theorem IsEssSquareIntegrableClass.any {ρ : Rp (GLv ι x.v)} {e} : IsEssSquareIntegrableClass (cl ρ) e → InD ρ e := fun ⟨_, _, h, k⟩ => let ⟨f, i⟩ := cl_eq.1 h; essentiallySquareIntegrable_of_iso f i k
theorem sl_two {γ α δ : Cl x} (h : ClassSubquotientOfProduct γ [α, δ]) (k : sl α ≤ sl γ) : sl α ≤ sl δ := by
  have a : (0 : ℝ) < dm α := by exact_mod_cast h.dim.2 α (by simp)
  have d : (0 : ℝ) < dm δ := by exact_mod_cast h.dim.2 δ (by simp)
  rw [sl, sl, h.ex, h.dim.1] at k
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add] at k
  rw [div_le_div_iff₀ a (add_pos a d)] at k
  rw [sl, sl, div_le_div_iff₀ a d]; linarith
theorem exists_emb (h : 0 < dm φ) : ∃ L, ClassEmbedsInProduct φ L ∧ (∀ a ∈ L, IsEssSquareIntegrableClass a (sl a)) ∧ L.Pairwise fun a b => sl a ≤ sl b := by
  induction' e : dm φ using Nat.strong_induction_on with N ih generalizing φ
  subst e
  obtain ⟨α, B, e, m⟩ := exists_min h
  have p := e.dim.2 α (by simp)
  have pos : ∀ {φ α : Cl x} {B}, B ≠ [] → ClassSubquotientOfProduct φ (α :: B) → dm α < dm φ := fun {φ α B} b e => by
    obtain ⟨c, B, rfl⟩ := List.exists_cons_of_ne_nil b
    have := e.dim.2 c (by simp)
    rw [e.dim.1]; simp only [List.map_cons, List.sum_cons]; omega
  have D : IsEssSquareIntegrableClass α (sl α) := by
    obtain ⟨ρ, g, k⟩ := rep p
    suffices k' : InD ρ (sl (cl ρ)) from ⟨_, ρ, k, by rwa [k] at k'⟩
    refine casselman_criterion_embeddings p g fun α1 B1 b e1 => ?_
    rw [k] at e1 ⊢
    have := m α1 (B1 ++ B) (ClassEmbedsInProduct.ins (A := []) e e1)
    exact this.1.lt_of_ne fun z => (this.2 z).not_gt (pos b e1.sq)
  by_cases b : B = []
  · subst b; exact ⟨[α], e, by simpa, by simp⟩
  obtain ⟨ψ, s, e2⟩ := ClassEmbedsInProduct.grp (A := [α]) (M := B) (B := []) (by simpa using e) b
  have lt : dm ψ < dm φ := by rw [e2.dim.1]; simpa using p
  obtain ⟨L, a1, a2, a3⟩ := ih _ lt (e2.dim.2 ψ (by simp)) rfl
  have e3 := ClassEmbedsInProduct.ins e2 a1
  refine ⟨α :: L, by simpa using e3, List.forall_mem_cons.2 ⟨D, a2⟩, ?_⟩
  cases L with
  | nil => simp
  | cons δ L =>
    obtain ⟨γ, s', e4⟩ := ClassEmbedsInProduct.grp (φ := φ) (A := []) (M := [α, δ]) (B := L) (by simpa using e3) (by simp)
    have := sl_two s' (m γ L e4).1
    exact List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨this, fun b hb => this.trans ((List.pairwise_cons.1 a3).1 b hb)⟩, a3⟩
theorem exists_embedding_essentiallySquareIntegrable_product {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) : ∃ (β : Blocks n) (d : ∀ i, Rp (GLv (β.B i) x.v))
    (e : Fin β.r → ℝ), Monotone e ∧ (∀ i, (d i).Good ∧ InD (d i) (e i)) ∧ Emb (ParabolicInducedSpace β d 0) ρ := by
  obtain ⟨L, a, b, c⟩ := exists_emb (φ := cl ρ) (by rw [dm_class_eq_card g]; simpa)
  obtain ⟨β, d, D⟩ := exists_dat a.dim.2 (a.dim.1.symm.trans ((dm_class_eq_card g).trans (Fintype.card_fin n)))
  refine ⟨β, d, fun i => sl (cl (d i)), monotone_iff_forall_lt.2 fun i j l => ?_,
    fun i => ⟨D.1 i, (b _ (D.mem i)).any⟩, a.any g D⟩
  rw [← D.2] at c; exact List.pairwise_ofFn.1 c l
theorem essentiallySquareIntegrable_dual {ρ ρ' : Rp (GLv ι x.v)} (g : ρ.Good) (g' : ρ'.Good) (d : IsDual ρ ρ') {e} (h : InD ρ e) : InD ρ' (-e) := by
  let f := (Fintype.equivFin ι).symm
  obtain ⟨δ, k⟩ := essentiallySquareIntegrable_of_iso f RIso.refl h
  obtain ⟨δ', k'⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.sq_dual δ
  refine essentiallySquareIntegrable_of_iso f.symm (reidx_reidx_iso _ _ _) ⟨δ', AutomorphicRepresentationsGL.ZelevinskyClassification.dual_uniq (good_reidx f g) (good_reidx f g') (good_tw (AutomorphicComparison.sq_good δ') _)
    (AutomorphicRepresentationsGL.ZelevinskyClassification.isDual_reidx f d) (BernsteinZelevinskyTheory.dual_symm (dual_iso (BernsteinZelevinskyTheory.dual_symm ?_) k))⟩
  simpa using AutomorphicRepresentationsGL.ZelevinskyClassification.dual_tw ((-e : ℝ) : ℂ) k'
end LocalHarmonicAnalysis.LinkedSegments
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc AutomorphicRepresentationsGL.Red
theorem langlandsQuotient_surjective (x : WeilDeligneTheory.Pt) (n : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)) (n0 : 0 < n) (g : ρ.Good) :
    ∃ β d, IsStandardOrder β d ∧ AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β d 0) ρ := by
  obtain ⟨ρ', g', d⟩ := exists_dual g
  obtain ⟨β, δ, e, m, h, E⟩ := LinkedSegments.exists_embedding_essentiallySquareIntegrable_product n0 g'
  choose δ' g1 d1 using fun i => exists_dual (h i).1
  obtain ⟨τ, g2, d2, q⟩ := BernsteinZelevinskyTheory.emb_dual (fun i => (h i).1) g1 d1 g' E
  exact ⟨β, δ', ⟨fun i => -e i, m.neg, fun i => LinkedSegments.essentiallySquareIntegrable_dual (h i).1 (g1 i) (d1 i) (h i).2⟩,
    quo_iso q (ZelevinskyClassification.dual_uniq g' g2 g d2 (BernsteinZelevinskyTheory.dual_symm d))⟩
end LocalHarmonicAnalysis
