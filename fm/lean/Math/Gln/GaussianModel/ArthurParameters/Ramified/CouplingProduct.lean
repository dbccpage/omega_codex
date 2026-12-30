import Gln.GaussianModel.ArthurParameters.Ramified.IwahoriFixedVectors
import Gln.GaussianModel.ArthurParameters.Ramified.Defs
import Gln.GaussianModel.ArthurParameters.Spectrum.Product
import Gln.GaussianModel.ArthurParameters.Spectrum.Eigenvector
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Spectrum

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Chevalley NumberField MeasureTheory Change Filter Topology
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing
variable {ι ι₁ ι₂ n n₁ n₂ E V V₁ V₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Field E] [NumberField E] {C : Cartan ι} {C₁ : Cartan ι₁} {C₂ : Cartan ι₂} {G : Chevalley C n}
  {G₁ : Chevalley C₁ n₁} {G₂ : Chevalley C₂ n₂} (v : Place E) {d d' : ℕ} {a b : ℝ}

section
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (B : C.Node → Module.End ℂ V)

def short (d : ℕ) : Submodule ℂ V := .span ℂ {x | ∃ (u : List C.Node) (f : V), u.length ≤ d ∧ (∀ i, B (.inl i) f = 0) ∧ (u.map B).prod f = x}

def Couples (w : C.AffWeyl) (d : ℕ) (b : ℝ) : Prop := ∃ f ∈ short B d, f ≠ 0 ∧ kl B w (kl B w⁻¹ f) = (b : ℂ) • f

variable {B}

theorem of_short (T : V →ₗ[ℂ] V₁) (S : Submodule ℂ V₁) {x} (m : x ∈ short B d)
    (h : ∀ (u : List C.Node) f, u.length ≤ d → (∀ i, B (.inl i) f = 0) → T ((u.map B).prod f) ∈ S) : T x ∈ S :=
  (show short B d ≤ S.comap T from Submodule.span_le.2 fun _ ⟨u, f, p, q, e⟩ => e ▸ h u f p q) m

theorem short_mono (le : d ≤ d') : short B d ≤ short B d' := Submodule.span_mono fun _ ⟨u, f, l, h⟩ => ⟨u, f, l.trans le, h⟩

theorem mem_short {f} (h : ∀ i, B (.inl i) f = 0) : f ∈ short B d := Submodule.subset_span ⟨[], f, d.zero_le, h, rfl⟩

theorem step_mem (s) {f} (m : f ∈ short B d) : B s f ∈ short B (d + 1) := of_short (B s) _ m fun u f l z => Submodule.subset_span ⟨s :: u, f, by simpa, z, rfl⟩

abbrev subst (v : ℂ) (B : C.Node → Module.End ℂ V) := FreeAlgebra.lift ℂ fun s : Option C.Node => s.elim ((v + v⁻¹) • 1) B

theorem exists_steps (X : FreeAlgebra ℂ (Option C.Node)) :
    ∃ L, ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {B : C.Node → Module.End ℂ V} (v) {d f}, f ∈ short B d → subst v B X f ∈ short B (d + L) := by
  induction X with
  | grade0 c => exact ⟨0, fun _ _ _ m => by simpa using Submodule.smul_mem _ c m⟩
  | grade1 s =>
    obtain _ | s := s
    exacts [⟨0, fun v _ _ m => by simpa using Submodule.smul_mem _ (v + v⁻¹) m⟩, ⟨1, fun _ _ _ m => by simpa using step_mem s m⟩]
  | mul _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨b + a, fun v _ _ m => by simpa [add_assoc] using p v (q v m)⟩
  | add _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨b + a, fun v _ _ m => by
      rw [map_add]; exact add_mem (short_mono (by omega) (p v m)) (short_mono (by omega) (q v m))⟩

theorem Couples.times (S : Parts C C₁ C₂) {f : _ →+* ℂ} {Φ} (h : IsHecke f B Φ) {B₁ B₂ y z} (T : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V) (ne : ∀ x y, x ≠ 0 → y ≠ 0 → T x y ≠ 0)
    (p : Couples B₁ y d a) (q : Couples B₂ z d' b) (left : ∀ y s x, T (B₁ s x) y = B (S.node s) (T x y)) (right : ∀ x s y, T x (B₂ s y) = B (S.symm.node s) (T x y)) :
    Couples B (S.aff y * S.symm.aff z) (d + d') (a * b) := by
  obtain ⟨⟨x, m, n, p⟩, x', m', n', q⟩ := And.intro p q
  refine ⟨T x x', of_short (T x) _ m' fun u' f' l' z' => of_short (T.flip _) _ m fun u f l z => Submodule.subset_span ?_, ne _ _ n n', ?_⟩
  · refine ⟨u.map S.node ++ u'.map S.symm.node, T f f', by simp; omega, fun j => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := S.cover j
      exacts [(left f' (.inl i) f).symm.trans (by simp [z]), (right f (.inl i) f').symm.trans (by simp [z'])]
    rw [map_word (B' := B ∘ S.node) (T.flip _) (left _), T.flip_apply, map_word (B' := B ∘ S.symm.node) (T f) (right f)]; simp
  have l (y x x') : kl (B ∘ S.node) y (T x x') = T (kl B₁ y x) x' := (map_comb (B' := B ∘ S.node) (T.flip x') (left x') _ x).symm
  have r (y x x') : kl (B ∘ S.symm.node) y (T x x') = T x (kl B₂ y x') := (map_comb (B' := B ∘ S.symm.node) (T x) (right x) _ x').symm
  rw [mul_inv_rev, ← map_inv, ← map_inv, S.commute, S.kl_mul h, S.kl_mul h]
  simp only [Module.End.mul_apply, l, r, p, q, map_smul, LinearMap.smul_apply]; module

end

theorem Ultra.exists_tensor [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℂ V₂] (T : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V) (h : ∀ x y, ‖T x y‖ = ‖x‖ * ‖y‖) : ∃ U : Ultra V₁ →ₗ[ℂ] Ultra V₂ →ₗ[ℂ] Ultra V, (∀ x y, ‖U x y‖ = ‖x‖ * ‖y‖) ∧
      ∀ (A : V₁ →L[ℂ] V₁) (B : V₂ →L[ℂ] V₂) (X : V →L[ℂ] V), (∀ x y, T (A x) (B y) = X (T x y)) → ∀ x y, U (map A x) (map B y) = map X (U x y) := by
  let N : Spectrum.boundedNets ℕ V₁ →ₗ[ℂ] Spectrum.boundedNets ℕ V₂ →ₗ[ℂ] Spectrum.boundedNets ℕ V := by
    refine .mk₂ ℂ (fun x y => ⟨fun k => T (x.1 k) (y.1 k), x.2.elim fun a p => y.2.elim fun b q => ⟨a * b, fun k =>
      h .. ▸ mul_le_mul (p k) (q k) (norm_nonneg _) ((norm_nonneg _).trans (p 0))⟩⟩) ?_ ?_ ?_ ?_ <;> intros <;> ext <;> simp
  have norm (x y) : ‖mk (N x y)‖ = ‖mk x‖ * ‖mk y‖ := tendsto_nhds_unique ((tendsto_norm (N x y)).congr fun _ => h ..) ((tendsto_norm x).mul (tendsto_norm y))
  obtain ⟨s, p⟩ := (mk (H := V₁)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 mk_surjective)
  obtain ⟨t, q⟩ := (mk (H := V₂)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 mk_surjective)
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.id_apply] at p q
  have e (x y) : (N.compl₁₂ s t).compr₂ mk (mk x) (mk y) = mk (N x y) :=
    .trans (b := mk (N x (t (mk y)))) (by simpa [p, sub_eq_zero] using norm (s (mk x) - x) (t (mk y))) (by simpa [q, sub_eq_zero] using norm x (t (mk y) - y))
  refine ⟨(N.compl₁₂ s t).compr₂ mk, ?_, fun A B X k => ?_⟩ <;> refine mk_surjective.forall.2 fun x => mk_surjective.forall.2 fun y => ?_
  · rw [e, norm]
  simp only [map_mk, e]; exact congrArg mk (Subtype.ext (funext fun _ => k ..))

theorem sum_ultra {Γ J : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : Γ →* V ≃ₗᵢ[ℂ] V) (s : Finset J) (a : J → ℂ) (γ : J → Γ) (c : ℂ)
    (x : Spectrum.boundedNets ℕ V) : Tendsto (fun k => ‖∑ j ∈ s, a j • π (γ j) (x.1 k) - c • x.1 k‖) (hyperfilter ℕ) (𝓝 ‖∑ j ∈ s, a j • ultra π (γ j) (Ultra.mk x) - c • Ultra.mk x‖) := by
  simpa [ultra_apply, Ultra.map_mk] using Ultra.tendsto_norm (∑ j ∈ s, a j • Ultra.onNets (op π (γ j)) x - c • x)

theorem norm_ultra {Γ J : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : Γ →* V ≃ₗᵢ[ℂ] V) (s : Finset J) (a : J → ℂ) (γ : J → Γ) {c}
    (h : ∀ x, ‖∑ j ∈ s, a j • π (γ j) x‖ ≤ c * ‖x‖) : ∀ x, ‖∑ j ∈ s, a j • ultra π (γ j) x‖ ≤ c * ‖x‖ := Ultra.mk_surjective.forall.2 fun x =>
  le_of_tendsto_of_tendsto' (by simpa using sum_ultra π s a γ 0 x) ((Ultra.tendsto_norm x).const_mul c) fun _ => h _

theorem exists_mul {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {m : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {j} (mp : MeasurePreserving j m (μ.prod ν)) : ∃ T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 m, (∀ x y, ‖T x y‖ = ‖x‖ * ‖y‖) ∧
      ∀ (x : Lp ℂ 2 μ) (y : Lp ℂ 2 ν) {φ ψ}, x =ᵐ[μ] φ → y =ᵐ[ν] ψ → T x y =ᵐ[m] fun ω => φ (j ω).1 * ψ (j ω).2 := by
  have (x : Lp ℂ 2 μ) (y : Lp ℂ 2 ν) : ∃ z : Lp ℂ 2 m, ‖z‖ = ‖x‖ * ‖y‖ ∧ ∀ {φ ψ}, x =ᵐ[μ] φ → y =ᵐ[ν] ψ → z =ᵐ[m] fun ω => φ (j ω).1 * ψ (j ω).2 := by
    have p := (Lp.stronglyMeasurable x).measurable; have q := (Lp.stronglyMeasurable y).measurable
    have k : Measurable fun z : _ × _ => x z.1 * y z.2 := (p.comp measurable_fst).mul (q.comp measurable_snd)
    have e := (eLpNorm_comp_measurePreserving k.aestronglyMeasurable mp).trans (Spectrum.eLpNorm_tensor _ _ p q)
    have mem : MemLp ((fun z : _ × _ => x z.1 * y z.2) ∘ j) 2 m := by
      simp [MemLp, (k.comp mp.measurable).aestronglyMeasurable, e, ENNReal.mul_lt_top (Lp.eLpNorm_lt_top x) (Lp.eLpNorm_lt_top y)]
    exact ⟨mem.toLp, by rw [Lp.norm_toLp, e, ENNReal.toReal_mul]; rfl, fun a b => mem.coeFn_toLp.trans
      (((measurePreserving_fst.comp mp).quasiMeasurePreserving.ae_eq_comp a).mul ((measurePreserving_snd.comp mp).quasiMeasurePreserving.ae_eq_comp b))⟩
  choose T norm val using this
  refine ⟨.mk₂ ℂ T (fun x x' y => Lp.ext ?_) (fun c x y => Lp.ext ?_) (fun x y y' => Lp.ext ?_) fun c x y => Lp.ext ?_, norm, val⟩
  · exact (val _ _ (Lp.coeFn_add ..) .rfl).trans (.trans (.of_forall fun _ => add_mul ..) ((Lp.coeFn_add ..).trans ((val _ _ .rfl .rfl).add (val _ _ .rfl .rfl))).symm)
  · exact (val _ _ (Lp.coeFn_smul ..) .rfl).trans (.trans (.of_forall fun _ => by simp [mul_assoc]) ((Lp.coeFn_smul ..).trans ((val _ _ .rfl .rfl).const_smul c)).symm)
  · exact (val _ _ .rfl (Lp.coeFn_add ..)).trans (.trans (.of_forall fun _ => mul_add ..) ((Lp.coeFn_add ..).trans ((val _ _ .rfl .rfl).add (val _ _ .rfl .rfl))).symm)
  · exact (val _ _ .rfl (Lp.coeFn_smul ..)).trans (.trans (.of_forall fun _ => by simp [mul_left_comm]) ((Lp.coeFn_smul ..).trans ((val _ _ .rfl .rfl).const_smul c)).symm)

theorem exists_tensor {A B D X Y Z : Type} [Group A] [Group B] [Group D] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MulAction A X] [MulAction B Y]
    [MulAction D Z] [MeasurableConstSMul A X] [MeasurableConstSMul B Y] [MeasurableConstSMul D Z] (μ : Measure X) (ν : Measure Y) (m : Measure Z) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [SMulInvariantMeasure A X μ] [SMulInvariantMeasure B Y ν] [SMulInvariantMeasure D Z m] {e : A × B ≃* D} {j : X × Y ≃ Z}
    (emb : MeasurableEmbedding j) (equi : ∀ a b ω, e (a, b) • j ω = j (a • ω.1, b • ω.2)) (unique : ∀ k, IsProbabilityMeasure k → SMulInvariantMeasure D Z k → k = m) :
    ∃ T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 m, (∀ x y, ‖T x y‖ = ‖x‖ * ‖y‖) ∧ ∀ a b x y, T (regular A μ a x) (regular B ν b y) = regular D m (e (a, b)) (T x y) := by
  obtain ⟨T, norm, val⟩ := exists_mul (j := j.symm) (m := m) (μ := μ) (ν := ν) <|
    .symm ⟨j, emb.measurable, emb.measurable_comp_iff.1 (by simpa using measurable_id)⟩ ⟨emb.measurable, unique (.map j _) ⟨by simp [emb.map_apply]⟩
      ⟨e.surjective.forall.2 fun ⟨a, b⟩ s ms => by
        rw [emb.map_apply, emb.map_apply, ← ((measurePreserving_smul a μ).prod (measurePreserving_smul b ν)).measure_preimage (emb.measurable ms).nullMeasurableSet]
        simp only [Set.preimage_preimage, equi]; rfl⟩⟩
  refine ⟨T, norm, fun a b x y => Lp.ext <| (val _ _ (coe_regular ..) (coe_regular ..)).trans (.trans (.of_forall (j.surjective.forall.2 fun ω => ?_))
    ((coe_regular ..).trans ((measurePreserving_smul (e (a, b))⁻¹ m).quasiMeasurePreserving.ae_eq_comp (val x y .rfl .rfl))).symm)⟩
  simp [← map_inv, equi]

variable (G) in
structure Host where
  {ι' : Type}
  [fintype : Fintype ι']
  [dec : DecidableEq ι']
  {C' : Cartan ι'}
  G' : Chevalley C' n
  le (K : Type) [Field K] : G.points K ≤ G'.points K

attribute [instance] Host.fintype Host.dec

theorem residues_disc : Satake.residues (disc v) = v.asIdeal.absNorm := Spectrum.Induce.card_residues v

instance finite_residues : Finite (_ ⧸ Ideal.span {(disc v).t}) := Nat.finite_of_card_ne_zero ((residues_disc v).trans_ne (Spectrum.absNorm_ne_zero v))

variable (G) in
theorem weak_ultra {Γ : Type} [Group Γ] [MulAction Γ (G.Space E)] (τ : Γ →* G.points (v.adicCompletion E)) (act : ∀ (γ : Γ) (ω : G.Space E), γ • ω = G.place v (τ γ) • ω) :
    WeaklyContained (G.colours E) ((KatoIdentity.rep (ultra (forms G v))).comp τ) := fun a c h =>
  norm_ultra (forms G v) a.support a τ (Spectrum.norm_sum_le _ a.support a (fun γ => G.place v (τ γ)) c fun φ => by
    simpa only [Finsupp.sum, act, map_inv] using! h φ ⟨φ.finite_range, φ.measurableSet_preimage⟩)

theorem wt_inl (a) : (G₁.times G₂).wt (.inl a) = (parts C₁ C₂).vec (G₁.wt a) :=
  funext (Sum.rec (congrFun ((parts C₁ C₂).vec_left _).symm) (congrFun ((parts C₁ C₂).vec_right _).symm))

theorem wt_inr (a) : (G₁.times G₂).wt (.inr a) = (parts C₁ C₂).symm.vec (G₂.wt a) :=
  funext (Sum.rec (congrFun ((parts C₁ C₂).symm_vec _).symm) (congrFun ((parts C₁ C₂).symm.vec_left _).symm))

theorem of_pairs_mem {x} (m : (Spectrum.pairs G₁ G₂ _ x).1 ∈ (G₁.times G₂).I (disc v)) : x.1.1 ∈ G₁.I (disc v) ∧ x.2.1 ∈ G₂.I (disc v) :=
  ⟨⟨Satake.mem_scheme _, fun a b => by simpa [Disc.gauge, wt_inl, ← map_sub, Parts.reg_nonneg, Spectrum.coe_pairs, Matrix.one_apply, -sub_dotProduct] using m.2 (.inl a) (.inl b)⟩,
    Satake.mem_scheme _, fun a b => by
      simpa [Disc.gauge, wt_inr, ← map_sub, Parts.reg_nonneg, Spectrum.coe_pairs, Matrix.one_apply, -sub_dotProduct, -Parts.symm_left] using m.2 (.inr a) (.inr b)⟩

namespace Host
variable (A : Host G) (A₁ : Host G₁) (A₂ : Host G₂)

def rep := (ultra (forms A.G' v)).comp (Subgroup.inclusion (A.le (v.adicCompletion E)))

@[reducible] def times : Host (G₁.times G₂) :=
  ⟨A₁.G'.times A₂.G', fun K _ => by rw [times_points, times_points]; exact Subgroup.map_mono (Subgroup.prod_mono (A₁.le K) (A₂.le K))⟩

set_option maxHeartbeats 800000 in
theorem couples_times {y z} (p : Couples (cop (disc v) (A₁.rep v)) y d a) (q : Couples (cop (disc v) (A₂.rep v)) z d' b) :
    Couples (cop (disc v) ((A₁.times A₂).rep v)) ((parts C₁ C₂).aff y * (parts C₁ C₂).symm.aff z) (d + d') (a * b) := by
  obtain ⟨j, emb, equi⟩ := Spectrum.exists_spaces E A₁.G' A₂.G'
  obtain ⟨T, norm, e⟩ := exists_tensor (A₁.G'.measure E) (A₂.G'.measure E) _ emb equi fun k _ _ => eq_measure _ k
  obtain ⟨U, norm, k⟩ := Ultra.exists_tensor T norm
  replace k (a b) : ∀ x y, U (A₁.rep v a x) (A₂.rep v b y) = (A₁.times A₂).rep v (Spectrum.pairs G₁ G₂ _ (a, b)) (U x y) :=
    k _ _ _ fun x y => (e _ _ x y).trans (by rw [← Spectrum.place_pairs]; rfl)
  have l := (parts C₁ C₂).respects (G₁ := G₁) (disc v) (pair.comp (.inl _ (GL n₂ _))) (φ := (Spectrum.pairs G₁ G₂ _).toMonoidHom.comp (.inl ..)) (fun _ => rfl) fun i c => by
    simp [Units.ext_iff, coe_x, E_simple, E_neg_simple, parts, Chevalley.times, exp_blocks, divided_e, divided_f, Divided.zero, zero_exp]
  have r := (parts C₁ C₂).symm.respects (G₁ := G₂) (disc v) (pair.comp (.inr (GL n₁ _) _)) (φ := (Spectrum.pairs G₁ G₂ _).toMonoidHom.comp (.inr ..)) (fun _ => rfl) fun i c => by
    simp [Units.ext_iff, coe_x, E_simple, E_neg_simple, parts, Chevalley.times, exp_blocks, divided_e, divided_f, Divided.zero, zero_exp]
  have fix (x : Fix (disc v) (A₁.rep v)) (y : Fix (disc v) (A₂.rep v)) : U x y ∈ Fix (disc v) ((A₁.times A₂).rep v) :=
    (Spectrum.pairs G₁ G₂ _).surjective.forall.2 fun ⟨a, b⟩ m => by rw [← k, x.2 a (of_pairs_mem v m).1, y.2 b (of_pairs_mem v m).2]
  exact p.times _ (exists_hecke _ _).choose_spec.1 (.mk₂ ℂ (fun x y => ⟨_, fix x y⟩) (by simp) (by simp) (by simp) (by simp))
    (fun x y p q e => by simpa [p, q] using (norm x y).symm.trans (congrArg (‖·.1‖) e)) q
    (fun y s x => Subtype.ext (l.cop (U.flip y) (fun g x => by simpa using k g 1 x y) rfl s)) fun x s y => Subtype.ext (r.cop (U x) (fun g y => by simpa using k 1 g x y) rfl s)

end Host
end ArthurParameters.Ramified
