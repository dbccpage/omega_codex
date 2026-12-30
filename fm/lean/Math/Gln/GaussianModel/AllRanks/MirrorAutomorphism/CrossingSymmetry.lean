import Gln.GaussianModel.AllRanks.MirrorAutomorphism.DualCoordinates
import Gln.GaussianModel.AllRanks.Descent.Rigidity

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Grand.Descent Filter Topology Far 𝔸 Matrix MeasureTheory HaarGroup
open Sht (flow act)
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n M : ℕ} [HasField n] [NeZero n] {κ : ℝ} {e : TwistFormula L n} {u : Label (Const L) ℝ} {S R : Set Site}
  {ι : Type} [Finite ι]

def moveTwist (a : GL (Fin n) 𝔸) (E : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋) :=
  .ofContinuous _ (fun x => E (a⁻¹.1 *ᵥ x.1, x.2)) (by simp) (by fun_prop)
    (E.hasCompactSupport_points.comp_homeomorph ((𝔸.mulEquiv a⁻¹).toHomeomorph.prodCongr (.refl _)))

theorem moveTwist_apply (a : GL (Fin n) 𝔸) (E x) : moveTwist a E x = E (a⁻¹.1 *ᵥ x.1, x.2) := rfl

theorem mass_moveTwist (a : GL (Fin n) 𝔸) (E) : (moveTwist a E).mass = absDet a * E.mass := by
  have (E : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) : E.mass = ∫ u, ∫ ϑ, E (u, ϑ) :=
    (mass_shift E).trans (integral_prod _ (Continuous.integrable_of_hasCompactSupport (by fun_prop) E.hasCompactSupport_points))
  rw [this, this]
  exact (integral_mulVec a⁻¹ fun u => ∫ ϑ, E (u, ϑ)).trans (by simp)

abbrev moved (a : GL (Fin n) 𝔸) (e : TwistFormula L n) : TwistFormula L n := e.relabel (Pos.det a * ·) fun _ => moveTwist a

theorem Bounds.moved (h : Bounds e κ M) (a) : Bounds (moved a e) κ M :=
  ⟨h.pos, fun s _ => h.le s _, fun f s => by simpa [mass_moveTwist, absDet_pos, mul_left_comm (M : ℝ)] using h.mass f s⟩

variable [IsRich L] [HasCopies L] [Motives.HasReadings L]

variable (W u S) in
def value (e : TwistFormula L n) (ξ : Fin n → 𝔸) : (Sht W n).Sub Unit := e.formulaMixtureVote u S (Sht.const W n) ((Sht.model W n).kernelsAtFrequency ((twist n).1 *ᵥ ξ))

section
variable (b : IsUniformDisjointLabel u S R) (r : On S e.rel)
include b r

theorem emb_value {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {j : SitedFieldEmbedding (Const L) Ω} {T : FarModel Ω n} (h : IsGeneric W j T) (ξ) :
    h.emb (value W u S e ξ) = e.formulaMixtureVote u S j (T.kernelsAtFrequency ((twist n).1 *ᵥ ξ)) := by
  rw [value, Formula.map_formulaMixtureVote b r, show h.emb.comp (Sht.const W n) = j by ext : 1; simp]
  exact Formula.vote_mixture_eq_of_alike b r fun w => (h.alike_model w).symm.comp _

theorem flow_value (t ξ) : flow W n t (value W u S e ξ) = value W u S (scaled (.exp t) e) ξ := by
  rw [← (Sht.isGeneric W n).emb.eq_iff, IsGeneric.emb_flow, emb_value b r, emb_value (e := scaled _ e) b r, Formula.vote_mixture_relabel]
  exact congrArg _ (funext₂ fun w E => congrArg (Sht.model W n _) (Prod.ext (by ext; simp [Real.exp_nonneg]) rfl))

theorem act_value {a} (lin : a ∈ linearGL n) (ξ) : act W a (value W u S e ((inverseTransposeOverField a)⁻¹.1 *ᵥ ξ)) = value W u S (moved a e) ξ := by
  rw [← (Sht.isGeneric W n).emb.eq_iff, IsGeneric.emb_act _ lin, emb_value b r, emb_value (e := moved _ e) b r, Formula.vote_mixture_relabel]
  refine congrArg _ (funext₂ fun w E => congrArg (Sht.model W n _) (Prod.ext (DFunLike.ext _ _ fun x => congrArg (fun y => E (_, phase y)) ?_) rfl))
  rw [← map_inv, inverseTransposeOverField_eq, mulVec_mulVec, ← Units.val_mul, mul_assoc, twist_cancel, Units.val_mul, ← mulVec_mulVec,
    dotProduct_mulVec, show (dualGL a⁻¹).1 = a.1ᵀ from rfl, mulVec_transpose, vecMul_vecMul, a.mul_inv, vecMul_one]

end

section
variable {k Ω : Lin} [Tensor k] [Complete k] [IsRich k] {j : SitedFieldEmbedding (Const L) k} {F F' : FarModel k n} (m : IsGeneric W j F) {g : IsGeneric W j F'}
  [World Ω] [IsRich Ω] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P} [C.IsLine]
  {x : g.line.Ext C} {v : C.Var} (lang : HasLang F F') (h : IsOver x v) (w : v.IsFunctionFieldOf)

theorem reads_iff {j : SitedFieldEmbedding (Sht W n) Ω} {A : Ω.Sub Unit} {Y : FarGroup n → _} :
    Reads v j (x.pt 0) A Y ↔ v.field A ∧ Tendsto (fun ξ => dist (v.val (x.pt ξ) A) (j (Y (shift ξ)))) (cocompact _) (𝓝 0) := by
  have p (g : FarGroup n) : g • x.pt 0 = x.pt (shift.symm g) := (map_smul x.pt g 0).symm.trans (congrArg x.pt (add_zero _))
  refine Iff.trans ⟨fun r => And.intro r.field r.tendsto, fun r => ⟨r.1, r.2⟩⟩ ?_
  simp only [p, farAt_eq_cocompact C]; rfl

theorem not_const {j : SitedFieldEmbedding (Sht W n) Ω} {A : ℤ → Ω.Sub Unit} {Y : FarGroup n → _} {φ} (a : IsCoordinate v j φ (x.pt 0) A Y)
    (no : ∀ X, ¬Tendsto Y (cocompact _) (𝓝 X)) : ¬v.const (A 0) := fun c => by
  have t : Tendsto (fun g => j (Y g)) (cocompact _) (𝓝 (A 0)) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [(v.fixes _).eq c, farAt_eq_cocompact C, φ.pow_zero, dist_comm] using (a.reads 0).tendsto)
  obtain ⟨X, q⟩ := j.range_apply.1 ((j.range.closed _).mem_of_tendsto t (.of_forall fun _ => j.range_self _))
  exact no X (j.isometry.tendsto_nhds_iff.2 (q ▸ t))

variable (u S x v) in
abbrev IsTwistFormulaFamilyVote (e : TwistFormula L n) (A : ℤ → Ω.Sub Unit) : Prop :=
  IsCoordinate v (x.emb.comp m.emb) (Sht.frobenius W n one_pos) (x.pt 0) A fun g => value W u S e (shift.symm g)

include lang h w

theorem exists_isTwistFormulaFamilyVote (b : IsUniformDisjointLabel u S R) (r : On S e.rel) (B : Bounds e κ M) :
    ∃ A, IsTwistFormulaFamilyVote u S m x v e A ∧ v.ht (A 0) ≤ Fintype.card e.Slots * (M * (3 * κ)) := by
  choose A a l using fun k : ℤ => exists_limit (e := scaled (.exp k) e) lang h w b r (B.scaled _)
  refine ⟨A, ⟨fun k => reads_iff.2 ⟨(a k).1.1, (l k).congr fun ξ => ?_⟩, fun k => (a k).1,
    ⟨Fintype.card e.Slots * (M * (3 * κ)), fun k => (a k).2.trans_eq ?_⟩, equicontinuous lang h w b r B (by simp) (fun k => (a k).1) fun k => l k⟩,
    by simpa using (a 0).2⟩
  · simp [error, flow_value b r, emb_value (e := scaled _ e) b r]
  · simp [← Real.rpow_intCast]; ring

end

variable (W n) in
theorem exists_value : ∃ (e : TwistFormula L n) (u S R : _), IsUniformDisjointLabel u S R ∧ On S e.rel ∧ ∀ X, ¬Tendsto (value W u S e) (cocompact _) (𝓝 X) :=
  let ⟨e, u, S, R, b, r, no⟩ := (Sht.isGeneric W n).vote_exists_coordInvariant_not_tendsto
  ⟨e, u, S, R, b, r, fun X t => no X ((t.comp (tendsto_twist n)).congr fun ξ => by simp [value])⟩

variable (m : Mirror W n)

theorem range_le : m.symm.isGeneric.emb.range ≤ m.isGeneric.emb.range := by
  obtain ⟨Ω, _, _, P, _, _, _, _, Φ, _, -, f, -⟩ := Curve.IsLine.exists_functionField m.symm.isGeneric.line m.symm.isGeneric.isFull_line 0
  have h : IsOver Φ.ext Φ.var := ⟨Φ.const_eq, fun _ m => Φ.frames_eq ▸ Set.mem_image_of_mem _ m, Φ.rational⟩
  obtain ⟨e, u, S, R, b, r, no⟩ := exists_value W n
  obtain ⟨κ, M, B⟩ := exists_bounds e
  obtain ⟨A, a, -⟩ := exists_isTwistFormulaFamilyVote m.isGeneric m.hasLang h Φ.world b r B
  obtain ⟨_, c, -⟩ := a.exists_areCoordinates f (h.rational 0) (fun _ => h.const _) (not_const a no)
  exact m.symm.isGeneric.range_emb_le (SitedFieldEmbedding.rich_range _) (m.const.range_le.2 fun _ _ X => m.isGeneric.emb_const X ▸ SitedFieldEmbedding.range_self ..)
    fun _ => c.exists_frame_over m.symm.isGeneric.isFull_line f

theorem emb_apply (X : (Sht W n).Sub ι) : m.isGeneric.emb (m X) = m.symm.isGeneric.emb X := by
  unfold emb
  exact Classical.epsilon_spec (p := fun σ : SitedFieldEmbedding (Sht W n) (Sht W n) => ∀ {ι : Type} [Finite ι] (X : (Sht W n).Sub ι),
    m.isGeneric.emb (σ X) = m.symm.isGeneric.emb X) ⟨m.isGeneric.emb.invOn.after m.symm.isGeneric.emb fun _ _ _ => m.range_le (SitedFieldEmbedding.range_self ..),
      fun X => SitedFieldEmbedding.apply_invOn _ (m.range_le (SitedFieldEmbedding.range_self ..))⟩ X

@[simp] theorem map_const (C : (Const L).Sub ι) : m (Sht.const _ n C) = Sht.const _ n C := (m.isGeneric.emb.eq_iff).1 (by rw [emb_apply]; simp)

theorem exists_twist : ∃ c, ∀ ξ, ∀ a ∈ linearGL n, ∃ d ≤ c, ∀ {ι : Type} [Finite ι] (X : (Sht W n).Sub ι),
    flow W n ξ (act W a (m X)) = m (flow W n (ξ + (absDet a).log + d) (act W (inverseTransposeOverField a) X)) := by
  obtain ⟨Ω, _, _, P, _, _, _, _, Φ, _, -, f, -⟩ := Curve.IsLine.exists_functionField m.symm.isGeneric.line m.symm.isGeneric.isFull_line 0
  have h : IsOver Φ.ext Φ.var := ⟨Φ.const_eq, fun _ m => Φ.frames_eq ▸ Set.mem_image_of_mem _ m, Φ.rational⟩
  obtain ⟨e, u, S, R, b, r, no⟩ := exists_value W n
  obtain ⟨κ, M, B⟩ := exists_bounds e
  obtain ⟨A, vote, -⟩ := exists_isTwistFormulaFamilyVote m.isGeneric m.hasLang h Φ.world b r B
  have ne := not_const vote no
  obtain ⟨D, c, val⟩ := vote.exists_areCoordinates f (h.rational 0) (fun _ => h.const _) ne
  have pos : 0 < Φ.var.ht (A 0) := (Φ.var.ht_nonneg (vote.bdl 0)).lt_of_ne' fun z => ne (Φ.var.const_iff.2 ⟨vote.bdl 0, z⟩)
  refine ⟨Real.log (Fintype.card e.Slots * (M * (3 * κ)) / Φ.var.ht (A 0)), fun ξ a lin => ?_⟩
  obtain ⟨A', vote', le⟩ := exists_isTwistFormulaFamilyVote (e := scaled (.exp ξ) (moved a e)) m.isGeneric m.hasLang h Φ.world b r ((B.moved a).scaled _)
  let σ := m.isGeneric.emb.comp ((flow W n ξ).comp (act W a))
  let q : FarGroup n ≃ₜ* FarGroup n := shiftEquiv (𝔸.mulEquiv (inverseTransposeOverField a)⁻¹)
  have co : IsCoordinate Φ.var (Φ.ext.emb.comp σ) (Sht.frobenius W n one_pos) (Φ.ext.pt 0) A' fun g => value W u S e (shift.symm (q g)) :=
    { vote' with reads k := ⟨(vote'.bdl k).1, (vote'.reads k).tendsto.congr fun g => congrArg _ (congrArg _ (congrArg _ (by
        rw [← flow_value (e := moved a e) b r, ← act_value b r lin]
        simp only [Sht.frobenius_pow, SitedFieldEmbedding.comp_apply, Sht.act_flow, Sht.flow_flow, add_comm]; rfl : _ = (flow W n ξ).comp (act W a) _) :
          m.isGeneric.emb _ = _) : Φ.ext.emb _ = _)⟩ }
  have far : farAt (FarGroup n) (Φ.ext.pt 0) = (farAt _ (Φ.ext.pt 0)).comap q := by
    rw [farAt_eq_cocompact Φ.curve]; exact q.toHomeomorph.comap_cocompact.symm
  obtain ⟨D', c', val'⟩ := co.exists_areCoordinates f (h.rational 0) (fun _ => h.const _)
    (not_const co fun X t => no X ((t.comp q.symm.toHomeomorph.map_cocompact.le).congr fun g => congrArg (value W u S e) (q.apply_symm_apply g)))
  have comm k g : q (root k g) = root k (q g) := (root k).symm.injective (by rw [root_symm, ← map_zpow, ← root_symm]; simp)
  simp only [comm] at c'
  obtain ⟨t, p, ht, takes⟩ := (Theorem.out c).symmetry q f far c'
  have scale : (Level.ofEquiv q t p).scale = t * absDet (inverseTransposeOverField a) := by rw [scale_ofEquiv_eq, ← scale_actLevel]
  have dual : absDet (inverseTransposeOverField a) = (absDet a)⁻¹ := absDet_inverseTransposeOverField a
  have ht := ht 1 0
  rw [eq_of_orbit ((c.coordinate 1).bdl 0).1 (vote.bdl 0).1 (Φ.ext.pt 0) (by simpa using val 1 0),
    eq_of_orbit ((c'.coordinate 1).bdl 0).1 (vote'.bdl 0).1 (Φ.ext.pt 0) (by simpa using val' 1 0), scale, dual] at ht
  have a0 := absDet_pos a
  refine ⟨t.log - (ξ + (absDet a).log), ?_, fun X => ?_⟩
  · rw [← Real.log_exp ξ, ← Real.log_mul (by simp) a0.ne', ← Real.log_div p.ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [ht, Pos.exp_coe] at le; field_simp at le ⊢; linarith
  rw [add_sub_cancel, ← m.isGeneric.emb.eq_iff, emb_apply]
  refine m.symm.isGeneric.eq_emb_flow_act (σ := σ.comp m.emb) (inverseTransposeOverField_mem lin) (by ext : 1; simp [σ]) (fun U mem => ?_) X
  rw [Real.exp_log p, ← scale]
  obtain z | z := le_or_gt U.width 0
  · obtain ⟨U', k, w, -⟩ := m.symm.isGeneric.line.exists_frame ((Level.ofEquiv q t p).scale * U.width) Set.countable_empty
    have bot {k : Lin} [Tensor k] (U : Frame k (FarGroup n) (Fin n → 𝔸)) (z : U.width ≤ 0) E : U.K E = ⊥ :=
      rk_eq_zero.1 (by simp [U.rk_K, z.trans E.mass_nonneg])
    exact ⟨U', k, w, by simp [bot U z, bot U' (w ▸ mul_nonpos_of_nonneg_of_nonpos (Level.scale_pos _).le z)]⟩
  have k := m.symm.isGeneric.map_mem mem
  have width : (Φ.ext.frame (U.map m.symm.isGeneric.emb)).width = U.width := congrArg (·.width) (Φ.ext.restrict_frame k)
  obtain ⟨T, i, w, -, -, K⟩ := takes _ (Φ.ext.mem k) (width ▸ z) (fun ψ => m (U.K (ψ.about 0))) (by simp [Φ.ext.K_about k, emb_apply])
  obtain ⟨U', i, w', -, -, K'⟩ := exists_frame_below m.symm.isGeneric.isFull_line Φ.ext (x := 0) i
    ((Level.surjective_ofEquiv q t p).forall.2 fun ψ => K ψ ▸ Φ.ext.emb.range_self _)
  refine ⟨U', i, by rw [w', w, width], fun E => Φ.ext.emb.eq_iff.1 ?_⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Profile (FarGroup n), ψ.about 0 = E := ⟨E, DFunLike.ext _ _ fun x => (about_shift ..).trans (congrArg E (sub_zero x))⟩
  refine Eq.trans (congrArg _ (congrArg _ (DFunLike.ext _ _ fun x => ?_))) ((K' _ 0).trans (K ψ))
  simp [p.le, q, 𝔸.mulEquiv]

end
end Grand.Mirror
