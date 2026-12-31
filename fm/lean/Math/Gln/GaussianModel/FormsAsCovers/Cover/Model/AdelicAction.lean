import Gln.GaussianModel.FormsAsCovers.Cover.Model.RankInvariance
import Gln.GaussianModel.FormsAsCovers.Cover.Model.SubfieldTotalSpace

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology Grand.𝔸
open FormsAsCovers.Powers Shtuka Joint Points Canonical
open RamanujanBound.Cusp (GA)
open FormsAsCovers.Graph (base)
noncomputable section
variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] {n : ℕ} [HasField n] {B : Base} {ι : Type} [Finite ι] (x : B.Point L n) (y : B.Point L (base n))

def continuousField {T : Type*} [TopologicalSpace T] (σ : T → SitedFieldEmbedding Ω Ω) : SubField Ω where
  Mem X := Continuous (σ · X)
  top := (continuous_const (y := ⊤)).congr (by simp)
  inf a b := by simpa using a.inf b
  map {_ _ _ _ f X} a := (show Continuous fun t => (σ t X).map f by fun_prop).congr (by simp)
  comap {_ _ _ _ f X} a := (show Continuous fun t => (σ t X).comap f by fun_prop).congr (by simp)
  perm_mem g X a := (show Continuous fun t => perm g (σ t X) by fun_prop).congr (by simp)
  closed := by
    intro ι _
    refine isClosed_of_closure_subset fun X m => continuous_of_uniform_approx_of_continuous fun u k => ?_
    obtain ⟨ε, e, sub⟩ := Metric.mem_uniformity_dist.1 k
    obtain ⟨Y, c, near⟩ := Metric.mem_closure_iff.1 m ε e
    exact ⟨_, c, fun t => sub (((σ t).isometry.dist_eq ..).trans_lt near)⟩

def Four.flow (t : ℝ) (q : Four ι L n) : Four ι L n := (Sht.flow _ _ t q.1, Sht.flow _ _ t q.2.1, (Kbar L).flow t q.2.2.1, (Kbar L).flow t q.2.2.2)

theorem flow_meet (t) (q : Four ι L n) : (B.flow L).emb t (meet x y q) = meet x y (q.flow t.log) := by
  simp only [meet, Hom.map_inf]
  refine congrArg₂ _ (congrArg₂ _ (x.emb_flow ..).symm (y.emb_flow ..).symm) ?_
  simp [Base.flow, Four.flow, add_comm]

def host : Host L B where
  field := sInf {F | ∀ ⦃ι : Type⦄ [Finite ι] (q : Four ι L n), F (meet x y q)}
  consts_le := le_sInf fun F m => (SitedFieldEmbedding.range_le _).2 fun _ _ C => by simpa [meet, x.emb_const, -SitedFieldEmbedding.ultralimit_apply] using m (Sht.const _ n C, ⊤)
  flow_mem t := sInf_le fun _ _ q => SubField.preimage_apply.2 (SubField.sInf_apply.2 fun _ m => flow_meet x y t q ▸ m _)

theorem meet_mem (q : Four ι L n) : (host x y).field (meet x y q) := SubField.sInf_apply.2 fun _ m => m q

def gen (q : Four ι L n) : (host x y).lin.Sub ι := (host x y).field.toLin (meet x y q)

@[simp] theorem incl_gen (q : Four ι L n) : (host x y).incl (gen x y q) = meet x y q := SubField.incl_toLin (meet_mem x y q)

variable {x y}

theorem mem_of_gen {G : SubField (host x y).lin} (h : ∀ ⦃ι : Type⦄ [Finite ι] (q : Four ι L n), G (gen x y q)) (A : Lin.Sub _ ι) : G A :=
  have l : (host x y).field ≤ G.image (host x y).incl := sInf_le fun _ _ q => ⟨_, h q, incl_gen ..⟩
  (SubField.preimage_image (host x y).incl).le (l (SubField.incl_mem _ A))

theorem ext_gen (σ τ : SitedFieldEmbedding (host x y).lin Ω) (h : ∀ ⦃ι : Type⦄ [Finite ι] (q : Four ι L n), σ (gen x y q) = τ (gen x y q)) (A : Lin.Sub _ ι) : σ A = τ A :=
  SubField.equalizer_apply.1 (mem_of_gen (fun _ _ q => SubField.equalizer_apply.2 (h q)) A)

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {E : GalExt (intField L) (Kbar L).field Γ} (p p' : symmetries E x y) (A : (host x y).lin.Sub ι)

theorem exists_act : ∃ σ : SitedFieldEmbedding (host x y).lin (host x y).lin, ∀ ⦃ι : Type⦄ [Finite ι] (q : Four ι L n), σ (gen x y q) = gen x y (turn E p q) := by
  let P : Pairing (host x y).lin (host x y).lin :=
    { pairs _ _ := {r | ∃ q, meet x y q = (host x y).incl r.1 ∧ meet x y (turn E p q) = (host x y).incl r.2}
      bot := ⟨⊥, by simp [meet, turn]⟩
      inf := fun ⟨q, a, b⟩ ⟨r, c, d⟩ => ⟨q ⊓ r, by
        simp only [Hom.map_inf]
        rw [← a, ← b, ← c, ← d]
        simp only [meet, turn, Prod.fst_inf, Prod.snd_inf, Hom.map_inf]
        constructor <;> ac_rfl⟩
      comap := fun f _ ⟨q, a, b⟩ => ⟨(q.1.comap f, q.2.1.comap f, q.2.2.1.comap f, q.2.2.2.comap f), by
        simp [← a, ← b, meet, turn, Lin.Sub.comap_inf, -SitedFieldEmbedding.ultralimit_apply]⟩
      copy := fun g _ ⟨q, a, b⟩ => ⟨(perm g q.1, perm g q.2.1, perm g q.2.2.1, perm g q.2.2.2), by simp [← a, ← b, meet, turn, -SitedFieldEmbedding.ultralimit_apply]⟩
      rank := fun ⟨q, a, b⟩ => by have := p.2 q; rwa [a, b, Emb.rk_eq, Emb.rk_eq, eq_comm] at this }
  obtain ⟨F, τ, all⟩ := P.exists_emb
  replace all ⦃ι : Type⦄ [Finite ι] (q : Four ι L n) := all (gen x y q, gen x y (turn E p q)) ⟨q, by simp⟩
  exact ⟨τ.after (.id _) fun _ _ => mem_of_gen fun _ _ q => (all q).1, fun _ _ q => (all q).2⟩

def act : SitedFieldEmbedding (host x y).lin (host x y).lin := (exists_act p).choose

@[simp] theorem act_gen (q : Four ι L n) : act p (gen x y q) = gen x y (turn E p q) := (exists_act p).choose_spec q

variable {A} in
theorem act_eq {A'} (q) (a : (host x y).incl A = meet x y q) (b : (host x y).incl A' = meet x y (turn E p q)) : act p A = A' := by
  rw [← incl_gen] at a b
  rw [(host x y).ext a, (host x y).ext b, act_gen]

@[simp] theorem act_one : act (1 : symmetries E x y) A = A := ext_gen _ (.id _) (by simp) A

theorem act_mul : act (p * p') A = act p (act p' A) := ext_gen _ ((act p).comp (act p')) (by simp [turn_mul]) A

@[simp] theorem act_const (C : (Const L).Sub ι) : act p ((host x y).const C) = (host x y).const C := by
  apply act_eq p (Sht.const _ n C, ⊤) <;> simp [meet, turn, x.emb_const, -SitedFieldEmbedding.ultralimit_apply]

theorem act_scale (t) : act p ((host x y).scale t A) = (host x y).scale t (act p A) := by
  have e {ι : Type} [Finite ι] (q : Four ι L n) : (host x y).scale t (gen x y q) = gen x y (q.flow t.log) := (host x y).ext (by simp [flow_meet])
  refine ext_gen ((act p).comp _) (((host x y).scale t).comp _) (fun _ _ q => ?_) A
  simp [e, turn, Four.flow, Sht.act_flow, action_flow, add_comm]

theorem continuous_act [IsTopologicalGroup Γ] : Continuous fun p : symmetries E x y => act p A :=
  mem_of_gen (G := continuousField (act (E := E))) (fun _ _ q => (host x y).incl.isometry.comp_continuous_iff.1 <|
    ((continuous_meet E x y q).comp continuous_subtype_val).congr (by simp)) A

variable (x) in
def IsRational : Prop := ∀ i a, ∃ c, embeddingInAlgebraicClosure₂ n c = (x.pt i).α a

theorem IsRational.fixed (h : IsRational x) {γ} (fix : ∀ A : (Kbar L).lin.Sub ι, legField L n ((Kbar L).incl A) → E.action γ A = A) (X : Lin.Sub _ ι) :
    (E.action γ).upow B.𝒰 (x.emb X) = x.emb X := by
  obtain ⟨Y, v, m⟩ := Sht.exists_values X
  choose Z e using fun i => (Kbar L).field.exists_incl (v.mem (x.pt i))
  rw [show x.emb X = ulim B.𝒰 Z from ((Kbar L).incl.upow B.𝒰).isometry.injective (by rw [x.incl_emb, v.emb_eq]; simp [e])]
  simp [fun i => fix (Z i) (e i ▸ FarPoint.legField_invariant (m _) (h i))]

variable [NeZero n]

variable (L n) in
theorem exists_rational : ∃ (B : Base) (x : B.Point L n) (y : _), IsRational x ∧ IsRational y ∧ IsDet x y := by
  let g (i : ℕ) : GA (frank n) (Fld n) := Refine.ray (-i)
  have far : Tendsto g atTop (both n) := tendsto_ray.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have recede := tendsto_comap_iff.1 far
  let l := (atTop : Filter ℕ).curry (Filter.comap intDir (directions (1 : GL (Fin n) 𝔸)))
  have ev {P : ℕ → _ → Prop} (h : ∀ᶠ i in atTop, ∀ᶠ α in directions (1 : GL (Fin n) 𝔸), P i α) : ∀ᶠ p in l, P p.1 (intDir p.2) :=
    eventually_curry_iff.2 (h.mono fun _ h => h.comap _)
  have : l.NeBot := forall_mem_nonempty_iff_neBot.1 fun s m =>
    have ⟨i, h⟩ := (eventually_curry_iff.1 (show ∀ᶠ p in l, p ∈ s from m)).exists
    have ⟨α, h⟩ := exists_int (eventually_comap.1 h)
    ⟨_, h α rfl⟩
  have _ : Countable (NumberField.RingOfIntegers (Fld n)) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  obtain ⟨e, 𝒰, t⟩ : ∃ (e : ℕ → _) (𝒰 : Ultrafilter ℕ), Tendsto e 𝒰 l :=
    (exists_surjective_nat _).imp fun e s => have := this.comap_of_surj s; ⟨.of (l.comap e), tendsto_iff_comap.2 (Ultrafilter.of_le _)⟩
  have top : Tendsto (fun i => (e i).1) 𝒰 atTop := fun s m => t (ev (P := fun i _ => i ∈ s) (Eventually.mono m fun _ h => .of_forall fun _ => h))
  let B : Base := ⟨𝒰, fun i => (density (resGL n (g (e i).1))).log, Real.tendsto_log_atTop.comp (tendsto_density.comp (recede.fst.comp top))⟩
  let x : B.Point L n := ⟨fun i => ⟨resGL n (g (e i).1), intDir (e i).2⟩, fun s m => t (ev (P := fun i α => FarPoint.mk (resGL n (g i)) α ∈ s)
    (((tendsto_stableRecedingFilter.2 ⟨recede.fst, .of_forall fun _ => isStable_of_mem (restrictScalarsGL_mem ..)⟩).eventually (eventually_most _ m)).mono fun i h => by
      rwa [← directions_congr (linearAt_of_mem (restrictScalarsGL_mem n (g i)))])), by simp [B]⟩
  let y : B.Point L (base n) := ⟨fun i => onePoint (detGL n (g (e i).1)),
    (tendsto_onePoint _ rfl).comp (tendsto_distant.2 ⟨recede.snd.comp top, .of_forall fun _ => detGL_mem _⟩), by simp [B, density_detGL]⟩
  refine ⟨B, x, y, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun s => tendsto_nhds_unique (tendsto_jointCount x y s)
    (((tendsto_leastJoint _ s).comp (far.comp top)).congr_dist (Metric.tendsto_nhds.2 fun ε p => ?_))⟩
  filter_upwards [t.eventually (ev (.of_forall fun i => (directions_mem 1).and (directions_lt (matrices L) s (g i) p)))] with i ⟨m, lt⟩
  have := leastJoint_le (matrices L) s (g (e i).1) m
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_abs, abs_lt, x, y]; constructor <;> linarith

variable (E) in
theorem exists_fixing [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (a : IsRational x) (b : IsRational y) (h : IsDet x y) (g) :
    ∃ γ, (g, 1, γ) ∈ symmetries E x y := by
  obtain ⟨⟨γ, δ⟩, m⟩ := exists_mem_symmetries E h g
  have fix {ι : Type} [Finite ι] (A : (Kbar L).lin.Sub ι) (z : legField L n ((Kbar L).incl A)) : E.action γ A = A := by
    have := act_eq ⟨_, m⟩ (A := gen x y (⊤, ⊤, A, ⊤)) (A' := gen x y (⊤, ⊤, A, ⊤)) (Sht.leg₁ L n ((Kbar L).incl A), ⊤)
      (by simp [meet, x.emb_leg₁ z, -SitedFieldEmbedding.ultralimit_apply]) (by simp [meet, turn, Sht.act_leg₁ z, x.emb_leg₁ z, -SitedFieldEmbedding.ultralimit_apply])
    replace := (slow L B).isometry.injective (a₁ := E.action γ⁻¹ A) (a₂ := A) (by simpa [meet, turn, -SitedFieldEmbedding.ultralimit_apply] using congrArg ((host x y).incl ·) this)
    exact (congrArg (E.action γ ·) this).symm.trans E.action.apply_inv_apply
  have diag : (1, γ⁻¹, γ⁻¹) ∈ symmetries E x y := fun _ _ q => by
    refine .trans (congrArg rk ?_) (((E.action γ).upow B.𝒰).rk_eq _)
    have same : legField L (base n) = legField L n := by unfold legField embeddingInAlgebraicClosure₂; rfl
    have u := a.fixed (E := E) (γ := γ) fix q.1
    have v := b.fixed (E := E) (γ := γ) (fun A z => fix A (by rwa [← same])) q.2.1
    simp [meet, turn, u, v, action_flow]
  exact ⟨δ * γ⁻¹, by simpa using mul_mem m diag⟩

end
end FormsAsCovers.Cover.Model
