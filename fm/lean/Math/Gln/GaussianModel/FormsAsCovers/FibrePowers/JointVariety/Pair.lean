import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.GenericCount
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Main

noncomputable section
namespace FormsAsCovers.Powers.Joint
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Grand.𝔸 Points Shtuka Canonical
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] {n : ℕ} [HasField n] {ι : Type} [Finite ι]

theorem IsPair.rk_inf_eq {τ : Scale} {W : AllFields τ L} {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {j : SitedFieldEmbedding (Const L) Ω} {j' : SitedFieldEmbedding (Const L) Ω'}
    {T : FarModel Ω n} {T' : FarModel Ω' n} {S S'} (h : IsPair W j T S) (h' : IsPair W j' T' S') (a : IsGeneric W j T) (b : IsGeneric W j S) (a' : IsGeneric W j' T')
    (b' : IsGeneric W j' S') (X : (Sht W n).Sub ι) (Y) : rk (a.emb X ⊓ b.emb Y) = rk (a'.emb X ⊓ b'.emb Y) := eq_of_forall_dist_le fun ε p => by
  obtain ⟨e, x⟩ := Sht.exists_gap_lt X (ε := ε / 4) (by positivity)
  obtain ⟨e', y⟩ := Sht.exists_gap_lt Y (ε := ε / 4) (by positivity)
  obtain ⟨t, c, near⟩ := exists_test e e'
  have u := near j T S (a.emb X) (b.emb Y)
  have v := near j' T' S' (a'.emb X) (b'.emb Y)
  simp only [IsGeneric.gap_emb, h t, h' t, a _, b _, a' _, b' _, ← Real.dist_eq] at u v
  exact (dist_triangle_right ..).trans ((add_le_add u v).trans (by linarith))

variable [Arith L] {B : Base}

def IsDet (x : B.Point L n) (y : B.Point L (base n)) : Prop := IsPair (matrices L) x.generic.const x.generic.model y.generic.model

variable (L n) in
theorem exists_isDet [NeZero n] : ∃ (B : Base) (x : B.Point L n) (y : _), IsDet x y := by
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
  refine ⟨B, x, y, fun s => tendsto_nhds_unique (tendsto_jointCount x y s)
    (((tendsto_leastJoint _ s).comp (far.comp top)).congr_dist (Metric.tendsto_nhds.2 fun ε p => ?_))⟩
  filter_upwards [t.eventually (ev (.of_forall fun i => (directions_mem 1).and (directions_lt (matrices L) s (g i) p)))] with i ⟨m, lt⟩
  have := leastJoint_le (matrices L) s (g (e i).1) m
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_abs, abs_lt, x, y]; constructor <;> linarith

variable (x : B.Point L n) (y : B.Point L (base n))

abbrev field : SubField (B.Field L) := generated y.emb fun _ : Unit => x.emb

def left : SitedFieldEmbedding (Sht (matrices L) n) (field x y).lin := genCopy y.emb (fun _ => x.emb) ()

def right : SitedFieldEmbedding (Sht (matrices L) (base n)) (field x y).lin := genBase y.emb fun _ : Unit => x.emb

@[simp] theorem incl_left (X : Lin.Sub _ ι) : (field x y).incl (left x y X) = x.emb X := incl_genCopy ..
@[simp] theorem incl_right (X : Lin.Sub _ ι) : (field x y).incl (right x y X) = y.emb X := incl_genBase ..

theorem flow_mem (t : ℝ) : field x y ≤ (field x y).preimage ((B.flow L).emb t) := by
  refine sup_le ?_ (iSup_le fun _ => ?_) <;> rintro _ _ _ ⟨X, -, rfl⟩
  · have := SubField.incl_mem (field x y) (right x y ((Sht.scaling _ _).emb t X)); rwa [incl_right, y.emb_flow] at this
  · have := SubField.incl_mem (field x y) (left x y ((Sht.scaling _ _).emb t X)); rwa [incl_left, x.emb_flow] at this

def flow (t : ℝ) : SitedFieldEmbedding (field x y).lin (field x y).lin := (((B.flow L).emb t).comp (field x y).incl).codRestrict _ fun _ _ X => flow_mem x y t (SubField.incl_mem _ X)

@[simp] theorem incl_flow (t) (X : Lin.Sub _ ι) : (field x y).incl (flow x y t X) = (B.flow L).emb t ((field x y).incl X) := SitedFieldEmbedding.incl_codRestrict ..

variable {x y} in
theorem field_ext {X Y : (field x y).lin.Sub ι} (e : (field x y).incl X = (field x y).incl Y) : X = Y := (field x y).incl.isometry.injective e

def ground : Ground L n where
  F := (field x y).lin
  const := (right x y).comp (Sht.const _ _)
  φ.emb := flow x y
  φ.emb_one X := field_ext (by rw [incl_flow, Flow.emb_one])
  φ.emb_mul p q X := field_ext (by simp only [incl_flow, Flow.emb_mul _ p q])
  φ.emb_const := by
    rintro _ _ t _ ⟨C, -, rfl⟩
    exact field_ext (by rw [incl_flow, SitedFieldEmbedding.comp_apply, incl_right, ← Base.Point.emb_flow, Count.Scaling.emb_const _ _ (SitedFieldEmbedding.range_self ..)])
  into := ⟨_, (field x y).incl, fun C => (incl_right ..).trans (y.emb_const C)⟩
  one := right x y
  one_const _ := rfl
  one_flow X t := field_ext (by simp only [incl_flow, incl_right, Base.Point.emb_flow])

variable {x y} (h : IsDet x y) (g : GA (frank n) (Fld n))
include h

theorem IsDet.rk_act (X : Lin.Sub _ ι) (Y) : rk (x.emb (Sht.act _ (resGL n g) X) ⊓ y.emb (Sht.act _ (detGL n g) Y)) = rk (x.emb X ⊓ y.emb Y) := by
  have e (X : Lin.Sub _ ι) (Y) : rk (x.emb X ⊓ y.emb Y) = rk (x.generic.emb X ⊓ y.generic.emb Y) := by
    rw [← x.incl_emb, ← y.incl_emb, ← Hom.map_inf]; exact (((Kbar L).incl.upow B.𝒰).rk_eq _).symm
  rw [e, e, x.generic.isGeneric.emb_act X (restrictScalarsGL_mem n g), y.generic.isGeneric.emb_act Y (detGL_mem g)]
  exact (IsPair.act h g).rk_inf_eq h _ (y.generic.isGeneric.act (detGL_mem g)) _ y.generic.isGeneric X Y

theorem IsDet.exists_act : ∃ σ : SitedFieldEmbedding (field x y).lin (B.Field L), ∀ {ι : Type} [Finite ι], (∀ X : Lin.Sub _ ι, σ (left x y X) = x.emb (Sht.act _ (resGL n g) X)) ∧
    (∀ Y : Lin.Sub _ ι, σ (right x y Y) = y.emb (Sht.act _ (detGL n g) Y)) ∧ ∀ t (A : Lin.Sub _ ι), σ (flow x y t A) = (B.flow L).emb t (σ A) := by
  let P : Pairing (B.Field L) (B.Field L) :=
    { pairs _ _ := {p | ∃ X Y, (x.emb X ⊓ y.emb Y, x.emb (Sht.act _ (resGL n g) X) ⊓ y.emb (Sht.act _ (detGL n g) Y)) = p}
      bot := ⟨⊥, ⊥, by simp⟩
      inf := by rintro _ _ _ _ ⟨X, Y, rfl⟩ ⟨X', Y', rfl⟩; exact ⟨X ⊓ X', Y ⊓ Y', by simp only [Hom.map_inf]; exact Prod.ext (inf_inf_inf_comm ..) (inf_inf_inf_comm ..)⟩
      comap := by rintro _ _ _ _ f _ ⟨X, Y, rfl⟩; exact ⟨X.comap f, Y.comap f, by simp [Lin.Sub.comap_inf]⟩
      copy := by rintro _ _ π _ ⟨X, Y, rfl⟩; exact ⟨perm π X, perm π Y, by simp⟩
      rank := by rintro _ _ _ ⟨X, Y, rfl⟩; exact (h.rk_act g X Y).symm }
  obtain ⟨F, τ, all⟩ := P.exists_emb
  have a {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : F (x.emb X) ∧ τ (x.emb X) = x.emb (Sht.act _ (resGL n g) X) := by simpa using all _ ⟨X, ⊤, rfl⟩
  have b {ι : Type} [Finite ι] (Y : Lin.Sub _ ι) : F (y.emb Y) ∧ τ (y.emb Y) = y.emb (Sht.act _ (detGL n g) Y) := by simpa using all _ ⟨⊤, Y, rfl⟩
  have le : field x y ≤ F := by refine sup_le ?_ (iSup_le fun _ => ?_) <;> rintro _ _ _ ⟨X, -, rfl⟩; exacts [(b X).1, (a X).1]
  obtain ⟨σ, e⟩ : ∃ σ : SitedFieldEmbedding (field x y).lin (B.Field L), ∀ {ι : Type} [Finite ι] (A : Lin.Sub _ ι), σ A = τ ((field x y).incl A) :=
    ⟨τ.after (field x y).incl fun _ _ X => le (SubField.incl_mem _ X), fun _ => rfl⟩
  replace a {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : σ (left x y X) = x.emb (Sht.act _ (resGL n g) X) := by rw [e, incl_left, (a X).2]
  replace b {ι : Type} [Finite ι] (Y : Lin.Sub _ ι) : σ (right x y Y) = y.emb (Sht.act _ (detGL n g) Y) := by rw [e, incl_right, (b Y).2]
  have comm (t : ℝ) : σ.comp (flow x y t) = ((B.flow L).emb t).comp σ := generated_ext
    (fun Y => show σ (flow x y t (right x y Y)) = (B.flow L).emb t (σ (right x y Y)) by
      rw [field_ext (X := flow x y t _) (Y := right x y ((Sht.scaling _ _).emb t Y)) (by simp only [incl_flow, incl_right, y.emb_flow]), b, b, ← y.emb_flow]
      exact congrArg (y.emb ·) (Sht.act_flow ..))
    fun _ X => show σ (flow x y t (left x y X)) = (B.flow L).emb t (σ (left x y X)) by
      rw [field_ext (X := flow x y t _) (Y := left x y ((Sht.scaling _ _).emb t X)) (by simp only [incl_flow, incl_left, x.emb_flow]), a, a, ← x.emb_flow]
      exact congrArg (x.emb ·) (Sht.act_flow ..)
  exact ⟨σ, fun {_ _} => ⟨a, b, fun t A => congrArg (fun σ : SitedFieldEmbedding _ _ => σ A) (comm t)⟩⟩

end FormsAsCovers.Powers.Joint
