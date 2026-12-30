import Mathlib

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries

noncomputable section

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (σ : Type) (r : σ → ℝ)

def polyradiusTateAlgebra₂ : Type := MvPowerSeries.IsRestricted.subring (R := K) (σ := σ) r

instance : CommRing (polyradiusTateAlgebra₂ K σ r) :=
  inferInstanceAs (CommRing (MvPowerSeries.IsRestricted.subring (R := K) (σ := σ) r))

variable {K σ r}

def polyradiusTateAlgebra₂.val (f : polyradiusTateAlgebra₂ K σ r) : MvPowerSeries σ K := f.1

theorem polyradiusTateAlgebra₂.restricted (f : polyradiusTateAlgebra₂ K σ r) : MvPowerSeries.IsRestricted r f.val := f.2

def polyradiusTateAlgebra₂.mk (f : MvPowerSeries σ K) (hf : MvPowerSeries.IsRestricted r f) : polyradiusTateAlgebra₂ K σ r :=
  ⟨f, hf⟩

@[simp] theorem polyradiusTateAlgebra₂.val_mk (f : MvPowerSeries σ K) (hf : MvPowerSeries.IsRestricted r f) :
    (polyradiusTateAlgebra₂.mk f hf).val = f := rfl

theorem polyradiusTateAlgebra₂.ext {f g : polyradiusTateAlgebra₂ K σ r} (h : f.val = g.val) : f = g := Subtype.ext h

@[simp] theorem polyradiusTateAlgebra₂.val_add (f g : polyradiusTateAlgebra₂ K σ r) : (f + g).val = f.val + g.val := rfl
@[simp] theorem polyradiusTateAlgebra₂.val_mul (f g : polyradiusTateAlgebra₂ K σ r) : (f * g).val = f.val * g.val := rfl
@[simp] theorem polyradiusTateAlgebra₂.val_neg (f : polyradiusTateAlgebra₂ K σ r) : (-f).val = -f.val := rfl
@[simp] theorem polyradiusTateAlgebra₂.val_sub (f g : polyradiusTateAlgebra₂ K σ r) : (f - g).val = f.val - g.val := rfl
@[simp] theorem polyradiusTateAlgebra₂.val_zero : (0 : polyradiusTateAlgebra₂ K σ r).val = 0 := rfl
@[simp] theorem polyradiusTateAlgebra₂.val_one : (1 : polyradiusTateAlgebra₂ K σ r).val = 1 := rfl

def polyradiusTateAlgebra₂.valHom : polyradiusTateAlgebra₂ K σ r →+* MvPowerSeries σ K :=
  (MvPowerSeries.IsRestricted.subring (R := K) (σ := σ) r).subtype

@[simp] theorem polyradiusTateAlgebra₂.valHom_apply (f : polyradiusTateAlgebra₂ K σ r) : polyradiusTateAlgebra₂.valHom f = f.val := rfl

def polyradiusTateAlgebra₂.C : K →+* polyradiusTateAlgebra₂ K σ r :=
  (MvPowerSeries.C (σ := σ) (R := K)).codRestrict (MvPowerSeries.IsRestricted.subring (R := K) (σ := σ) r)
    (fun c => MvPowerSeries.isRestricted_C r c)

@[simp] theorem polyradiusTateAlgebra₂.val_C (c : K) : (polyradiusTateAlgebra₂.C c : polyradiusTateAlgebra₂ K σ r).val = MvPowerSeries.C c := rfl

instance : Algebra K (polyradiusTateAlgebra₂ K σ r) := (polyradiusTateAlgebra₂.C (σ := σ) (r := r)).toAlgebra

theorem polyradiusTateAlgebra₂.algebraMap_eq (c : K) : algebraMap K (polyradiusTateAlgebra₂ K σ r) c = polyradiusTateAlgebra₂.C c := rfl

def mvPowerSeriesGaussNorm (r : σ → ℝ) (f : MvPowerSeries σ K) : ℝ := MvPowerSeries.gaussNorm (fun a : K => ‖a‖) r f

section Norm

variable (hr : ∀ i, 0 < r i)
include hr

theorem mvPowerSeriesGaussNorm_bdd (f : polyradiusTateAlgebra₂ K σ r) :
    MvPowerSeries.HasGaussNorm (fun a : K => ‖a‖) r f.val := by
  exact Filter.Tendsto.bddAbove_range_of_cofinite f.restricted

theorem mvPowerSeriesGaussNorm_le_iff (f : polyradiusTateAlgebra₂ K σ r) (b : ℝ) (hb : 0 ≤ b) :
    mvPowerSeriesGaussNorm r f.val ≤ b ↔ ∀ I, ‖MvPowerSeries.coeff I f.val‖ * I.prod (r · ^ ·) ≤ b := by
  constructor
  · intro h I
    exact (MvPowerSeries.le_gaussNorm _ r f.val (mvPowerSeriesGaussNorm_bdd hr f) I).trans h
  · intro h
    exact Real.iSup_le h hb

theorem mvPowerSeriesGaussNorm_coeff_le (f : polyradiusTateAlgebra₂ K σ r) (I : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff I f.val‖ * I.prod (r · ^ ·) ≤ mvPowerSeriesGaussNorm r f.val := by
  exact MvPowerSeries.le_gaussNorm _ r f.val (mvPowerSeriesGaussNorm_bdd hr f) I

theorem mvPowerSeriesGaussNorm_nonneg (f : MvPowerSeries σ K) : 0 ≤ mvPowerSeriesGaussNorm r f := by
  exact MvPowerSeries.gaussNorm_nonneg _ r f (fun a => norm_nonneg a)

theorem mvPowerSeriesGaussNorm_zero : mvPowerSeriesGaussNorm r (0 : MvPowerSeries σ K) = 0 := by
  exact MvPowerSeries.gaussNorm_zero _ r norm_zero

theorem mvPowerSeriesGaussNorm_add_le (f g : polyradiusTateAlgebra₂ K σ r) :
    mvPowerSeriesGaussNorm r (f.val + g.val) ≤ max (mvPowerSeriesGaussNorm r f.val) (mvPowerSeriesGaussNorm r g.val) := by
  exact MvPowerSeries.gaussNorm_add_le_max _ r f.val g.val (fun i => (hr i).le)
    (fun a => norm_nonneg a) (fun a b => IsUltrametricDist.norm_add_le_max a b)
    (mvPowerSeriesGaussNorm_bdd hr f) (mvPowerSeriesGaussNorm_bdd hr g)

theorem mvPowerSeriesGaussNorm_neg (f : MvPowerSeries σ K) : mvPowerSeriesGaussNorm r (-f) = mvPowerSeriesGaussNorm r f := by
  exact MvPowerSeries.gaussNorm_neg _ r (fun x => norm_neg x) f

theorem mvPowerSeriesGaussNorm_mul_le (f g : polyradiusTateAlgebra₂ K σ r) :
    mvPowerSeriesGaussNorm r (f.val * g.val) ≤ mvPowerSeriesGaussNorm r f.val * mvPowerSeriesGaussNorm r g.val := by
  exact MvPowerSeries.gaussNorm_mul_le _ r f.val g.val (fun i => (hr i).le)
    (fun a => norm_nonneg a) (fun a b => norm_mul_le a b)
    (fun a b => IsUltrametricDist.norm_add_le_max a b) norm_zero
    (mvPowerSeriesGaussNorm_bdd hr f) (mvPowerSeriesGaussNorm_bdd hr g)

theorem mvPowerSeriesGaussNorm_eq_zero (f : polyradiusTateAlgebra₂ K σ r) (h : mvPowerSeriesGaussNorm r f.val = 0) : f = 0 := by
  apply polyradiusTateAlgebra₂.ext
  rw [polyradiusTateAlgebra₂.val_zero]
  exact (MvPowerSeries.gaussNorm_eq_zero_iff _ r f.val norm_zero (fun a => norm_nonneg a)
    (fun x hx => norm_eq_zero.mp hx) hr (mvPowerSeriesGaussNorm_bdd hr f)).mp h

theorem mvPowerSeriesGaussNorm_C_mul (c : K) (f : polyradiusTateAlgebra₂ K σ r) :
    mvPowerSeriesGaussNorm r (MvPowerSeries.C c * f.val) = ‖c‖ * mvPowerSeriesGaussNorm r f.val := by
  unfold mvPowerSeriesGaussNorm MvPowerSeries.gaussNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1
  funext t
  dsimp only
  rw [MvPowerSeries.coeff_C_mul, norm_mul, mul_assoc]

theorem mvPowerSeriesGaussNorm_C (c : K) : mvPowerSeriesGaussNorm r (MvPowerSeries.C c : MvPowerSeries σ K) = ‖c‖ := by
  classical
  unfold mvPowerSeriesGaussNorm MvPowerSeries.gaussNorm
  have hv : ∀ t : σ →₀ ℕ, ‖MvPowerSeries.coeff t (MvPowerSeries.C c : MvPowerSeries σ K)‖ *
      t.prod (r · ^ ·) = if t = 0 then ‖c‖ else 0 := by
    intro t
    rw [MvPowerSeries.coeff_C]
    split_ifs with ht
    · subst ht; simp
    · simp
  simp_rw [hv]
  apply le_antisymm
  · refine Real.iSup_le (fun t => ?_) (norm_nonneg c)
    split_ifs
    · exact le_rfl
    · exact norm_nonneg c
  · have hb : BddAbove (Set.range fun t : σ →₀ ℕ => if t = 0 then ‖c‖ else (0 : ℝ)) := by
      refine ⟨‖c‖, ?_⟩
      rintro _ ⟨t, rfl⟩
      dsimp only
      split_ifs
      · exact le_rfl
      · exact norm_nonneg c
    have := le_ciSup hb 0
    simpa using this

end Norm

class posPolyradius (r : σ → ℝ) : Prop where
  pos : ∀ i, 0 < r i

variable [hr : posPolyradius r]

def polyradiusTateAlgebra₂.ringNorm : RingNorm (polyradiusTateAlgebra₂ K σ r) where
  toFun f := mvPowerSeriesGaussNorm r f.val
  map_zero' := mvPowerSeriesGaussNorm_zero hr.pos
  add_le' f g := (mvPowerSeriesGaussNorm_add_le hr.pos f g).trans
    (max_le_add_of_nonneg (mvPowerSeriesGaussNorm_nonneg hr.pos _) (mvPowerSeriesGaussNorm_nonneg hr.pos _))
  neg' f := mvPowerSeriesGaussNorm_neg hr.pos f.val
  mul_le' f g := mvPowerSeriesGaussNorm_mul_le hr.pos f g
  eq_zero_of_map_eq_zero' f h := mvPowerSeriesGaussNorm_eq_zero hr.pos f h

instance polyradiusTateAlgebra₂.instNormedCommRing : NormedCommRing (polyradiusTateAlgebra₂ K σ r) :=
  { (polyradiusTateAlgebra₂.ringNorm (K := K) (σ := σ) (r := r)).toNormedRing with
    mul_comm := mul_comm }

theorem polyradiusTateAlgebra₂.norm_def (f : polyradiusTateAlgebra₂ K σ r) : ‖f‖ = mvPowerSeriesGaussNorm r f.val := rfl

instance polyradiusTateAlgebra₂.instUltra : IsUltrametricDist (polyradiusTateAlgebra₂ K σ r) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => ?_
  rw [polyradiusTateAlgebra₂.norm_def, polyradiusTateAlgebra₂.norm_def, polyradiusTateAlgebra₂.norm_def, polyradiusTateAlgebra₂.val_add]
  exact mvPowerSeriesGaussNorm_add_le hr.pos f g

instance polyradiusTateAlgebra₂.instNormedAlgebra : NormedAlgebra K (polyradiusTateAlgebra₂ K σ r) where
  norm_smul_le c f := by
    rw [Algebra.smul_def, polyradiusTateAlgebra₂.norm_def, polyradiusTateAlgebra₂.norm_def, polyradiusTateAlgebra₂.val_mul,
      polyradiusTateAlgebra₂.algebraMap_eq, polyradiusTateAlgebra₂.val_C, mvPowerSeriesGaussNorm_C_mul hr.pos]

instance polyradiusTateAlgebra₂.instNormOne : NormOneClass (polyradiusTateAlgebra₂ K σ r) where
  norm_one := by
    rw [polyradiusTateAlgebra₂.norm_def, polyradiusTateAlgebra₂.val_one, ← map_one (MvPowerSeries.C (σ := σ) (R := K)),
      mvPowerSeriesGaussNorm_C hr.pos, norm_one]

theorem tt_radPow_pos (t : σ →₀ ℕ) : 0 < t.prod (r · ^ ·) :=
  Finset.prod_pos fun i _ => pow_pos (hr.pos i) _

theorem tt_coeff_dist_le (a b : polyradiusTateAlgebra₂ K σ r) (t : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff t a.val - MvPowerSeries.coeff t b.val‖ * t.prod (r · ^ ·) ≤ dist a b := by
  rw [dist_eq_norm, polyradiusTateAlgebra₂.norm_def]
  have := mvPowerSeriesGaussNorm_coeff_le hr.pos (a - b) t
  rwa [polyradiusTateAlgebra₂.val_sub, map_sub] at this

theorem polyradiusTateAlgebra₂.complete [CompleteSpace K] : CompleteSpace (polyradiusTateAlgebra₂ K σ r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  set P : (σ →₀ ℕ) → ℝ := fun t => t.prod (r · ^ ·) with hP
  have hPpos : ∀ t, 0 < P t := fun t => tt_radPow_pos t
  have hcs : ∀ t, CauchySeq fun k => MvPowerSeries.coeff t (u k).val := by
    intro t
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * P t) (mul_pos hε (hPpos t))
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    have := (tt_coeff_dist_le (u m) (u k) t).trans_lt (hN m hm k hk)
    exact lt_of_mul_lt_mul_right this (hPpos t).le
  choose c hc using fun t => cauchySeq_tendsto_of_complete (hcs t)
  have hunif : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ t,
      ‖MvPowerSeries.coeff t (u m).val - c t‖ * P t ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm t => ?_⟩
    have hlim : Filter.Tendsto
        (fun k => ‖MvPowerSeries.coeff t (u m).val - MvPowerSeries.coeff t (u k).val‖ * P t)
        Filter.atTop (nhds (‖MvPowerSeries.coeff t (u m).val - c t‖ * P t)) :=
      ((tendsto_const_nhds.sub (hc t)).norm).mul_const _
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    exact (tt_coeff_dist_le (u m) (u k) t).trans (hN m hm k hk).le
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries σ K, ∀ t, MvPowerSeries.coeff t W = c t :=
    ⟨fun t => c t, fun _ => rfl⟩
  have hWt : MvPowerSeries.IsRestricted r W := by
    show Filter.Tendsto (fun t => ‖MvPowerSeries.coeff t W‖ * P t) Filter.cofinite (nhds 0)
    refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall fun t =>
      ha.trans_le (mul_nonneg (norm_nonneg _) (hPpos t).le), fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
    have h0 : Filter.Tendsto (fun t => ‖MvPowerSeries.coeff t (u N).val‖ * P t)
        Filter.cofinite (nhds 0) := (u N).restricted
    filter_upwards [(tendsto_order.1 h0).2 (ε / 2) (half_pos hε)] with t ht
    have key : ‖c t‖ ≤ max ‖MvPowerSeries.coeff t (u N).val‖
        ‖MvPowerSeries.coeff t (u N).val - c t‖ := by
      have := IsUltrametricDist.norm_add_le_max (MvPowerSeries.coeff t (u N).val)
        (c t - MvPowerSeries.coeff t (u N).val)
      rwa [add_sub_cancel, norm_sub_rev (c t)] at this
    calc ‖MvPowerSeries.coeff t W‖ * P t = ‖c t‖ * P t := by rw [hW]
      _ ≤ max ‖MvPowerSeries.coeff t (u N).val‖ ‖MvPowerSeries.coeff t (u N).val - c t‖ * P t :=
        mul_le_mul_of_nonneg_right key (hPpos t).le
      _ = max (‖MvPowerSeries.coeff t (u N).val‖ * P t)
          (‖MvPowerSeries.coeff t (u N).val - c t‖ * P t) :=
        max_mul_of_nonneg _ _ (hPpos t).le
      _ < ε := max_lt (ht.trans (half_lt_self hε)) ((hN N le_rfl t).trans_lt (half_lt_self hε))
  refine ⟨polyradiusTateAlgebra₂.mk W hWt, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm, polyradiusTateAlgebra₂.norm_def]
  refine lt_of_le_of_lt ((mvPowerSeriesGaussNorm_le_iff hr.pos _ _ (half_pos hε).le).2 fun t => ?_)
    (half_lt_self hε)
  rw [polyradiusTateAlgebra₂.val_sub, polyradiusTateAlgebra₂.val_mk, map_sub, hW]
  exact hN m hm t

instance [CompleteSpace K] : CompleteSpace (polyradiusTateAlgebra₂ K σ r) := polyradiusTateAlgebra₂.complete

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
