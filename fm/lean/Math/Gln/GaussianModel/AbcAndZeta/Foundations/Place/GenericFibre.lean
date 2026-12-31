import Gln.GaussianModel.AbcAndZeta.Foundations.Place.LatticeRays
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Filtration

open Filter Topology ValuedModule RankModule MetricLattice

noncomputable section

namespace PlaceModule

variable {O : Type} [CommRing O] {P : PlaceModule O} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (P) in
def rayModule : ValuedModule O where
  Obj ι _ := {A : ℕ → P.Sub ι // IsRay A}
  hom A B := ⨅ n, (A.1 n).hom (B.1 n)
  mapSup A t B := ⟨_, isRay_limitRay (.inl (A.2.mapSup_le_shift t B.2))⟩
  infComap A t B := ⟨_, isRay_limitRay (.inr (A.2.shift_le_infComap t B.2))⟩
  val {ι} _ A := val (A.1 1) + Fintype.card ι
  nonempty _ _ := ⟨⟨_, isRay_ball⟩⟩
  one_mem := by simp [Sub.one_mem_hom_iff_le]
  mul_mem hs ht := by
    simp only [Submodule.mem_iInf] at *
    exact fun n => Sub.mul_mem_hom (hs n) (ht n)
  mem_mapSup {_ _ _ _ _ _ A B Y s t} := by
    simpa only [Submodule.mem_iInf, ← forall_and, ← Sub.mem_mapSup_hom, Y.2.limitRay_eq] using
      mem_hom_limitRay_iff (A.2.mapSup_le_shift t B.2) (Y.2 · |>.le)
  mem_infComap {_ _ _ _ _ _ A B X s t} := by
    simpa only [Submodule.mem_iInf, ← forall_and, ← Sub.mem_hom_infComap_iff, X.2.limitRay_eq] using
      mem_hom_limitRay_iff (X.2 · |>.ge) (A.2.shift_le_infComap t B.2)
  val_mono le := by simpa using val_mono (Sub.one_mem_hom_iff_le.1 ((Submodule.mem_iInf _).1 le 1))
  modular A t B := by
    have rates := (A.2.tendsto_val_mapSup_div t B.2).add (A.2.tendsto_val_infComap_div t B.2)
    have law (m : ℕ) (hm : m ≠ 0) : val ((A.1 m).mapSup t (B.1 m)) / m +
        val ((A.1 m).infComap t (B.1 m)) / m = val (A.1 1) + val (B.1 1) := by
      rw [← add_div, val_mapSup_add_val_infComap, A.2.val_eq, B.2.val_eq]
      field_simp
    linarith [tendsto_nhds_unique rates
      (tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono law))]
  eq_of_val_le {_ _ _ A B} le ge := Subtype.ext <| funext fun n => by
    refine eq_of_le_of_val_le (Sub.one_mem_hom_iff_le.1 ((Submodule.mem_iInf _).1 le n)) ?_
    grw [A.2.val_eq, B.2.val_eq, le_of_add_le_add_right ge]

variable {A A' : P.rayModule.Sub ι} {t : Matrix κ ι O} {B : P.rayModule.Sub κ}

theorem mem_hom_ray_iff : t ∈ A.hom B ↔ ∀ n, t ∈ (A.1 n).hom (B.1 n) :=
  mem_hom_iff_mapsTo_points.symm.trans (Submodule.mem_iInf _)

theorem ray_le_iff : A ≤ A' ↔ A.1 ≤ A'.1 := by
  classical simp only [← Sub.one_mem_hom_iff_le, mem_hom_ray_iff, Pi.le_def]

theorem isLax_ray (n : ℕ) : IsLax (.id O) (.id O) fun {ι} _ (A : P.rayModule.Sub ι) => A.1 n :=
  ⟨fun _ _ _ maps => mem_hom_ray_iff.1 maps n⟩

variable (A t B)

theorem val_ray (n : ℕ) : val (A.1 n) = n * (val A - Fintype.card ι) :=
  (A.2.val_eq n).trans (congrArg _ (add_sub_cancel_right ..).symm)

instance : CompleteSpace (P.rayModule.Sub ι) := by
  refine completeSpace_of_monotone_or_antitone
    (fun A B C => by simpa using dist_sup_sup_le_add A A B C) fun {u} monotone _ => ?_
  replace monotone : Monotone (u · |>.1) ∨ Antitone (u · |>.1) := by
    simpa only [Monotone, Antitone, ray_le_iff] using monotone
  obtain ⟨X, limit⟩ := exists_tendsto_of_mem_Icc monotone fun k => (u k).2.mem_Icc
  have shifted (q) : Tendsto (u · |>.1) atTop (𝓝 (shift q X)) :=
    (((continuous_shift q).tendsto X).comp limit).congr fun k => (u k).2 q
  let A : P.rayModule.Sub ι := ⟨X, fun q => tendsto_nhds_unique (shifted q) limit⟩
  have comparable (k) : u k ≤ A ∨ A ≤ u k := by
    obtain mono | anti := monotone
    · exact .inl (ray_le_iff.2 (mono.ge_of_tendsto limit k))
    · exact .inr (ray_le_iff.2 (anti.le_of_tendsto limit k))
  have ranks : Tendsto (fun k => val (u k)) atTop (𝓝 (val A)) :=
    ((continuous_val.tendsto _).comp (tendsto_pi_nhds.1 limit 1)).add_const _
  exact ⟨A, by simpa only [tendsto_iff_dist_tendsto_zero (a := A), dist_eq_dist_val, comparable]
    using tendsto_iff_dist_tendsto_zero.1 ranks⟩

variable (P) in
def genericFibre : RankModule O where
  toValuedModule := P.rayModule
  boundedOrder ι _ :=
    { bot := ⟨_, isRay_ball⟩
      top := ⟨_, isRay_const⟩
      bot_le A := ray_le_iff.2 (A.2.mem_Icc · |>.1)
      le_top A := ray_le_iff.2 (A.2.mem_Icc · |>.2) }
  valuation_bot ι _ := show val (P.ball (1 : ℕ) ι) + _ = 0 by simp [val_ball]
  val_top ι _ := show val (P.ball 0 ι) + _ = _ by simp [val_ball]

def residueLength (A : P.genericFibre.Sub ι) (v : Matrix κ ι O) (n : ℕ) (d : κ → ℕ := fun _ => n) :
    ℝ :=
  letI D := Sub.box fun j => P.ball (d j) Unit
  val ((A.1 n).mapSup v D) - val D

theorem tendsto_residueLength_div (A : P.genericFibre.Sub ι) (v : Matrix κ ι O) :
    Tendsto (fun m : ℕ => residueLength A v m / m) atTop (𝓝 (dim (A.map v))) := by
  refine ((A.2.tendsto_val_mapSup_div v isRay_ball).add_const (Fintype.card κ : ℝ)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m ne
  simp [residueLength, ← ball_eq_box, val_ball, add_div, ne]

variable {G : Type} [Monoid G] (a : P.Action G)

def Action.mapRay (g : G) : P.rayModule.Sub ι :=
  ⟨fun n => (a.hom g).app (A.1 n), fun _ => funext fun n => by
    rw [shift, ← a.app_layer, A.2.layer_eq le_self_add]⟩

theorem Action.mapRay_infComap (g : G) :
    a.mapRay (A.infComap t B) g = (a.mapRay A g).infComap t (a.mapRay B g) :=
  Subtype.ext <| .symm <| Tendsto.limUnder_eq <| tendsto_pi_nhds.2 fun n => by
    have limit := tendsto_limitRay (.inr (A.2.shift_le_infComap t B.2))
    simpa only [Function.comp_def, shift, a.app_layer, Hom.app_infComap] using!
      ((a.hom g).continuous_app.tendsto _).comp (tendsto_pi_nhds.1 limit n)

def Action.genericFibre : P.genericFibre.Action G where
  toFun g :=
    { app A := a.mapRay A g
      app_infComap A t B := a.mapRay_infComap A t B g
      val_sub A B := congr($(a.val_app g (A.1 1)) + _ - ($(a.val_app g (B.1 1)) + _)) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp [mapRay])
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp [mapRay])

end PlaceModule
