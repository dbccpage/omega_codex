import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.Filtrations

open Filter Topology Fintype
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.WF
open AbcFoundations HCone ValLat Tower Tower.Sight

variable {A : Arith} {dg : Degree A} {T : Tower} {W : LatW dg T} {S : T.Sight} {V : LatV W S} (F : LatF V)

theorem ftop : ⊤ ∈ F.K := F.U.cls_top ▸ F.step_mem ⊤ (.of_forall fun _ _ => A.top_mem_steps)
theorem fbot : ⊥ ∈ F.K := F.U.cls_bot ▸ F.step_mem ⊥ (.of_forall fun _ _ => A.bot_mem_steps)
def rF (x : Fil F.N) : Fil V.Λ.W := Fil.mapVal F.red F.red_val F.red_top x
def famF (y : S.Fam A) : Fil V.Λ.W := rF F (F.U.lim (tf y))
def Low₀ (y : S.Fam A) : Prop := Fil.UniformlySquareIntegrable T.U (tf y) ∧ F.U.lim (tf y) ∈ St F.K
def Low (y : S.Fam A) : Prop := ∀ k, Low₀ F (mvF k y)
variable {F}
theorem Low.zero {y} (h : Low F y) : Low₀ F y := familyAction_one y ▸ h _
theorem limitFamilyFiltration_step {y} (h : Fil.UniformlySquareIntegrable T.U (tf y)) (a) :
    (famF F y).step a = ⨅ b ∈ Set.Iio a, F.red (F.U.cls fun j => (tf y j).step b) := by
  rw [famF, rF, Fil.mapVal_step, F.U.lim_step h, map_biInf F.red.monotone F.red_val (cls_anti F.U _)]
theorem act_step {y} (h : Fil.UniformlySquareIntegrable T.U (tf y)) (t a) : (isoF (V.act t) (V.act_val t) (famF F y)).step a =
    ⨅ b ∈ Set.Iio a, V.act t (F.red (F.U.cls fun j => (tf y j).step b)) := by
  rw [filtrationIso_step, limitFamilyFiltration_step h, OrderIso.map_iInf₂]
theorem placeReduction_dist_eq_and_map_boxPlus {x y} (hx : x ∈ St F.K) (hy : y ∈ St F.K) :
    dist (rF F x) (rF F y) = dist x y ∧ rF F (x ⊞₂ y) = rF F x ⊞₂ rF F y :=
  mapBox _ _ _ _ _ x y fun a b => inf_cl F.red.monotone F.red_val F.red_inf (hx a) (hy b)
theorem low₀_par {y} (h : Sight.Par y) : Low₀ F y := ⟨uniformIntegrable_familyFiltration h, fun a => by
  rw [F.U.lim_step (uniformIntegrable_familyFiltration h)]
  obtain ⟨R, h⟩ := h
  exact biInf_mem (ftop F) fun b => subset_cl _ (F.step_mem _ (h.mono fun j hj p => par_step (hj p).1 b))⟩
theorem low₀_box {y z} (hy : Low₀ F y) (hz : Low₀ F z) : Low₀ F (fun j p => y j p ⊞₂ z j p) ∧
    famF F (fun j p => y j p ⊞₂ z j p) = famF F y ⊞₂ famF F z := by
  have e : tf (fun j p => y j p ⊞₂ z j p) = fun j => tf y j ⊞₂ tf z j := funext (familyFiltration_boxAdd y z)
  obtain ⟨h₁, h₂⟩ := F.U.lim_box hy.1 hz.1
  rw [Low₀, famF, e, h₂]
  exact ⟨⟨h₁, St_box (ftop F) (fbot F) hy.2 hz.2⟩, (placeReduction_dist_eq_and_map_boxPlus hy.2 hz.2).2⟩
theorem low₀_smul (c : ℝ≥0) {y} (hy : Low₀ F y) : Low₀ F (fun j p => c • y j p) ∧
    famF F (fun j p => c • y j p) = c • famF F y := by
  have e : tf (fun j p => c • y j p) = fun j => c • tf y j := funext (familyFiltration_smul y c)
  obtain ⟨h₁, h₂⟩ := F.U.lim_smul hy.1 (t := fun _ => c) tendsto_const_nhds
  rw [Low₀, famF, e, h₂]
  exact ⟨⟨h₁, St_smul (ftop F) (fbot F) c hy.2⟩, Fil.mapVal_smul _ _ _ _ _⟩

theorem off_fam (t) (N : ℕ → Type) [∀ j, Fintype (N j)] (k : ∀ j, S.P j → N j → T.G j) (c : ∀ j, S.P j → N j → ℂ)
    {y} (ht : Tame t) (ho : Off t (fun j p => ∑ n, c j p n • rightTranslationMatrix₂ ℂ (k j p n))) (hy : Fil.UniformlySquareIntegrable T.U (tf y))
    (h : S.Mean (fun j p => (∑ n, dist (y j p) (A.mv (T.π j (k j p n)) (y j p))) ^ 2) 0) :
    isoF (V.act t) (V.act_val t) (famF F y) = famF F y := by
  choose z _ h₂ h₃ using fun j p => exists_above (y j p) (fun n => A.mv (T.π j (k j p n)) (y j p)) Finset.univ
  have hm : S.Mean (fun j p => dist (y j p) (z j p) ^ 2) 0 :=
    squeeze_zero (fun j => by positivity) (fun j => div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun p _ => pow_le_pow_left₀ dist_nonneg (h₃ j p) 2) (Nat.cast_nonneg _)) h
  obtain ⟨hz, e⟩ := near_lim F.U hy hm
  have e' : famF F y = famF F z := congrArg (rF F) e
  refine Fil.ext (funext fun a => eq_of_le_of_val_le ?_ (by rw [filtrationIso_step, V.act_val]))
  rw [act_step hy, e', limitFamilyFiltration_step hz]
  exact iInf₂_mono fun b _ => F.off t N k c ht ho _ _ fun j p n => h₂ j p n (Finset.mem_univ n) b

variable (F)
def view : View (world W) S where
  Y := Fil V.Λ.W
  red := Fil.mapVal V.red V.red_val V.red_top
  red_lip := Fil.mapVal_lip V.red V.red_val V.red_top
  red_nrm x := (Fil.inner_le_mapVal V.red V.red_val V.red_top x x).2
  red_smul := Fil.mapVal_smul V.red V.red_val V.red_top
  red_iso h x hx y hy :=
    (mapBox _ _ _ _ _ x y fun a b => inf_cl V.red.monotone V.red_val (V.red_inf h) (hx a) (hy b)).1
  fam := famF F
  fam_congr y z h := congrArg (rF F) (F.U.lim_congr (h.mono fun j hj => by rw [tf, tf, hj]))
  fam_const y h := by
    have h' : Sight.Par (S := S) fun j _ => y j := h.imp fun _ h => h.mono fun _ hj _ => hj
    refine Fil.ext (funext fun a => ?_)
    change _ = V.red ((W.U.lim (ioF W y)).step a)
    rw [limitFamilyFiltration_step (uniformIntegrable_familyFiltration h'), W.U.lim_step (uniformIntegrable_inducedFiltration W h), map_biInf V.red.monotone V.red_val (cls_anti W.U _)]
    obtain ⟨R, h⟩ := h
    exact iInf_congr fun b => iInf_congr fun _ =>
      F.const (fun j => (y j).step b) (h.mono fun j hj => Arith.word_step (par_step hj.1 b))
  Low := Low F
  low_par y h k := low₀_par (isPartitionFamily_familyAction h k)
  low_box y z hy hz := ⟨fun k => by
    have e : mvF k (fun j p => y j p ⊞₂ z j p) = fun j p => mvF k y j p ⊞₂ mvF k z j p := by
      funext j p; exact A.mv_box _ _ _
    exact e ▸ (low₀_box (hy k) (hz k)).1, (low₀_box hy.zero hz.zero).2⟩
  low_smul c y hy := ⟨fun k => by
    have e : mvF k (fun j p => c • y j p) = fun j p => c • mvF k y j p := by
      funext j p; exact A.mv_smul _ _ _
    exact e ▸ (low₀_smul c (hy k)).1, (low₀_smul c hy.zero).2⟩
  low_near y z hy h k := by
    obtain ⟨h₁, h₂⟩ := near_lim (z := mvF k z) F.U (hy k).1 (by
      simpa only [mvF, (A.isometry_mv _).dist_eq] using h)
    exact ⟨h₁, h₂ ▸ (hy k).2⟩
  low_dist y z hy hz := by
    have := (F.U.tendsto_dist hy.zero.1 hz.zero.1).pow 2
    rw [← (placeReduction_dist_eq_and_map_boxPlus hy.zero.2 hz.zero.2).1] at this
    simp only [familyFiltration_dist_sq] at this
    exact this
  act t := isoF (V.act t) (V.act_val t)
  act_iso t _ := filtrationIso_isometry _ _
  act_mul t t' t'' a b c y := Fil.ext (funext fun s => V.act_mul t t' t'' a b c (y.step s))
  act_perm₂ k y hy := ⟨fun k' => by
    have := hy fun j p => k' j p * k j p
    rwa [← familyAction_mul] at this, Fil.ext (funext fun a => by
      rw [act_step hy.zero.1]
      refine Eq.trans ?_ (limitFamilyFiltration_step (hy k).1 a).symm
      exact iInf_congr fun b => iInf_congr fun _ => F.prm k _)⟩
  off_red t θ a b c x := Fil.ext (funext fun s => V.off_red t θ a b c (Fil.step x s))
  off_fam t N _ k c y a b hy h := off_fam t N k c a b hy.zero.1 h

end HeightLimitLattices.WF
