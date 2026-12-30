import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.LatticeDefs
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.Quotient

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open WF ValLat
namespace Gr
variable {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N)

theorem cls_finSup {ι : Type} (s : Finset ι) (x : ι → ∀ j, T j) :
    U.cls (fun j => s.sup fun i => x i j) = s.sup fun i => U.cls (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact U.cls_bot
  | insert a s _ ih =>
    simp only [Finset.sup_insert]
    rw [← ih, ← SupHomClass.map_sup]; rfl

theorem sup_filter {L ι : Type} [CompleteLattice L] [Fintype ι] (p : ι → Prop) [DecidablePred p] (S : ι → L) :
    ⨆ i, ⨆ _ : p i, S i = (Finset.univ.filter p).sup S := by
  rw [Finset.sup_eq_iSup]; simp

theorem lim_fin {y : Fil N} (h : (Set.range y.step).Finite) : ∃ x, Fil.UniformlySquareIntegrable 𝒰 x ∧ U.lim x = y := by
  obtain ⟨n, β, hβ, h0, hs⟩ := Fil.exists_chain_of_finite h
  have : ∀ i, ∃ s, U.cls s = y.step (β i) ∧ (i = 0 → s = ⊤) := fun i => by
    by_cases e : i = 0
    · exact ⟨⊤, by rw [e, h0, U.cls_top], fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := U.surj (y.step (β i)); exact ⟨s, hs, fun a => absurd a e⟩
  choose s e₁ e₂ using this
  have t0 : ∀ j, s 0 j = ⊤ := fun j => by rw [e₂ 0 rfl]; rfl
  let x : ∀ j, Fil (T j) := fun j => Fil.join Finset.univ (fun i => s i j) β
    (top_unique ((t0 j).ge.trans (le_iSup₂_of_le 0 (Finset.mem_univ _) le_rfl)))
  have st : ∀ j a, (x j).step a = ⨆ i, ⨆ _ : a ≤ β i, s i j := fun j a => by rw [Fil.join_step]; simp
  have ui : Fil.UniformlySquareIntegrable 𝒰 x := by
    refine .of_bounded (‖β 0‖₊ + ‖β (Fin.last n)‖₊) (.of_forall fun j => Fil.ext (funext fun a => ?_))
    rw [Fil.step_clip_eq_ite]
    have := abs_nonneg (β 0); have := abs_nonneg (β (Fin.last n))
    split_ifs with h₁ h₂
    · refine (top_unique ?_).symm
      rw [st]
      exact (t0 j).ge.trans (le_iSup₂_of_le 0 (by have := neg_abs_le (β 0); change a ≤ -(|β 0| + |β (Fin.last n)|) at h₁; linarith) le_rfl)
    · rfl
    · refine (bot_unique ?_).symm
      rw [st]
      refine iSup₂_le fun i hi => absurd ?_ h₂
      have := hβ.monotone (Fin.le_last i); have := le_abs_self (β (Fin.last n))
      change a ≤ |β 0| + |β (Fin.last n)|; linarith
  refine ⟨x, ui, Fil.ext (funext fun a => ?_)⟩
  rw [U.lim_step ui, y.left a]
  refine iInf_congr fun b => iInf_congr fun _ => ?_
  simp only [st, sup_filter]
  rw [cls_finSup, hs b, sup_filter]
  exact Finset.sup_congr rfl fun i _ => e₁ i

theorem lim_surj (hU : (𝒰 : Filter ℕ) ≤ atTop) (y : Fil N) : ∃ x, Fil.UniformlySquareIntegrable 𝒰 x ∧ U.lim x = y := by
  choose z hz _ hd using fun n : ℕ => y.exists_finite_steps (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose x ui e using fun n => lim_fin U (hz n)
  obtain ⟨m, hm, h⟩ := exists_diag 𝒰 hU (fun n j => ∀ i ∈ Finset.range (n + 1), dist (x n j) (x i j) < 2 * (1 / ((i : ℝ) + 1)))
    fun n => (eventually_all_finset _).2 fun i hi => (U.tendsto_dist (ui n) (ui i)).eventually_lt_const (by
      rw [e, e]
      have := Nat.one_div_le_one_div (α := ℝ) (show i ≤ n by simpa [Nat.lt_succ_iff] using hi)
      linarith [dist_triangle_left (z n) (z i) y, hd n, hd i])
  have k : ∀ i : ℕ, ∀ᶠ j in (𝒰 : Filter ℕ), dist (x (m j) j) (x i j) ≤ 2 * (1 / ((i : ℝ) + 1)) := fun i => by
    filter_upwards [h, hm.eventually_ge_atTop i] with j hj hi
    exact (hj _ le_rfl i (Finset.mem_range.2 (by omega))).le
  have u : Fil.UniformlySquareIntegrable 𝒰 fun j => x (m j) j := .of_near fun ε hε => by
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (half_pos hε)
    exact ⟨x i, ui i, (k i).mono fun j a => a.trans (by linarith)⟩
  refine ⟨_, u, eq_of_forall_dist_le fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have := le_of_tendsto (U.tendsto_dist u (ui i)) (k i)
  rw [e] at this
  linarith [dist_triangle_right (U.lim fun j => x (m j) j) y (z i), hd i]

variable {P : ℕ → Type} [∀ j, Nonempty (P j)]
theorem worst {l : Filter ℕ} {Q : ∀ j, P j → Prop} (h : ∀ p : ∀ j, P j, ∀ᶠ j in l, Q j (p j)) : ∀ᶠ j in l, ∀ p, Q j p :=
  (h fun j => Classical.epsilon fun p => ¬ Q j p).mono fun j a p => by
    by_contra n
    exact Classical.epsilon_spec (p := fun p => ¬ Q j p) ⟨p, n⟩ a
variable [∀ j, Fintype (P j)]
theorem limit_mean_le_of_selections {f : ∀ j, P j → ℝ} {g : (∀ j, P j) → ℝ} {a c : ℝ} (hf : ∀ p, Tendsto (fun j => f j (p j)) 𝒰 (𝓝 (g p)))
    (ha : Tendsto (fun j => (weightAux (P j)).1 * ∑ p, f j p) 𝒰 (𝓝 a)) (h : ∀ p, g p ≤ c) : a ≤ c := by
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc => le_of_tendsto ha ?_
  refine (worst (Q := fun j p => f j p < c') fun p => (hf p).eventually_lt_const ((h p).trans_lt hc)).mono fun j k => ?_
  have := Finset.sum_le_sum (s := Finset.univ) fun p _ => (k p).le
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  exact (inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos)).2 this
theorem le_mean {f : ∀ j, P j → ℝ} {g : (∀ j, P j) → ℝ} {a c : ℝ} (hf : ∀ p, Tendsto (fun j => f j (p j)) 𝒰 (𝓝 (g p)))
    (ha : Tendsto (fun j => (weightAux (P j)).1 * ∑ p, f j p) 𝒰 (𝓝 a)) (h : ∀ p, c ≤ g p) : c ≤ a :=
  neg_le_neg_iff.1 (limit_mean_le_of_selections (f := fun j p => -f j p) (g := fun p => -g p) (fun p => (hf p).neg)
    (by simpa only [Finset.sum_neg_distrib, mul_neg] using ha.neg) fun p => neg_le_neg (h p))

section
variable {c : {c : ℝ // 0 < c}} {Q L : Type} [Fintype Q] [RkLat L]
theorem toFil_smul (t : ℝ≥0) (y : Q → Fil L) : FamT.toFil c (fun p => t • y p) = t • FamT.toFil c y := by
  refine Fil.ext (funext fun b => funext fun p => ?_)
  change (t • y p).step b = _
  rw [Fil.smul_def, Fil.smul_def, Fil.scale_step, Fil.scale_step, Fil.const_step, Fil.const_step]
  split_ifs <;> rfl
theorem toFil_zero : FamT.toFil c (fun _ : Q => (0 : Fil L)) = 0 := by
  simpa using toFil_smul (c := c) 0 fun _ : Q => (0 : Fil L)
theorem toFiltration_clip (a : ℝ≥0) (y : Q → Fil L) : FamT.toFil c (fun p => (y p).clip a) = (FamT.toFil c y).clip a := by
  refine Fil.ext (funext fun b => funext fun p => ?_)
  change ((y p).clip a).step b = _
  rw [Fil.step_clip_eq_ite, Fil.step_clip_eq_ite]
  split_ifs <;> rfl
theorem inner_toFiltration_eq_mul_sum (y z : Q → Fil L) : ip (FamT.toFil c y) (FamT.toFil c z) = c.1 * ∑ p, ip (y p) (z p) := by
  simp only [ip, nrm, ← toFil_zero (c := c) (Q := Q) (L := L), FamT.dist_toFil, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring
end

variable {U} {N' : Type} [RkLat N'] (UF : RkLat.IsUltra 𝒰 (MeanLengthFamily P T) N') {x x' : ∀ j, P j → Fil (T j)} {y y' : (∀ j, P j) → Fil N}
theorem Rep.sq (h : Rep U x y) (h' : Rep U x' y') :
    (∀ p : ∀ j, P j, Tendsto (fun j => dist (x j (p j)) (x' j (p j)) ^ 2) 𝒰 (𝓝 (dist (y p) (y' p) ^ 2))) ∧
    Tendsto (fun j => (weightAux (P j)).1 * ∑ p, dist (x j p) (x' j p) ^ 2) 𝒰 (𝓝 (dist (UF.lim (tf x)) (UF.lim (tf x')) ^ 2)) :=
  ⟨fun p => by rw [← (h.2 p).2, ← (h'.2 p).2]; exact (U.tendsto_dist (h.2 p).1 (h'.2 p).1).pow 2,
    ((UF.tendsto_dist h.1 h'.1).pow 2).congr fun _ => FamT.dist_toFil _ _⟩
theorem Rep.dist_le (h : Rep U x y) (h' : Rep U x' y') {c} (k : ∀ p, dist (y p) (y' p) ≤ c) :
    dist (UF.lim (tf x)) (UF.lim (tf x')) ≤ c :=
  (abs_le_of_sq_le_sq' (limit_mean_le_of_selections (h.sq UF h').1 (h.sq UF h').2 fun p => pow_le_pow_left₀ dist_nonneg (k p) 2)
    (dist_nonneg.trans (k (Classical.arbitrary _)))).2
theorem Rep.le_dist (h : Rep U x y) (h' : Rep U x' y') {c} (k : ∀ p, c ≤ dist (y p) (y' p)) :
    c ≤ dist (UF.lim (tf x)) (UF.lim (tf x')) := by
  rcases le_total c 0 with l | l
  · exact l.trans dist_nonneg
  · exact (abs_le_of_sq_le_sq' (le_mean (h.sq UF h').1 (h.sq UF h').2 fun p => pow_le_pow_left₀ l (k p) 2) dist_nonneg).2
theorem Rep.inner_lim_eq_of_forall_inner_eq (h : Rep U x y) (h' : Rep U x' y') {c} (k : ∀ p, ip (y p) (y' p) = c) :
    ip (UF.lim (tf x)) (UF.lim (tf x')) = c := by
  have a : ∀ p : ∀ j, P j, Tendsto (fun j => ip (x j (p j)) (x' j (p j))) 𝒰 (𝓝 (ip (y p) (y' p))) := fun p => by
    rw [← (h.2 p).2, ← (h'.2 p).2]; exact U.tendsto_inner_lim (h.2 p).1 (h'.2 p).1
  have b : Tendsto (fun j => (weightAux (P j)).1 * ∑ p, ip (x j p) (x' j p)) 𝒰 _ :=
    (UF.tendsto_inner_lim h.1 h'.1).congr fun _ => inner_toFiltration_eq_mul_sum _ _
  exact le_antisymm (limit_mean_le_of_selections a b fun p => (k p).le) (le_mean a b fun p => (k p).ge)

variable (U) in
open Classical in
def famL (y : (∀ j, P j) → Fil N) : Fil N' := if h : ∃ x, Rep U x y then UF.lim (tf h.choose) else 0
theorem Rep.fam (h : Rep U x y) : famL U UF y = UF.lim (tf x) := by
  have e : ∃ x, Rep U x y := ⟨x, h⟩
  rw [famL, dif_pos e]
  exact dist_le_zero.1 (e.choose_spec.dist_le UF h fun p => (dist_self _).le)

theorem isoOn_red {K : Sublattice N'} {W : Type v} [RkLat W] (r : LengthPreservingMonotoneMap N' W)
    (h : ∀ x ∈ K, ∀ y ∈ K, r.f (x ⊓ y) = r.f x ⊓ r.f y) : IsoOn (St K) r.fil := by
  have k : ∀ x ∈ cl (K : Set N'), ∀ y ∈ cl (K : Set N'), r.f (x ⊓ y) = r.f x ⊓ r.f y := fun x hx y hy => by
    refine eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (d1_nonneg _ _))
    obtain ⟨a, ha, da⟩ := hx (ε / 4) (by positivity)
    obtain ⟨b, hb, db⟩ := hy (ε / 4) (by positivity)
    have h₁ := d1_map_le r.f.monotone r.hv (x ⊓ y) (a ⊓ b)
    have h₂ := valDist_inf_inf_le x y a b
    have h₃ := valDist_inf_inf_le (r.f a) (r.f b) (r.f x) (r.f y)
    have h₄ := d1_map_le r.f.monotone r.hv a x
    have h₅ := d1_map_le r.f.monotone r.hv b y
    have h₆ := d1_triangle (r.f (x ⊓ y)) (r.f (a ⊓ b)) (r.f x ⊓ r.f y)
    rw [← h a ha b hb] at h₃
    rw [d1_comm a] at h₄
    rw [d1_comm b] at h₅
    linarith
  refine ⟨fun c x _ => r.smul c x, fun x hx y hy => ?_⟩
  have e : dist (r.fil x) (r.fil y) = dist x y := by
    simp only [Fil.dist_def, Fil.ell, ValLat.rel, LengthPreservingMonotoneMap.fil_step, ← k _ (hx _) _ (hy _), ← k _ (hy _) _ (hx _), r.hv]
  exact ⟨e, map_box r.lip r.smul e⟩

def _root_.HeightLimitLattices.FamSys.push {Sel : Type} {X : Type} {Y : Type} {Y' : Type v} [MetricSpace X] [Hadamard X] [HCone X]
    [MetricSpace Y] [Hadamard Y] [HCone Y] [MetricSpace Y'] [Hadamard Y'] [HCone Y'] {K : Set X} (φ : FamSys Sel K Y)
    {K' : Set Y} (h0 : (0 : Y) ∈ K') (hK : ∀ y, φ.In y → φ.fam y ∈ K') {f : Y → Y'} (hf : IsoOn K' f) : FamSys Sel K Y' where
  In := φ.In
  fam y := f (φ.fam y)
  const := φ.const
  mem := φ.mem
  box y z a b := ⟨(φ.box y z a b).1, by rw [(φ.box y z a b).2, (hf.2 _ (hK _ a) _ (hK _ b)).2]⟩
  smul c y a := ⟨(φ.smul c y a).1, by rw [(φ.smul c y a).2, hf.1 c _ (hK _ a)]⟩
  dist_le y z c a b h := by rw [(hf.2 _ (hK _ a) _ (hK _ b)).1]; exact φ.dist_le y z c a b h
  le_dist y z c a b h := by rw [(hf.2 _ (hK _ a) _ (hK _ b)).1]; exact φ.le_dist y z c a b h
  ip_eq y z c a b h := by
    have f0 : f 0 = 0 := by simpa using hf.1 0 0 h0
    rw [← φ.ip_eq y z c a b h]
    simp only [ip, nrm]
    rw [← f0, (hf.2 _ (hK _ a) _ (hK _ b)).1, (hf.2 _ (hK _ a) _ h0).1, (hf.2 _ (hK _ b) _ h0).1]

theorem families_along_all_choices : ConeLatticeDataStatement := by
  intro 𝒰 T _ N _ U P _ _ g hU
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨N', _, ⟨UF⟩⟩ := RkLat.exists_ultra' 𝒰 (MeanLengthFamily P T) C (hC.mono fun j a => ((diag P T j).hv ⊤).trans_le a)
  have cn := g.cn U
  have cn' := (g.fam P).cn UF
  have cst : ∀ x, (∃ z, Rep (P := P) U z fun _ => x) ∧ famL U UF (fun _ => x) = (um U UF (diag P T)).fil x := fun x => by
    obtain ⟨z, ui, rfl⟩ := lim_surj U hU x
    obtain ⟨a, b⟩ := ultraproductMap_lim U UF (diag P T) ui
    have r : Rep (P := P) U (fun j _ => z j) fun _ => U.lim z := ⟨a, fun _ => ⟨ui, rfl⟩⟩
    exact ⟨⟨_, r⟩, (r.fam UF).trans b.symm⟩
  let φ : FamSys (∀ j, P j) (St (g.K U)) (Fil N') :=
    { In := fun y => (∃ x, Rep U x y) ∧ (∀ p, y p ∈ St (g.K U)) ∧ famL U UF y ∈ St ((g.fam P).K UF)
      fam := famL U UF
      const := fun x hx => ⟨(cst x).1, fun _ => hx, by
        rw [(cst x).2]
        refine St_map _ ?_ hx
        rintro _ ⟨z, c, rfl, hz⟩
        exact ⟨_, c, (ultraproductMap_class _ _ _ _).symm, hz.mono fun j a _ => a⟩⟩
      mem := fun _ h => h.2.1
      box := by
        rintro y z ⟨⟨a, ha⟩, y₁, y₂⟩ ⟨⟨b, hb⟩, z₁, z₂⟩
        have e : tf (fun j p => a j p ⊞₂ b j p) = fun j => tf a j ⊞₂ tf b j := funext fun _ => FamT.box_toFil _ _
        obtain ⟨u, l⟩ := UF.lim_box ha.1 hb.1
        have r : Rep U (fun j p => a j p ⊞₂ b j p) fun p => y p ⊞₂ z p := ⟨e ▸ u, fun p => by
          beta_reduce; rw [← (ha.2 p).2, ← (hb.2 p).2]; exact U.lim_box (ha.2 p).1 (hb.2 p).1⟩
        have q : famL U UF (fun p => y p ⊞₂ z p) = famL U UF y ⊞₂ famL U UF z := by
          rw [r.fam UF, ha.fam UF, hb.fam UF, e, l]
        exact ⟨⟨⟨_, r⟩, fun p => cn.2.2 _ (y₁ p) _ (z₁ p), q ▸ cn'.2.2 _ y₂ _ z₂⟩, q⟩
      smul := by
        rintro c y ⟨⟨a, ha⟩, y₁, y₂⟩
        have e : tf (fun j p => c • a j p) = fun j => c • tf a j := funext fun _ => toFil_smul _ _
        obtain ⟨u, l⟩ := UF.lim_smul ha.1 (t := fun _ => c) tendsto_const_nhds
        have r : Rep U (fun j p => c • a j p) fun p => c • y p := ⟨e ▸ u, fun p => by
          beta_reduce; rw [← (ha.2 p).2]; exact U.lim_smul (ha.2 p).1 (t := fun _ => c) tendsto_const_nhds⟩
        have q : famL U UF (fun p => c • y p) = c • famL U UF y := by rw [r.fam UF, ha.fam UF, e, l]
        exact ⟨⟨⟨_, r⟩, fun p => cn.2.1 c _ (y₁ p), q ▸ cn'.2.1 c _ y₂⟩, q⟩
      dist_le := by
        rintro y z c ⟨⟨a, ha⟩, -⟩ ⟨⟨b, hb⟩, -⟩ h
        rw [ha.fam UF, hb.fam UF]; exact ha.dist_le UF hb h
      le_dist := by
        rintro y z c ⟨⟨a, ha⟩, -⟩ ⟨⟨b, hb⟩, -⟩ h
        rw [ha.fam UF, hb.fam UF]; exact ha.le_dist UF hb h
      ip_eq := by
        rintro y z c ⟨⟨a, ha⟩, -⟩ ⟨⟨b, hb⟩, -⟩ h
        rw [ha.fam UF, hb.fam UF]; exact ha.inner_lim_eq_of_forall_inner_eq UF hb h }
  refine ⟨{ N := N', UF := UF, φ := φ, low := fun _ h => h.2.2, rep := fun _ h => h.1.imp fun _ r => ⟨r, r.fam UF⟩
            const := fun x => (cst x).2, mv := ?_
            red₀ := fun W _ r h => ⟨φ.push cn'.1 (fun _ h => h.2.2) (isoOn_red r h), rfl, fun _ => rfl⟩
            red₁ := fun W _ r h => ⟨φ.push cn'.1 (fun _ h => h.2.2) (isoOn_red r h), rfl, fun _ => rfl⟩ }⟩
  rintro e y ⟨⟨a, ha⟩, y₁, y₂⟩ he
  obtain ⟨u, l⟩ := ultraproductMap_lim UF UF (famV e) ha.1
  have r : Rep U (fun j p => (e j p).fil (a j p)) fun p => (um U U fun j => e j (p j)).fil (y p) := ⟨u, fun p => by
    beta_reduce; rw [← (ha.2 p).2]
    exact (ultraproductMap_lim U U (fun j => e j (p j)) (ha.2 p).1).imp_right Eq.symm⟩
  have q : famL U UF (fun p => (um U U fun j => e j (p j)).fil (y p)) = (um UF UF (famV e)).fil (famL U UF y) := by
    rw [r.fam UF, ha.fam UF, l]; rfl
  refine ⟨⟨⟨_, r⟩, fun p => St_map _ ?_ (y₁ p), q ▸ St_map _ ?_ y₂⟩, q⟩
  · rintro _ ⟨z, c, rfl, hz⟩
    obtain ⟨c', h⟩ := he c
    exact ⟨_, c', (ultraproductMap_class _ _ _ _).symm, (hz.and h).mono fun j a => a.2 _ _ a.1⟩
  · rintro _ ⟨z, c, rfl, hz⟩
    obtain ⟨c', h⟩ := he c
    exact ⟨_, c', (ultraproductMap_class _ _ _ _).symm, (hz.and h).mono fun j a p => a.2 _ _ (a.1 p)⟩

end Gr
end HeightLimitLattices
