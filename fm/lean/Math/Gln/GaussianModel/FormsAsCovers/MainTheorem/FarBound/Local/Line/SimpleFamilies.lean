import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameArrows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.PencilLifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.PolarisationRounding

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open Lift.Worlds (ruleOf)
open Words (Lat)
open scoped Grand.GradedComplexes

variable {P P' ι V K Φ N κ B G : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n L : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {h : Deg H'} {T : ℕ+} {δ η C : ℝ} {A : Subring Φ} [Fintype κ]

local notation "𝐀" => X'.self.all.rich H'

theorem spaces_ops (W : Words.Pair N 𝒱) (ω : G → Module.End 𝒱.R N) : (fun g => onPairs W W (ω g)) = (W.ops ω).spaces.e := funext fun g => by
  by_cases m : ω g ∈ W.ring
  · exact ObjectProperty.hom_ext _ (Sends.hom_eq ⟨m.1, m.2⟩ (ModuleCat.ofHom (W.act (ω g))) fun v => (Words.Pair.act_cls m v).symm)
  exact (dite_eq_right fun k => m ⟨k.1, k.2⟩).trans ((congrArg Lift.Worlds.spaceMap (show W.act (ω g) = 0 from dite_eq_right m)).trans Lift.Worlds.spaceMap_zero).symm

theorem kills_pair {M : Lat Λ} (t : Λ.IsTame A) {x : Submonoid.center Φ} (k : M.hi ≤ M.lo.comap (M.φ x)) : (M.pair t).hi ≤ (M.pair t).lo.comap (M.φ x) :=
  closure_le_comap (QuaternionForms.Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (times_le.2 fun a m v i => Submodule.mem_comap.2 <|
    Set.mem_of_eq_of_mem congr($((Commute.map (Submonoid.mem_center_iff.1 x.2 a) M.φ).eq.symm) v) (mem_times m (k i)))))

variable {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray n deg (k.mid h) F) {𝒰 : Set (Lift.Chart (X'.self.all.rich H'))}
  {ξ : Frac (X'.self.all.rich H') → Submonoid.center Φ}

variable (n f h F 𝒰 ξ) in
structure AreLocal : Prop where
  small : ∀ c ∈ 𝒰, Dom 𝐀 ((n : ℝ)⁻¹ • h) c.u.g
  mem {q : Frac 𝐀} : q.1 ∈ 𝒰 → ∃ c, (ξ q).1 ∈ Λ.sec c
  ratio {q : Frac 𝐀} : q.1 ∈ 𝒰 → ∀ v w t t', F.act v w (t * f.low H' (q.1.s q.2).x * t') = ξ q * F.act v w (t * f.low H' q.1.u.x * t')

variable (T) in
def Ray.weight (j : ℕ) : ℝ := f.lines.share T (j • h) * ‖F.act (ρ.row j) (ρ.row j) 1‖

namespace HasPencils
variable [Grand.Variety.Serves K Φ] (p : HasPencils ι d d' L n C) (far : (numbers d').N < L) (long : IsLong n k h T δ) {α : Type*} {l : Filter α} {M : α → Lat Λ} {𝓐 : Set (Subring Φ)}
  (deep : Lat.IsDeep l M 𝓐) (charts : AreLocal n f h F 𝒰 ξ) {parts : κ → Lift.Worlds.Part (X'.self.all.rich H')} (w : κ → B → ℤ) {a : ℕ → ℝ} {𝒩 : Set (Frac (X'.self.all.rich H'))}
  (sums : Sums L h 𝒰 parts a 𝒩) (nil : ∀ᶠ i in l, ∀ q ∈ 𝒩, q.1 ∈ 𝒰 ∧ ∃ j : ℕ, (M i).hi ≤ (M i).lo.comap ((M i).φ (ξ q ^ j)))
include p far long deep charts sums nil

theorem eventually_weighs (t : Λ.IsTame A) (mem : A ∈ 𝓐) (ψ : Φ →+* Φ) (le : F.ring ≤ A.comap ψ) (copy : ∀ x, ∃ γ : GaussianFoundations.Laurent.Sym, ψ x = γ • x) (pos : 0 < η) :
    ∀ᶠ i in l, letI m := (M i).base.space.len
    Weighs (pencilLiftConstant κ d' L a * (C * (δ / (T : ℕ) * m + η))) ((∑ j ∈ Ico 1 L, a j * ρ.weight T j) * m) (ρ.weight T 1 * m) parts w ((M i).ops t (ψ <| ρ.arrow T ξ ·)) := by
  obtain ⟨s, round⟩ := p ρ long
  have fix (x : Submonoid.center Φ) : ψ x = x := (copy x).elim fun γ e => e.trans (FormsAsCovers.Near.Lift.fixed_of_central x.2 γ)
  have norm x : ‖ψ x‖ = ‖x‖ := (copy x).elim fun γ e => by simp [e]
  filter_upwards [s.eventually_all.2 fun x _ => eventually_generic t deep mem (le x.2) pos, nil] with i all nil
  obtain ⟨Q, q⟩ := round (𝒰 := 𝒰) (ξ := ξ) (m := (M i).base.space.len) (η := η) (isWord_pair t (M i) ψ le) ENNReal.toReal_nonneg
    (fun x m => by simpa only [IsGeneric, norm, Words.Pair.len_eq] using! all x m) ⟨fun {q} m => by
      have := (M i).mem_ring t (.inr ⟨charts.mem m, fun a _ => (Submonoid.mem_center_iff.1 (ξ q).2 a).symm⟩)
      rw [RingHom.comp_apply, fix]; exact ⟨this.1, this.2⟩, charts.ratio⟩ charts.small
  simp only [sum_mul, mul_assoc (a _)]
  exact sums.weighs w (x := (ρ.weight T · * (M i).base.space.len)) far (sums.has q.inv fun x m => (nil x m).2.imp fun j k => q.nil (nil x m).1
    (by rw [RingHom.comp_apply, show ψ (ξ x ^ j) = _ from fix (ξ x ^ j)]; exact kills_pair t k)) (spaces_ops ((M i).pair t) (fun s => (M i).φ (ψ (ρ.arrow T ξ s))) ▸ q.carries.some) fun j m =>
      ⟨le_of_add_le_of_nonneg_left (q.reg j m) (kerLen_nonneg ..), by simpa only [Ray.weight, mul_assoc] using q.len j (Ico_subset_Icc_self m)⟩

theorem eventually_simple {Y : Words.Layout G (Lift.Sym 𝐀) B} (σ : Words.Setup Λ Y) (frame : σ.frame = F.ring) (arrow : σ.arrow = ρ.arrow T ξ) (mem : F.ring ∈ 𝓐) {j : ℕ}
    (rings : ∀ s ⊆ range j, s.sup σ.ring ∈ 𝓐) {c : NNReal} (eq : c = ∑ j ∈ Ico 1 L, a j * ρ.weight T j) {m} (bound : ∀ᶠ i in l, (M i).base.space.len ≤ m)
    (pos : 0 ≤ C ∧ 0 < η) (lt : pencilLiftConstant κ d' L a * C * (δ / (T : ℕ) * m) < η) : ∀ᶠ i in l, σ.Simple (ruleOf parts w) η c (3 * (ruleOf parts w).C) j (M i) := by
  obtain ⟨γ, γ0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (pencilLiftConstant κ d' L a * C)
  filter_upwards [(range j).powerset.eventually_all.2 fun s k => (deep.tight (rings s (mem_powerset.1 k)) pos.2).and (s.eventually_all.2 fun m i =>
    p.eventually_weighs ρ far long deep charts w sums nil (σ.rings s).tame (rings s (mem_powerset.1 k)) (QuaternionForms.moveHom (σ.J m))
      (fun y k => s.le_sup (f := σ.ring) i (σ.moved m y (frame.ge k))) (QuaternionForms.exists_move_eq _) γ0), deep.tight (frame ▸ mem) pos.2, bound,
    p.eventually_weighs ρ far long deep charts w sums nil σ.tame (frame ▸ mem) (.id _) frame.ge (fun _ => ⟨1, by simp⟩) γ0] with i many tight bound one
  have le : pencilLiftConstant κ d' L a * (C * (δ / (T : ℕ) * (M i).base.space.len + γ)) ≤ η := by
    have := zero_le_one.trans (one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a); have := pos.1; have := long.mem.1
    grw [bound]; linarith only [small]
  have near := abs_le.1 (one.near.trans le)
  refine ⟨fun s k => (many s (mem_powerset.2 k)).1, tight, ?_, ?_, fun s k m i => ?_⟩
  · rw [arrow, eq]; exact sub_le_iff_le_add'.1 near.2
  · rw [arrow, eq]; exact sub_le_comm.1 (abs_sub_le_iff.1 (one.near.trans le)).2
  have q := (many s (mem_powerset.2 k)).2 m i
  simp only [σ.arr, arrow]; exact q.ruleCondition.weaken (by positivity) ((abs_nonneg _).trans q.near) le_rfl le

end HasPencils

variable (n k h δ 𝒰) in
structure IsNearlyFlat (θ : ℝ) (g : Deg H') : Prop where
  mem : θ ∈ Set.Icc 0 δ
  small : Dom 𝐀 h ((n * θ) • k.ends) ∧ ((n * θ) • k.ends).1 ≤ h
  nef : g ∈ (𝐀).nef
  near : ∃ y ∈ Submonoid.closure (Lift.Chart.u '' 𝒰), 0 ≤ (g - y.g).1 ∧ (n • (g - y.g)).1 ≤ (θ • k.ends).1

variable (ι d d' n C) in
def HasWalls : Prop := ∀ {P P' V K Φ : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {k : f.lines.Fits H H'} {Λ : Degrees K Φ} {deg : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {h T δ} (ρ : Ray n deg (k.mid h) F), IsLong n k h T δ → ∃ s : Finset F.ring,
  ∀ {𝒱 N} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {φ} {W : Words.Pair N 𝒱} {𝒰 ξ m η θ g 𝒦}, IsWord F φ W → 0 ≤ m ∧ 0 ≤ η → (∀ x ∈ s, IsGeneric φ W m η x) →
    Ray.Acts f F φ W 𝒰 ξ → (∀ c ∈ 𝒰, Dom (X'.self.all.rich H') ((n : ℝ)⁻¹ • h) c.u.g) → IsNearlyFlat n k h δ 𝒰 θ g → (∀ w ∈ 𝒦, Dom (X'.self.all.rich H') g (Form.g w)) →
    (∀ Q : (X'.self.all.axes H').Mod 𝒱.R, Lift.Inv 𝒰 Q → (∀ ⦃q : Frac _⦄ ⦃j : ℕ⦄, q.1 ∈ 𝒰 → W.hi ≤ W.lo.comap (φ (ξ q ^ j)) → Grand.GradedComplexes.Kills (q.1.s q.2 ^ j) (𝟙 Q.obj)) →
      ∀ w ∈ 𝒦, Grand.GradedComplexes.Kills (equation X'.self.all (θ • k.ends) * w) (𝟙 Q.obj)) →
    ∃ Q, Inside Q h (C * (δ / (T : ℕ) * m + η)) (C * (m + η)) 𝒰 𝒦 (W.ops (φ <| ρ.arrow T ξ ·)).spaces.e

set_option maxHeartbeats 800000 in
variable (ι d d') in
theorem eventually_walls : ∃ C ≥ 0, ∀ᶠ n in atTop, HasWalls ι d d' n C := by
  obtain ⟨K, big⟩ := exists_gt (d' + 2 + (numbers d').b + (numbers d').N)
  have wide := (numbers d').wide.1
  obtain ⟨M, M0, inside⟩ := ((eventually_gt_atTop 0).and (exists_inside d' K (by rw [mem_Icc]; omega))).exists
  obtain ⟨C, C0, pencils⟩ := eventually_pencils ι d d' (L := K + wallRows d' M + 1) (by rw [mem_Icc]; omega)
  obtain ⟨A, A0, cost'⟩ : ∃ A ≥ (0 : ℝ), A = (1 + M * wallCostConstant d') * (C + 2 * Fintype.card ι) := ⟨_, by positivity, rfl⟩
  obtain ⟨B, B0, first, second⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (C + A)).and (eventually_ge_atTop (cost d' 1 * (d' + 1) * (1 + (C + 2 * A)))))).exists
  refine ⟨B, B0, (pencils.and (eventually_ge_atTop (wallRows d' M * M + M + K))).mono fun n p => ?_⟩
  obtain ⟨p, far⟩ := p
  intro P P' V K' Φ _ _ _ _ _ _ _ X X' f H H' k Λ deg F h T δ ρ long
  refine (p ρ long).imp fun s round => ?_
  intro 𝒱 N _ _ φ W 𝒰 ξ m η θ g 𝒦 w ⟨m0, η0⟩ all acts small flat dom kills
  obtain ⟨⟨Q, q⟩, y, mem, pos, less⟩ := And.intro (round w m0 all acts small) flat.near
  have nef := long.ample.nef; have θ0 := flat.mem.1
  have n2 : (2 : ℝ) ≤ n := by norm_cast; omega
  have n0 := two_pos.trans_le n2
  have M1 : (0 : ℝ) < M := Nat.cast_pos.2 M0
  have e0 : 0 ≤ δ / (T : ℕ) * m + η := by have := long.mem.1; positivity
  have e1 : δ / (T : ℕ) * m + η ≤ m + η := by grw [div_le_one_of_le₀ long.mem.2 (by simp), one_mul]
  have e2 : θ / (T : ℕ) * m ≤ δ / (T : ℕ) * m + η := by grw [flat.mem.2, ← η0, add_zero]
  generalize δ / (T : ℕ) * m + η = e at q e0 e1 e2 ⊢
  have sum {a b} (u : Dom (X'.self.all.rich H') ((n : ℝ)⁻¹ • h) a) (v : Dom (X'.self.all.rich H') g b) : Dom (X'.self.all.rich H') ((M : ℝ)⁻¹ • (h + M • g)) (a + b) :=
    ((u.of_le nef (inv_anti₀ M1 (Nat.cast_le.2 (by omega)))).add v).congr (by rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ M1.ne']) rfl
  have whole {a} (u : Dom (X'.self.all.rich H') ((n : ℝ)⁻¹ • h) a) := (u.of_le nef n.cast_inv_le_one).congr (one_smul ..) rfl
  obtain ⟨E, inv, kill, near⟩ := inside (Q := Q) (y := y ^ M) (E := θ • k.ends) (Δ := M • (g - y.g)) (η := (C + 2 * Fintype.card ι) * e) long.ample
    (Lift.nef_of_mem (pow_mem mem M)) (nsmul_mem flat.nef M) (by rw [show (y ^ M).g = M • y.g from rfl]; module) (nsmul_nonneg pos _)
    ⟨by rw [smul_smul]; exact (nsmul_le_nsmul_left pos (by omega)).trans less, fun x => le_of_mul_le_mul_left (b := θ * k.ends.1 x + θ * k.ends.1 x)
      (by linarith only [show n * θ * k.ends.1 x ≤ h.1 x from flat.small.2 x, mul_le_mul_of_nonneg_right n2 (long.nonneg x)]) n0⟩
    ((ObjectProperty.isIso_hom_iff _).2 (q.inv.isIso (pow_mem mem M))) q.inv (fun c i => ⟨whole (small c i), (sum (small c i) (.zero flat.nef)).congr rfl (add_zero _)⟩) fun j i => by
      replace i := Icc_subset_Ico_right (Nat.lt_add_one _) i
      have reg := (q.reg j i).trans (c := (C + 2 * Fintype.card ι) * e) (by gcongr; simp)
      exact ⟨le_of_add_le_of_nonneg_left reg (kerLen_nonneg ..), le_of_add_le_of_nonneg_right reg (Frame.irreg_nonneg ..),
        (q.grow θ0 (whole ((flat.small.1.smul (inv_pos.2 n0).le).congr rfl (by rw [mul_smul, inv_smul_smul₀ n0.ne']))) j i).trans (by grw [e2, add_mul])⟩
  rw [show ((C + 2 * Fintype.card ι) * e + M * (wallCostConstant d' * ((C + 2 * Fintype.card ι) * e)) : ℝ) = A * e by rw [cost']; ring] at near
  have le : C * e + A * e ≤ B * e := by linear_combination e * first
  refine ⟨E, inv, fun w i => kill w ((sum (.zero (PointedCone.smul_mem _ (by positivity) nef)) (dom w i)).congr rfl (zero_add _)) (kills Q q.inv (fun _ _ => q.nil) w i),
    fun j i => (near.irreg j (Icc_subset_Icc_right (by omega) i)).trans (le_of_add_le_of_nonneg_right le (by positivity)), ?_,
    spaces_ops W (φ <| ρ.arrow T ξ ·) ▸ ⟨(near.carries q.carries.some).some.mono le⟩⟩
  have row j (i : j ∈ range (d' + 1)) : Tests.Mods.row E (j • h + h) ≤ (1 + (C + 2 * A)) * (m + η) := by
    replace i : j + 1 ∈ Icc 1 K := by rw [mem_range] at i; rw [mem_Icc]; omega
    have size := le_of_abs_le (q.len _ (Icc_subset_Icc_right (by omega) i))
    grw [(long.within (j := j + 1) (by have := (mem_Icc.1 i).2; omega)).share.2, GaussianFoundations.Laurent.rank_le_one] at size
    have := near.irreg _ i
    rw [← succ_nsmul]; rw [irreg] at this
    linear_combination this + neg_le_of_abs_le (near.len _ i) + size + (C + 2 * A) * e1 + η0
  have := size_tw (K := 1) nef (Dom.of_abs nef (x := -1) (by simp)) ((Shear.tw _ _ h).obj E)
  simp only [size_eq_sum, Tests.Mods.row_tw, neg_one_smul, neg_add_cancel_right] at this ⊢
  have _ := cost_twist_constant_pos d' 1
  grw [this, sum_le_card_nsmul _ _ _ row, ← second]; exact le_of_eq (by simp; ring)

end FormsAsCovers.Summit.Far.Line
