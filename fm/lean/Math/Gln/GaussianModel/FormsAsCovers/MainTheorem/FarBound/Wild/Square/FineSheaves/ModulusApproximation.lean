import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.KernelQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.AmpleDegreeThinness

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Transport Long
open Transport.Frame hiding turns_of_rk
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Rate.Fast (abs_proj mass_le_two_mul)
open Language.Thick (coh len_coh)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)
open Robustness.Ranks (cohMap IsWindow)
open Grand.Limit (Divisors IsConvex)
open Fibres.Polytope.Along (IsSlim Tamed)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {σ : Stability (Y.Cx H)}

variable (Y H) in
def units : Submonoid (Y.all.Alg H) := ⟨⟨injective Y H, mul_mem_injective⟩, 0, 1, Y.all.one le_rfl, isUnit_one, Tests.Filtration.of_one⟩

theorem mem_units (θ) (m : θ ∈ Y.all.deg H 0) (θ') (_ : θ' ∈ Y.all.deg H 0) (e : θ * θ' = 1) (e' : θ' * θ = 1) : θ ∈ units Y H :=
  ⟨0, _, Tests.Filtration.value_mem m, (Units.isUnit ⟨θ, θ', e, e'⟩).map Y.all.value, Tests.Filtration.of_value m⟩

theorem map_mem_units : ∀ s ∈ units Y H, (evenMoves Y H).map s ∈ units Y H := by
  rintro _ ⟨g, s, m, u, rfl⟩
  exact ⟨g, _, Y.toEven_mem m, u.map Y.toEven, ((Y.evenMap H).alg_of m).symm⟩

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_floor [NeZero d] : ∃ K ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∃ c > 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H⦄ ⦃h v : Deg H⦄ ⦃t D⦄ ⦃E : Y.Cx H⦄
    ⦃θ ρ a A ε m M : ℝ⦄, X.IsBig H → IsUnder X h v → AreSmall X.self D (δ • h) → θ ∈ Set.Ioc 0 δ → 0 ≤ a → Caps X t D h v (θ⁻¹ * √·) a → Tamed X t D h ⟨h, 1, le_rfl⟩ A ε →
    IsFine D (K • h) E → m ∈ Set.Ioc 0 M → size h E ≤ m → (∀ y ∈ Set.Ioc 0 1, thinAt h y E ≤ y * M) → thin (injective Y H) h (θ • v) E ≤ ρ →
      |value t E| ≤ c * (a * m + A * (ρ + θ * m) + ε * M) := by
  obtain ⟨p⟩ := price_nonempty_reductionData d
  obtain ⟨b, o, N, -, -, window⟩ := Robustness.Ranks.exists_window d d.lt_succ_self
  obtain ⟨W, window, W0⟩ := ((window p.C).and (eventually_gt_atTop 0)).exists
  have C1 := p.big.1.1; have c1 := p.one_le; have k₁ := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d (N + o); have := slope_pos d; have := pi_gt_d2
  have cut0 : 0 ≤ cutCostErrorConstant d p.C := le_trans (by positivity) (mul_sq_le_cutConstant_for_cost C1)
  have greedy0 : 0 ≤ greedyCostConstant d p.C := by rw [greedyCostConstant_def]; positivity
  obtain ⟨c₁, e₁⟩ : ∃ c, c = 2 * p.C * (W * cost d (N + o) * (1 + cost d 1) + p.C * Frame.slope d) := ⟨_, rfl⟩
  obtain ⟨c₂, e₂⟩ : ∃ c, c = greedyCostConstant d p.C + (cutCostErrorConstant d p.C + 1) * (2 * (1 + cost d 1)) := ⟨_, rfl⟩
  obtain ⟨z₁, z₂⟩ : 0 < c₁ ∧ 0 < c₂ := by rw [e₁, e₂]; constructor <;> positivity
  obtain ⟨c, l⟩ := ({1, p.c * (p.c * c₁), p.c * ((2 + cost d 1) * 2 * (p.c * c₂)), p.c * ((2 + cost d 1) * 2 * (p.c * (2 * cutCostErrorConstant d p.C)))} : Finset ℝ).exists_le
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at l
  have K1 : (1 : ℝ) ≤ N + o + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨_, K1, _, p.pos, c, by linarith only [l.1], fun P _ X Y H h v t D E θ ρ a A ε m M big under small ⟨θ0, θδ⟩ a0 caps prior wide ⟨m0, mM⟩ le linear floor => ?_⟩
  have am : IsAmple (Y.all.rich H) h := under.top
  have θ1 := θδ.trans p.small.2; have M0 := m0.trans_le mM; have ρ0 := (thin_nonneg ..).trans floor
  have tiny : p.C * θ ≤ 1 / 100 := by grw [p.big.1.2, θδ, p.le]; field_simp; rfl
  have fine : IsFine D h E := wide.of_subset fun _ e => Dom.of_le (x := 1) e.nef e.congr K1
  obtain ⟨σ, L⟩ := p.lab big am Y
  obtain ⟨z, f⟩ := L.sharp
  have w := window ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ (moves Y H) f
  obtain ⟨x, ⟨x0, x1⟩, n, T, I, Z, j, ext, ker, narrow, ⟨iso⟩, ⟨u, unit, mem, rank⟩, good⟩ := exists_greedy (evenMoves Y H) f (U := units Y H) mem_units map_mem_units
    θ0 (under.dom θ0.le) tiny (f.narrow fine.regular) m0 le (η := (m / M) ^ 2) (by positivity) (d.succ • h + -(o • h))
  obtain ⟨hl, thins, γ, neat⟩ : letI F := ((evenMoves Y H).on 0).obj^[n] E; (∀ a j, F.obj.hl a j = E.obj.hl a j) ∧
      (∀ g, thin (injective Y H) h g F ≤ thin (injective Y H) h g E) ∧ ∃ γ, IsNearlyRegularComplex (Y.all.rich H) (translatedDefects Y H γ D) ((1 - p.δ) • h) 0 F := by
    clear ext iso
    induction n with
    | zero => exact ⟨fun _ _ => rfl, fun _ => le_rfl, 1, neat_translatedDefects_one₂ (fine.isNearlyRegularComplex_of_isFine small (Dom.refl (am.smul p.pos).nef).congr)⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨fun _ _ => by rw [Rate.Moves.homologyLength_on_obj, add_zero, ih.1], fun _ => (thin_moved ..).trans (ih.2.1 _), _, 
        neat_translatedDefects_moved (Y := Y) small (am.smul p.pos).nef ih.2.2.choose_spec⟩
  have start := (turns_of_rk (σ := σ) (F := ((evenMoves Y H).on 0).obj^[n]) (ε := 1 / 100) (by norm_num) (by linarith)
    fun θ E => Function.Iterate.rec (σ.rk θ · = σ.rk θ E) rfl (fun _ => (f.rk_on ..).trans) n).between (f.narrow fine.regular)
  generalize ((evenMoves Y H).on 0).obj^[n] E = F at *
  have chi : F.obj.chi = E.obj.chi := funext fun _ => by simp only [Large.chi, hl]
  have size : size h F ≤ m := by simpa only [size_eq_sum, Tests.Mods.row, fun a => funext (hl a)] using le
  have dom : Dom (Y.all.rich H) (θ • h) (x • θ • v) := Dom.of_le (x := x * θ) am.nef (under.dom (mul_nonneg x0 θ0.le)).congr (mul_le_of_le_one_left θ0.le x1)
  have rows {n : ℕ} (l : n ≤ N) : Dom (Y.all.rich H) ((N + o : ℝ) • h) (n • h + -(o • h)) :=
    (Dom.of_abs (x := n - o) (y := N + o) am.nef ((abs_sub ..).trans (by simpa))).congr
  have short : Transport.size h T ≤ c₁ * (ρ + θ * m) := by
    have same (a j) : Z.obj.hl a j = E.obj.hl (a + x • θ • v) j := (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso iso.symm) a j).trans (by simp [hl])
    have key := proj_le_of_row w j narrow.mono (((f.turns θ0.le dom).between start).of_iso iso).mono fun n i =>
      Regular.irreg (A := Y.all.rich H) (fun g k j ne => (same ..).trans (wide.regular (k.add (dom.of_le am.nef θ1)).congr j ne)) (rows (mem_Icc.1 i).2)
    have lost := (isoError_le_lossAt 0 ..).trans (cost_lossAt_le_const_mul_loss am.nef (rows (w.order.2.1.trans w.order.2.2)) (x • θ • v) u E)
    have e : θ • v - x • θ • v = ((1 - x) * θ) • v := by module
    have pos := mul_nonneg (sub_nonneg.2 x1) θ0.le
    grw [loss_le_thin (U := injective Y H) unit mem, thin_le_thin (g := θ • v) am.nef (e ▸ Divisors.smul_mem pos under.1.nef)
      (e ▸ Dom.of_le am.nef (under.dom pos) (by nlinarith only [x0, θ0, θ1])), floor, isoError, ← len_nonneg (kernel _), len_cokernel, len_coh, ← same, ← len_coh, rank] at lost
    rw [zero_add] at lost
    have slow := (abs_le.1 (abs_tw_le am (σ.proj_additive (-(1 / 10))) (by positivity) (fun X => (abs_proj ..).trans (f.mass_le X)) θ0.le θ1 dom F)).1
    grw [size] at slow
    grw [f.le_mass, mass_le_two_mul (θ := -(1 / 10)) ker.mono, show σ.proj (-(1 / 10)) T ≤ W * (cost d (N + o) * ((1 + cost d 1) * ρ)) + p.C * Frame.slope d * (θ * m) by
      replace key := key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left lost W0.le)); linarith only [key, slow, σ.proj_additive (-(1 / 10)) ext,
        (σ.proj_additive (-(1 / 10))).iso iso], e₁, ← sub_nonneg]
    ring_nf; positivity
  have cut := f.cut (moves Y H) (θ := -1) ext ker.below.mono narrow.above.mono
  have rest := cut.third ext
  have old : IsSlim h ⟨h, 1, le_rfl⟩ _ T := IsSlim.below (m := M) ⟨isUnder_self am, size.trans mM, fun y i =>
    ((thins _).trans (linear y i)).trans ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (Fibres.Polytope.Along.Modulus.le _ i) M0.le))⟩ am.nef cut
  have new : IsSlim h ⟨v, θ⁻¹, (one_le_inv₀ θ0).2 θ1⟩ (c₂ * m) I := by
    have top : Transport.size h I ≤ (cutCostErrorConstant d p.C + 1) * m := by grw [← size, ← rest.size, one_mul]
    refine ⟨under, by grw [top, e₂, ← sub_nonneg]; ring_nf; positivity, fun y ⟨y0, y1⟩ => ?_⟩
    have root : y ≤ √y := le_sqrt_of_sq_le (by nlinarith only [y0, y1])
    have more : y ≤ θ⁻¹ * y := le_mul_of_one_le_left y0.le ((one_le_inv₀ θ0).2 θ1)
    dsimp only
    have one := (one_le_inv₀ θ0).2 θ1
    have w0 : 0 ≤ m * (θ⁻¹ * √y) := by positivity
    have up : m * (θ⁻¹ * y) ≤ m * (θ⁻¹ * √y) := by gcongr
    have b₁ : greedyCostConstant d p.C ≤ c₂ := e₂ ▸ le_add_of_nonneg_right (by positivity)
    have b₂ : (cutCostErrorConstant d p.C + 1) * (2 * (1 + cost d 1)) ≤ c₂ := e₂ ▸ le_add_of_nonneg_left greedy0
    rw [mul_assoc]
    obtain half | half := le_total 2⁻¹ (θ⁻¹ * y)
    · refine (thin_le_size (E := I) am under ⟨y0.le, y1⟩).trans ((mul_le_mul_of_nonneg_left top (by positivity)).trans (le_of_eq_of_le (by ring)
        (mul_le_mul b₂ ((mul_le_mul_of_nonneg_left half m0.le).trans up) (by positivity) z₂.le)))
    refine thin_le_of (by positivity) fun s unit mem => ?_
    obtain low | low := le_total ((m / M) ^ 2) (θ⁻¹ * y)
    · have := good _ ⟨low, half⟩ s unit
      rw [smul_smul, mul_right_comm, inv_mul_cancel₀ θ0.ne', one_mul] at this
      exact (this mem).trans (mul_le_mul b₁ ((mul_comm ..).trans_le up) (by positivity) z₂.le)
    have less : y * M ≤ m * (θ⁻¹ * √y) := calc
      _ = √y * M * (1 * √y) := by rw [one_mul, mul_right_comm, mul_self_sqrt y0.le]
      _ ≤ _ := by gcongr; exact (le_div_iff₀ M0).1 ((sqrt_le_left (by positivity)).2 (more.trans low))
    have old := (loss_le_thin (h := h) (X := F) unit mem).trans ((thins _).trans ((Robustness.Hodge.thin_le_thinAt (Y := Y) am.nef (under.dom y0.le) (by linarith only [more, half]) E).trans
      (mul_le_mul_of_nonneg_left ((linear y ⟨y0, y1⟩).trans less) (by positivity))))
    refine (one_mul _).ge.trans ((rest.loss s y0.le y1 (under.dom y0.le)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right b₂ w0)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [old, less, mul_le_mul_of_nonneg_left (size.trans mM) y0.le, mul_nonneg k₁.le w0]) (by positivity)
  obtain ⟨A0, ε0⟩ := prior.nonneg
  have first := L.round t (r := A * (p.c * (c₁ * (ρ + θ * m))) + ε * ((2 + cost d 1) * 2 * (p.c * (2 * cutCostErrorConstant d p.C * M)))) small subset_rfl neat
    ⟨.sub .base ext narrow.above.mono, ker.mono⟩ (by simp) (old.thick am) (by positivity) fun F fine k =>
      (prior.le fine (old.within (by positivity) k)).trans (by grw [k.small, short])
  have second := L.round t (r := a * ((2 + cost d 1) * 2 * (p.c * (c₂ * m)))) small subset_rfl neat ⟨.quot .base ext ker.below.mono, narrow.mono⟩ (by simp) (new.thick am)
    (by positivity) fun F fine k => have s := new.within (by positivity) k; caps fine ⟨by positivity, s.2, s.3⟩ trivial
  grw [show value t E = value t F from congrArg t chi.symm, additive_value t ext, abs_add_le, first, second]
  linarith only [mul_le_mul_of_nonneg_right l.2.1 (show 0 ≤ A * (ρ + θ * m) by positivity), mul_le_mul_of_nonneg_right l.2.2.1 (mul_nonneg a0 m0.le),
    mul_le_mul_of_nonneg_right l.2.2.2 (mul_nonneg ε0 M0.le)]

end FormsAsCovers.Summit.Far.Fine
