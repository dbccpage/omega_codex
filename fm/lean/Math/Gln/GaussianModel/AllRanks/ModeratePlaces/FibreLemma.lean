import Gln.GaussianModel.AllRanks.ModeratePlaces.ScalarSections
import Gln.GaussianModel.AllRanks.ModeratePlaces.BigUnits

noncomputable section

namespace Grand.Place

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Volume Toric
open GaussianFoundations.Laurent (Op Products)
open _root_.Grand.Count (Scaling Stable)
open scoped Pointwise

variable {Ω Λ : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [World Λ] {k : SubField Ω} [Exact k] {I E C : Type} [AddCommGroup E] [Module ℚ E] {φ : Scaling k}
  {H : Count.Sizes k} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} {R : Val E → ℝ} (U : IsUnits φ H 𝒰 u)
  (𝓢 : Stable φ H 𝒰 d) {m : E → I → Auto Ω}

def row (m : E → I → Auto Ω) (A : Finset E) (n : I) : Finset (Op Ω) := A.image (unitOp <| m · n)

theorem fills_row (h : ∀ ψ, U.Agrees ψ (m ψ)) (A : Finset E) : (U.monos 𝓢).Fills (row m A) A := by
  convert Monos.Fills.finsetSup (s := A) fun ψ _ => Monos.Fills.of_mono (𝓜 := U.monos 𝓢) ⟨_, h ψ, rfl⟩
  · ext; simp [row, unitOp, eq_comm]
  · exact (Set.biUnion_of_singleton _).symm

theorem exists_net (h : ∀ ψ, U.Agrees ψ (m ψ)) (r : IsPolytope R) (o : 0 ≤ R) {τ : ℝ} (p : 0 < τ) : ∃ (A : Finset E) (X : I → Sys Ω) (Z : I → Finset (Op Ω)),
    0 ∈ A ∧ ↑A ⊆ points R ∧ (∀ n, Rep k (X n) (Z n)) ∧ 1 ≤ Z ∧ H.Within 𝒰 X 1 τ ∧ Apt (row m A) Z ∧ (U.monos 𝓢).Fills (row m A * Z) (points R) := by
  classical
  obtain ⟨X, f, s, w⟩ := U.exists_fills 𝓢 r o
  obtain ⟨D, z, e⟩ := exists_digits r o
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt (s / τ) one_lt_two
  obtain ⟨A, a0, e⟩ : ∃ A : Finset E, 0 ∈ A ∧ ↑A + (2 ^ j : ℚ)⁻¹ • points R = points R := by
    clear l
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j i =>
      obtain ⟨A, a0, q⟩ := i
      refine ⟨A + (2 ^ (j + 1) : ℚ)⁻¹ • D, by simpa using Finset.add_mem_add a0 (Finset.smul_mem_smul_finset (a := (2 ^ (j + 1) : ℚ)⁻¹) z), ?_⟩
      rwa [Finset.coe_add, Finset.coe_smul_finset, add_assoc, ← smul_add, e, smul_smul, pow_succ, mul_inv, inv_mul_cancel_right₀ two_ne_zero]
  obtain ⟨Z, rep, one, fill⟩ := f (2 ^ j)⁻¹ (by positivity)
  obtain ⟨g, a⟩ := exists_separatedFamilies_smul Z (row m A)
  refine ⟨A, _, g • Z, a0, e ▸ Set.subset_add_left _ ⟨0, by simpa [mem_points]⟩, fun n => (rep n).copy _, one_le_copy one g, ?_, a.symm,
    e ▸ (fills_row U 𝓢 h A).mul (fill.copy g) a.symm⟩
  refine Eventually.mono ((w (2 ^ j) (by positivity)).flow 𝓢.scales (t := (2 ^ j)⁻¹) (by positivity) (by positivity)) fun n w => ?_
  simpa using w.imp_right (·.trans ((inv_mul_le_iff₀ (by positivity)).2 ((div_le_iff₀ p).1 l.le)))

def Central.Liouville (ρ : Central Λ E) (far : C → Val E) : Prop :=
  ∃ M : ℝ, ∀ {A B : Type} [Fintype A] [Fintype B] (χ : A → B → E) (σ : Λ.Map Unit Unit) (e : A → Λ.Map (B × Unit) Unit) {s t ε : ℝ},
    (∀ x, ∃ a, ∀ b, far x (χ a b) < -1) → HasSize σ.graph s s → (∀ a, HasSize (e a).graph t t) →
    (∀ a, rk (σ - (e a).comp (.tuple fun b => (ρ.auto (χ a b)).1)).range ≤ ε) → rk σ.range ≤ ε + M * (s + Fintype.card A * t)

theorem seesFar (ρ : Central Λ E) {e : SitedFieldEmbedding Ω Λ} (neutral : ∀ {κ : Type} [Finite κ] {X : Ω.Sub κ}, k X → Neutral (e X))
    (mem : Height.mk Λ (e.toPartialFieldEmb ⊤) le_top neutral ∈ H)
    (near : ∀ {ψ a}, U.Agrees ψ a → Tendsto (fun n => disc (InvertibleMatrixClass.emb e (matrixClass (a n))) (matrixClass (ρ.auto ψ))) 𝒰 (𝓝 0)) {N : E → ℝ} {ζ : E} {far : C → Val E}
    (small : ∀ ψ, ρ.Small ψ (N ψ)) (null : ρ.Small ζ 0) (bound : ∀ x ψ, |far x ψ| ≤ N ψ) (zero : ∀ x, seg ζ (far x) = 0) (liouville : ρ.Liouville far) :
    SeesFar (U.numbers 𝓢) d N ζ far := fun M => by
  obtain ⟨L, liouville⟩ := liouville
  obtain ⟨ε, e0, e1, eM, eL⟩ : ∃ ε : ℚ, 0 < ε ∧ (ε : ℝ) < 1 ∧ ε * (M + M) < 1 ∧ L * (16 * ε * (M + M)) < 1 / 4 := by
    have t {f : ℝ → ℝ} {c} (k : Continuous f) (l : f 0 < c) : ∀ᶠ ε : ℚ in 𝓝 0, f ε < c :=
      ((k.comp Rat.continuous_coe_real).tendsto 0).eventually_lt_const (by simpa)
    exact ((t continuous_id one_pos).and ((t (f := (· * (M + M))) (by fun_prop) (by simp)).and
      (t (f := fun ε => L * (16 * ε * (M + M))) (by fun_prop) (by simp)))).exists_gt
  have e0' := Rat.cast_pos (K := ℝ).2 e0
  obtain ⟨θ, t0, move⟩ := exists_move_base 𝓢 (ε := 1 / 4) (by simp)
  refine ⟨θ * ε ^ d / 2, by positivity, ?_⟩
  suffices key : ∀ (P P' : Val E → ℝ) (T : ℕ), IsPolytope P → IsPolytope P' → 0 ≤ P → P ≤ P' → HasWidth N P' (M + M) → 0 < vol (U.numbers 𝓢) (P + T • seg ζ) →
      vol (U.numbers 𝓢) (P' + T • seg ζ) ≤ (1 + θ * ε ^ d / 2) * vol (U.numbers 𝓢) (P + T • seg ζ) → ∃ x, P' (far x) ≤ P (far x) + 2 by
    intro P P' T p p' l w pos le
    obtain ⟨ω, o⟩ := p.nonempty
    have eq {P} (p : IsPolytope P) : Chow.of (P + lin (-ω) + T • seg ζ) = Chow.of (P + T • seg ζ) := by
      rw [add_right_comm, Chow.of_add (by fun_prop) (isToric_lin _), show Chow.of (lin (-ω)) = 0 from Chow.of_unit _, add_zero]
    exact (key (P + lin (-ω)) (P' + lin (-ω)) T (by fun_prop) (by fun_prop) (by simpa [mem_points] using o) (by simpa)
      (w.add (w.imp fun s h => ⟨fun G => by simpa using (o (-G)).trans ((l _).trans (h.1 _)), h.2⟩)) (by rw [Volume.vol, eq p]; positivity)
      (by grw [Volume.vol, Volume.vol, eq p, eq p', le, mul_div_assoc])).imp fun x l => by simp only [Pi.add_apply] at l; linarith
  intro P P' T p p' o l w pos le
  by_contra! apart
  have T0 := nsmul_nonneg (seg_nonneg ζ) T
  have r : IsPolytope (P + T • seg ζ) := by fun_prop
  have r' : IsPolytope (P' + T • seg ζ) := by fun_prop
  obtain ⟨S, sub, beyond⟩ : ∃ S : Finset E, ↑S + points ((ε : ℝ) • (P' + T • seg ζ)) ⊆ points (P' + T • seg ζ) ∧
      ∀ x, ∃ a ∈ S, ∀ b ∈ points (P + T • seg ζ), far x (b - a) < -1 := by
    classical
    obtain ⟨S, a, b⟩ := isPolytope_iff.1 p'
    refine ⟨S.image ((1 - ε) • ·), Set.add_subset_iff.2 (Finset.forall_mem_image.2 fun ψ m χ n G => ?_), fun x => ?_⟩
    · have := n G
      have := T0 G
      simp only [lin_apply, map_add, Val.map_rat, Pi.add_apply, Pi.smul_apply (ε : ℝ), smul_eq_mul, Rat.cast_sub, Rat.cast_one, Pi.zero_apply] at *
      nlinarith [a ψ m G]
    obtain ⟨ψ, m, q⟩ := b (far x)
    obtain ⟨s, k, k'⟩ := w
    refine ⟨_, Finset.mem_image_of_mem _ m, fun χ n => ?_⟩
    replace n : far x χ ≤ P (far x) := by simpa [zero] using n (far x)
    rw [map_sub, Val.map_rat, q]; push_cast
    linarith [apart x, mul_le_mul_of_nonneg_left ((k _).trans ((Multiset.sum_map_le_sum_map _ _ fun ψ _ => bound x ψ).trans k')) e0'.le]
  obtain ⟨τ, τ0, tiny⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / 4 by simp) (L * (7 + S.card * 7))
  obtain ⟨m, m0, agree⟩ : ∃ m : E → I → Auto Ω, m 0 = 1 ∧ ∀ ψ, U.Agrees ψ (m ψ) := by
    classical
    exact ⟨fun ψ => if ψ = 0 then 1 else fun n => (u ψ n).rep, by simp, fun ψ => by dsimp only; split; exacts [‹ψ = 0› ▸ U.agrees_one, U.agrees_rep ψ]⟩
  obtain ⟨A, X, Z, -, inside, rep, one, size, sep, fill⟩ := exists_net U 𝓢 agree r (add_nonneg o T0) τ0
  obtain ⟨A₀, X₀, Z₀, a0, inside₀, rep₀, one₀, size₀, sep₀, fill₀⟩ := exists_net U 𝓢 agree (r'.ratCast_smul e0.le) (smul_nonneg e0'.le (add_nonneg (o.trans l) T0)) τ0
  obtain ⟨m', agree', off⟩ : ∃ m' : E → I → Auto Ω, (∀ ψ, U.Agrees ψ (m' ψ)) ∧ Apt (row m' S) (row m A₀ * Z₀ ⊔ row m A * Z ⊔ Z) := by
    obtain ⟨g, a⟩ := exists_separatedFamilies_smul (row m S) (row m A₀ * Z₀ ⊔ row m A * Z ⊔ Z)
    exact ⟨fun ψ n => Auto.copy (g n) (m ψ n), by simpa [IsUnits.Agrees] using agree, by convert a; ext; simp [row, unitOp, ofMap_copy, Finset.mem_smul_finset]⟩
  obtain ⟨off, off'⟩ := separatedFamilies_sup_right.1 off
  obtain ⟨W', fill', -⟩ := (U.filled 𝓢).fill r'
  have mono : vol (U.numbers 𝓢) (P + T • seg ζ) ≤ vol (U.numbers 𝓢) (P' + T • seg ζ) := div_le_div_of_nonneg_right
    (by simpa only [Finset.prod_const, Finset.card_range] using (U.numbers 𝓢).prod_mono (s := .range d) (fun _ _ => r) (fun _ _ => r') fun _ _ => by gcongr) (by simp)
  have scale : vol (U.numbers 𝓢) ((ε : ℝ) • (P' + T • seg ζ)) = ε ^ d * vol (U.numbers 𝓢) (P' + T • seg ζ) := by
    rw [Volume.vol, Chow.of_ratCast_smul r'.toric, smul_pow, map_smul, smul_eq_mul, mul_div_assoc, Volume.vol]
  have pos' := pos.trans_le mono
  have w0 := scale ▸ mul_pos (pow_pos e0' d) pos'
  obtain ⟨Y, B, repB, oneB, neg, offB, ex⟩ := move (row m' S ⊔ row m A ⊔ row m A₀ ⊔ Z ⊔ Z₀) (U.hasMult 𝓢 r fill) (U.hasMult 𝓢 (r'.ratCast_smul e0.le) fill₀) w0
    (le_trans (fun n => Finset.one_subset.2 (Finset.mem_image.2 ⟨0, a0, by simp [m0]⟩)) (le_mul_of_one one₀ _)) off <| by
      have p := add_pos pos w0
      grw [((((fills_row U 𝓢 agree' S).mul fill₀ (separatedFamilies_sup_right.1 off).1).sup fill).sub fill' (Set.union_subset sub (by gcongr))).le.tail_le p, U.hasMult 𝓢 r' fill' _ p,
        min_le_left, scale]
      have q := mul_pos t0 (pow_pos e0' d)
      linarith [mul_pos q pos, mul_le_mul_of_nonneg_left mono q.le]
  simp only [separatedFamilies_sup_left] at offB
  obtain ⟨⟨⟨⟨offS, offA⟩, offA₀⟩, offZ⟩, offZ₀⟩ := offB
  have cheap {X : I → Sys Ω} {Z} (rep : ∀ n, Rep k (X n) (Z n)) (one : 1 ≤ Z) (size : H.Within 𝒰 X 1 τ) (off : Apt Z B) :
      ∀ᶠ n in 𝒰, 1 ∈ Z n * B n ∧ RowsBounded (cost Λ) (Op.mapHom e.toHom '' ↑(Z n * B n)) (3 * τ) := by
    filter_upwards [size, neg τ τ0] with n a b
    have o := Finset.one_subset.1 (one.trans (le_mul_of_one oneB Z) n)
    exact ⟨o, operatorSizeLe_image neutral ((rep n).mul (repB n) (off.1 n)) o <|
      (Finset.single_le_sum (f := (Height.tilt · (X n * Y n) 1)) (fun h _ => h.tilt_nonneg _ zero_le_one) mem).trans <|
        (H.tilt_mul_le_two a.1 b.1 zero_le_one).trans (by linarith [a.2, b.2])⟩
  obtain ⟨n, ⟨σ, mσ, unit, ex⟩, c, c₀, gap₀, gap⟩ := (ex.and <| (cheap rep one size offZ).and <| (cheap rep₀ one₀ size₀ offZ₀).and <|
    ((tendsto_finsetSum A₀ fun ψ _ => near (agree ψ)).eventually_le_const (u := τ) (by simpa)).and <| eventually_all.2 fun a : S =>
      (tendsto_finsetSum A fun ψ _ => (near (agree' a)).add (near (agree ψ))).eventually_le_const (u := τ) (by simpa)).exists
  choose b mb close using fun a : S => ex _ (Finset.mem_image_of_mem _ a.2)
  choose y sum cy using fun a : S => exists_row ρ neutral c.2 c.1 ((sep.symm.mul offA.symm).symm.1 n) (mul_assoc (row m A n) .. ▸ mb a) a
    ((off'.symm.mul offS.symm).symm.1 n _ (Finset.mem_image_of_mem _ a.2))
  have hs {ι : Type} [Finite ι] {G : Λ.Sub ι} {s} (l : cost Λ G ≤ s) : HasSize G s s := by simpa using hasSize_tiltHt one_pos (eq_tiltedHeight_one_for_cost G ▸ l)
  have rank (x : Op Ω) : rk (mapOf (Op.mapHom e.toHom x)).range = ‖x‖ := by
    rw [← Op.rk_range, ← e.rk_eq, ← Op.range_map, Lin.Map.range, Lin.Map.image, Lin.Sub.relImage_top, graph_mapOf]; rfl
  have := liouville (fun (a : S) (b : A) => b.1 - a) (mapOf (Op.mapHom e.toHom σ)) (fun a => .cotuple fun b => mapOf (y a b)) (s := 16 * ε * (M + M) + 7 * τ)
    (t := 7 * τ) (ε := 1 / 4) (fun x => let ⟨a, m, l⟩ := beyond x; ⟨⟨a, m⟩, fun b => l b (inside b.2)⟩)
    (hs ((cost_size_section_graph_le ρ neutral c₀.2 c₀.1 ((Central.operatorSizeLe_of_hasWidth small null w e0.le T).mono (Set.image_mono inside₀)) a0 (m := (m · n)) (congrFun m0 n)
      ((sep₀.symm.mul offA₀.symm).symm.1 n) (mul_assoc (row m A₀ n) .. ▸ mσ)).trans (by linarith)))
    (fun a => hs ((cy a).trans (by linarith [gap a]))) fun a => by
      grw [← close a, ← Laurent.rank_mul_le_right (unitOp (m' a n)⁻¹), ← rank, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel, map_sub, ← sum]
      refine le_of_eq (congrArg (fun f => rk (Lin.Map.range f)) ?_)
      ext; simp [Central.op, unitOp]
  rw [rank, Laurent.isUnit_iff_rank.1 unit, Fintype.card_coe] at this
  linarith

end Grand.Place
