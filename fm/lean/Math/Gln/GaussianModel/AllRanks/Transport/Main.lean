import Gln.GaussianModel.AllRanks.Transport.FilteredCube
import Gln.GaussianModel.AllRanks.Transport.CubeSequence
import Gln.GaussianModel.AllRanks.Transport.AsymptoticAction
import Gln.GaussianModel.AllRanks.Families.Sections
import Gln.GaussianModel.AllRanks.Families.FilteredAlgebra

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Laurent Filter Function Transport
open Variety (late)
open QuaternionForms (Rk)

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {dim s : ℕ} {X : Variety K E dim} {V : Blocks} {τ : Fin s → E × V.Lat}
  {χ : Chow (E × V.Lat) →ₗ[ℝ] ℝ} {h P Q : Val (E × V.Lat) → ℝ} {b : ℕ} {η : ℕ → ℝ}

namespace Transport

def below (P : Val (E × V.Lat) → ℝ) : Set ((Val E → ℝ) × V.Lat) := {l | IsPolytope l.1 ∧ ∀ (G : Val E) (w : Val V.Lat), l.1 G + w l.2 ≤ P (G.coprod w)}

theorem gauge_le_map {Λ M N : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (ℓ : QuaternionForms.Gauge Λ) (f : M →ₗ[Λ] N) {A B : Submodule Λ M}
    (l : B ≤ A) (i : Set.InjOn f A) : ℓ A B ≤ ℓ (A.map f) (B.map f) := by
  rw [ℓ.map_left, ← ℓ.self_inf A (.comap ..)]
  exact ℓ.anti_right fun _ ⟨m, _, n, e⟩ => i (l n) m e ▸ n

structure Data (T : Thick X.toPads V τ χ) (h : Val (E × V.Lat) → ℝ) (b m : ℕ) (η : ℕ → ℝ) (Ω R : Type) [OpField Ω] [OpField R] where
  i : T.K' →ₒ Ω
  𝒢 : Space K X.F (lin Ω) s
  ℓ : Labels ((Val E → ℝ) × V.Lat) 𝒢
  hS : 𝒢.S = T.S
  hρ : ∀ f, 𝒢.ρ f = toOp Ω (i (T.ρ (UltraPower.diag late f)))
  hc : ∀ q, 𝒢.c q = toOp Ω (i (T.c q))
  hγ : ∀ l, ℓ.γ l = toOp Ω (i (T.y (V.unit l.2)))
  S : Stages X (.fst ..) ℓ (fun d : Fin (b + 1) => below (d.1 • h)) (fun d => part m T i (d.1 • h)) η
  ψ : Limit Ω R S.𝒰

theorem exists_data [RamanujanBound.IsHard (lin K)] [Algebra ℚ K] (T : Thick X.toPads V τ χ) (p : IsPolytope h) (pos : 0 ≤ h) (b m) (hη : ∀ l, 0 < η l) :
    ∃ (Ω R : Type) (_ : OpField Ω) (_ : OpField R), Nonempty (Data T h b m η Ω R) := by
  classical
  obtain ⟨Ω, _, i, 𝒢, hS, hρ, hc⟩ := exists_space T.ambient T.c
    (fun j => T.c_X j ▸ (lying T.K' _).mul_mem ((T.ambient.lies (T := ∅) (.of_fixed (X.smul_x · _))).mono (by simp)) (T.lies_y _))
    fun f j => T.c_X j ▸ ((X.commute_unit ..).symm.map T.ρ).mul_right (T.commute ..)
  let φ := (toOp Ω).comp i
  let ℓ : Labels ((Val E → ℝ) × V.Lat) 𝒢 := ⟨(φ.toRingHom.comp T.y).toMonoidHom.compAddChar (V.unit.compAddMonoidHom (.snd ..)), fun _ => hS ▸ φ.lies_iff.2 (T.lies_y _),
    fun _ f => hρ f ▸ (T.commute ..).symm.map φ,
    fun _ q => hc q ▸ (commute_polynomial T.c (fun j => T.c_X j ▸ (T.commute ..).symm.mul_right ((Commute.all ..).map T.y)) q).map φ⟩
  have zero (d : ℕ) : 0 ∈ below (d • h) := ⟨.zero, fun G w => by simpa using nsmul_nonneg (pos (G.coprod w)) d⟩
  obtain ⟨k, hard⟩ := RamanujanBound.IsHard.out (L := lin K)
  obtain ⟨n, cube⟩ := exists_cube X (hard.map (i.comp T.j).toLin.toEmb) (generated T i hρ hc) (D := fun G => (b • h) (G.coprod 0)) (fun _ => nsmul_nonneg (pos _) b) ℓ (zero b)
    (((Toric.finite_shadow (b • h)).image fun m => ℓ.γ (0, m)).subset (Set.image_subset_iff.2 fun l m => ⟨l.2, fun w => by simpa [show l.1 0 = 0 by simpa using IsPolytope.map_smul m.1 le_rfl 0] using m.2 0 w, rfl⟩))
    (B := fun d : Fin (b + 1) => below (d.1 • h)) (fun d => ⟨zero _, fun l m => ⟨m.1, fun G w => (m.2 G w).trans (nsmul_le_nsmul_left (pos _) d.is_le)⟩⟩)
    (M := fun d => part m T i (d.1 • h)) (fun d => hS ▸ on_part T i (p.nsmul d))
    (fun d δ hδ => (eventually_exc_spread_part_le T i (m := 0) .zero (p.nsmul d) (p.nsmul d) (by simp) m hδ).mono fun N near _ =>
      le_trans (excess_mono₃ (spread_le_iff.2 fun t mem x k => by
        let C : Submonoid _ := ⟨⟨{q | ∀ ξ ∈ T.M (d.1 • h), T.c q • ξ ∈ T.M (d.1 • h)}, by simp +contextual [mul_smul]⟩, by simp⟩
        have c : mono t.l ∈ C := by rw [mono_apply]; exact C.prod_mem fun j _ => C.pow_mem (fun _ => T.c_mem j (p.nsmul d)) _
        simp only [hρ, hc, AddChar.map_zero_eq_one, map_one, mul_one]
        exact mem_spread (ρ := fun f _ => toOp Ω (i (T.ρ (UltraPower.diag late f)))) mem.1 (mem_part T i c x k)) le_rfl) near)
    hη (fun d => Finset.mem_image_of_mem (fun d : Fin (b + 1) => below (d.1 • h)) (Finset.mem_univ d)) s le_rfl
  obtain ⟨S⟩ := nonempty_stages X (.fst ..) (fun l m G => by simpa using m.2 G 0) cube
  let _ := Variety.algebraAlong ℚ (i.comp T.j)
  obtain ⟨R, _, ⟨ψ⟩⟩ := exists_limit Ω S.𝒰
  exact ⟨Ω, R, _, _, ⟨i, 𝒢, ℓ, hS, hρ, hc, fun _ => rfl, S, ψ⟩⟩

namespace Data
variable {T : Thick X.toPads V τ χ} {m : ℕ} {Ω R : Type} [OpField Ω] [OpField R] (D : Data T h b m η Ω R) {v w : RamanujanBound.Descent.Cube s}

def lim : (D.S.I → Op (lin Ω)) →+* R := D.ψ.comp ((ofOp Ω).toRingHom.compLeft _)

def const : T.K' →+* R := (D.ψ.comp (Pi.constRingHom _ _)).comp D.i.toRingHom

theorem lim_const (r) : D.lim (fun _ => toOp Ω (D.i r)) = D.const r := congrArg D.ψ.toRingHom (funext fun _ => ofOp_toOp _)

def F : Filt R χ := (filt T).push D.const

theorem cut_F (p : IsPolytope P) (k) : (D.F.M P).map (cut R k) = D.ψ.sub fun _ => part k T D.i P := by
  rw [D.ψ.sub_const, mod_part T D.i p, QuaternionForms.Mx.push.eq_1 D.i.toRingHom, push_span, Set.image_image]; exact cut_push _

theorem smul_mem (p : IsPolytope P) (q : IsPolytope Q) {u : D.S.I → Op (lin Ω)}
    (l : ∀ k, ∀ ε > 0, ∀ᶠ n in D.S.𝒰, imageDefectLeak (fun _ => u n) (part k T D.i P) (part k T D.i Q) ≤ ε) {ξ} (mem : ξ ∈ D.F.M P) : D.lim u • ξ ∈ D.F.M Q :=
  (D.F.seen q).choose_spec.mem fun k => (D.cut_F q k).ge (D.ψ.mul_mem (l k) ((D.cut_F p k).le ⟨ξ, mem, rfl⟩))

def face (v) (P : Val (E × V.Lat) → ℝ) (n : D.S.I) := vertex (part m T D.i P) (fun j κ => (D.S.C n).𝒳 j κ (below P)) v

variable (R m) in
def first (v : RamanujanBound.Descent.Cube s) : (Face v → ℕ → R) →ₗ[Rᵐᵒᵖ] Face v × Fin m → R := ⟨⟨fun ξ p => ξ p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def N (v : RamanujanBound.Descent.Cube s) (P : Val (E × V.Lat) → ℝ) : Submodule Rᵐᵒᵖ (Face v → ℕ → R) := .pi .univ (fun _ => D.F.M P) ⊓ (D.ψ.sub (D.face v P)).comap (first m R v)

theorem mem_N (p : IsPolytope P) (q : IsPolytope Q) (u : (Fin s → Bool) → D.S.I → Op (lin Ω))
    (corner : ∀ κ k, ∀ ε > 0, ∀ᶠ n in D.S.𝒰, imageDefectLeak (fun _ => u κ n) (part k T D.i P) (part k T D.i Q) ≤ ε)
    (edge : ∀ ε > 0, ∀ᶠ n in D.S.𝒰, ∀ j, v.side j = none → ∀ κ, imageDefectLeak (fun b => u (update κ j b) n) ((D.S.C n).𝒳 j κ (below P)) ((D.S.C n).𝒳 j κ (below Q)) ≤ ε)
    {ξ} (mem : ξ ∈ D.N v P) : (fun κ => D.lim (u κ.1) • ξ κ) ∈ D.N v Q := by
  refine ⟨fun κ _ => D.smul_mem p q (corner κ.1) (mem.1 κ trivial), D.ψ.mul_mem (u := fun n (p : Face v × Fin m) => u p.1.1 n) (fun ε pos => ?_) mem.2⟩
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt pos (weight (Fin m) v)
  filter_upwards [eventually_all.2 (corner · m δ hδ), edge δ hδ] with n a b using (leak_vertex_le_weight_mul (u := (u · n)) a b).trans l.le

theorem exists_act [Algebra ℚ K] : ∃ α : (V.alg X.alg).A →+* R, ∀ a r, α (UltraPower.mk late a ⊗ₜ r) =
    D.lim fun n => toOp Ω (D.i (T.ρ (UltraPower.diag late (D.S.g n • a (D.S.t n))) * T.y r)) := by
  let f : (ℕ → X.F) →+* R := D.lim.comp (.pi fun n => (D.𝒢.ρ.comp (MulSemiringAction.toRingHom _ _ (D.S.g n))).comp (Pi.evalRingHom _ (D.S.t n)))
  obtain ⟨ρ, e⟩ : ∃ ρ : X.Lim →+* R, ∀ a, ρ (UltraPower.mk late a) = f a := ⟨(UltraPower.mk late).liftOfSurjective (UltraPower.mk_surjective _) ⟨f, fun a z =>
    (D.ψ.eq_of_tendsto (y := 0) (by simpa [RamanujanBound.norm_ringHom D.𝒢.ρ, comp_def] using ((UltraPower.mk_eq_zero _).1 z).norm.comp D.S.tendsto)).trans (map_zero _)⟩,
      RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  let _ : Algebra ℚ R := ((D.const.comp T.c).comp MvPolynomial.C).toAlgebra' fun q z => ((lies_rat (S := ∅) _ q).apart (Nominal.lies z) (by simp)).commute
  refine ⟨(Algebra.TensorProduct.lift ρ.toRatAlgHom (D.const.comp T.y).toRatAlgHom ((UltraPower.mk_surjective late).forall.2 fun a r => ?_)).toRingHom, fun a r => ?_⟩
  · change Commute (ρ _) (D.const _)
    rw [e, ← lim_const]
    exact Commute.map (funext fun n => show Commute (D.𝒢.ρ _) _ from D.hρ _ ▸ ((T.commute ..).map D.i).map (toOp Ω)) D.lim
  · change ρ _ * D.const _ = _
    rw [e, ← lim_const]; exact (map_mul D.lim ..).symm.trans (congrArg _ (funext fun n => by simp [D.hρ]))

theorem act_mem {a : ℕ → X.F} {Δ u} (d : IsPolytope Δ) (p : IsPolytope P) (q : IsPolytope Q)
    (l : ∀ (G : Val E) (w : Val V.Lat), Δ G + w u + P (G.coprod w) ≤ Q (G.coprod w)) (sec : Tendsto (fun n => {a n}) late (X.sections Δ)) {ξ} (mem : ξ ∈ D.N v P) :
    D.lim (fun n => toOp Ω (D.i (T.ρ (UltraPower.diag late (D.S.g n • a (D.S.t n))) * T.y (V.unit u)))) • ξ ∈ D.N v Q := by
  refine D.mem_N p q (fun _ => _) (fun _ k ε pos => ?_) (fun ε pos => ?_) mem
  · refine ((sec.comp D.S.tendsto).eventually (eventually_part X (eventually_exc_spread_part_le T D.i d p q l k pos))).mono fun n h =>
      le_trans (excess_mono₃ (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_) le_rfl) (h (D.S.g n) {D.S.g n • a (D.S.t n)} (by simp))
    exact mem_spread (ρ := fun f _ => toOp Ω (D.i (T.ρ (UltraPower.diag late f) * T.y (V.unit u)))) (Set.mem_singleton _) m
  · refine (D.S.leak ⟨a, (Δ, u), 0⟩ (below P) (below Q) sec (fun k m => ⟨d.add m.1, fun G w => by simp; linarith [m.2 G w, l G w]⟩) ε pos).mono fun n h j _ κ => ?_
    simpa only [Labels.act, Space.op, D.hγ, D.hρ, (T.commute ..).eq, map_mul, AddChar.map_zero_eq_one, map_one, power_zero, mul_one] using h j κ

theorem Λ_mem (p : IsPolytope P) (n j b k) : ∀ x ∈ part k T D.i P, (fun i => (D.S.C n).Λ j b (x i)) ∈ part k T D.i P := fun _ =>
  Op.apply_mem (On.indep (on_part T D.i p) (Op.lies_iff.1 ((D.S.C n).lies_Λ j b)) (D.hS ▸ Set.disjoint_sdiff_right))

theorem act_c (i) (p : IsPolytope P) (ξ) (mem : ξ ∈ D.N v P) : (fun κ => (D.const (T.c (.X i)) * D.lim fun n => (D.S.C n).Λ i (κ.1 i)) • ξ κ) ∈ D.N v P := by
  simp only [← lim_const, ← map_mul]
  refine D.mem_N p p (fun κ n => toOp Ω (D.i (T.c (.X i))) * (D.S.C n).Λ i (κ i)) (fun κ k ε pos => .of_forall fun n =>
    (imageDefectLeak_eq_zero.2 fun x m => (mem_part T D.i (fun _ => T.c_mem i p) _ (D.Λ_mem p n i (κ i) k x m) :)).trans_le pos.le) (fun ε pos => ?_) mem
  refine (D.S.leak _ (below P) (below P) (isSection_one X _ (Pi.single i 1)) (by simp) ε pos).mono fun n h j _ κ => ?_
  simpa [Labels.act, Space.op, D.hc, Cube.Θ, show mono (Pi.single i 1) = .X i by simp [mono_apply, Pi.single_apply]] using h j κ

theorem act_Λ {i b} (e : v.side i = some b) (p : IsPolytope P) (ξ) (mem : ξ ∈ D.N v P) : (D.lim fun n => (D.S.C n).Λ i b) • ξ ∈ D.N v P :=
  D.mem_N p p (fun _ n => (D.S.C n).Λ i b) (fun _ k _ pos => .of_forall fun n => (imageDefectLeak_eq_zero.2 (D.Λ_mem p n i b k)).trans_le pos.le) (fun _ pos =>
    (D.S.mem (below P)).mono fun n m j z κ => (imageDefectLeak_eq_zero.2 ((D.S.C n).stable j j.2 i (by rintro rfl; simp [e] at z) κ b _ _ m)).trans_le pos.le) mem

theorem saturated (v) (p : IsPolytope P) : QuaternionForms.Saturated (D.N v P) := by
  have := QuaternionForms.Saturated.sup_of_field (.of_injective QuaternionForms.saturated_bot_pi _ (LinearEquiv.curry Rᵐᵒᵖ R (Face v) ℕ).symm.injective) (Submodule.fg_pi fun _ => D.F.fg p)
  rw [sup_bot_eq] at this
  exact QuaternionForms.Gauge.Closed.inf this (QuaternionForms.Gauge.Closed.comap (QuaternionForms.saturated_iff_fg.2 D.ψ.fg_sub) _)

theorem restrict (l : v ≤ w) (ξ) (mem : ξ ∈ D.N v P) : ξ ∘ Face.incl l ∈ D.N w P :=
  ⟨fun _ _ => mem.1 _ trivial, ((D.ψ.map_sub (Prod.map (Face.incl l) id)).trans_le (D.ψ.sub_le.2 fun _ m => D.ψ.mem_sub fun n => map_vertex l (m n))) ⟨_, mem.2, rfl⟩⟩

theorem map_N (p : IsPolytope P) : (D.N v P).map (first m R v) = D.ψ.sub (D.face v P) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_right) (D.ψ.sub_le.2 fun x mem => ?_)
  choose ξ k e using fun κ => (D.cut_F p m).ge (D.ψ.mem_sub fun n => (mem_vertex.1 (mem n)).1 κ)
  have : first m R v ξ = fun p => D.ψ.toRingHom (x · p) := funext fun p => congrFun (e p.1) p.2
  exact ⟨ξ, ⟨fun κ _ => k κ, Submodule.mem_comap.2 (this ▸ D.ψ.mem_sub mem)⟩, this⟩

theorem mono (v) (p : IsPolytope P) (q : IsPolytope Q) (l : P ≤ Q) : D.N v P ≤ D.N v Q := fun ξ mem => by
  simpa [← Pi.one_def] using D.act_mem (a := 1) (u := 0) .zero p q (by simp [l _]) (isSection_one (s := s) X (.id _) 0) mem

theorem mem_corner (p : IsPolytope P) (ξ) (mem : ξ ∈ D.F.M P) : (fun _ => ξ) ∈ D.N .corner P :=
  ⟨fun _ _ => mem, (D.ψ.sub_le (N := (D.ψ.sub (D.face .corner P)).comap (.funLeft _ _ Prod.snd))).2
    (fun x k => D.ψ.mem_sub (x := fun n (p : Face .corner × Fin m) => x n p.2) fun n => mem_vertex.2 ⟨fun _ => k n, nofun⟩) ((D.cut_F p m).le ⟨ξ, mem, rfl⟩)⟩

theorem commute (j b) (f : D.S.I → X.F) (r) :
    Commute (D.lim fun n => (D.S.C n).Λ j b) (D.lim fun n => toOp Ω (D.i (T.ρ (UltraPower.diag late (f n)) * T.y r))) := by
  refine Commute.map (funext fun n => show Commute ((D.S.C n).Λ j b) (toOp Ω _) from ?_) D.lim
  rw [map_mul, map_mul, ← D.hρ]
  exact (D.𝒢.commute_ρ ((D.S.C n).lies_Λ ..) _).mul_right (Space.commute_of_lies (((toOp Ω).comp D.i).lies_iff.2 (T.lies_y r)) (D.hS ▸ (D.S.C n).lies_Λ j b)).symm

theorem root {S} (h : ∀ᶠ n in D.S.𝒰, (D.S.C n).T = S) (j b) : (∏ t ∈ S j b, (.X - t) : Polynomial ℤ).aeval (D.lim fun n => (D.S.C n).Λ j b) = 0 := by
  have z (x : D.S.I → Op (lin Ω)) (h : ∀ᶠ n in D.S.𝒰, x n = 0) : D.lim x = 0 :=
    (D.ψ.congr (y := 0) (h.mono fun _ e => (congrArg (ofOp Ω) e).trans (map_zero _))).trans (map_zero _)
  refine (Polynomial.aeval_algHom_apply D.lim.toIntAlgHom ..).trans (z _ (h.mono fun k e => ?_))
  exact (Polynomial.aeval_algHom_apply (Pi.evalRingHom (fun _ => Op (lin Ω)) k).toIntAlgHom ..).symm.trans (e ▸ (((D.S.C k).roots j j.2).2.2 b).2)

variable (m v w) in
def loss : ℝ := Fintype.card (Face v × Fin m) * (Nat.card (Face v × Fin m) * 2) +
  Fintype.card (Face w × Fin m) * (Nat.card (Face w × Fin m) + weight (Fin m) w * (2 * Nat.card (Fin m) + 5))

theorem near {i} (st : RamanujanBound.Descent.Cube.Step i v w) (d : Fin (b + 1)) (p : IsPolytope h) (seen : Seen m (T.M (d.1 • h))) {ε} (pos : 0 ≤ ε)
    (e : ∀ᶠ n in D.S.𝒰, η ((D.S.C n).ρ i) = ε) : Rk (D.N v (d.1 • h) ⊓ (LinearMap.funLeft Rᵐᵒᵖ _ (Face.incl st.le)).ker) ⊥ +
      Rk (D.N w (d.1 • h)) ((D.N v (d.1 • h)).map (.funLeft Rᵐᵒᵖ _ (Face.incl st.le))) ≤ .ofReal (loss m v w * ε) := by
  have inj v : Set.InjOn (first m R v) (D.N v (d.1 • h)) := fun _ a _ b e => funext fun κ =>
    (seen.push D.const).eq (a.1 κ trivial) (b.1 κ trivial) fun k l => congrFun e (κ, ⟨k, l⟩)
  have a := D.ψ.Rk_sub (X := fun n => D.face v (d.1 • h) n ⊓ .ker (.pull (Prod.map (Face.incl st.le) id))) (Y := fun _ => ⊥) <|
    e.mono fun n e => (excess_bot₂ _).trans_le (rk_ker_vertex (ε := ε) st fun κ => e ▸ (D.S.C n).near i i.2 κ d)
  have c := D.ψ.Rk_sub (X := D.face w (d.1 • h)) (Y := fun n => (D.face v (d.1 • h) n).map (.pull (Prod.map (Face.incl st.le) id))) <|
    e.mono fun n e => excess_vertex_le st pos (fun κ => e ▸ (D.S.C n).near i i.2 κ d)
      (fun j l κ b => congrFun ((D.S.C n).congr j j.2 _ _ fun k m => update_of_ne (m.trans_le l).ne ..) _) fun j l κ => e ▸ (D.S.C n).carries i i.2 j l κ d
  rw [D.ψ.sub_bot] at a
  rw [← D.ψ.map_sub, ← D.map_N (p.nsmul d), ← D.map_N (p.nsmul d), ← Submodule.map_comp] at c
  refine le_trans (add_le_add (le_trans ?_ a) (le_trans ?_ c)) (Eq.le ?_)
  · exact (gauge_le_map Rk _ bot_le ((inj v).mono (inf_le_left (a := D.N v _)))).trans (Rk.mono (Submodule.map_le_iff_le_comap.2 fun ξ m =>
      D.ψ.inf_ker_le _ ⟨m.1.2, congrArg (first _ R w) m.2⟩) bot_le)
  · exact (gauge_le_map Rk _ (Submodule.map_le_iff_le_comap.2 (D.restrict st.le)) (inj w)).trans (by rw [← Submodule.map_comp]; rfl)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), loss]; congr 1; ring

end Data

theorem exists_faces [RamanujanBound.IsHard (lin K)] [Algebra ℚ K] (T : Thick X.toPads V τ χ) (p : IsPolytope h) (pos : 0 ≤ h) (b) (hη : ∀ l, 0 < η l) :
    ∃ (R : Type) (_ : OpField R), Nonempty (Faces (V.alg X.alg) τ χ h b η R) := by
  obtain ⟨m, seen⟩ := (eventually_all.2 fun d : Fin (b + 1) => eventually_atTop.2 (((filt T).seen (p.nsmul d)).imp fun _ h _ => h.mono)).exists
  obtain ⟨C, hC, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun p : (Fin s → Option Bool) × (Fin s → Option Bool) =>
    eventually_ge_atTop (Data.loss m ⟨p.1⟩ ⟨p.2⟩))).exists
  obtain ⟨Ω, R, _, _, ⟨D⟩⟩ := exists_data T p pos b m fun l => div_pos (hη l) hC
  obtain ⟨α, act⟩ := D.exists_act
  obtain ⟨S, ρ, const⟩ := D.S.exists_const
  obtain ⟨n, rfl, rfl⟩ := const.exists
  exact ⟨R, inferInstance, ⟨{
    α, c := D.const.comp T.c, Λ j b := D.lim fun n => (D.S.C n).Λ j b, T := (D.S.C n).T, ρ i := if l : i < s then (D.S.C n).ρ ⟨i, l⟩ else D.S.n, F := D.F, N := D.N
    c_X i := ((act (fun _ => X.x (τ i).1) _).trans (by simp only [X.smul_x, D.lim_const, RingHom.comp_apply, T.c_X]; rfl)).symm
    isUnit_c _ ne := (T.isUnit_c ne).map D.const
    comm _ _ _ _ := Commute.map (funext fun n => (D.S.C n).commute ..) D.lim
    comm_α j b a := a.inductionOn ((UltraPower.mk_surjective late).forall.2 fun a r => by rw [act]; exact D.commute ..)
      fun _ _ p q => by rw [map_add]; exact p.add_right q
    disjoint j := ((D.S.C n).roots j j.2).2.1
    subset j i l b := by split; exacts [(D.S.C n).subset ⟨i, ‹_›⟩ ‹_› j l b, (((D.S.C n).roots j j.2).2.2 b).1]
    root := D.root (const.mono fun _ => And.left)
    le _ _ := inf_le_left
    corner := D.mem_corner
    saturated := fun v _ => D.saturated v
    mono := fun v _ _ => D.mono v
    act := fun {v P Q a ξ} p q mem k => Blocks.times_induction mem (by simp) (fun x y a b => by rw [map_add, add_smul]; exact add_mem a b) fun u Δ d l =>
      (UltraPower.mk_surjective late).forall.2 fun a sec => by rw [act]; exact D.act_mem d q (p.add q) (by simpa) (X.mk_mem_iff.1 sec) k
    act_c := D.act_c, act_Λ := D.act_Λ, restrict := D.restrict
    near := fun {i v w} st d l => (D.near st ⟨d, by omega⟩ p (seen _) (div_pos (hη ((D.S.C n).ρ i)) hC).le (const.mono fun _ e => by rw [e.2])).trans
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (big (v.side, w.side)) (div_pos (hη _) hC).le).trans (by simp [mul_div_cancel₀ _ hC.ne']))) }⟩⟩

end Transport

theorem Thick.chi_eq_zero [RamanujanBound.IsHard (lin K)] [Algebra ℚ K] (T : Thick X.toPads V τ χ) {ζ} (null : (∏ i, Chow.fibre (τ i)) * ζ ∈ (V.alg X.alg).null) : χ ζ = 0 := by
  refine ToricAlg.chi_eq_zero (frequently_iff.2 fun mem => ?_) null
  unfold GradedComplexes.fine at mem
  obtain ⟨H, p, h⟩ := mem
  obtain ⟨t, le, eq⟩ := isPolytope_iff.1 p
  obtain ⟨φ, mem, -⟩ := eq 0
  obtain ⟨Y, e⟩ := GradedComplexes.Fan.exists_h_eq (p.add (isPolytope_neg_unit φ))
  have pos : 0 ≤ Y.h.1 := fun G => by simpa [e] using le φ mem G
  refine ⟨Y, h Y (Y.mem_of_sub Y.h.2 p (by simpa [e] using isPolytope_neg_unit φ)), fun m b => ⟨0, fun η hη => ?_⟩⟩
  obtain ⟨R, _, ⟨Φ⟩⟩ := exists_faces T Y.polytope pos b hη
  obtain ⟨C, N, roofs⟩ := Φ.exists_roofs Y pos (fun l => (hη l).le) m
  exact ⟨_, _, inferInstance, C, N, _, _, roofs⟩

end Grand
