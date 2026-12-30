import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.Circle
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  (F : Frame K) {σ : Emb p K} {δ : Kˣ →ₜ* Rˣ} {f : R →+* S} {x : Per p R}

def dd (δ : Kˣ →ₜ* Rˣ) (w : weil K) : Module.End R (Per p R) := (δ (recip w) : R) • DistribSMul.toLinearMap R _ w.1 - 1
theorem characterCoboundary_apply (w) : dd δ w x = (δ (recip w) : R) • w.1 • x - x := rfl
theorem cob_char (x w i) : cob (ofChar δ) x w i = dd δ w (x ()) := by simp [cob_apply, tw_apply, characterCoboundary_apply]

theorem mem_oneCocycles_ofChar {c} : c ∈ Z1 (ofChar δ) ↔ Continuous (c · ()) ∧ ∀ v w, c (v * w) () = c v () + (δ (recip v) : R) • v.1 • c w () :=
  and_congr (continuous_pi_iff.trans Unique.forall_iff) (forall₂_congr fun v w => by simp [funext_iff, Unique.forall_iff, tw_apply])

theorem map_ell (h : IsHom p f) (l : IsLin p f) (σ) : Per.map h (F.ell R σ) = F.ell S σ := by
  simp only [Frame.ell, Per.map_map, show f.comp (cp p R) = cp p S from RingHom.ext (l.cp h.cont)]

scoped instance (priority := 10) overQp : NormedAlgebra ℚ_[p] R := .restrictScalars _ (PadicAlgCl p) R

open Classical in
theorem wt_emb (τ : Emb p K) : wt (emb R σ) τ = if τ = σ then 1 else 0 := wt_char σ τ

theorem separated {n : ℤ} (z : Div.Factor p n) {J : Ivl} (a : J.fst < n) (b : n < J.snd) {x : Ann p R J} (h : ∀ m : ℕ, Per.res J (z.d R) ^ m ∣ x) : x = 0 := by
  obtain ⟨D, e⟩ : ∃ D, D = (1 - z.u R 1) * (1 - z.u R (-1)) := ⟨_, rfl⟩
  have i : z.u R 1 * z.u R (-1) = 1 := by simp [← z.u_add R]
  have e1 : z.u R 1 * D = -(1 - z.u R 1) ^ 2 := by rw [e]; linear_combination (z.u R 1 - 1) * i
  have : ∀ m : ℕ, Per.res J D ^ m ∣ x := fun m => .trans (by
    rw [pow_mul, ← map_pow _ _ 2]; exact pow_dvd_pow_of_dvd (map_dvd _ (dvd_neg.1 (Dvd.intro_left _ e1))) m) (h (2 * m))
  choose y hy using this
  have E : ∀ {I} (l : I ≤ J) v, ‖Per.res I v‖ < 1 → v * D = -(1 - v) ^ 2 → Tendsto (fun m => ‖Ann.res l (y m)‖) atTop (𝓝 0) := fun {I} l v lt e => by
    have s : ∀ t, ‖t‖ ≤ ‖(1 - Per.res I v) * t‖ := fun t => by
      have := IsUltrametricDist.norm_add_le_max ((1 - Per.res I v) * t) (Per.res I v * t)
      rw [← add_mul, sub_add_cancel, one_mul, le_max_iff] at this
      exact this.elim id fun h => le_trans (by nlinarith [norm_mul_le (Per.res I v) t]) (norm_nonneg _)
    have s : ∀ t, ‖t‖ ≤ ‖Per.res I v‖ * ‖Per.res I D * t‖ := fun t => ((s t).trans (s _)).trans (le_trans (by
      rw [← mul_assoc (Per.res I v), ← map_mul, e]; simp [sq, mul_assoc]) (norm_mul_le ..))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (zero_mul ‖Ann.res l x‖ ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).mul_const ‖Ann.res l x‖)
    rw [hy m, map_mul, map_pow, Ann.res_res]
    generalize Ann.res l (y m) = t
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ', mul_assoc, mul_assoc]; exact ih.trans (by gcongr; exact s _)
  have t := (E (Ann.pure_le (s := J.fst) ⟨le_rfl, J.2⟩) _ (z.down_lt R a) (by rw [e]; linear_combination (z.u R (-1) - 1) * i)).max
    (E (Ann.pure_le (s := J.snd) ⟨J.2, le_rfl⟩) _ (z.up_lt R b) e1)
  simp only [← Ann.norm_eq_max, max_self] at t
  have D1 : ‖Per.res (.pure n) D‖ ≤ 1 := by
    simp only [e, map_mul, map_sub, map_one]
    grw [norm_mul_le, Tilt.norm_sub_le_max_ultrametric₃, Tilt.norm_sub_le_max_ultrametric₃, Ann.norm_one_le, z.up_le R le_rfl, z.down_le R le_rfl]; simp [Ann.norm_one_le]
  refine (map_eq_zero_iff _ (Ann.res_injective (Ann.pure_le (s := n) ⟨a.le, b.le⟩))).1 (norm_le_zero_iff.1 (ge_of_tendsto' t fun m => ?_))
  rw [hy m]
  generalize y m = t
  induction m with
  | zero => rw [pow_zero, one_mul]; exact Div.norm_res_le ..
  | succ m ih => rw [pow_succ', mul_assoc, map_mul, Ann.res_res]; exact (norm_mul_le_of_le D1 ih).trans_eq (one_mul _)

namespace Fibre
variable {F} (B : Fibre R F σ)

def π : Per p R →ₐ[R] B.Q := B.μ.comp (Per.res _)
theorem ρ_π (g x) : B.fib.ρ g (B.π x) = B.π (g.1 • x) := by simp only [π, AlgHom.comp_apply, B.ρ, annulusAction_res_inertia]
theorem ev_π (x) : B.fib.ev (B.π x) = fontaineMap (F.pt σ • x) := B.ev x
theorem d_π (g) : B.fib.d (onI δ) (B.π x) g = B.π (dd δ (ofI g) x) := by simp only [Fib.d_apply, characterCoboundary_apply, ρ_π, map_sub, map_smul, onInertia_apply, coe_ofInertia]
theorem π_dvd (h : F.ell R σ ∣ x) : B.π x = 0 := (B.ker _).2 (map_dvd (Per.res _) h)
theorem inv (h : ∀ w, F.ell R σ ∣ dd δ w x) : B.fib.d (onI δ) (B.π x) = 0 := funext fun g => (B.d_π g).trans (B.π_dvd (h _))

theorem π_smul (w : weil K) : B.π (w.1 • x) = 0 ↔ Per.res (.pure (deg (F.pt σ * w.1))) (F.ell R σ) ∣ Per.res _ x := by
  have k : ∀ (w : weil K) {I J : Ivl} x, (∀ s ∈ I, s + deg w.1 ∈ J) → Per.res J (F.ell R σ) ∣ Per.res J x → Per.res I (F.ell R σ) ∣ Per.res I (w.1 • x) :=
    fun w I J x h d => by
      have := map_dvd (Ann.mor _ h) d
      rw [Ann.mor_res, Ann.mor_res, F.smul_ell, map_smul, Algebra.smul_def] at this
      exact dvd_of_mul_left_dvd this
  rw [π, AlgHom.comp_apply, B.ker]
  exact ⟨fun h => inv_smul_smul w.1 x ▸ k w⁻¹ _ (by simp) h, k w _ (by simp)⟩

variable (hp : p ≠ 2) [F.IsStd]
include hp

theorem dvd (h : ∀ w : weil K, B.π (w.1 • x) = 0) : F.ell R σ ∣ x := (F.splits R hp σ).dvd fun n m => by
  obtain ⟨w, rfl⟩ := (Div.mem_radiiOfType (F.gal_pt σ)).1 m; exact (B.π_smul w).1 (h w)

theorem π_surj (q) : ∃ x, B.π x = q := by
  obtain ⟨y, rfl⟩ := B.quot.surjective q
  obtain ⟨s, -, h⟩ := F.exists_interpolate (R := R) hp σ
  have := (B.ker _).2 (h (Pi.single (M := fun d : ℤ => Ann p R (.pure d)) _ y) _)
  rw [Pi.single_eq_same, map_sub, sub_eq_zero] at this
  exact ⟨_, this⟩

theorem shapiro {c} (hc : c ∈ Z1 (ofChar δ)) {q} (h : ∀ g, B.fib.d (onI δ) q g = B.π (c (ofI g) ())) :
    ∃ x, B.π x = q ∧ ∀ w, F.ell R σ ∣ c w () - dd δ w x := by
  wlog q0 : q = 0 generalizing c q
  · obtain ⟨y, rfl⟩ := B.π_surj hp q
    obtain ⟨x, a, b⟩ := this (sub_mem hc (cob_mem _ fun _ => y)) (fun g => by simp [cob_char, ← h, d_π]) rfl
    exact ⟨y + x, by simp [a], by simpa only [Pi.sub_apply, cob_char, map_add, sub_sub] using b⟩
  simp only [q0, map_zero, Pi.zero_apply] at h ⊢
  have m := (mem_oneCocycles_ofChar.1 hc).2
  have c1 : c 1 () = 0 := by simpa using m 1 1
  obtain ⟨x, hx⟩ : ∃ x, ∀ w : weil K, B.π (w.1 • (x + c w⁻¹ ())) = 0 := by
    obtain ⟨s, -, k⟩ := F.exists_interpolate (R := R) hp σ
    obtain ⟨v, hv⟩ : ∃ v : ℤ → weil K, ∀ w : weil K, deg (v (deg w.1)).1 = deg w.1 := ⟨_, fun w => Function.invFun_eq (f := fun w : weil K => deg w.1) ⟨w, rfl⟩⟩
    replace k := k fun d => Per.res _ (-c (v (d - deg (F.pt σ)))⁻¹ ())
    generalize s _ = x at k
    refine ⟨x, fun w => ?_⟩
    have := k (deg (F.pt σ * w.1))
    obtain ⟨g, e⟩ : ∃ g, ofI g = w * (v (deg w.1))⁻¹ := ⟨⟨_, mem_inertia.2 ⟨(w * (v (deg w.1))⁻¹).2, by simp [hv]⟩⟩, rfl⟩
    rw [← map_sub, ← B.π_smul, deg_mul, add_sub_cancel_left, ← inv_mul_eq_iff_eq_mul.2 e, m, sub_neg_eq_add] at this
    simpa [smul_comm w.1 (_ : R), ← h] using this
  have x0 : B.π x = 0 := by simpa [c1] using hx 1
  have z : ∀ w, B.π (c w () - dd δ w x) = 0 := fun w => by
    rw [show c w () - dd δ w x = x - (δ (recip w) : R) • w.1 • (x + c w⁻¹ ()) + c (w * w⁻¹) () by rw [m, characterCoboundary_apply, smul_add, smul_add]; abel,
      mul_inv_cancel, c1, add_zero, map_sub, map_smul, hx, x0, smul_zero, sub_zero]
  refine ⟨x, x0, fun w => B.dvd hp fun v => ?_⟩
  have := congrArg B.π ((mem_oneCocycles_ofChar.1 (sub_mem hc (cob_mem _ fun _ => x))).2 v w).symm
  simpa only [Pi.sub_apply, cob_char, map_add, map_smul, z, zero_add, (Units.isUnit _).smul_eq_zero] using this

end Fibre

variable (hp : p ≠ 2) [F.IsStd]
include hp

theorem h0 (a : R) : (∃ x, (∀ w, F.ell R σ ∣ dd δ w x) ∧ fontaineMap (F.pt σ • x) = a) ↔ wt δ σ * a = 0 := by
  obtain ⟨B⟩ := nonempty_fibre R F σ hp
  rw [← (B.isWt hp δ).h0]
  exact ⟨fun ⟨x, h, e⟩ => ⟨_, B.inv h, (B.ev_π x).trans e⟩, fun ⟨q, h, e⟩ =>
    (B.shapiro (δ := δ) (q := q) hp (zero_mem _) (by simp [h])).imp fun x k => ⟨fun w => by simpa using k.2 w, by rw [← B.ev_π, k.1, e]⟩⟩

theorem h0_inj (h : ∀ w, F.ell R σ ∣ dd δ w x) (e : fontaineMap (F.pt σ • x) = 0) : F.ell R σ ∣ x := by
  obtain ⟨B⟩ := nonempty_fibre R F σ hp
  exact B.dvd hp fun w => by
    simpa only [characterCoboundary_apply, map_sub, map_smul, (B.isWt hp δ).inj _ (B.inv h) ((B.ev_π x).trans e), sub_zero, (Units.isUnit _).smul_eq_zero] using B.π_dvd (h w)

theorem dvd_of_regular (h : ∀ w, F.ell R σ ∣ dd δ w x) (r : IsRegular (wt δ σ)) : F.ell R σ ∣ x :=
  h0_inj F hp h (r.left.mul_left_eq_zero_iff.1 ((h0 F hp _).1 ⟨x, h, rfl⟩))

theorem dvd_of_eigen (h : ∀ w : weil K, w.1 • x = algebraMap _ R (σ (recip w)) • x) : F.ell R σ ∣ x :=
  dvd_of_regular (δ := (emb R σ)⁻¹) F hp (fun w => by
    rw [characterCoboundary_apply, h]; exact (dvd_zero _).trans (sub_eq_zero.2 (inv_smul_smul (emb R σ (recip w)) x)).symm.dvd) (by rw [wt_inv, wt_emb, if_pos rfl]; exact isUnit_neg_one.isRegular)

variable (σ δ) in
theorem h1 : ∃ e : Z1 (ofChar δ) →ₗ[R] R ⧸ Ideal.span {wt δ σ}, ∀ c, (e c = 0 ↔ ∃ x, ∀ w, F.ell R σ ∣ c.1 w () - dd δ w x) ∧
    ∃ s, (∀ w, F.ell R σ ∣ wt δ σ • c.1 w () - dd δ w s) ∧ e c = Ideal.Quotient.mk _ (fontaineMap (F.pt σ • s)) ∧
      ∀ (S : Type) [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] (f : R →+* S) η
        (h : Spec f δ η), IsLin p f → f (fontaineMap (F.pt σ • s)) = 0 → ∃ x, ∀ w, F.ell S σ ∣ Per.map h.hom (c.1 w ()) - dd η w x := by
  obtain ⟨B⟩ := nonempty_fibre R F σ hp
  obtain ⟨e, h⟩ := (B.isWt hp δ).h1
  obtain ⟨r, hr⟩ : ∃ r : Z1 (ofChar δ) →ₗ[R] B.fib.Z (onI δ), ∀ c g, (r c).1 g = B.π (c.1 (ofI g) ()) :=
    ⟨⟨⟨fun c => ⟨fun g => B.π (c.1 (ofI g) ()), (B.quot.continuous.comp (Per.continuous_res _)).comp ((mem_oneCocycles_ofChar.1 c.2).1.comp ofI.continuous),
      fun a b => by simp [(mem_oneCocycles_ofChar.1 c.2).2, B.ρ_π, onInertia_apply]⟩, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, fun _ _ => rfl⟩
  refine ⟨e ∘ₗ r, fun c => ?_⟩
  obtain ⟨a, ⟨q, d, v⟩, cl⟩ := h (r c)
  simp only [hr] at cl
  obtain ⟨s, rfl, hs⟩ := B.shapiro (q := q) hp (wt δ σ • c).2 (by simp [d, hr])
  rw [B.ev_π] at v
  refine ⟨⟨fun z => ?_, fun ⟨x, h⟩ => a (B.π x) (funext fun g => by rw [hr, B.d_π, eq_comm, ← sub_eq_zero, ← map_sub, B.π_dvd (h _)])⟩,
    s, hs, v, fun S _ _ _ _ _ f η h l z => ?_⟩
  · obtain ⟨y, h⟩ := cl 0 z
    exact (B.shapiro (q := y) hp c.2 fun g => .symm (by simpa [sub_eq_zero] using (show _ ∈ closure _ from h g))).imp fun _ => And.right
  generalize fontaineMap (F.pt σ • s) = t at v z
  obtain ⟨C⟩ := nonempty_fibre S F σ hp
  obtain ⟨y, m⟩ := cl _ v
  obtain ⟨y, rfl⟩ := B.π_surj hp y
  obtain ⟨M, -, b⟩ := SemilinearMapClass.bound_of_continuous (AlgHom.mk f l : R →ₐ[PadicAlgCl p] S).toLinearMap h.hom.cont
  obtain ⟨A, cA, eA⟩ := Ann.exists_map (J := circ F σ) (J' := circ F σ) h.hom (M := M) (e := 0) (by simp only [Real.rpow_zero, Real.rpow_one]; exact b) (by simp)
  obtain ⟨T, eT⟩ : ∃ T : B.Q →+* C.Q, ∀ x, T (B.μ x) = C.μ (A x) := ⟨_, B.μ.toRingHom.liftOfSurjective_comp_apply B.quot.surjective ⟨C.μ.toRingHom.comp A,
    fun x k => (C.ker (A x)).2 (by simpa only [eA, map_ell F _ l] using map_dvd A ((B.ker x).1 k))⟩⟩
  have cT : Continuous T := B.quot.continuous_comp_iff.1 ((C.quot.continuous.comp cA).congr fun x => (eT x).symm)
  have E : ∀ x, T (B.π x) = C.π (Per.map h.hom x) := fun x => by simp only [Fibre.π, AlgHom.comp_apply, eT, eA]
  refine (C.shapiro (q := C.π (Per.map h.hom y)) hp (h.over.mem c.2) fun g => ?_).imp fun _ => And.right
  have : T _ = 0 := closure_minimal ((RingHom.ker T).span_singleton_le_iff_mem.2 (by rw [RingHom.mem_ker, ← B.π.commutes, E]; simp [z]))
    (isClosed_singleton.preimage cT) (m g)
  rw [B.d_π, map_sub, E, E, sub_eq_zero] at this
  simp [this, C.d_π, characterCoboundary_apply, h.eq]

theorem eigen_eq_zero (h : ∀ g, dd δ (ofI g) x = 0) (e : fontaineMap (F.pt σ • x) = 0) (u : ∀ m : ℕ, IsUnit (wt δ σ + (m + 1))) : x = 0 := by
  obtain ⟨B⟩ := nonempty_fibre R F σ hp
  let J := about (deg (F.pt σ))
  have a : J.fst < deg (F.pt σ) := sub_lt_self _ one_half_pos
  have b : deg (F.pt σ) < J.snd := lt_add_of_pos_right _ one_half_pos
  have one : ∀ n : ℤ, (n : ℝ) ∈ J → n = deg (F.pt σ) := fun n ⟨a, b⟩ => sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by
    simp only [J, about] at a b; rify; exact abs_lt.2 ⟨by linarith, by linarith⟩))
  have sp := F.splits R hp σ
  refine (map_eq_zero_iff _ (Per.res_injective J)).1 (separated _ a b fun m => (sp.assoc_one ⟨_, rfl, F.gal_pt σ⟩ fun n _ => one n).pow_pow.dvd.trans ?_)
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    rw [hy, pow_succ]
    refine mul_dvd_mul_left _ (sp.ann_dvd fun n _ hn => ?_)
    obtain rfl := one n hn
    have W := B.isWt hp (δ * emb R σ ^ m)
    have i : B.fib.d (onI (δ * emb R σ ^ m)) (B.μ (Ann.res (Ann.pure_le hn) y)) = 0 := funext fun g => by
      have : onI (δ * emb R σ ^ m) g • Ann.ia g.1 y = y := IsLeftRegular.pow (a := Per.res J (F.ell R σ)) m (fun _ _ => sp.cancel) <| by
        have := congrArg (Per.res J) (h g)
        rw [characterCoboundary_apply, map_sub, map_smul, coe_ofInertia, ← annulusAction_res_inertia, hy, map_mul, map_pow, annulusAction_res_ell] at this
        simpa [sub_eq_zero, smul_pow, onInertia_apply, mul_smul, -emb_apply] using this
      rw [Fib.d_apply, B.ρ, ← Ann.res_annulusAction, ← map_smul, ← map_smul, this]; exact sub_self _
    refine (B.ker _).1 (W.inj _ i ?_)
    obtain _ | m := m
    · rw [pow_zero, one_mul] at hy; rw [← hy, Ann.res_res, B.ev, e]
    have := (W.h0 _).1 ⟨_, i, rfl⟩
    rwa [wt_mul, wt_pow, wt_emb, if_pos rfl, mul_one, Nat.cast_succ, (u m).mul_right_eq_zero] at this

end ArtinSoluble.L.Blk.Sen
