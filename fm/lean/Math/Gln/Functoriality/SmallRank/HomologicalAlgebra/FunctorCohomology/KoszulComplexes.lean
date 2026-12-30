import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (N : Sm.{u} R (Fin d → ℤ_[p]))

open scoped Classical in
def pre (v : LocallyConstant (Fin d → ℤ_[p]) N.N) : N.N :=
  if h : ∃ a, iota N a = v then h.choose else 0

theorem pre_iota (b : N.N) : pre N (iota N b) = b := by
  have h : ∃ a, iota N a = iota N b := ⟨b, rfl⟩
  unfold pre; rw [dif_pos h]; exact iota_inj N h.choose_spec

theorem pre_zero : pre N 0 = 0 := by
  rw [← map_zero (iota N), pre_iota]

theorem mk_iota (a : N.N) : (LinearMap.range (iota N)).mkQ (iota N a) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)

theorem mem_of_mk {v : LocallyConstant (Fin d → ℤ_[p]) N.N} (h : (LinearMap.range (iota N)).mkQ v = 0) :
    ∃ a, iota N a = v := (Submodule.Quotient.mk_eq_zero _).1 h

abbrev ci : Cx.Hom (RingHom.id R) N.cont (ind N).cont := Sm.contMap (iota N) (iota_eqv N)
abbrev cp : Cx.Hom (RingHom.id R) (ind N).cont (inducedCokernel N).cont :=
  Sm.contMap (N := ind N) (N' := inducedCokernel N) (LinearMap.range (iota N)).mkQ fun _ _ => rfl
abbrev ki : Cx.Hom (RingHom.id R) N.kos (ind N).kos :=
  kosMap N.D_comm (ind N).D_comm (iota N) (D_map (N := N) (N' := ind N) (iota N) (iota_eqv N))
abbrev kp : Cx.Hom (RingHom.id R) (ind N).kos (inducedCokernel N).kos :=
  kosMap (ind N).D_comm (inducedCokernel N).D_comm (LinearMap.range (iota N)).mkQ
    (D_map (N := ind N) (N' := inducedCokernel N) (LinearMap.range (iota N)).mkQ fun _ _ => rfl)

theorem degreewiseShortExact_continuousCochains : DegreewiseShortExact (ci N) (cp N) where
  inj n a b e := Subtype.ext (LocallyConstant.ext fun t =>
    iota_inj N (congrArg (fun v : (ind N).HomogeneousLocallyConstantCochains n => v.1 t) e))
  ex n y hy := by
    have hm : ∀ t, ∃ a, iota N a = y.1 t := fun t =>
      mem_of_mk N (congrArg (fun v : (inducedCokernel N).HomogeneousLocallyConstantCochains n => v.1 t) hy)
    refine ⟨⟨y.1.map (pre N), fun g t => ?_⟩, Subtype.ext (LocallyConstant.ext fun t => ?_)⟩
    · show pre N (y.1 (fun i => g + t i)) = N.ρ (.ofAdd g) (pre N (y.1 t))
      rw [y.2 g t]
      obtain ⟨a, ha⟩ := hm t
      rw [← ha, ← iota_eqv, pre_iota, pre_iota]
    · show iota N (pre N (y.1 t)) = y.1 t
      obtain ⟨a, ha⟩ := hm t
      rw [← ha, pre_iota]
  surj n z := by
    let ψ := homogeneousInhomogeneousEquiv (inducedCokernel N) n z
    let ψ' : LocallyConstant (Fin n → Fin d → ℤ_[p]) (LocallyConstant (Fin d → ℤ_[p]) N.N) :=
      ψ.map fun v => (Submodule.mkQ_surjective (LinearMap.range (iota N)) v).choose
    refine ⟨(homogeneousInhomogeneousEquiv (ind N) n).symm ψ', (homogeneousInhomogeneousEquiv (inducedCokernel N) n).injective (LocallyConstant.ext fun t => ?_)⟩
    show (LinearMap.range (iota N)).mkQ (((homogeneousInhomogeneousEquiv (ind N) n).symm ψ').1 (Fin.cons 0 t)) = ψ t
    rw [← homogeneousInhomogeneousEquiv_apply, LinearEquiv.apply_symm_apply]
    exact (Submodule.mkQ_surjective (LinearMap.range (iota N)) (ψ t)).choose_spec
  comp n x := Subtype.ext (LocallyConstant.ext fun t => mk_iota N (x.1 t))

theorem degreewiseShortExact_koszul : DegreewiseShortExact (ki N) (kp N) where
  inj n a b e := Subtype.ext (funext fun S =>
    iota_inj N (congrFun (congrArg Subtype.val e) S))
  ex n y hy := by
    have hm : ∀ S, ∃ a, iota N a = y.1 S := fun S => mem_of_mk N (congrFun (congrArg Subtype.val hy) S)
    refine ⟨⟨fun S => pre N (y.1 S), fun S hS => ?_⟩, Subtype.ext (funext fun S => ?_)⟩
    · show pre N (y.1 S) = 0
      rw [y.2 S hS, pre_zero]
    · show iota N (pre N (y.1 S)) = y.1 S
      obtain ⟨a, ha⟩ := hm S
      rw [← ha, pre_iota]
  surj n z := by
    classical
    refine ⟨⟨fun S => if S.card = n then
      (Submodule.mkQ_surjective (LinearMap.range (iota N)) (z.1 S)).choose else 0,
      fun S hS => if_neg hS⟩, Subtype.ext (funext fun S => ?_)⟩
    show (LinearMap.range (iota N)).mkQ (if S.card = n then _ else 0) = z.1 S
    split_ifs with hS
    · exact (Submodule.mkQ_surjective (LinearMap.range (iota N)) (z.1 S)).choose_spec
    · rw [map_zero, z.2 S hS]; rfl
  comp n x := Subtype.ext (funext fun S => mk_iota N (x.1 S))

theorem nat_i (n : ℕ) (x : N.HomogeneousLocallyConstantCochains n) :
    (cochainToKoszulHom (ind N)).f n ((ci N).f n x) = (ki N).f n ((cochainToKoszulHom N).f n x) :=
  cochainToKoszulHom_naturality (N := N) (N' := ind N) (iota N) (iota_eqv N) n x

theorem nat_p (n : ℕ) (x : (ind N).HomogeneousLocallyConstantCochains n) :
    (cochainToKoszulHom (inducedCokernel N)).f n ((cp N).f n x) = (kp N).f n ((cochainToKoszulHom (ind N)).f n x) :=
  cochainToKoszulHom_naturality (N := ind N) (N' := inducedCokernel N) (LinearMap.range (iota N)).mkQ (fun _ _ => rfl) n x
end KoszulComparison
end
end PerfectRingCohomology
end
section

open Function Topology
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem δ_cons {G M : Type*} [AddCommGroup M] {m : ℕ} (ψ : (Fin (m + 1) → G) → M) (c : G)
    (z : Fin (m + 1) → G) :
    δf (m + 1) ψ (Fin.cons c z) = ψ z - δf m (fun w => ψ (Fin.cons c w)) z := by
  simp only [δf]
  rw [Fin.sum_univ_succ]
  have h0 : (Fin.cons c z : Fin (m + 2) → G) ∘ (0 : Fin (m + 2)).succAbove = z := by
    funext i; simp
  have hs : ∀ i' : Fin (m + 1), (Fin.cons c z : Fin (m + 2) → G) ∘ i'.succ.succAbove =
      Fin.cons c (z ∘ i'.succAbove) := by
    intro i'; funext k; refine Fin.cases ?_ (fun k' => ?_) k
    · simp
    · simp [Fin.succ_succAbove_succ]
  simp only [h0, hs, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

variable (N : Sm.{u} R (Fin d → ℤ_[p]))

theorem ev_sum {X : Type} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → LocallyConstant X N.N) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (LocallyConstant.evalAddMonoidHom (Y := N.N) x) f s

def hF {q : ℕ} (φ : (ind N).HomogeneousLocallyConstantCochains (q + 1)) (z : (Fin (q + 1) → Fin d → ℤ_[p]) × (Fin d → ℤ_[p])) : N.N :=
  φ.1 (Fin.cons 0 fun i => z.2 + z.1 i) 0

theorem hF_lc {q : ℕ} (φ : (ind N).HomogeneousLocallyConstantCochains (q + 1)) : IsLocallyConstant (hF N φ) :=
  (φ.1.isLocallyConstant.comp_continuous ((cons_cont 0).comp
    (continuous_pi fun i => continuous_snd.add ((continuous_apply i).comp continuous_fst)))).comp
    fun v : LocallyConstant (Fin d → ℤ_[p]) N.N => v 0

def hrow {q : ℕ} (φ : (ind N).HomogeneousLocallyConstantCochains (q + 1)) (w : Fin (q + 1) → Fin d → ℤ_[p]) :
    LocallyConstant (Fin d → ℤ_[p]) N.N :=
  ⟨fun x => hF N φ (w, x), (hF_lc N φ).comp_continuous (continuous_const.prodMk continuous_id)⟩

def hφ {q : ℕ} (φ : (ind N).HomogeneousLocallyConstantCochains (q + 1)) : (ind N).HomogeneousLocallyConstantCochains q :=
  ⟨⟨hrow N φ, by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w₀
    filter_upwards [tube (hF N φ) (hF_lc N φ) w₀] with w hw
    exact LocallyConstant.ext fun x => hw x⟩, fun g w => LocallyConstant.ext fun x => by
    show φ.1 (Fin.cons 0 fun i => x + (g + w i)) 0 = φ.1 (Fin.cons 0 fun i => (x + g) + w i) 0
    simp only [add_assoc]⟩

theorem ind_acyc (q : ℕ) (φ : (ind N).HomogeneousLocallyConstantCochains (q + 1)) (hφc : (ind N).cont.d (q + 1) φ = 0) :
    φ ∈ (ind N).cont.B (q + 1) := by
  refine ⟨hφ N φ, Subtype.ext (LocallyConstant.ext fun y => LocallyConstant.ext fun x => ?_)⟩
  rw [cont_d_apply]
  have hc := congrArg (fun v : (ind N).HomogeneousLocallyConstantCochains (q + 2) => v.1 (Fin.cons 0 fun k => x + y k) 0) hφc
  simp only at hc
  rw [cont_d_apply, δ_cons] at hc
  change ((φ.1 fun k => x + y k) - δf (q + 1) (fun w => φ.1 (Fin.cons 0 w)) fun k => x + y k) 0 = 0
    at hc
  rw [LocallyConstant.sub_apply, sub_eq_zero] at hc
  have e1 : (φ.1 fun k => x + y k) 0 = φ.1 y x := by
    rw [φ.2 x y]; show φ.1 y (0 + x) = _; rw [zero_add]
  rw [e1] at hc
  rw [hc]
  simp only [δf]
  rw [ev_sum, ev_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl
end KoszulComparison
end
end PerfectRingCohomology
end
section

open Function Topology
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {p d : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

def res (M : ℕ) (k : Fin d) (x : Fin d → ℤ_[p]) : ℕ := (PadicInt.toZModPow M (x k)).val

theorem res_lc (M : ℕ) (k : Fin d) : IsLocallyConstant (res (p := p) M k) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  have h : ∀ᶠ a in 𝓝 (x₀ k), PadicInt.toZModPow M a = PadicInt.toZModPow M (x₀ k) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (x₀ k)
      (zpow_pos (a := (p : ℝ)) (by exact_mod_cast hp.out.pos) (-(M : ℤ)))) fun a ha => ?_
    have h1 : ‖a - x₀ k‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := le_of_lt (by rwa [Metric.mem_ball, dist_eq_norm] at ha)
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ M).1 h1
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at h2
    exact h2
  filter_upwards [(continuous_apply k).continuousAt.preimage_mem_nhds h] with x hx
  exact congrArg ZMod.val hx

theorem res_succ (M : ℕ) (hM : 1 ≤ M) (k : Fin d) (x : Fin d → ℤ_[p]) :
    res M k (x + Pi.single k 1) = (res M k x + 1) % p ^ M := by
  have : Fact (1 < p ^ M) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
  unfold res
  rw [Pi.add_apply, Pi.single_eq_same, map_add, map_one, ZMod.val_add, ZMod.val_one]

theorem res_lt (M : ℕ) (k : Fin d) (x : Fin d → ℤ_[p]) : res M k x < p ^ M := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact ZMod.val_lt _

theorem res_other (M : ℕ) {i k : Fin d} (h : i ≠ k) (x : Fin d → ℤ_[p]) :
    res M k (x + Pi.single i 1) = res M k x := by
  unfold res; rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h), add_zero]

theorem lc_comp {X Y : Type*} [TopologicalSpace X] (r : X → ℕ) (hr : IsLocallyConstant r)
    (G : ℕ → X → Y) (hG : ∀ j, IsLocallyConstant (G j)) : IsLocallyConstant fun x => G (r x) x := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x₀
  have h1 := (IsLocallyConstant.iff_eventually_eq _).1 hr x₀
  have h2 := (IsLocallyConstant.iff_eventually_eq _).1 (hG (r x₀)) x₀
  filter_upwards [h1, h2] with x e1 e2
  rw [e1, e2]

variable (N : Sm.{u} R (Fin d → ℤ_[p]))

theorem per_mul (f : LocallyConstant (Fin d → ℤ_[p]) N.N) (e : Fin d → ℤ_[p]) (P : ℕ)
    (hP : ∀ y, f (y + P • e) = f y) : ∀ b y, f (y + (P * b) • e) = f y
  | 0, y => by simp
  | b + 1, y => by rw [mul_add, mul_one, add_smul, ← add_assoc, hP, per_mul f e P hP b y]

theorem sum_period (f : LocallyConstant (Fin d → ℤ_[p]) N.N) (e : Fin d → ℤ_[p]) (P : ℕ)
    (hP : ∀ y, f (y + P • e) = f y) (y : Fin d → ℤ_[p]) : ∀ b,
    ∑ t ∈ Finset.range (P * b), f (y + t • e) = b • ∑ t ∈ Finset.range P, f (y + t • e)
  | 0 => by simp
  | b + 1 => by
    rw [mul_add, mul_one, Finset.sum_range_add, sum_period f e P hP y b, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [add_smul, add_comm (_ • e), ← add_assoc, per_mul N f e P hP b]

theorem periodic_exists (f : LocallyConstant (Fin d → ℤ_[p]) N.N) (k : Fin d) :
    ∃ m, 1 ≤ m ∧ ∀ y, f (y + (p ^ m) • (Pi.single k 1 : Fin d → ℤ_[p])) = f y := by
  have hlt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have ht : Filter.Tendsto (fun m : ℕ => ((p : ℤ_[p]) ^ m) • (Pi.single k 1 : Fin d → ℤ_[p]))
      Filter.atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).smul_const (Pi.single k 1 : Fin d → ℤ_[p])
    simpa using this
  have hU := ht.eventually (((ind N).sm f).mem_nhds (by
    show (ind N).ρ (.ofAdd 0) f = f; exact ρ_zero (ind N) f))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hU
  refine ⟨m₀ + 1, by omega, fun y => ?_⟩
  have h := congrArg (fun v : LocallyConstant (Fin d → ℤ_[p]) N.N => v y) (hm₀ (m₀ + 1) (by omega))
  simp only at h
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  exact h

theorem induced_difference_apply (i : Fin d) (f : LocallyConstant (Fin d → ℤ_[p]) N.N) (x : Fin d → ℤ_[p]) :
    ((ind N).D i f) x = f (x + Pi.single i 1) - f x := rfl
end KoszulComparison
end
end PerfectRingCohomology
end
section

open Function Topology
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {p d : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] (N : Sm.{u} R (Fin d → ℤ_[p]))

def TranslatePartialSum (f : LocallyConstant (Fin d → ℤ_[p]) N.N) (e : Fin d → ℤ_[p]) (j : ℕ) :
    LocallyConstant (Fin d → ℤ_[p]) N.N :=
  ∑ t ∈ Finset.range j, trI (R := R) N.N (t • e - j • e) f

theorem Gs_apply_eq_sum (f : LocallyConstant (Fin d → ℤ_[p]) N.N) (e : Fin d → ℤ_[p]) (j : ℕ)
    (x : Fin d → ℤ_[p]) : TranslatePartialSum N f e j x = ∑ t ∈ Finset.range j, f (x + (t • e - j • e)) := by
  unfold TranslatePartialSum; rw [ev_sum N]; rfl

def differenceEquationSolution (M : ℕ) (k : Fin d) (f : LocallyConstant (Fin d → ℤ_[p]) N.N) :
    LocallyConstant (Fin d → ℤ_[p]) N.N :=
  ⟨fun x => TranslatePartialSum N f (Pi.single k 1) (res M k x) x,
    lc_comp _ (res_lc M k) (fun j x => TranslatePartialSum N f (Pi.single k 1) j x) fun j =>
      (TranslatePartialSum N f (Pi.single k 1) j).isLocallyConstant⟩

theorem gsol_apply_eq_Gs (M : ℕ) (k : Fin d) (f : LocallyConstant (Fin d → ℤ_[p]) N.N) (x) :
    differenceEquationSolution N M k f x = TranslatePartialSum N f (Pi.single k 1) (res M k x) x := rfl

theorem ind_surj (n : ℕ) (htor : ∀ x : N.N, p ^ n • x = 0) (k : Fin d)
    (f : LocallyConstant (Fin d → ℤ_[p]) N.N) (hf : ∀ i < k, (ind N).D i f = 0) :
    ∃ g, (∀ i < k, (ind N).D i g = 0) ∧ (ind N).D k g = (1 : R) • f := by
  obtain ⟨m, hm, hper⟩ := periodic_exists N f k
  have hsum0 : ∀ y, ∑ t ∈ Finset.range (p ^ (m + n)), f (y + t • (Pi.single k 1 : Fin d → ℤ_[p])) = 0 :=
    fun y => by rw [pow_add, sum_period N f _ (p ^ m) hper y (p ^ n), htor]
  refine ⟨differenceEquationSolution N (m + n) k f, fun i hi => ?_, ?_⟩
  · have hik : i ≠ k := ne_of_lt hi
    have hfi : ∀ y, f (y + Pi.single i 1) = f y := fun y => by
      have := congrArg (fun v : LocallyConstant (Fin d → ℤ_[p]) N.N => v y) (hf i hi)
      simp only at this
      exact sub_eq_zero.1 this
    refine LocallyConstant.ext fun x => ?_
    rw [induced_difference_apply, gsol_apply_eq_Gs, gsol_apply_eq_Gs, res_other _ hik, Gs_apply_eq_sum, Gs_apply_eq_sum]
    show _ - _ = 0
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [add_right_comm, hfi]
  · refine LocallyConstant.ext fun x => ?_
    rw [induced_difference_apply, LocallyConstant.smul_apply, one_smul, gsol_apply_eq_Gs, gsol_apply_eq_Gs]
    have hlt := res_lt (m + n) k x
    rw [res_succ (m + n) (by omega) k x]
    set r := res (m + n) k x
    rcases Nat.lt_or_ge (r + 1) (p ^ (m + n)) with h | h
    · rw [Nat.mod_eq_of_lt h, Gs_apply_eq_sum, Gs_apply_eq_sum]
      have e1 : ∀ t : ℕ, x + Pi.single k 1 + (t • (Pi.single k 1 : Fin d → ℤ_[p]) - (r + 1) • Pi.single k 1) =
          x + (t • Pi.single k 1 - r • Pi.single k 1) := fun t => by
        rw [succ_nsmul]; abel
      simp only [e1]
      rw [Finset.sum_range_succ, sub_self, add_zero, add_sub_cancel_left]
    · have hr : r + 1 = p ^ (m + n) := by omega
      rw [hr, Nat.mod_self, Gs_apply_eq_sum, Gs_apply_eq_sum, Finset.range_zero, Finset.sum_empty, zero_sub,
        neg_eq_iff_add_eq_zero]
      have h0 := hsum0 (x - r • Pi.single k 1)
      rw [← hr, Finset.sum_range_succ, sub_add_cancel] at h0
      rw [← h0]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1; abel

theorem ind_kos_acyc (n : ℕ) (htor : ∀ x : N.N, p ^ n • x = 0) (q : ℕ) (z : (ind N).kos.X (q + 1))
    (hz : (ind N).kos.d (q + 1) z = 0) : z ∈ (ind N).kos.B (q + 1) := by
  have := kosReg R d (LocallyConstant (Fin d → ℤ_[p]) N.N) (ind N).D (ind N).D_comm 1
    (fun k x hx => ind_surj N n htor k x hx) q ((kos (ind N).D (ind N).D_comm).cl (q + 1) ⟨z, LinearMap.mem_ker.2 hz⟩)
  rw [one_pow, one_smul] at this
  exact ((kos (ind N).D (ind N).D_comm).cl_eq_zero _).1 this
end KoszulComparison
end
end PerfectRingCohomology
end
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {p d : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

theorem main (n : ℕ) (q : ℕ) : ∀ (N : Sm.{u} R (Fin d → ℤ_[p])), (∀ x : N.N, p ^ n • x = 0) →
    CocycleInjective (cochainToKoszulHom N) q ∧ CocycleSurjective (cochainToKoszulHom N) q := by
  induction q with
  | zero => intro N _; exact ⟨cocycleInjective_of_injective _ 0 (cochainToKoszulHom_H_zero_bijective N).1, cocycleSurjective_of_surjective _ 0 (cochainToKoszulHom_H_zero_bijective N).2⟩
  | succ q ih =>
    intro N hN
    have hI := ih (ind N) (ind_tors N n hN)
    have hC := ih (inducedCokernel N) (torsion_cok_pow_smul_eq_zero N n hN)
    refine ⟨fun x hx hκx => ?_, fun x' hx' => ?_⟩
    · have hix : (ci N).f (q + 1) x ∈ (ind N).cont.B (q + 1) :=
        ind_acyc N q _ (by rw [← (ci N).comm, hx, map_zero])
      obtain ⟨z, hz, hR⟩ := Rel_A (degreewiseShortExact_continuousCochains N) x hix
      have hR' := Rel_nat (cochainToKoszulHom N) (cochainToKoszulHom (ind N)) (cochainToKoszulHom (inducedCokernel N)) (nat_i N) (nat_p N) hR
      obtain ⟨c', hc', ec'⟩ := Rel_B (degreewiseShortExact_koszul N) hR' hκx
      obtain ⟨c, hc, ecc⟩ := hI.2 c' hc'
      have hB : (cochainToKoszulHom (inducedCokernel N)).f q (z - (cp N).f q c) ∈ (inducedCokernel N).kos.B q := by
        rw [map_sub, show (cochainToKoszulHom (inducedCokernel N)).f q ((cp N).f q c) = (kp N).f q ((cochainToKoszulHom (ind N)).f q c) from
          nat_p N q c, ← ec', ← map_sub]
        exact (kp N).mem_B ecc
      have hzc : (inducedCokernel N).cont.d q (z - (cp N).f q c) = 0 := by
        rw [map_sub, hz, ← (cp N).comm, hc, map_zero, sub_zero]
      exact Rel_C (degreewiseShortExact_continuousCochains N) hR c hc (hC.1 _ hzc hB)
    · have hix : (ki N).f (q + 1) x' ∈ (ind N).kos.B (q + 1) :=
        ind_kos_acyc N n hN q _ (by rw [← (ki N).comm, hx', map_zero])
      obtain ⟨z', hz', hR'⟩ := Rel_A (degreewiseShortExact_koszul N) x' hix
      obtain ⟨z, hz, ez⟩ := hC.2 z' hz'
      obtain ⟨x, hR, hx⟩ := Rel_ex (degreewiseShortExact_continuousCochains N) z hz
      have hRk := Rel_nat (cochainToKoszulHom N) (cochainToKoszulHom (ind N)) (cochainToKoszulHom (inducedCokernel N)) (nat_i N) (nat_p N) hR
      refine ⟨x, hx, Rel_C (degreewiseShortExact_koszul N) (Rel_sub hR' hRk) 0 (map_zero _) ?_⟩
      rw [map_zero, sub_zero]
      exact ez
end KoszulComparison

theorem kosCont : T.KosCont.{u} := by
  intro R _ p d _ N
  refine ⟨KoszulComparison.cochainToKoszulHom N, fun q φ S => rfl, fun ⟨n, hn⟩ q => ?_⟩
  exact KoszulComparison.bij_of _ q (KoszulComparison.main n q N hn).1 (KoszulComparison.main n q N hn).2
end
end PerfectRingCohomology
end
section

universe u
namespace PerfectRingCohomology
theorem ha2_all : T.HomogeneousEqInhomogeneousCochains.{u} ∧ T.KosCont.{u} ∧ T.KosKill.{u} ∧ T.KosReg.{u} ∧ T.KosUnit.{u} ∧
    T.KosEnds.{u} :=
  ⟨contInh, kosCont, kosKill, kosReg, kosUnit, kosEnds⟩
end PerfectRingCohomology
end
