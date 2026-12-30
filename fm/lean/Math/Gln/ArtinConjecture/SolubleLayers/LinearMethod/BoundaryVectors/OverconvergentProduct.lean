import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ValueFormula
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Cofactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.MahlerCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.SmallLattice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BanachRing
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  {F : Model 𝔈 K} {S : Site K E}

namespace OverconvergentProduct
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R] {t η ε : ℝ} {M : ℕ}

theorem exists_sum {I α : Type} [Fintype I] {x : (I →₀ ℕ) → α → R} (h0 : 0 < t) (h1 : t < 1)
    (hn : ∀ m, Tendsto (x m) cofinite (𝓝 0)) (h : ∀ m ≠ 0, ∀ a, ‖x m a‖ ≤ t ^ m.degree) :
    ∃ A : α → R, Tendsto A cofinite (𝓝 0) ∧ (∀ a, HasSum (x · a) (A a)) ∧ ∀ a, ‖A a - x 0 a‖ ≤ t := by
  classical
  have T {β : Type} {f : β → R} : Tendsto f cofinite (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ b in cofinite, ‖f b‖ ≤ ε := by
    simp only [Metric.nhds_basis_closedBall.tendsto_right_iff, mem_closedBall_zero_iff]
  have k (ε : ℝ) (e : 0 < ε) : ∀ᶠ m in cofinite, ∀ a, ‖x m a‖ ≤ ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e h1
    filter_upwards [eventually_cofinite_ne 0, (Finsupp.finite_of_degree_le (σ := I) n).eventually_cofinite_notMem] with m a b c
    exact (h m a c).trans ((pow_le_pow_of_le_one h0.le h1.le (le_of_not_ge b)).trans hn.le)
  have s a : Summable (x · a) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (T.2 fun ε e => (k ε e).mono fun _ h => h a)
  refine ⟨_, T.2 fun ε e => ?_, fun a => (s a).hasSum, fun a => ?_⟩
  · filter_upwards [(eventually_cofinite.1 (k ε e)).eventually_all.2 fun m _ => T.1 (hn m) ε e] with a ha
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun m => (em (∀ a, ‖x m a‖ ≤ ε)).elim (· a) (ha m)
  · rw [← (hasSum_ite_sub_hasSum (s a).hasSum 0).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun m => ?_
    split_ifs with e
    exacts [norm_zero.trans_le h0.le, (h m e a).trans (pow_le_of_le_one h0.le h1.le (mt (Finsupp.degree_eq_zero_iff m).1 e))]

theorem exists_vector {𝔉 : Frame N F} {j u} (hs : Small 𝔉 j η ε u) (ι : Z2 p →+* R) (hι : ∀ z, ‖ι z‖ ≤ 1) (ψ : Kˣ →* R)
    (hψ : ∀ v, ‖ψ v‖ ≤ 1) (T : Rˣ) (eT : T.1 = ψ (u (.inl 𝔉.o)) - 1) (t0 : 0 < t) (t1 : t < 1) (hT : ‖T.1‖ ≤ t) (hT' : ‖T⁻¹.1‖ ≤ t⁻¹)
    (hM : p ^ 3 * (Fintype.card (Two N F) + 1) < M) (hp : ‖(p : R)‖ ≤ t ^ (M * 2))
    (deep : ∀ v : Kˣ, ‖(v : K)‖ = 1 → ‖logNorm (v : K)‖ ≤ η * ‖logNorm (u (.inl 𝔉.o) : K)‖ → ‖ψ v - 1‖ ≤ t ^ (M * 2))
    {g : (Two N F →₀ ℕ) → Z2 p} (hg : ∀ m, (p : Z2 p) ^ m.degree ∣ mahlerCoefficient 1 g m) :
    ∃ A : Pole p (Two N F) → R, Null A ∧ ∀ (φ : R →+* ℂ_[p]) (s : ℝ), Continuous φ → 0 < s → (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) →
      (∀ z, φ (ι z) = inc z) → ∀ χ : Kˣ →ₜ* ℂ_[p]ˣ, IsAlg χ → (∀ v : Kˣ, ‖(v : K)‖ = 1 → φ (ψ v) = χ v) →
      ∀ (n : ℕ) (a : ℚ_[p]), 1 ≤ n → ‖a‖ = 1 → (sm χ (u (.inl 𝔉.o)) : ℂ_[p]) = ex 𝔈 (a / (p : ℚ_[p]) ^ (2 * n)) →
      ∃ T κ, ‖T‖ = cyc p n ∧ IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ ∧
        (∀ m, ‖mahlerCoefficient (centre 𝔉.o T) (fun k => ext0 (fun u => (sm χ u : ℂ_[p])) (latPt (𝔉.b j) k).det) m‖ ≤ (‖T‖ ^ (p ^ 3 + 1)) ^ m.degree) ∧
        (∀ a, HasSum (fun m => mahlerCoefficient (centre 𝔉.o T) (fun k => inc (g k) * ext0 (fun u => (χ u : ℂ_[p])) (latPt (𝔉.b j) k).det) m * κ m a)
          (φ (A a))) ∧ (inc (g 0) = 1 → ∃ a, 1 ≤ ‖φ (A a)‖) := by
  have := CoefficientExtension₂.ultra K
  have one {v : Kˣ} (h : ‖(v : K) - 1‖ ≤ (p : ℝ)⁻¹) := Pow.norm_of_sub_one (h.trans_lt (Pow.inv_p_lt p))
  obtain ⟨κ, k0, k1, k2⟩ := 𝔉.isThin.exists_kernel 𝔈 ι hι T t0 t1 hT hT'
    (hp.trans (pow_le_pow_of_le_one t0.le t1.le (by rw [Nat.mul_succ] at hM; omega))) (g := 𝔉.g j)
    (mul_mem (weil_mem 𝔈 _) (prod_mem fun _ _ => weil_mem 𝔈 _))
  have hm := hs.norm_mahler_centre_mul_le ψ T (pow_pos t0 M).le (pow_lt_one₀ t0.le t1 (by omega)) (hp.trans_eq (pow_mul ..)) (fun v _ => hψ v)
    (fun v a b => (deep v (one a) b).trans_eq (pow_mul ..)) (by rw [eT, add_sub_cancel, sub_self, norm_zero]; positivity)
    (g := fun k => ι (g k)) fun m => by
      obtain ⟨z, hz⟩ := hg m
      have e := map_mahler ι 1 g m
      simp only [hz, Pi.one_apply, map_one, map_mul, map_pow, map_natCast] at e
      refine (congrArg norm e).ge.trans ((norm_mul_le_of_le (norm_pow_le _ _) (hι z)).trans ?_)
      rw [mul_one]; gcongr; exact hp.trans (pow_le_pow_of_le_one t0.le t1.le (by omega))
  obtain ⟨A, a0, a1, a2⟩ := exists_sum t0 t1
    (x := fun m a => mahlerCoefficient (centre 𝔉.o T.1) (fun k => ι (g k) * ext0 ψ (latPt (𝔉.b j) k).det) m * κ m a)
    (fun m => by simpa only [mul_zero] using (k0 m).const_mul _) fun m e a => (norm_mul_le_of_le (hm m) (k1 m a)).trans <| by
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_inv_le_iff₀ (by positivity), ← pow_add]
      refine pow_le_pow_of_le_one t0.le t1.le ?_
      nlinarith [Nat.mul_le_mul_right m.degree (Nat.add_one_le_iff.2 hM), Nat.le_mul_of_pos_right (p ^ 3 * Fintype.card (Two N F))
        (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff m).1 e))]
  refine ⟨A, a0, fun φ s hc s0 hφ φι χ hχ φψ n a n1 ha e => ?_⟩
  have le {r : R} {B : ℝ} (h : ‖r‖ ≤ B) : ‖φ r‖ ≤ B ^ s := (hφ r).trans (Real.rpow_le_rpow (norm_nonneg _) h s0.le)
  have T0 : 0 < ‖φ T‖ := norm_pos_iff.2 (T.isUnit.map φ).ne_zero
  have nT : ‖φ T‖ = t ^ s := (le hT).antisymm <| by
    have := le hT'
    rwa [map_units_inv, norm_inv, Real.inv_rpow t0.le, inv_le_inv₀ T0 (by positivity)] at this
  have T1 := nT.trans_lt (Real.rpow_lt_one t0.le t1 s0)
  have le' {r : R} (h : ‖r‖ ≤ t ^ (M * 2)) : ‖φ r‖ ≤ ‖φ T‖ ^ (M * 2) := by rw [nT, Real.rpow_pow_comm t0.le]; exact le h
  have lp := le' hp
  rw [map_natCast] at lp
  have sub {v : Kˣ} (h) : ‖(sm χ v : ℂ_[p]) - φ (ψ v)‖ ≤ ‖φ T‖ ^ (M * 2) :=
    (φψ v (one h)).symm ▸ (norm_smoothPart_sub_le hχ h).trans ((Pow.norm_p p ℂ_[p]).ge.trans lp)
  have cen := sub (hs.near (.inl 𝔉.o))
  rw [← add_sub_cancel 1 (ψ _), ← eT, map_add, map_one] at cen
  have hn : ‖φ T‖ = cyc p n := by
    refine Eq.trans (P.Phase.neq ?_).symm (norm_e_sub_one 𝔈 n1 ha)
    rw [sub_sub]; exact (e ▸ cen).trans_lt (pow_lt_self_of_lt_one₀ T0 T1 (by omega))
  have W := k2 φ s s0 hφ (RingHom.ext φι)
  have d : ‖φ T‖ ^ (M * 2) ≤ (‖φ T‖ ^ (p ^ 3 + 1)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one T0.le T1.le (by rw [Nat.mul_succ] at hM; omega)
  refine ⟨_, _, hn, W, fun m => ?_, fun a => ?_, fun g0 => ?_⟩
  · have := hs.norm_mahler_centre_mul_le ((Units.coeHom ℂ_[p]).comp (sm χ).toMonoidHom) (φ T) (by positivity) (pow_lt_one₀ T0.le T1 (by omega))
      (lp.trans d) (fun v h => (FarTwistSite.isOfFinOrder_smoothPart hχ (Pow.norm_of_sub_one h)).norm_eq_one.le)
      (fun v a b => (Pow.add_le (sub a) (le' (deep v (one a) b)) (by simp)).trans d) (cen.trans d) (norm_mahler_one_le (by positivity)) m
    simp only [one_mul] at this; exact this
  · have h1 (k : Two N F →₀ ℕ) : φ (ext0 ψ (latPt (𝔉.b j) k).det) = ext0 (fun u => (χ u : ℂ_[p])) (latPt (𝔉.b j) k).det := by
      have h := (det_near hs.pos.le hs.lt.le hs.ent k).trans_lt hs.lt
      obtain ⟨v, hv⟩ := isUnit_of_near h
      rw [← hv] at h ⊢
      simp only [ext0, Units.val_injective.extend_apply, φψ v (Pow.norm_of_sub_one h)]
    have h2 i : φ (centre 𝔉.o T.1 i) = centre 𝔉.o (φ T) i := by unfold centre; split_ifs <;> simp
    simpa only [comp_def, map_mul, map_mahler, h1, h2, φι] using (a1 a).map φ hc
  · refine (exists_one_le 𝔉 hn W ha ((e ▸ cen).trans_lt (pow_lt_pow_right_of_lt_one₀ T0 T1 (by omega)))).imp fun b hb => ?_
    have := (le (a2 b)).trans_lt (nT ▸ T1)
    rw [Smooth.mahler_zero, Smooth.latPt_zero, Matrix.det_one, ← Units.val_one, ext0, Units.val_injective.extend_apply, map_one, mul_one,
      map_sub, map_mul, φι, g0, one_mul] at this
    exact hb.trans (P.Phase.neq (this.trans_le hb)).ge

theorem exists_ring {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] {i : Λ →+* ℂ_[p]} (hi : IsPoint i)
    (hD : E.D = ⊤) {d : G} (hd : E.ℓ d ≠ 1) (e : ℕ) : ∃ (R : Type) (_ : NormedCommRing R) (_ : IsUltrametricDist R) (_ : CompleteSpace R)
    (_ : NormOneClass R) (ι : Λ →+* R) (ψ : G →* R) (T : Rˣ) (t : ℝ) (c : ℕ) (out : R → E.𝔸 Λ), (∀ z, ‖ι z‖ ≤ 1) ∧ (∀ g, ‖ψ g‖ ≤ 1) ∧
    T.1 = ψ d - 1 ∧ 0 < t ∧ t < 1 ∧ ‖T.1‖ ≤ t ∧ ‖T⁻¹.1‖ ≤ t⁻¹ ∧ ‖(p : R)‖ ≤ t ^ e ∧
    (∀ g, ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ e * ‖(E.ℓ d).toAdd‖ → ‖ψ g - 1‖ ≤ t ^ e) ∧
    (∀ (α : Type) (A : α → R), Tendsto A cofinite (𝓝 0) → Bdry.Null c fun a => out (A a)) ∧
    ∀ᶠ χ in E.near ℂ_[p], ∃ (φ : R →+* ℂ_[p]) (s : ℝ), Continuous φ ∧ 0 < s ∧ (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) ∧ (∀ z, φ (ι z) = i z) ∧
      (∀ g, φ (ψ g) = χ g) ∧ ∀ r, E.val i (out r) χ = φ r := by
  obtain ⟨t, t0, H⟩ := E.banach_exists_multiplicative_pseudoUniformiser Λ hD hd e
  obtain ⟨c, t1, T, eT, hT, hT', hp, deep⟩ := H.exists
  have le := Bdry.BoundedBanachRing.norm_of_le (I := E.I Λ) (T := E.T Λ) (c := c)
  have pts : ∀ᶠ χ in E.near ℂ_[p], ∃ (φ : Bdry.BoundedBanachRing (E.I Λ) (E.T Λ) c →+* ℂ_[p]) (s : ℝ), Continuous φ ∧ 0 < s ∧ (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) ∧
      (∀ a, φ (Bdry.BoundedBanachRing.of (E.I Λ) (E.T Λ) c a) = ev i a χ) ∧ ∀ r, E.val i (Bdry.BoundedBanachRing.out r) χ = φ r := by
    filter_upwards [E.eventually_conv (C := ℂ_[p]) hi c] with χ cv
    obtain ⟨s, s0, -, hφ⟩ := Bdry.BoundedBanachRing.norm_point cv
    exact ⟨Bdry.BoundedBanachRing.point cv, s, Bdry.BoundedBanachRing.continuous_point cv, s0, hφ, Bdry.BoundedBanachRing.point_of cv, fun _ => rfl⟩
  generalize Bdry.BoundedBanachRing.of (E.I Λ) (E.T Λ) c = f at le pts eT deep
  refine ⟨Bdry.BoundedBanachRing (E.I Λ) (E.T Λ) c, inferInstance, inferInstance, inferInstance, inferInstance,
    f.comp (algebraMap Λ _), f.toMonoidHom.comp (Iwasawa.of Λ), T, t, c,
    Bdry.BoundedBanachRing.out, fun z => le (algebraMap Λ _ z), fun g => le (Iwasawa.of Λ g), eT, t0, t1, hT, hT', hp, deep,
    fun _ _ => Bdry.BoundedBanachRing.null_iff.2, ?_⟩
  filter_upwards [pts] with χ ⟨φ, s, a, b, c, d, e⟩
  exact ⟨φ, s, a, b, c, fun z => (d _).trans (ev_algebraMap _ z _), fun g => (d _).trans (ev_of _ g _), e⟩

theorem main (𝔉 : Frame N F) (hS : S.IsUniv) (𝒱 : Weight N) {C : 𝒱.End K ℂ_[p]} {C' : (flat 𝒱).End K ℂ_[p]}
    (hC : IsRat 𝒱 C) (hC' : IsRat (flat 𝒱) C') (h : ‖C.trace + C'.trace‖ ≤ 1) : ∀ᶠ j : ℕ in atTop,
    ∃ (z : (Z2 p)ˣ) (A : Pole p (Two N F) → E.𝔸 (Z2 p)) (c : ℕ), Bdry.Null c A ∧ ∀ᶠ y in S.far 𝔈 ℂ_[p], Pos F 𝒱 y.1 →
      (∀ a, E.val inc (A a) y.2 = inc z.1 * 𝔈.pull (𝔉.change (-j))
        (nt F 𝒱 y.1 (prodFn 𝒱 (𝔉.U j) C) + nt F (flat 𝒱) y.1 (prodFn (flat 𝒱) (𝔉.U j) C')) a) ∧
      (C.trace + C'.trace = 1 → ∃ a, 1 ≤ ‖E.val inc (A a) y.2‖) := by
  have := CoefficientExtension₂.ultra K
  obtain ⟨ε₀, e0, hg⟩ := exists_factor (Two N F) hC hC' h
  obtain ⟨M, hM⟩ := exists_gt (p ^ 3 * (Fintype.card (Two N F) + 1))
  filter_upwards [𝔉.value, eventually_small 𝔉 (pow_pos (Pow.inv_p_pos p) (M * 2)) e0] with j ⟨z, hv⟩ ⟨ε, he, u, hs⟩
  obtain ⟨g, g1, g2⟩ := hg _ fun i r c => (hs.ent i r c).trans he
  have u1 := Pow.norm_of_sub_one ((hs.near (.inl 𝔉.o)).trans_lt (Pow.inv_p_lt p))
  have hd : E.ℓ (S.π (u (.inl 𝔉.o))) ≠ 1 := fun e => by
    have := hs.main
    rw [(S.ker _ u1).1 e, zero_div, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨R, _, _, _, _, ι, ψ, T, t, c, out, hι, hψ, eT, t0, t1, hT, hT', hp, deep, nul, pts⟩ := exists_ring isPoint_inc hS.D_eq hd (M * 2)
  obtain ⟨A, a0, H⟩ := exists_vector hs ι hι (ψ.comp S.π.toMonoidHom) (fun v => hψ (S.π v)) T eT t0 t1 hT hT' hM hp
    (fun v a b => deep (S.π v) (by rw [hS.ℓ_π v a, hS.ℓ_π _ u1]; exact b)) g2
  have hr := far_root (𝔈 := 𝔈) (hs.near (.inl 𝔉.o)) (fun k => by
    rw [← hS.ℓ_π _ (by rw [Units.val_pow_eq_pow_val, norm_pow, u1, one_pow]), ← hS.ℓ_π _ u1]; simp) hs.main
  refine ⟨z, _, c, nul _ A a0, eventually_inf_principal.2 ?_⟩
  filter_upwards [(hv.and hr).prod_mk pts] with y ⟨⟨hv, hχ, n1, a, ha, e⟩, φ, s, hc, s0, hφ, φι, φψ, ev⟩ hl pos
  obtain ⟨T, κ, h1, h2, h3, h4, h5⟩ := H φ s hc s0 hφ φι _ hχ (fun v h => (φψ _).trans (hl v h)) _ a n1 ha e
  simp only [ev]
  refine ⟨fun a => (h4 a).unique ?_, fun e => h5 (by rwa [g1, katz_zero, katz_zero])⟩
  have := (hv T κ h1 h2 h3 𝒱 C pos a).add (hv T κ h1 h2 h3 (flat 𝒱) C' (fun s => ⟨(pos s).1, (pos s).2⟩) a)
  rw [map_add, ZeroAtInftyContinuousMap.add_apply, mul_add]
  refine this.congr_fun fun m => ?_
  rw [← add_mul, mahlerCoefficient, mahlerCoefficient, mahlerCoefficient, ← LinearMap.add_apply, ← map_add]
  simp only [g1, add_mul, ← katz_eq, Pi.add_def]

end OverconvergentProduct

theorem Frame.isOverconvergent_prodFn_add (𝔉 : Frame N F) (hS : S.IsUniv) (𝒱 : Weight N) {C : 𝒱.End K ℂ_[p]} {C' : (flat 𝒱).End K ℂ_[p]}
    (hC : IsRat 𝒱 C) (hC' : IsRat (flat 𝒱) C') (h : ‖C.trace + C'.trace‖ ≤ 1) : ∀ᶠ j in atTop,
    IsOverconvergentVector F 𝒱 S fun x => nt F 𝒱 x (prodFn 𝒱 (𝔉.U j) C) + nt F (flat 𝒱) x (prodFn (flat 𝒱) (𝔉.U j) C') := by
  filter_upwards [OverconvergentProduct.main 𝔉 hS 𝒱 hC hC' h] with j ⟨z, A, c, hA, H⟩
  obtain ⟨Γ, hΓ⟩ := 𝔉.isUnit_change (-j)
  have : IsOverconvergentVector F 𝒱 S fun x => inc z.1 • 𝔈.pull (𝔉.change (-j))
      (nt F 𝒱 x (prodFn 𝒱 (𝔉.U j) C) + nt F (flat 𝒱) x (prodFn (flat 𝒱) (𝔉.U j) C')) :=
    ⟨A, ⟨c, hA⟩, H.mono fun y h pos => (h pos).1⟩
  refine ((this.smul (c := inc z⁻¹.1) ⟨_, z⁻¹.1.2, rfl⟩).pull Γ⁻¹.isUnit).congr (.of_forall fun x _ => ?_)
  rw [Pi.smul_apply, smul_smul, ← inc.map_mul, z.inv_mul, inc.map_one, one_smul, ← hΓ, ← ContinuousLinearMap.mul_apply,
    ← 𝔈.pull_mul Γ.isUnit Γ⁻¹.isUnit, Γ.mul_inv, 𝔈.pull_one]
  rfl

theorem Frame.one_le_norm (𝔉 : Frame N F) (hS : S.IsUniv) (𝒱 : Weight N) : ∀ᶠ j in atTop, ∀ᶠ y in S.far 𝔈 ℂ_[p],
    Pos F 𝒱 y.1 → 1 ≤ ‖nt F (flat 𝒱) y.1 (prodFn (flat 𝒱) (𝔉.U j) 1)‖ := by
  have tr : (0 : 𝒱.End K ℂ_[p]).trace + (1 : (flat 𝒱).End K ℂ_[p]).trace = 1 := by
    simp [show Fintype.card (flat 𝒱).d = 1 from rfl]
  filter_upwards [OverconvergentProduct.main 𝔉 hS 𝒱 (C := 0) (C' := 1) (fun _ => ⟨0, by simp [coef]⟩) (by simpa using isRat_loc (K := K) (flat 𝒱) 1)
    (by rw [tr, norm_one])] with j ⟨z, A, c, _, H⟩
  filter_upwards [H] with y H pos
  obtain ⟨a, ha⟩ := (H pos).2 tr
  rw [(H pos).1, show prodFn 𝒱 (𝔉.U j) 0 = 0 by ext; simp [prodFn, coef], map_zero, zero_add] at ha
  rw [← 𝔈.norm_pull (𝔉.isUnit_change (-j))]
  exact ha.trans (P.Phase.nmul ((norm_algebraMap' ℂ_[p] z.1.1).trans_le z.1.2.2) ((ZeroAtInftyContinuousMap.toBCF _).norm_coe_le_norm a))

end ArtinSoluble.L.Vec
