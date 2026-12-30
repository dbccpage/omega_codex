import Gln.ArtinConjecture.AllFields.EveryField.Companions.RigidExponentials
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Criterion
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Matrix PowerSeries TensorProduct ArtinSoluble.L.Blk.Sen ArtinSoluble.L.Blk.GalAux
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
open ArtinSoluble ArtinSoluble.L Filter Topology An.Runge
open An (hyp expChar)
open ArtinSoluble.P (padicLogarithm)
open Companions₂.RigidExponentials (AffinoidBanachRing)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p}
  {𝔈 : L.Loc.Curve p} {m k : Emb p K → ℤ} {T : Finset (Emb p K)} {S ν ι : Type} [CommRing S] [Algebra C S] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]

variable (C) in
theorem gen_alg {l} {k : Emb p K → ℕ} (h : Gen 𝒯.S.π T l (k ·)) {ε : ℝ} (e : 0 < ε) : ∃ N : C, N ≠ 0 ∧ ∀ᶠ j : ℕ in atTop,
    expChar ((p : C) ^ j • fun g => N * algebraMap _ C (l g)) ∈ {ν ∈ Chars.ball C .univ ε | An.Runge.Alg 𝒯.S.π T 0 ν} ∩ Set.range (An.Runge.up (p := p) C) := by
  have := Algebra.charZero_of_charZero ℚ_[p] C
  obtain ⟨N, N0, H⟩ := exists_exponent K C
  refine ⟨N, Nat.cast_ne_zero.2 N0, ?_⟩
  filter_upwards [(tendsto_p p C).eventually (ev_exp (p := p) (((continuous_algebraMap _ C).comp' h.cont).const_mul (N : C)) (by simp [h.add, mul_add]) e)] with j ⟨a, b⟩
  refine ⟨⟨a, fun σ => N * (p ^ j * k σ), fun σ => Nat.zero_le _, fun u m => H _ _ _ _ m (b _).1 ?_⟩, ?_⟩
  · simp only [(b _).2, h.unit u m, map_sum, Finset.mul_sum, map_mul, Int.cast_natCast, map_natCast]
    exact Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_mul, Nat.cast_pow]; ring
  have lt (g) : ‖p ^ j * N * l g‖ < (p : ℝ)⁻¹ := by
    rw [← norm_algebraMap' C, map_mul, map_mul, map_pow, map_natCast, map_natCast, mul_assoc, ← (b g).2, HasLog.norm_padicLog_eq₂ (b g).1]; exact (b g).1
  obtain ⟨η, hη⟩ := Chars.exists_char_padicLog_eq_of_norm_lt p (h.cont.const_mul (p ^ j * N)) (by simp [h.add, mul_add]) lt
  refine ⟨η, Chars.ext_val fun g => HasLog.eq_of_padicLog_eq ?_ (b g).1 (by rw [padicLog_up_eq_map, (hη g).2, (b g).2]; simp [mul_assoc])⟩
  have := (hη g).1.trans_lt (lt g)
  rwa [← norm_algebraMap' C, map_sub, map_one] at this

variable (C 𝒯) in
theorem runge (hT : T ≠ .univ) {r₀ : ℝ} (h0 : r₀ < 1) : ∃ r < 1, r₀ ≤ r ∧ ∀ f : Chars 𝒯.G C → C, Chars.Approx (An.Runge.cut (hyp C 𝒯.S.π T 0) r) f →
    ∀ ε > 0, ε ≤ r → (∀ ν ∈ Chars.ball C .univ ε, An.Runge.Alg 𝒯.S.π Tᶜ 0 ν → ν ∈ Set.range (An.Runge.up (p := p) C) → f ν = 0) →
    ∀ χ ∈ An.Runge.cut (hyp C 𝒯.S.π T 0) r₀, f χ = 0 := by
  obtain ⟨I, l, gen, H⟩ := gen_lims (π := 𝒯.S.π) C (𝒯.π₀ ▸ 𝒯.alone.inj) hT h0
  obtain ⟨r, H, le, lt⟩ := (H.and (Ico_mem_nhdsLT h0)).exists
  refine ⟨r, lt, le, fun f h ε e0 e1 z χ m => ?_⟩
  have o : 1 ∈ An.Runge.cut (hyp C 𝒯.S.π T 0) r := ⟨hyp_fin _ .one, Chars.one_mem_ball (e0.le.trans e1)⟩
  let M : Submonoid (Chars 𝒯.G C) := ⟨⟨{ν ∈ Chars.ball C .univ ε | An.Runge.Alg 𝒯.S.π Tᶜ 0 ν}, fun a b => ⟨Chars.mul_mem_ball (e1.trans_lt lt) a.1 b.1, a.2.mul b.2⟩⟩,
    Chars.one_mem_ball e0.le, 0, by simp⟩
  let N := M ⊓ MonoidHom.mrange (An.Runge.up (p := p) (G := 𝒯.G) C)
  suffices k : ∀ i, (fun g => algebraMap _ C (l i g)) ∈ lims p (An.Runge.cut (hyp C 𝒯.S.π T 0) r) (N.map fn) from
    zero_of_lims (p := p) (Y := ⟨⟨An.Runge.cut (hyp C 𝒯.S.π T 0) r, fun a b => ⟨hyp_shift a.1 b.1, Chars.mul_mem_ball lt a.2 b.2⟩⟩, o⟩) (N := N) h
      ((Chars.affinoid_ball lt).mono fun _ h => h.2) (fun ν h => ⟨h.1.2.hyp, Chars.ball_mono e1 h.1.1⟩) (fun ν h => z ν h.1.1 h.1.2 h.2) ⟨m.1, Chars.ball_mono le m.2⟩
      (clo_le_clo_of_le (adjoin_le (const_lims o) (Set.range_subset_iff.2 k)) (H χ m))
  intro i
  obtain ⟨k, g⟩ := gen i
  obtain ⟨c, c0, ev⟩ := gen_alg C g e0
  have hc := ((continuous_algebraMap _ C).comp' g.cont).const_mul c
  rw [← inv_smul_smul₀ c0 fun g => algebraMap _ C (l i g)]
  exact smul_lims o _ (log_lims o hc (by simp [g.add, mul_add]) ((ev_exp hc (by simp [g.add, mul_add]) (e0.trans_le e1)).mono fun x h =>
    ⟨g.hyp fun g => (h.2 g).2.trans (mul_assoc _ _ _).symm, h.1⟩) (ev.mono fun j h => ⟨_, h, rfl⟩))

variable {Q : Chars 𝒯.G C → Prop} (h : ∀ᶠ y in 𝒯.far 𝔈 t C m, Q y.2)
include h

theorem theta {r : ℝ} (hr : r < 1) : ∃ ξ : Chars 𝒯.G C, IsOfFinOrder ξ ∧ ∀ k, ∀ δ ∈ Set.range (An.Runge.up (p := p) C), δ ∈ Chars.ball C .univ r →
    δ ∈ hyp C 𝒯.S.π .univ k → δ ∈ 𝒯.hyp t C m → Q (ξ * δ) ∧ IsFar ((ξ * δ).comp 𝒯.S.π) := by
  obtain ⟨a, ha, b, hb, H⟩ := eventually_inf.1 (eventually_inf_principal.1 h)
  replace hb := mem_comap'.1 (mem_inf_principal.1 (mem_iSup.1 (mem_iSup.1 hb r) hr))
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 1
  obtain ⟨c, far⟩ := exists_isFar (C := C) K Companions₂.RigidExponentials.odd
  have A := 𝒯.S.far_of 1 (fun u h => (𝒯.ℓ_unit h).trans (by simp)) (P := (· ∈ a)) ha r hr
  have B := 𝒯.isLocal.level (R := C) Companions₂.RigidExponentials.odd (z.map (algebraMap _ C)) 1 (by simp [Blk.tOf]) c r hr
  obtain ⟨n, ev, A, B, hb⟩ := (Nat.frequently_even.and_eventually (A.and (B.and hb))).exists
  have fin := 𝒯.E.isOfFinOrder_θ (z.map (algebraMap _ C)) n
  refine ⟨_, fin, ?_⟩
  rintro k _ ⟨η, rfl⟩ bl w mem
  have bl' := Chars.ball_anti (Set.subset_univ (𝒯.E.D : Set 𝒯.G)) bl
  replace A := A ev _ bl' (z.map (algebraMap _ C)) 1 fun x => by rw [Roots.map_e, hz]
  replace B := B ev _ bl'
  have val (g) : (𝒯.E.θ (z.map (algebraMap _ C)) n g : C) = algebraMap ℂ_[p] C (𝒯.E.θ z n g) := by rw [Edge.θ_apply, Roots.map_e]; rfl
  dsimp only at B
  generalize 𝒯.E.θ (z.map (algebraMap _ C)) n = ξ at A B val fin ⊢
  obtain ⟨χ, e⟩ : ∃ χ : Kˣ →ₜ* ℂ_[p]ˣ, ∀ u, ((ξ * An.Runge.up C η) (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (χ u) :=
    ⟨(𝒯.E.θ z n * An.Runge.up ℂ_[p] η).comp 𝒯.S.π, fun u =>
      (congrArg₂ (· * ·) (val (𝒯.S.π u)) (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C (η (𝒯.S.π u)))).trans (RingHom.map_mul ..).symm⟩
  replace w := hyp_shift w (hyp_fin ξ fin)
  replace mem := hyp_shift mem (hyp_fin ξ fin)
  rw [mul_comm] at w mem
  have alg := (L.Loc.isAlg_of_wt (χ := χ) (k := k) fun σ => (algebraMap ℂ_[p] C).injective <| by
    rw [← wt_map χ _ (continuous_algebraMap ℂ_[p] C) (fun _ => (IsScalarTower.algebraMap_apply ..).symm) e, map_intCast]; exact w σ (Finset.mem_univ _)).1
  refine ⟨H _ ⟨A χ alg fun u _ => e u, hb rfl fun g => ?_⟩ ⟨mul_one _, mem, e⟩, ?_⟩
  · have : algebraMap _ C (Vec.ex 𝔈 ((𝒯.E.ℓ g).toAdd / (p : ℚ_[p]) ^ n)) = (ξ g : C) := by rw [val, Edge.θ_apply, hz, Units.val_one, PadicInt.coe_one, one_mul]
    dsimp only
    rw [this, Chars.mul_apply, Units.val_mul, ← mul_sub_one, norm_mul, CriticalPoints₂.norm_eq_one, one_mul]; exact bl g trivial
  obtain ⟨j, rfl⟩ := ev.two_dvd
  exact (B ((ξ * An.Runge.up C η).comp 𝒯.S.π) fun _ _ => by rw [𝒯.π_eq]; exact (mul_one _).symm).elim (far _ j)

theorem far_dense (hT : T ≠ .univ) (sub : cmType K t ⊆ T) {X : Set (Chars 𝒯.G C)} (aff : Chars.Affinoid X) : ∃ U ⊆ hyp C 𝒯.S.π T m, Chars.Affinoid U ∧
    ∀ ψ ∈ X, ψ ∈ hyp C 𝒯.S.π T m → ψ ∈ U ∧ ∀ f : _ → C, Chars.Approx U f → (∀ χ ∈ U, Q χ ∧ IsFar (χ.comp 𝒯.S.π) → f χ = 0) → f ψ = 0 := by
  obtain ⟨η, w⟩ := exists_hyp (π := 𝒯.S.π) C m (𝒯.π₀ ▸ 𝒯.alone.inj)
  obtain ⟨ε, e0, e1, bl⟩ := Chars.exists_ball (An.Runge.up C η)
  obtain ⟨ξ, fin, H⟩ := theta h e1
  have w' : An.Runge.up C η ∈ hyp C 𝒯.S.π T m := fun σ _ => w σ (Finset.mem_univ _)
  have h1 : ξ * An.Runge.up C η ∈ hyp C 𝒯.S.π T m := by rw [mul_comm]; exact hyp_shift w' (hyp_fin ξ fin)
  obtain ⟨r₀, r0, r1, big⟩ := (aff.union (.singleton (ξ * An.Runge.up C η))).subset_ball
  obtain ⟨r, lt, le, R⟩ := runge 𝒯 C hT r1
  have mul (ν) (k : ν ∈ An.Runge.cut (hyp C 𝒯.S.π T 0) r) : ξ * An.Runge.up C η * ν ∈ An.Runge.cut (hyp C 𝒯.S.π T m) r :=
    ⟨hyp_shift h1 k.1, Chars.mul_mem_ball lt (Chars.ball_mono le (big (.inr rfl))) k.2⟩
  refine ⟨An.Runge.cut _ r, Set.inter_subset_left, (Chars.affinoid_ball lt).mono Set.inter_subset_right,
    fun ψ x y => ⟨⟨y, Chars.ball_mono le (big (.inl x))⟩, fun f ap z => ?_⟩⟩
  rw [← mul_div_cancel (ξ * An.Runge.up C η) ψ]
  refine R (fun ν => f (ξ * An.Runge.up C η * ν)) (ap.affine ((Chars.affinoid_ball lt).mono Set.inter_subset_right) (ξ * An.Runge.up C η) (.id _) mul)
    _ (lt_min e0 r0) (inf_le_right.trans le) ?_ _ ⟨hyp_div y h1, Chars.div_mem_ball r1 (big (.inl x)) (big (.inr rfl))⟩
  rintro _ b a ⟨ν, rfl⟩
  refine z _ (mul _ ⟨a.hyp, Chars.ball_mono (inf_le_right.trans le) b⟩) ?_
  rw [mul_assoc]
  exact H _ _ ⟨η * ν, MonoidHom.map_mul ..⟩ (Chars.mul_mem_ball e1 bl (Chars.ball_mono inf_le_left b)) (hyp_mul w (hyp_of_pow a.choose_spec.2))
    fun σ s => hyp_shift w' a.hyp σ (sub s)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
