import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Periods.DenseTwists
noncomputable section
open scoped Classical Matrix PowerSeries TensorProduct ArtinSoluble.L.Blk.Sen ArtinSoluble.L.Blk.GalAux
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods.Layer
open ArtinSoluble ArtinSoluble.L Filter Topology An.Runge
open An (hyp expChar)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p}
  {𝔈 : L.Loc.Curve p} {m : Emb p K → ℤ} {T : Finset (Emb p K)} {V : Type} [NormedAddCommGroup V] [NormedSpace C V] [CompleteSpace V] [IsUltrametricDist V]

variable (C 𝒯 V) in
theorem runge_vec (hT : T ≠ .univ) {r₀ : ℝ} (h0 : r₀ < 1) : ∃ r < 1, r₀ ≤ r ∧ ∀ f : Chars 𝒯.G C → V, Chars.Approx (An.Runge.cut (hyp C 𝒯.S.π T 0) r) f →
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

theorem fin_up {ξ : Chars 𝒯.G C} (h : IsOfFinOrder ξ) : ∃ η, An.Runge.up (p := p) C η = ξ := by
  obtain ⟨n, n0, e⟩ := h.exists_pow_eq_one
  have ex (g : 𝒯.G) : ∃ a, algebraMap (PadicAlgCl p) C a = ξ g :=
    minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (IsIntegral.of_pow n0 (by
      rw [← Units.val_pow_eq_pow_val, ← ContinuousMonoidHom.pow_apply, e]; exact isIntegral_one))))
  choose a e using ex
  have iso := algebraMap_isometry (PadicAlgCl p) C
  have c : Continuous a := iso.comp_continuous_iff.1 ((Units.continuous_val.comp ξ.continuous).congr fun g => (e g).symm)
  exact ⟨⟨MonoidHom.toHomUnits ⟨⟨a, iso.injective (by simp [e])⟩, fun _ _ => iso.injective (by simp [e])⟩, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩, Chars.ext_val e⟩

variable (𝒯 t C 𝔈 m) in
theorem layers : ∃ ζ : L.Roots p C, ∀ Q : Chars 𝒯.G C → Prop,
    ((∀ r < (1 : ℝ), ∀ᶠ n in atTop, Even n → ∀ δ ∈ 𝒯.hyp t C m, δ ∈ Chars.ball C .univ r → Q (𝒯.E.θ ζ n * δ)) → ∀ᶠ y in 𝒯.far 𝔈 t C m, Q y.2) ∧
    ((∀ᶠ y in 𝒯.far 𝔈 t C m, Q y.2) → ∀ r < (1 : ℝ), ∀ᶠ n in atTop, Even n → ∀ k, ∀ δ ∈ Set.range (An.Runge.up (p := p) C), δ ∈ Chars.ball C .univ r →
      δ ∈ hyp C 𝒯.S.π .univ k → δ ∈ 𝒯.hyp t C m → Q (𝒯.E.θ ζ n * δ)) := by
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 1
  have val (n : ℕ) (g : 𝒯.G) : (𝒯.E.θ (z.map (algebraMap _ C)) n g : C) = algebraMap ℂ_[p] C (𝒯.E.θ z n g) := by rw [Edge.θ_apply, Roots.map_e]; rfl
  have nrm (n : ℕ) (δ : Chars 𝒯.G C) (g : 𝒯.G) :
      ‖((𝒯.E.θ (z.map (algebraMap _ C)) n * δ) g : C) - algebraMap _ C (Vec.ex 𝔈 ((𝒯.E.ℓ g).toAdd / (p : ℚ_[p]) ^ n))‖ = ‖(δ g : C) - 1‖ := by
    have : algebraMap _ C (Vec.ex 𝔈 ((𝒯.E.ℓ g).toAdd / (p : ℚ_[p]) ^ n)) = (𝒯.E.θ (z.map (algebraMap _ C)) n g : C) := by
      rw [val, Edge.θ_apply, hz, Units.val_one, PadicInt.coe_one, one_mul]
    rw [this, Chars.mul_apply, Units.val_mul, ← mul_sub_one, norm_mul, CriticalPoints₂.norm_eq_one, one_mul]
  have fin := 𝒯.E.isOfFinOrder_θ (z.map (algebraMap _ C))
  refine ⟨z.map (algebraMap _ C), fun Q => ⟨fun h => ?_, fun h r hr => ?_⟩⟩
  · have ev : ∀ᶠ x in Vec.far 𝔈 K, Even x.n := eventually_iSup.2 fun j => eventually_inf_principal.2 (.of_forall fun _ h => h.even)
    refine eventually_inf_principal.2 (eventually_inf.2 ⟨_, mem_inf_of_left (ev.prod_inl _), {y | Even y.1.n → y.2 ∈ 𝒯.hyp t C m → Q y.2},
      mem_iSup.2 fun r => mem_iSup.2 fun hr => mem_inf_principal.2 (((h r hr).comap _).mono ?_), fun y a b => a.2 a.1 b.2.1⟩)
    rintro ⟨x, χ⟩ H b e mem
    obtain ⟨δ, rfl⟩ := mul_left_surjective (𝒯.E.θ (z.map (algebraMap _ C)) x.n) χ
    exact H e δ (by simpa using hyp_shift mem (hyp_fin _ (fin x.n).inv)) fun g _ => (nrm x.n δ g).ge.trans (b g)
  obtain ⟨a, ha, b, hb, H⟩ := eventually_inf.1 (eventually_inf_principal.1 h)
  filter_upwards [𝒯.S.far_of 1 (fun u h => (𝒯.ℓ_unit h).trans (by simp)) (P := (· ∈ a)) ha r hr,
    mem_comap'.1 (mem_inf_principal.1 (mem_iSup.1 (mem_iSup.1 hb r) hr))] with n A hb ev
  rintro k _ ⟨η, rfl⟩ bl w mem
  replace A := A ev _ (Chars.ball_anti (Set.subset_univ (𝒯.E.D : Set 𝒯.G)) bl) (z.map (algebraMap _ C)) 1 fun x => by rw [Roots.map_e, hz]
  specialize val n; specialize nrm n; specialize fin n
  generalize 𝒯.E.θ (z.map (algebraMap _ C)) n = ξ at A nrm val fin ⊢
  obtain ⟨χ, e⟩ : ∃ χ : Kˣ →ₜ* ℂ_[p]ˣ, ∀ u, ((ξ * An.Runge.up C η) (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (χ u) :=
    ⟨(𝒯.E.θ z n * An.Runge.up ℂ_[p] η).comp 𝒯.S.π, fun u =>
      (congrArg₂ (· * ·) (val (𝒯.S.π u)) (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C (η (𝒯.S.π u)))).trans (RingHom.map_mul ..).symm⟩
  replace w := hyp_shift w (hyp_fin ξ fin)
  replace mem := hyp_shift mem (hyp_fin ξ fin)
  rw [mul_comm] at w mem
  have alg := (L.Loc.isAlg_of_wt (χ := χ) (k := k) fun σ => (algebraMap ℂ_[p] C).injective <| by
    rw [← wt_map χ _ (continuous_algebraMap ℂ_[p] C) (fun _ => (IsScalarTower.algebraMap_apply ..).symm) e, map_intCast]; exact w σ (Finset.mem_univ _)).1
  refine H _ ⟨A χ alg fun u _ => e u, hb rfl fun g => ?_⟩ ⟨mul_one _, mem, e⟩
  exact (nrm _ g).trans_le (bl g trivial)

theorem approx_sum {I : Type} [Fintype I] {X U : Set (Chars 𝒯.G C)} {f : I → Chars 𝒯.G C → C} (hf : ∀ i, An.HolOn X (f i)) (aff : Chars.Affinoid U) {χ : Chars 𝒯.G C}
    (h : ∀ ν ∈ U, χ * ν ∈ X) {x : I → Chars 𝒯.G C → V} (hx : ∀ i, Chars.Approx U (x i)) : Chars.Approx U fun ν => ∑ i, f i (χ * ν) • x i ν := by
  have e (ν : Chars 𝒯.G C) : ν.comp (.id 𝒯.G) = ν := rfl
  have a := aff.affine χ (.id 𝒯.G)
  simp only [e] at a
  have b (i : I) := (hf i ((χ * ·) '' U) (Set.forall_mem_image.2 h) a).affine aff χ (.id 𝒯.G) fun ν k => by rw [e]; exact ⟨ν, k, rfl⟩
  simp only [e] at b
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (Chars.Approx U) (fun _ _ => .add) (.const 0) fun i _ => ((b i).smul aff (hx i) :)

set_option maxHeartbeats 400000 in
theorem cancel (hT : cmType K t ≠ .univ) {I : Type} [Fintype I] {u : Chars 𝒯.G C → C} (hu : 𝒯.E.HolNear u)
    (ne : ∀ ζ δ, ¬ ∀ ξ : Chars 𝒯.G C, IsOfFinOrder ξ → ∃ᶠ n in atTop, u (𝒯.E.θ ζ n * (δ * ξ)) = 0) {f : I → Chars 𝒯.G C → C}
    (hf : ∀ i, An.HolOn (𝒯.hyp t C m) (f i)) {x : I → Chars 𝒯.G C → V} (hx : ∀ i, 𝒯.E.HolNear (x i))
    (h : ∀ᶠ y in 𝒯.far 𝔈 t C m, u y.2 • ∑ i, f i y.2 • x i y.2 = 0) : ∀ᶠ y in 𝒯.far 𝔈 t C m, ∑ i, f i y.2 • x i y.2 = 0 := by
  obtain ⟨ζ, Ly⟩ := layers 𝒯 t C 𝔈 m
  obtain ⟨δ, ⟨η, eη⟩, w, ne⟩ : ∃ δ ∈ Set.range (An.Runge.up (p := p) (G := 𝒯.G) C), δ ∈ hyp C 𝒯.S.π .univ m ∧ ∀ᶠ n in atTop, u (𝒯.E.θ ζ n * δ) ≠ 0 := by
    obtain ⟨η, w⟩ := exists_hyp (π := 𝒯.S.π) C m (𝒯.π₀ ▸ 𝒯.alone.inj)
    obtain ⟨ξ, fin, n⟩ := not_forall₂.1 (ne ζ (An.Runge.up C η))
    obtain ⟨ν, e⟩ := fin_up fin
    exact ⟨An.Runge.up C η * ξ, ⟨η * ν, by rw [MonoidHom.map_mul, e]⟩, hyp_shift w (hyp_fin ξ fin), not_frequently.1 n⟩
  have w' : δ ∈ 𝒯.hyp t C m := fun σ _ => w σ (Finset.mem_univ _)
  refine (Ly fun χ => ∑ i, f i χ • x i χ = 0).1 fun s hs => ?_
  obtain ⟨r₀, r0, r1, big⟩ := ((Chars.affinoid_ball hs).union (.singleton δ)).subset_ball
  obtain ⟨r, lt, le, R⟩ := runge_vec 𝒯 C V hT r1
  have aff : Chars.Affinoid (Chars.ball C (.univ : Set 𝒯.G) r) := Chars.affinoid_ball lt
  have aff' : Chars.Affinoid (An.Runge.cut (hyp C 𝒯.S.π (cmType K t) 0) r) := aff.mono Set.inter_subset_right
  filter_upwards [ne, (Ly fun χ => u χ • ∑ i, f i χ • x i χ = 0).2 h r₀ r1,
    (𝒯.E.tendsto_θ_mul ζ δ).eventually ((hu.approx aff).and (eventually_all.2 fun i => (hx i).approx aff'))] with n ne H ap ev ψ mem bl
  have h1 : 𝒯.E.θ ζ n * δ ∈ 𝒯.hyp t C m := by rw [mul_comm]; exact hyp_shift w' (hyp_fin _ (𝒯.E.isOfFinOrder_θ ζ n))
  generalize 𝒯.E.θ ζ n = ξ at ne H ap h1 ⊢
  obtain ⟨ε, e0, nz⟩ := Chars.tiny_basis.eventually_iff.1 ((ap.1.tendsto_tiny (r0.trans_le le)).eventually_ne (b₂ := 0) (by simpa only [mul_one] using ne))
  rw [← mul_div_cancel δ ψ, ← mul_assoc]
  refine R (fun ν => ∑ i, f i (ξ * δ * ν) • x i (ξ * δ * ν)) ?_ _ (lt_min e0 r0) (inf_le_right.trans le) ?_ _
    ⟨hyp_div mem w', Chars.div_mem_ball r1 (big (.inl bl)) (big (.inr rfl))⟩
  · have k : ∀ ν ∈ An.Runge.cut (hyp C 𝒯.S.π (cmType K t) 0) r, ξ * δ * ν ∈ 𝒯.hyp t C m := fun ν k => hyp_shift h1 k.1
    exact (approx_sum hf aff' k ap.2 :)
  rintro _ b a ⟨ν, rfl⟩
  refine (smul_eq_zero_iff_right (nz (Chars.ball_mono inf_le_left b))).1 ?_
  simp only [mul_assoc]
  exact H ev _ _ ⟨η * ν, by rw [MonoidHom.map_mul, eη]⟩ (Chars.mul_mem_ball r1 (big (.inr rfl)) (Chars.ball_mono inf_le_right b)) (hyp_mul w (hyp_of_pow a.choose_spec.2))
    (hyp_shift w' a.hyp)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods.Layer
