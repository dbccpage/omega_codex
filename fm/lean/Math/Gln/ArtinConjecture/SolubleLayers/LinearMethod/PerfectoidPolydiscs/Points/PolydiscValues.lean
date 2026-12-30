import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.NullstellensatzLattice

noncomputable section
open Filter Topology

namespace ArtinSoluble.L.BerkovichSpaces.BerkovichPoints
open C.Rec C.Rec.Disc
variable {p : ℕ} [hp : Fact p.Prime] {ι X : Type} [Fintype ι] (D : Disc p ι X) {ρ B : ℝ}

@[simp] theorem ev_coord (x i a) : Hol.ev D x (Hol.coord D i a) = D.T x i a := Hol.ev_mk (T_mem i a) x

def coordChar (i : ι) : AddChar (PInvertedNaturals p) (Hol D) := ⟨Hol.coord D i, by ext; simp, fun a b => by ext; simp [AddChar.map_add_eq_mul]⟩

def mono (a : ι → PInvertedNaturals p) : Hol D := ∏ i, Hol.coord D i (a i)

@[simp] theorem ev_mono (x a) : Hol.ev D x (mono D a) = D.mon a x := by simp [mono, mon]

variable {D}

theorem rad_le (h : 0 ≤ ρ) {x} : D.rad x ≤ ρ ↔ ∀ i, ‖D.T x i 1‖ ≤ ρ := pi_norm_le_iff_of_nonneg h

theorem mem_spec {x} : x ∈ spec D ↔ ∃ ρ ∈ Set.Ioo 0 1, x ∈ ball D ρ := by simp only [spec, Set.mem_iUnion, exists_prop]

theorem ball_mono : Monotone (ball D) := fun _ _ le _ h f B k => h f B fun x hx => k x (hx.trans le)

def IsNull (g : ℕ → Hol D) : Prop := ∀ ρ < 1, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, D.rad x ≤ ρ → ‖Hol.ev D x (g n)‖ ≤ ε

theorem IsNull.mul {g : ℕ → Hol D} (h : IsNull g) (f : Hol D) : IsNull fun n => f * g n := fun ρ hρ ε hε => by
  obtain ⟨B, B0, hB⟩ := Ser.approx_bound (mem_holIn.1 (Hol.mem D f)) hρ
  filter_upwards [h ρ hρ _ (div_pos hε B0)] with n h x hx
  rw [map_mul]; exact (norm_mul_le_of_le (hB x hx) (h x hx)).trans_eq (mul_div_cancel₀ _ B0.ne')

theorem exists_seq (f : Hol D) : ∃ g : ℕ → Hol D, (∀ n, g n ∈ Submodule.span ℂ_[p] (.range (mono D))) ∧ IsNull fun n => f - g n := by
  obtain ⟨g, m, h⟩ := Ser.approx_seq (mem_holIn.1 (Hol.mem D f))
  have ex (n) := Ser.poly_ind (P := fun g => ∃ G ∈ Submodule.span ℂ_[p] (.range (mono D)), ∀ x, Hol.ev D x G = g x)
    (fun r _ a => ⟨_, Submodule.smul_mem _ r (Submodule.subset_span ⟨a, rfl⟩), by simp⟩)
    (fun _ _ ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, add_mem a b, by simp [e, e']⟩) (m n)
  choose G m e using ex
  exact ⟨G, m, by simpa only [IsNull, map_sub, e] using h⟩

variable {Ω : Type} [NormedField Ω]

theorem norm_char (t : AddChar (PInvertedNaturals p) Ω) (a : PInvertedNaturals p) : ‖t a‖ = ‖t 1‖ ^ ((a : ℚ) : ℝ) := by
  obtain ⟨n, m, e⟩ := a.2
  have e' : p ^ n • a = m • 1 := Subtype.ext (by simpa [mul_comm, Ser.coe_nat] using e)
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero n hp.out.ne_zero), ← norm_pow, ← t.map_nsmul_eq_pow, e',
    t.map_nsmul_eq_pow, norm_pow, ← Real.rpow_mul_natCast (norm_nonneg _), ← Real.rpow_natCast]
  exact congrArg _ (by exact_mod_cast e.symm)

variable [NormedAlgebra ℂ_[p] Ω]

def Under (ρ : ℝ) (L : Hol D → Ω) : Prop := ∀ f B, (∀ x, D.rad x ≤ ρ → ‖Hol.ev D x f‖ ≤ B) → ‖L f‖ ≤ B

theorem Under.tendsto {L : Hol D → Ω} (h : Under ρ L) (h1 : ρ < 1) (g) (n : IsNull g) : Tendsto (fun n => L (g n)) atTop (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (n ρ h1 ε hε).mono fun _ k => mem_closedBall_zero_iff.2 (h _ _ k)

theorem lin_ext (L L' : Hol D →ₗ[ℂ_[p]] Ω) (h : ∀ g, IsNull g → Tendsto (fun n => L (g n)) atTop (𝓝 0))
    (h' : ∀ g, IsNull g → Tendsto (fun n => L' (g n)) atTop (𝓝 0)) (e : ∀ a, L (mono D a) = L' (mono D a)) (f) : L f = L' f := by
  obtain ⟨g, m, n⟩ := exists_seq f
  have eq (n) : L (g n) = L' (g n) := LinearMap.eqOn_span (Set.forall_mem_range.2 e) (m n)
  simpa [eq, sub_eq_zero] using (h _ n).sub (h' _ n)

variable [IsUltrametricDist Ω] {φ ψ : Hol D →ₐ[ℂ_[p]] Ω}

theorem hom_ext (h : .of φ ∈ spec D) (h' : .of ψ ∈ spec D) (e : ∀ i a, φ (Hol.coord D i a) = ψ (Hol.coord D i a)) : φ = ψ := by
  obtain ⟨ρ, hρ, h : Under ρ φ⟩ := mem_spec.1 h
  obtain ⟨σ, hσ, h' : Under σ ψ⟩ := mem_spec.1 h'
  exact AlgHom.ext (lin_ext φ.toLinearMap ψ.toLinearMap (h.tendsto hρ.2) (h'.tendsto hσ.2) fun a => by simp [mono, e])

variable (φ) in
def coords (i : ι) : AddChar (PInvertedNaturals p) Ω := φ.toMonoidHom.compAddChar (coordChar D i)

@[simp] theorem coords_apply (i a) : coords φ i a = φ (Hol.coord D i a) := rfl

theorem coord_le {x} (h : x ∈ ball D ρ) (i) : x (Hol.coord D i 1) ≤ ρ := h _ _ fun x hx => by rw [ev_coord]; exact (Ser.norm_T_le x i).trans hx

theorem coord_lt {x} (h : x ∈ spec D) (i) : x (Hol.coord D i 1) < 1 := (mem_spec.1 h).elim fun _ h => (coord_le h.2 i).trans_lt h.1.2

variable [CompleteSpace Ω]

variable (D) in
theorem exists_point (hρ : ρ ∈ Set.Ioo 0 1) (t : ι → AddChar (PInvertedNaturals p) Ω) (h : ∀ i, ‖t i 1‖ ≤ ρ) : ∃ φ : Hol D →ₐ[ℂ_[p]] Ω, .of φ ∈ ball D ρ ∧
    (∀ i a, φ (Hol.coord D i a) = t i a) ∧ ∀ f, HasSum (fun a => D.coeff (Hol.ev D · f) a • ∏ i, t i (a i)) (φ f) := by
  classical
  have le (c : ℂ_[p]) (a : ι → PInvertedNaturals p) : ‖c • ∏ i, t i (a i)‖ ≤ ‖c‖ * ρ ^ deg a := by
    rw [norm_smul, norm_prod, show deg a = ∑ i, ((a i : ℚ) : ℝ) by simp [deg], Real.rpow_sum_of_pos hρ.1]
    gcongr with i
    rw [norm_char]; exact Real.rpow_le_rpow (norm_nonneg _) (h i) (Ser.exponent_nonneg₂ _)
  have ex (f) : Summable fun a => D.coeff (Hol.ev D · f) a • ∏ i, t i (a i) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun a => le _ a) ((isSeries_coeff (Hol.mem D f)).1 ρ hρ.1 hρ.2))
  obtain ⟨L, sum⟩ : ∃ L : Hol D →ₗ[ℂ_[p]] Ω, ∀ f, HasSum (fun a => D.coeff (Hol.ev D · f) a • ∏ i, t i (a i)) (L f) := by
    choose L sum using ex
    refine ⟨⟨⟨L, fun f g => (sum _).unique ?_⟩, fun c f => (sum _).unique ?_⟩, sum⟩
    · rw [show D.coeff (Hol.ev D · (f + g)) = _ from (coeff_add (Hol.mem D f) (Hol.mem D g) :)]
      simpa only [Pi.add_apply, add_smul] using (sum f).add (sum g)
    · rw [show D.coeff (Hol.ev D · (c • f)) = _ from (coeff_smul c (Hol.mem D f) :)]
      simpa only [Pi.smul_apply, smul_assoc, RingHom.id_apply] using (sum f).const_smul c
  have un : Under ρ L := fun f B k => (sum f).tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun a =>
    (le _ a).trans ((norm_le_iff_on (Hol.mem D f) hρ.1 hρ.2).1 k a)
  have val (a) : L (mono D a) = ∏ i, t i (a i) := by
    rw [← (sum _).tsum_eq, funext (ev_mono D · a)]; simp [coeff_mon]
  have mul (f) : (∀ a, L (f * mono D a) = L f * L (mono D a)) → ∀ g, L (f * g) = L f * L g :=
    lin_ext (L ∘ₗ .mulLeft _ f) (L f • L) (fun g n => un.tendsto hρ.2 _ (n.mul f)) fun g n => by simpa using (un.tendsto hρ.2 g n).const_mul (L f)
  refine ⟨.ofLinearMap L ?_ fun f => mul f fun a => ?_, un, fun i a => ?_, sum⟩
  · rw [show 1 = mono D 0 by ext; simp [mon], val]; simp
  · rw [mul_comm, mul_comm (L f)]
    refine mul _ (fun b => ?_) f
    rw [show mono D a * mono D b = mono D (a + b) by ext; simp [Ser.mon_add]]
    simp [val, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
  · rw [show Hol.coord D i a = mono D (Pi.single i a) by ext; simp [Ser.mon_single]]
    exact (val _).trans ((Fintype.prod_eq_single i fun j n => by simp [n]).trans (by simp))

theorem hasSum_point (h : .of φ ∈ spec D) (f) : HasSum (fun a => D.coeff (Hol.ev D · f) a • ∏ i, φ (Hol.coord D i (a i))) (φ f) := by
  obtain ⟨ρ, hρ, m⟩ := mem_spec.1 h
  obtain ⟨ψ, a, b, c⟩ := exists_point D hρ (coords φ) (coord_le m)
  obtain rfl := hom_ext (mem_spec.2 ⟨ρ, hρ, a⟩) h b
  exact c f

theorem mem_ball (hρ : ρ ∈ Set.Ioo 0 1) {x} (h : x ∈ spec D) (le : ∀ i, x (Hol.coord D i 1) ≤ ρ) : x ∈ ball D ρ := by
  obtain ⟨Ω, φ, rfl⟩ := exists_geo x
  obtain ⟨ψ, a, b, -⟩ := exists_point D hρ (coords φ) le
  rwa [← hom_ext (mem_spec.2 ⟨ρ, hρ, a⟩) h b]

theorem exists_radius {V} (c : IsCompact V) (h : V ⊆ spec D) : ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ V, ∀ i, x (Hol.coord D i 1) < ρ := by
  have : ∀ᶠ ρ in 𝓝 1, ∀ x ∈ V, ∀ i, x (Hol.coord D i 1) < ρ := c.eventually_forall_of_forall_eventually fun x hx => eventually_all.2 fun i =>
    (Pt.continuous_val _).snd'.continuousAt.eventually_lt continuousAt_fst (coord_lt (h hx) i)
  exact (Eventually.and (Ioo_mem_nhdsLT one_pos) (nhdsWithin_le_nhds this)).exists

theorem exists_ball {V} (c : IsCompact V) (h : V ⊆ spec D) : ∃ ρ ∈ Set.Ioo 0 1, V ⊆ ball D ρ :=
  (exists_radius c h).imp fun _ k => ⟨k.1, fun x hx => mem_ball k.1 (h hx) fun i => (k.2 x hx i).le⟩

theorem ball_subset {c : ℂ_[p]} (c1 : ‖c‖ < 1) : ball D ‖c‖ ⊆ closure (cpt D '' {x | D.rad x ≤ ‖c‖}) := fun x hx => by
  have := D.nonempty
  have p0 := hp.out.ne_zero
  obtain ⟨U, hom, le, lim⟩ := exists_classical x
  obtain ⟨d, d0, gen⟩ : ∃ d : ℕ → PInvertedNaturals p, (∀ n, d n ≠ 0) ∧ ∀ a, ∀ᶠ n in atTop, ∃ m : ℕ, m • d n = a := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ → PInvertedNaturals p, ∀ n, (d n : ℚ) = ((p : ℚ) ^ n)⁻¹ := ⟨fun n => ⟨((p : ℚ) ^ n)⁻¹, n, 1, by simp [p0]⟩, fun _ => rfl⟩
    refine ⟨d, fun n e => by simpa [e, p0] using (hd n).symm, fun a => ?_⟩
    obtain ⟨k, m, e⟩ := a.2
    exact (eventually_ge_atTop k).mono fun n h => ⟨m * p ^ (n - k), Subtype.ext (by
      simp only [AddSubmonoidClass.coe_nsmul, hd]; simp [← e, mul_assoc, pow_mul_pow_sub _ h, p0])⟩
  choose τ hτ using fun (y : ℕ × (Hol D → ℂ_[p])) i => Ser.exists_addChar (d0 y.1) (y.2 (Hol.coord D i (d y.1)))
  let l := (atTop : Filter ℕ).curry U.1
  have : l.NeBot := frequently_true_iff_neBot _ |>.1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  have snd : Tendsto Prod.snd l U.1 := tendsto_snd.mono_left curry_le_prod
  have eτ (i a) : ∀ᶠ y in l, τ y i a = y.2 (Hol.coord D i a) := eventually_curry_iff.2 <| (gen a).mono fun n ⟨m, e⟩ =>
    (hom.eval id (.X (Hol.coord D i (d n)) ^ m)).mono fun u h => by
      rw [← e, AddChar.map_nsmul_eq_pow, hτ (n, u), show Hol.coord D i (m • d n) = Hol.coord D i (d n) ^ m from (coordChar D i).map_nsmul_eq_pow ..]
      simpa using h.symm
  have small : ∀ᶠ y in l, ∀ i, ‖τ y i 1‖ ≤ ‖c‖ := eventually_all.2 fun i => by
    filter_upwards [eτ i 1, snd.eventually (le _ _ ((coord_le hx i).trans (x.const c).ge)), snd.eventually (hom.const c)] with y a b e
    rwa [← a, e] at b
  obtain ⟨z, hz⟩ := (small.mono fun y h => D.surj _ fun i => (h i).trans_lt c1).choice
  have rad : ∀ᶠ y in l, D.rad (z y) ≤ ‖c‖ := by filter_upwards [hz, small] with y a b; rwa [rad_le (norm_nonneg _), a]
  have pol {g} (h : g ∈ Submodule.span ℂ_[p] (.range (mono D))) : ∀ᶠ y in l, y.2 g = Hol.ev D (z y) g := by
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      filter_upwards [hz, eventually_all.2 fun i => eτ i (a i), snd.eventually (hom.eval id (∏ i, .X (Hol.coord D i (a i))))] with y a b e
      simpa [mono, a, b] using e
    | zero => simpa using snd.eventually (hom.const 0)
    | add f g _ _ a b => filter_upwards [a, b, snd.eventually (hom.add f g)] with y a b e; rw [e, a, b, map_add]
    | smul r f _ a => filter_upwards [a, snd.eventually (hom.smul r f)] with y a e; rw [e, a, map_smul, smul_eq_mul]
  refine mem_closure_of_tendsto (Pt.isEmbedding.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun f => Metric.tendsto_nhds.2 fun ε hε => ?_))
    (rad.mono fun y h => Set.mem_image_of_mem (cpt D) (show z y ∈ _ from h))
  obtain ⟨g, m, null⟩ := exists_seq f
  obtain ⟨n, hn⟩ := (null _ c1 (ε / 3) (by positivity)).exists
  filter_upwards [rad, pol (m n), snd.eventually (Metric.tendsto_nhds.1 (lim (g n)) (ε / 3) (by positivity))] with y r e b
  have a := (abs_sub_map_le_sub x f (g n)).trans (hx _ _ hn)
  have a' := (abs_sub_map_le_sub (cpt D (z y)) f (g n)).trans (hn _ r)
  simp only [Function.comp_apply, cpt, Pt.of_apply, Real.dist_eq, e, abs_le, abs_lt] at a a' b ⊢
  constructor <;> linarith [a.1, a.2, a'.1, a'.2, b.1, b.2]

end ArtinSoluble.L.BerkovichSpaces.BerkovichPoints
