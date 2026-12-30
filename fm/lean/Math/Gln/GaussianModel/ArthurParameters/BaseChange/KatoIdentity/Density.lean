import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Spectrum
import Gln.GaussianModel.ArthurParameters.BaseChange.ConvolutionKernel

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open NumberField Matrix MeasureTheory Filter Topology Chevalley
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing
variable {ι n E H Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : Place E) {g χ : ι → ℂˣ}

section
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (π : Γ →* H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ (ℕ → H)) (I : Subgroup Γ) [Finitary (Γ ⧸ I) I]

structure IsSmoothingOperator (P : H →L[ℂ] H) : Prop where
  star : star P = P
  comm (x) : Commute P (op π x)
  mem (φ : ℕ → H) : (∀ k, ‖φ k‖ ≤ 1) → (∀ k, φ k ∈ fixed π I) → (P <| φ ·) ∈ S

theorem exists_smooths {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A]
    [SecondCountableTopology A] (ν : Measure A) [ν.IsHaarMeasure] (inv : ν.IsInvInvariant) (π : A →* H ≃ₗᵢ[ℂ] H) [IsCont π] {j : Γ →* A} {r : A →* Γ} (cj : Continuous j)
    (cr : Continuous r) (e : ∀ x, r (j x) = x) (comm : ∀ g, r g = 1 → ∀ x, Commute g (j x)) (o : IsOpen (I : Set Γ)) (f) (ε) (pos : 0 < ε) :
    ∃ P, IsSmoothingOperator (π.comp j) (smooth π) I P ∧ ‖P f - f‖ ≤ ε := by
  replace comm (g) := comm (g * (j (r g))⁻¹) (by simp [e])
  let away : A →* A := .mk' (fun g => g * (j (r g))⁻¹) fun g h => by rw [mul_assoc g _ (h * _), ← (comm h _).inv_right.eq]; simp [mul_assoc]
  have := IsCont.comp π (j := away) (continuous_id.mul (cj.comp cr).inv)
  obtain ⟨b, sym, p, one, small⟩ := exists_bump ν (isSmooth_const (π.comp away) f ε pos)
  have c (x) : Commute (op (π.comp j) x) (conv (π.comp away) ν b) := commute_conv _ _ _ fun g y => by
    simpa using congr(π $((show Commute (away g) (j x) from comm g x).eq) y).symm
  refine ⟨conv (π.comp away) ν b, ⟨by rw [star_conv, sym], fun x => (c x).symm, fun φ le fix δ pos => ?_⟩, norm_conv_sub p one fun g ne => small g ne 0⟩
  filter_upwards [eventually_conv (π.comp away) ν b pos, (o.preimage cr).mem_nhds (x := 1) (by simp)] with g h m k
  refine .trans_eq' ((h (φ k)).trans (mul_le_of_le_one_right pos.le (le k))) (congrArg (‖· - _‖) ?_)
  have := congr($((c (r g)⁻¹).eq) (φ k)).trans (congrArg (conv (π.comp away) ν b) (fix k _ (inv_mem m)))
  exact .trans (by simp [away]) (congrArg (π g) this)

variable {π S I} in
theorem mem_closure_approx [SecondCountableTopology Γ] (o : IsOpen (I : Set Γ)) (comm : ∀ x y, Commute (coset π I x) (coset π I y))
    (sm : ∀ f, ∀ ε > 0, ∃ P, IsSmoothingOperator π S I P ∧ ‖P f - f‖ ≤ ε) {z} (z1 : z 1 = 1) (h : z ∈ joint (coset π I)) : z ∈ closure {y | HasApprox π S I id y} := by
  classical
  refine mem_closure_iff.2 fun U p m => ?_
  obtain ⟨t, u, p, sub⟩ := isOpen_pi_iff.1 p z m
  obtain ⟨ε, pos, ball, ε1⟩ := ((t.eventually_all.2 fun x m => eventually_ball_subset ((p x m).1.mem_nhds (p x m).2)).and (eventually_lt_nhds one_pos)).exists_gt
  let s := insert 1 t
  obtain ⟨δ, q, small⟩ := ((Continuous.tendsto' (f := fun δ : ℝ => s.insertNone.card * δ ^ 2) (by fun_prop) 0 0 (by simp)).eventually_lt_const (pow_pos pos 2)).exists_gt
  obtain ⟨f, ne, lt⟩ := h s δ q
  obtain ⟨P, hP, le⟩ := sm f (δ * ‖f‖) (by positivity)
  have c : Commute P (proj π I) := by
    have e : proj π I * P * proj π I = P * proj π I := ContinuousLinearMap.ext fun y => proj_eq_self.2 fun k m =>
      congr($((hP.comm k).eq) (proj π I y)).symm.trans (congrArg P (proj_mem π I y k m))
    exact e.symm.trans (by simpa [hP.star, mul_assoc, show star (proj π I) = proj π I from isSelfAdjoint_starProjection _] using congrArg star e)
  have c' (x) : Commute P (coset π I x) := (c.mul_right (hP.comm x)).mul_right c
  have count : (Set.range (coset π I)).Countable := by
    have := QuotientGroup.discreteTopology o
    have : Countable (Γ ⧸ I) := countable_of_Lindelof_of_discrete
    refine (Set.countable_range fun p : Γ ⧸ I => coset π I p.out).mono ?_
    refine Set.range_subset_iff.2 fun x => ⟨x, ContinuousLinearMap.ext fun y => ?_⟩
    simp only [coset_apply, rep_out (proj_mem π I y)]
  obtain ⟨φ, y, one, acts, near⟩ := exists_near (count.insert P) (by simp [comm, c', fun x => (c' x).symm])
    (Set.forall_mem_insert.2 ⟨.inl hP.star, Set.forall_mem_range.2 fun x => .inr ⟨x⁻¹, (ContinuousLinearMap.eq_adjoint_iff _ _).2 (by simp [inner_coset])⟩⟩)
    s.insertNone (Option.elim' P (coset π I)) (by simp [Option.forall]) (Option.elim' 1 z) (x := f) (ε := ε ^ 2)
    ((Finset.sum_le_card_nsmul _ _ ((δ * ‖f‖) ^ 2) (Finset.forall_mem_insertNone.2 ⟨by gcongr; simpa, fun x m => by gcongr; exact (lt x m).le⟩)).trans_lt
      (by rw [nsmul_eq_mul, mul_pow, ← mul_assoc]; gcongr))
  replace near := Finset.forall_mem_insertNone.1 fun j m => lt_of_pow_lt_pow_left₀ 2 pos.le
    ((Finset.single_le_sum (f := fun j => ‖y (Option.elim' P (coset π I) j) - Option.elim' 1 z j‖ ^ 2) (fun _ _ => sq_nonneg _) (a := j) m).trans_lt near)
  have ne {a : ℂ} (lt : ‖a - 1‖ < ε) : a ≠ 0 := fun e => ε1.not_gt (by simpa [e] using lt)
  refine ⟨fun x => y (coset π I x), sub fun x m => ball x m (mem_ball_iff_norm.2 (near.2 x (Finset.mem_insert_of_mem m))), ?_⟩
  exact hasApprox_of_acts one ((acts P (.inl rfl)).mul (acts _ (.inr ⟨1, rfl⟩))) (mul_ne_zero (ne near.1) (ne (z1 ▸ near.2 1 (by simp [s]))))
    (hP.mem _ (fun k => (norm_coset_le π I 1 _).trans (one k).le) fun _ => proj_mem π I _) (fun _ => (c' 1).eq ▸ proj_mem π I _)
    fun x => ⟨_, acts _ (.inr ⟨x, rfl⟩), fun y => congr($(((c' x).symm.mul_right (comm x 1)).eq) y)⟩

theorem coset_congr {x y : Γ} (m : x⁻¹ * y ∈ I) : coset π I x = coset π I y := ContinuousLinearMap.ext fun f => by
  rw [coset_apply, coset_apply, ← rep_out (proj_mem π I f) x, QuotientGroup.eq.2 m, rep_out (proj_mem π I f)]

theorem commute_coset (h : ∀ ξ, Fixes I (rep π) ξ → ∀ x y, avg I I (rep π) x (avg I I (rep π) y ξ) = avg I I (rep π) y (avg I I (rep π) x ξ)) (x y) :
    Commute (coset π I x) (coset π I y) := ContinuousLinearMap.ext fun f => by
  have e (x y) : coset π I x (coset π I y f) = avg I I (rep π) x (avg I I (rep π) y (proj π I f)) := by
    rw [coset_apply, coset_apply, proj_proj, proj_eq_avg (proj_mem π I _), proj_eq_avg (proj_mem π I _)]
  exact (e x y).trans ((h _ (proj_mem π I f) x y).trans (e y x).symm)

theorem acts_le {φ : ℕ → H} (one : ∀ k, ‖φ k‖ = 1) {A a} (h : Acts φ A a) : ‖a‖ ≤ ‖A‖ :=
  le_of_tendsto' (h.inner one).norm fun k => by grw [norm_inner_le_norm, A.le_opNorm]; simp [one]

end

variable {v} in
theorem isCompact_iwahori (ℓ : Tame v) : IsCompact (iwahori G ℓ : Set (G.points (v.adicCompletion E))) :=
  (G.isCompact_integral v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_iwahori G ℓ)) (iwahori_le_integral G ℓ)

variable {v} in
theorem coset_add (ℓ : Tame v) (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) {μ ν} (p : C.IsDominant μ) (q : C.IsDominant ν) (y) :
    coset π (iwahori G ℓ) (step G ℓ μ) (coset π (iwahori G ℓ) (step G ℓ ν) y) = coset π (iwahori G ℓ) (step G ℓ (μ + ν)) y := by
  rw [step_add, ← proj_coset G ℓ π q fun u m => radical_le G ℓ (step_conj ℓ p m).2]; simp only [coset_apply, proj_proj]

theorem acts_shift (ℓ : Tame v) (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) (one : ℓ.d = 1) {φ μ c} : Acts φ (shift G ℓ π μ) c ↔
    Acts φ (coset π (iwahori G ℓ) (step G ℓ μ)) (((v.asIdeal.absNorm : ℂ) ^ ∑ i, μ i)⁻¹ * c) := by
  have ne := zpow_ne_zero (∑ i, μ i) (Nat.cast_ne_zero (R := ℂ) |>.2 (Spectrum.absNorm_ne_zero v))
  rw [shift, one, pow_one, ← step]
  exact ⟨fun h => by simpa only [inv_smul_smul₀ ne] using h.smul ((v.asIdeal.absNorm : ℂ) ^ ∑ i, μ i)⁻¹,
    fun h => by simpa only [mul_inv_cancel_left₀ ne] using h.smul ((v.asIdeal.absNorm : ℂ) ^ ∑ i, μ i)⟩

theorem exists_occurs {z} (h : HasApprox (localRep G v) (smooth (automorphic G E)) (G.integral v) id z) :
    z ∈ (setting G v).ω '' {χ | Dominant χ ∧ ∀ ℓ : Tame v, Occurs G ℓ (χ ^ ℓ.d)} := by
  obtain ⟨V, _, _, ρ, germ⟩ := exists_germs (localRep G v) (smooth (automorphic G E)) fun x _ => rep_smooth _ (G.place v x)
  obtain ⟨ξ, ne, fix, e⟩ := (germ _ _ _).1 (G.isOpen_integral v) h
  obtain ⟨χ, dom, eq, ξ, ne, fix, e⟩ := (setting G v).exists_dominant fix ne e
  obtain ⟨φ, m, ne, fix, e⟩ := (germ (iwahori G (full v)) (fun μ : Subtype C.IsDominant => step G (full v) μ)
    fun μ => ((v.asIdeal.absNorm : ℂ) ^ ∑ i, μ.1 i)⁻¹ * char μ.1 χ).2 (.id _) continuous_id (isCompact_iwahori G _) ⟨ξ, ne, fix, fun μ => by
      rw [mul_smul]; exact (eq_inv_smul_iff₀ (zpow_ne_zero _ (setting G v).q_ne)).2 (e μ μ.2)⟩
  obtain ⟨ψ, one, sm, mem, acts⟩ := exists_units (automorphic G E) ne
  refine ⟨χ, ⟨dom, fun ℓ => ⟨ψ, sm m, one, fun μ p => ?_⟩⟩, eq⟩
  refine ((acts_shift G v (full v) (localRep G v) rfl).2 (acts _ _ (e ⟨ℓ.d • μ, fun i => by rw [dotProduct_smul]; exact nsmul_nonneg (p i).le _⟩))).congr fun k => ?_
  rw [shift_eq G ℓ (localRep G v) p.isDominant (mem _ fix k), map_pow, show char μ χ ^ ℓ.d = char (ℓ.d • μ) χ from (map_nsmul (charHom χ) _ _).symm]

theorem mem_closure_occurs (h : G.InSpectrum v g) : ∃ w : C.Weyl, turn g w ∈ closure {χ | Dominant χ ∧ ∀ ℓ : Tame v, Occurs G ℓ (χ ^ ℓ.d)} := by
  have comm (π : G.points (v.adicCompletion E) →* Lp ℂ 2 (G.measure E) ≃ₗᵢ[ℂ] _) (x y) : Commute (coset π (G.integral v) x) (coset π (G.integral v) y) :=
    commute_coset π _ (fun _ => (setting G v).avg_comm) x y
  have m := closure_mono (fun _ => exists_occurs G v) (mem_closure_approx (G.isOpen_integral v) (comm _)
    (exists_smooths _ (G.haar E) (Maass.Adelic.AdelicHaarMeasure.invInvariant _) (automorphic G E) (G.continuous_place v) (G.continuous_component v) (G.component_place v)
      (fun _ => G.commute_place v) (G.isOpen_integral v)) (ω_one G v) ((inSpectrum_iff G v).1 h))
  have c : IsCompact (closure {χ | Dominant χ ∧ ∀ ℓ : Tame v, Occurs G ℓ (χ ^ ℓ.d)}) := by
    have this (M : ℝ) : IsCompact {x : ℂˣ | ‖x.1‖ ∈ Set.Icc 1 M} := Units.isEmbedding_val₀.isCompact_preimage' (K := norm ⁻¹' .Icc 1 M)
      ((isCompact_closedBall 0 M).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ m => mem_closedBall_zero_iff.2 m.2)
      fun x m => ⟨.mk0 x (norm_pos_iff.1 (one_pos.trans_le m.1)), rfl⟩
    refine (isCompact_univ_pi fun _ => this ‖shift G (full v) (localRep G v) C.reg‖).closure_of_subset fun χ ⟨dom, h⟩ i _ => ⟨dom i, ?_⟩
    obtain ⟨φ, -, one, acts⟩ := h (full v)
    refine .trans ?_ (acts_le one (acts _ C.A_reg_pos))
    simpa [char, full] using (zpow_le_zpow_right₀ (dom i) (reg_pos (C := C) i)).trans
      ((le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun i _ => one_le_zpow₀ (dom i) (reg_pos (C := C) i).le)).trans_eq
        (Finset.mul_prod_erase _ (fun i => ‖(χ i).1‖ ^ C.reg i) (Finset.mem_univ i)))
  obtain ⟨χ, m, e⟩ := closure_minimal (Set.image_mono subset_closure) (c.image (setting G v).continuous_ω).isClosed m
  obtain ⟨w, rfl⟩ := (setting G v).exists_turn e
  exact ⟨w, m⟩

theorem inSpectrum_of_eigen {ℓ : Tame v} {φ} (h : IsEigen G ℓ (localRep G v) χ φ) (dom : Dominant χ) (one : ℓ.d = 1) (all : ∀ s, Valued.v s.1 = 1 → s ∈ ℓ.S) :
    G.InSpectrum v χ := by
  have eq : iwahori G ℓ = iwahori G (full v) := Subgroup.ext fun _ => (mem_iwahori G ℓ all).trans (mem_iwahori G (full v) fun _ => id).symm
  have ne (k : ℤ) : (v.asIdeal.absNorm : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (setting G v).q_ne
  have acts (μ) (p : Contracts C μ) := (acts_shift G v ℓ _ one).1 (h.2 μ p)
  have same (μ) : coset (localRep G v) (iwahori G (full v)) (step G ℓ μ) = coset (localRep G v) (iwahori G (full v)) (step G (full v) μ) :=
    coset_congr _ _ ((mem_iwahori G (full v) fun _ => id).2 (step_eq G ℓ (full v) (congrArg (· • μ) one)))
  simp only [eq, same] at acts
  obtain ⟨V, _, _, ρ, germ⟩ := exists_germs (localRep G v) ⊤ fun _ _ _ => trivial
  obtain ⟨ξ, z, fix, e⟩ := (germ (iwahori G (full v)) (fun μ : Subtype (Contracts C) => step G (full v) μ) _).1 (isOpen_iwahori G _)
    (hasApprox_of_acts (S := ⊤) h.1 (acts _ C.A_reg_pos) (mul_ne_zero (inv_ne_zero (ne _)) (Units.ne_zero _)) trivial (fun _ => by rw [coset_apply]; exact proj_mem _ _ _)
      fun μ => ⟨_, acts μ μ.2, fun y => by
        have d := Contracts.isDominant C.A_reg_pos
        rw [coset_add G _ _ μ.2.isDominant d, coset_add G _ _ d μ.2.isDominant, add_comm]⟩)
  obtain ⟨a, p⟩ := (setting G v).exists_spherical fix z dom fun μ p => (eq_inv_smul_iff₀ (ne _)).1 ((e ⟨μ, p⟩).trans (mul_smul ..))
  exact inSpectrum_of_outer G v a ((germ (G.integral v) id _).2 _ (continuous_outer ..) (G.isCompact_integral v) p).mem_joint

end ArthurParameters.Change.KatoIdentity
