import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TateSen.CyclotomicLogarithm

set_option autoImplicit false

open PadicHodge hiding io ep
open WeilDeligneTheory.S ClassFieldsTheory.LA Filter Topology
open ArtinSoluble.P (logEps padicLogarithm IsChar HasWt wt)
open PhiModuleTheory.T PhiModuleTheory.T.SenRestriction PhiModuleTheory.T.SenOperatorIntertwining

namespace ArtinGaloisProofs.it1
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ} {s : Γ p}

def tw (η : Γ p → (Qp p)ˣ) (s g : Γ p) : ℂ_[p] := io (s⁻¹ (η g : Qp p))

theorem tw_ne (η : Γ p → (Qp p)ˣ) (s g : Γ p) : tw η s g ≠ 0 :=
  (map_ne_zero _).2 ((map_ne_zero _).2 (Units.ne_zero _))

theorem tw_Tw (hη : IsChar H η) (hf : ∀ a ∈ H, ∀ b ∈ H, a (s⁻¹ (η b : Qp p)) = s⁻¹ (η b : Qp p)) :
    IsFixedMultiplicativeTwist H (tw η s) := by
  refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · simp only [tw, hη.1 a ha b hb, Units.val_mul, map_mul]
  · simp only [tw, galois_action_embedding_comm, hf a ha b hb]

theorem tw_σ (η : Γ p → (Qp p)ˣ) (s g : Γ p) : tw η s g = σC s⁻¹ (io (η g : Qp p)) := (galois_action_embedding_comm _ _).symm

theorem nr_tw (hH : IsOpen (H : Set (Γ p))) (hη : IsChar H η) : ∀ᶠ g in 𝓝 1, Nr (tw η s g) :=
  (ArtinGaloisProofs.expr.nr_char hH hη).mono fun g h => by rw [tw_σ]; exact h.σ _

theorem log_twist_eq {g : Γ p} (h : Nr (io (η g : Qp p))) : lg (tw η s g) = io (s⁻¹ (padicLogarithm (η g : Qp p))) := by
  rw [tw_σ, ← sigmaC_lg_eq_lg_sigmaC h, ← ArtinGaloisProofs.expr.io_plog_eq_lg h, galois_action_embedding_comm]

theorem wt_eq (hH : IsOpen (H : Set (Γ p))) (hη : IsChar H η) {a : Qp p} {β : ℂ_[p]}
    (h : ∀ᶠ g in 𝓝 1, lg (tw η s g) = lg (chC g) * io a + (σC g β - β)) : wt η s = s a := by
  have hw : HasWt (fun g => padicLogarithm (η g : Qp p)) s (s a) := by
    refine ⟨β, ?_⟩
    filter_upwards [h, ArtinGaloisProofs.expr.nr_char hH hη, eventually_near_one_padicCyclotomicChar (p := p)] with g e n1 n2
    change io (s⁻¹ (padicLogarithm (η g : Qp p) - logEps g • s a)) = σC g β - β
    have k : s⁻¹ (logEps g • s a) = logEps g • a :=
      (s⁻¹.toLinearMap.map_smul _ _).trans (congrArg (logEps g • ·) (s.symm_apply_apply a))
    rw [map_sub, map_sub, ← log_twist_eq n1, k, coefficientEmbedding_smul, lgE n2, e]
    ring
  exact ArtinGaloisProofs.expr.hasWt_unique (Classical.epsilon_spec (p := HasWt (fun g => padicLogarithm (η g : Qp p)) s) ⟨_, hw⟩) hw

theorem cont_tw (hη : IsChar H η) : ContinuousOn (tw η s) H := by
  have hi : Continuous fun x : Qp p => io (s⁻¹ x) :=
    (AddMonoidHomClass.isometry_of_norm (io.comp ((s⁻¹ : Γ p) : Qp p →+* Qp p))
      (fun x => (norm_padicComplexEmbedding _).trans (norm_gal _ _))).continuous
  exact hi.comp_continuousOn hη.2

theorem dec (hH : IsOpen (H : Set (Γ p))) (hη : IsChar H η) (hχ : IsFixedMultiplicativeTwist H (tw η s)) :
    ∃ (a : Qp p) (β : ℂ_[p]), wt η s = s a ∧
      ∀ᶠ g in 𝓝 1, lg (tw η s g) = lg (chC g) * io a + (σC g β - β) := by
  obtain ⟨V, hV, hVn⟩ := ex_open ((nr_tw (s := s) hH hη).and ((ev_open hH).and (eventually_near_one_padicCyclotomicChar (p := p))))
  have hc : Cyc V (fun _ => 1) fun g => lg (tw η s g) := fun g hg h hh => by
    simp only [one_mul]
    rw [hχ.mul g (hVn g hg).2.1 h (hVn h hh).2.1, padicLog_mul₃ (hVn g hg).1 (hVn h hh).1, sigmaC_lg_eq_lg_sigmaC (hVn h hh).1,
      hχ.fix g (hVn g hg).2.1 h (hVn h hh).2.1]
  have hcont : ContinuousOn (fun g => lg (tw η s g)) V := by
    intro g hg
    refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    filter_upwards [Metric.continuousWithinAt_iff'.1
      ((cont_tw (s := s) hη).mono (fun x hx => (hVn x hx).2.1) g hg) ε hε, self_mem_nhdsWithin] with x hx hxV
    rw [dist_eq_norm] at hx ⊢
    rwa [norm_padicLog_sub_padicLog₂ (hVn x hxV).1 (hVn g hg).1]
  obtain ⟨a, β, -, e⟩ := h1_log hV hc hcont
  have key : ∀ᶠ g in 𝓝 1, lg (tw η s g) = lg (chC g) * io a + (σC g β - β) :=
    (hV.mem_nhds V.one_mem |> Filter.eventually_of_mem) fun g hg => by
      rw [e g hg, coefficientEmbedding_smul, lgE (hVn g hg).2.2]; ring
  exact ⟨a, β, wt_eq hH hη key, key⟩

theorem straight (hH : IsOpen (H : Set (Γ p))) (hη : IsChar H η) {a : Qp p} {β : ℂ_[p]}
    (e : ∀ᶠ g in 𝓝 1, lg (tw η s g) = lg (chC g) * io a + (σC g β - β)) :
    ∃ (V : Subgroup (Γ p)) (u : ℂ_[p]), IsOpen (V : Set (Γ p)) ∧ V ≤ H ∧ u ≠ 0 ∧
      ∀ g ∈ V, g a = a ∧ Nr (chC g) ∧ Nr (tw η s g * σC g u⁻¹ * u) ∧
        lg (tw η s g * σC g u⁻¹ * u) = lg (chC g) * io a := by
  obtain ⟨b, hb⟩ := approx β (p_pos (p := p))
  obtain ⟨u, nu, hu⟩ := exists_padicLog_eq₂ hb
  obtain ⟨V, hV, h⟩ := ex_open (((ev_fix b).and (ev_fix a)).and
    (((nr_tw (s := s) hH hη).and (eventually_near_one_padicCyclotomicChar (p := p))).and (e.and (ev_open hH))))
  refine ⟨V, u, hV, fun g hg => (h g hg).2.2.2, nu.ne, fun g hg => ?_⟩
  obtain ⟨⟨gb, ga⟩, ⟨n1, n2⟩, eg, -⟩ := h g hg
  refine ⟨ga, n2, (n1.mul (nu.inv.σ g)).mul nu, ?_⟩
  rw [padicLog_mul₃ (n1.mul (nu.inv.σ g)) nu, padicLog_mul₃ n1 (nu.inv.σ g), ← sigmaC_lg_eq_lg_sigmaC nu.inv, padicLog_inv nu, hu, eg]
  simp only [map_neg, map_sub, galois_action_embedding_comm, gb]
  ring

theorem nr_one : Nr (1 : ℂ_[p]) := by simp [Nr, (Fact.out : p.Prime).ne_zero]

theorem inv_of_wt (hH : IsOpen (H : Set (Γ p))) (hη : IsChar H η) (hχ : IsFixedMultiplicativeTwist H (tw η s)) (h0 : wt η s = 0) :
    ∃ x : ℂ_[p], x ≠ 0 ∧ ∀ g ∈ H, tw η s g * σC g x = x := by
  obtain ⟨a, β, ha, e⟩ := dec hH hη hχ
  rw [h0] at ha
  have a0 : a = 0 := s.injective (by rw [← ha, map_zero])
  obtain ⟨V, u, hV, hVH, u0, h⟩ := straight hH hη e
  refine descend_inv hH hV hVH hχ (inv_ne_zero u0) (fun g _ => tw_ne η s g) fun g hg => ?_
  obtain ⟨-, -, n, el⟩ := h g hg
  rw [a0, map_zero, mul_zero] at el
  exact eq_inv_of_mul_eq_one_left (eq_of_padicLog_eq₂ n nr_one (el.trans padicLog_one₄.symm))

theorem wt_of_inv (hH : IsOpen (H : Set (Γ p))) (hη : IsChar H η) {x : ℂ_[p]} (x0 : x ≠ 0)
    (hx : ∀ g ∈ H, tw η s g * σC g x = x) : wt η s = 0 := by
  have hP : Per fun g => (s⁻¹ (η g : Qp p))⁻¹ := ⟨x, x0, (ev_open hH).mono fun g hg => by
    rw [map_inv₀]
    exact (eq_inv_mul_iff_mul_eq₀ (tw_ne η s g)).2 (hx g hg)⟩
  obtain ⟨c, hc⟩ := hP.cob
  rw [← map_zero s]
  refine wt_eq hH hη (a := 0) (β := -c) ?_
  filter_upwards [hc, nr_tw (s := s) hH hη] with g e n
  rw [map_inv₀] at e
  change lg (tw η s g)⁻¹ = _ at e
  rw [padicLog_inv n] at e
  simp only [map_zero, mul_zero, zero_add, map_neg]
  linear_combination -e

theorem h1_zero (hH : IsOpen (H : Set (Γ p))) (hη : IsChar H η) (hχ : IsFixedMultiplicativeTwist H (tw η s)) (h0 : wt η s ≠ 0)
    {c : Γ p → ℂ_[p]} (hc : Cyc H (tw η s) c) (hcont : ContinuousOn c H) :
    ∃ x, ∀ g ∈ H, c g = cb (tw η s) x g := by
  obtain ⟨a, β, ha, e⟩ := dec hH hη hχ
  have a0 : a ≠ 0 := fun k => h0 (by rw [ha, k, map_zero])
  obtain ⟨V, u, hV, hVH, u0, h⟩ := straight hH hη e
  set ω : Γ p → ℂ_[p] := fun g => tw η s g * σC g u⁻¹ * u with hω
  have hfix : ∀ g ∈ V, ∀ k ∈ V, σC g (ω k) = ω k := fun g hg k hk => by
    obtain ⟨-, nk, n, el⟩ := h k hk
    refine eq_of_padicLog_eq₂ (n.σ g) n ?_
    rw [← sigmaC_lg_eq_lg_sigmaC n, el, map_mul, galois_fixes_lg_chC nk, galois_action_embedding_comm, (h g hg).1]
  have hw : IsFixedMultiplicativeTwist V ω := ⟨fun g hg k hk => by
    rw [← hfix g hg k hk]
    simp only [hω, hχ.mul g (hVH hg) k (hVH hk), σC_mul, map_mul, hχ.fix g (hVH hg) k (hVH hk), map_inv₀]
    have : σC g u ≠ 0 := (map_ne_zero _).2 u0
    field_simp, hfix⟩
  have n1 : Nr (1 : ℂ_[p]) := nr_one
  have hinf : ∀ k ∈ CyclotomicKernelSubgroup₃ V, ω k = 1 := fun k hk => by
    obtain ⟨-, -, n, el⟩ := h k (inf_mem hk)
    rw [PhiModuleTheory.Y.TateTwistCocycles.cyclotomicCharacter_eq_one_of_mem_kernel₂ hk, padicLog_one₄, zero_mul] at el
    exact eq_of_padicLog_eq₂ n n1 (el.trans padicLog_one₄.symm)
  have hn : ∀ g ∈ V, ‖ω g - 1‖ = ‖io a‖ * ‖chC g - 1‖ := fun g hg => by
    obtain ⟨-, ng, n, el⟩ := h g hg
    rw [← norm_padicLog₃ n, el, norm_mul, norm_padicLog₃ ng, mul_comm]
  have hc' : Cyc V ω fun g => c g * u := fun g hg k hk => by
    simp only [hω, hc g (hVH hg) k (hVH hk), map_mul, map_inv₀]
    have : σC g u ≠ 0 := (map_ne_zero _).2 u0
    field_simp
  obtain ⟨b, hb⟩ := van hV hw hinf (norm_pos_iff.2 ((map_ne_zero _).2 a0)) hn hc'
    ((hcont.mul continuousOn_const).mono fun g hg => hVH (inf_mem hg))
  refine descend hH hV hVH hχ hc (y := u⁻¹ * b) fun g hg => ?_
  have := hb g hg
  simp only [cb, hω, map_mul] at this ⊢
  field_simp at this ⊢
  linear_combination this

end
end ArtinGaloisProofs.it1
