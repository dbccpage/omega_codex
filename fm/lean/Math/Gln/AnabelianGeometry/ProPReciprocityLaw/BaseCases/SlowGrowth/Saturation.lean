import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow.Krull
open MvPolynomial MumfordTateTateForms.LG Comparison

section algebra
variable {R S K κ : Type} {g : ℕ} [CommRing R] [CommRing S] [CommRing K] [Fintype κ]

def picard (E : Quadrics R κ g) : ℕ → κ → MvPolynomial (Fin g) R
  | 0, _ => 0
  | n + 1, i => ∑ a, C (E.linear i a) * X a -
      ∑ s, C (E.quadratic i s) * (picard E n s.1 * picard E n s.2)

variable {E : Quadrics R κ g} {ψ : R →+* S} {x : Fin g → S} {u : κ → S} {I : Ideal S}

theorem sub_picard_mem (h : E.Solves ψ x u) (hu : ∀ i, u i - ψ (E.origin i) ∈ I) (n : ℕ) (i : κ) :
    u i - ψ (E.origin i) - eval₂Hom ψ x (picard E n i) ∈ I ^ (n + 1) := by
  induction n generalizing i with
  | zero => simpa [picard] using hu i
  | succ n ih =>
    have hw (j) : eval₂Hom ψ x (picard E n j) ∈ I := by
      simpa using I.sub_mem (hu j) (Ideal.pow_le_self n.succ_ne_zero (ih j))
    rw [h i, picard]
    simp only [map_sub, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', sub_sub_sub_cancel_left]
    rw [← Finset.sum_sub_distrib, pow_succ]
    refine Ideal.sum_mem _ fun s _ => ?_
    convert Ideal.mul_mem_left _ (-ψ (E.quadratic i s)) (Ideal.add_mem _
      (Ideal.mul_mem_mul (ih s.1) (hu s.2)) (Ideal.mul_mem_mul (ih s.2) (hw s.1))) using 1
    ring

variable (E) in
def approximation (n : ℕ) : MvPolynomial κ R →+* MvPolynomial (Fin g) R :=
  eval₂Hom C fun i => C (E.origin i) + picard E n i

theorem sub_approximation_mem (h : E.Solves ψ x u) (hu : ∀ i, u i - ψ (E.origin i) ∈ I) (n : ℕ)
    (P : MvPolynomial κ R) : eval₂Hom ψ u P - eval₂Hom ψ x (approximation E n P) ∈ I ^ (n + 1) := by
  have e : (Ideal.Quotient.mk (I ^ (n + 1))).comp (eval₂Hom ψ u) =
      (Ideal.Quotient.mk _).comp ((eval₂Hom ψ x).comp (approximation E n)) :=
    ringHom_ext (fun c => by simp [approximation]) fun i => Ideal.Quotient.eq.2 (by
      simpa [approximation, sub_sub] using sub_picard_mem h hu n i)
  exact Ideal.Quotient.eq.1 (RingHom.congr_fun e P)

theorem eval_mem_pow {H : MvPolynomial (Fin g) R} {n : ℕ} (hx : ∀ a, x a ∈ I)
    (hH : ∀ d : Fin g →₀ ℕ, d.degree < n → ψ (H.coeff d) = 0) : eval₂Hom ψ x H ∈ I ^ n := by
  rw [coe_eval₂Hom, eval₂_eq']
  refine Ideal.sum_mem _ fun d _ => ?_
  rcases lt_or_ge d.degree n with hd | hd
  · simp [hH d hd]
  · refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hd ?_)
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun a _ => Ideal.pow_mem_pow (hx a) _

theorem le_order_of_mem_pow {n : ℕ} {f : MvPowerSeries (Fin g) K}
    (hf : f ∈ RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin g) (R := K)) ^ n) :
    (n : ℕ∞) ≤ f.order := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_)
      fun a b ha hb => (le_min ha hb).trans MvPowerSeries.min_order_le_add
    exact (add_le_add (ih ha) (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 hb)).trans
      MvPowerSeries.le_order_mul

variable {φ : R →+* K} {U : κ → MvPowerSeries (Fin g) K}

theorem coeff_approximation (hU : E.Solves (MvPowerSeries.C.comp φ) MvPowerSeries.X U)
    (h0 : ∀ i, MvPowerSeries.constantCoeff (U i) = φ (E.origin i)) (P : MvPolynomial κ R) {n : ℕ}
    {d : Fin g →₀ ℕ} (hd : d.degree < n + 1) :
    MvPowerSeries.coeff d (aeval U (P.map φ)) = φ ((approximation E n P).coeff d) := by
  have h := le_order_of_mem_pow (sub_approximation_mem hU (fun i => by simp [h0]) n P)
  have e : eval₂Hom (MvPowerSeries.C.comp φ) (MvPowerSeries.X (σ := Fin g)) =
      coeToMvPowerSeries.ringHom.comp (map φ) := ringHom_ext (by simp) (by simp)
  have e' : eval₂Hom (MvPowerSeries.C.comp φ) U P = aeval U (P.map φ) := by
    rw [aeval_def, eval₂_map]; rfl
  have := MvPowerSeries.coeff_of_lt_order (d := d) (lt_of_lt_of_le (by exact_mod_cast hd) h)
  rw [map_sub, sub_eq_zero, e, e'] at this
  simpa [coeff_map] using this

theorem exists_mul_eq [IsNoetherianRing R] (ψ : R →+* S) (x : Fin g → MvPolynomial κ R)
    (hx : ∀ a, eval E.origin (x a) = 0) (hU : E.Solves (MvPowerSeries.C.comp φ) MvPowerSeries.X U)
    (h0 : ∀ i, MvPowerSeries.constantCoeff (U i) = φ (E.origin i)) (𝔞 : Ideal R)
    (P : MvPolynomial κ R) (hP : ∀ d c, MvPowerSeries.coeff d (aeval U (P.map φ)) = φ c → c ∈ 𝔞) :
    ∃ D N : MvPolynomial κ R, eval E.origin D = 1 ∧ (∀ d, N.coeff d ∈ 𝔞) ∧
      ∀ v, E.Solves ψ (fun a => eval₂ ψ v (x a)) v → eval₂ ψ v D * eval₂ ψ v P = eval₂ ψ v N := by
  let q (i : κ) : MvPolynomial κ R := X i - C (E.origin i) - (∑ a, C (E.linear i a) * x a -
    ∑ s, C (E.quadratic i s) * ((X s.1 - C (E.origin s.1)) * (X s.2 - C (E.origin s.2))))
  obtain ⟨T, _, π, onto, ker⟩ : ∃ (T : Type) (_ : CommRing T) (π : MvPolynomial κ R →+* T),
      Function.Surjective π ∧ ∀ {H}, π H = 0 ↔ H ∈ Ideal.span (Set.range q) ⊔ 𝔞.map C :=
    ⟨_, _, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_mem⟩
  have := isNoetherianRing_of_surjective _ _ π onto
  let I := (RingHom.ker (eval E.origin)).map π
  have hs : E.Solves (π.comp C) (fun a => π (x a)) fun i => π (X i) := fun i => by
    have : π (q i) = 0 := ker.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    simpa only [q, map_sub, map_sum, map_mul, sub_eq_zero, RingHom.comp_apply] using this
  have hπ : eval₂Hom (π.comp C) (fun i => π (X i)) = π := ringHom_ext (by simp) (by simp)
  have hI (n : ℕ) : π P ∈ I ^ (n + 1) := by
    have h := sub_approximation_mem (I := I) hs (fun i => by
      rw [RingHom.comp_apply, ← map_sub]; exact Ideal.mem_map_of_mem _ (by simp)) n P
    rw [hπ] at h
    refine (Submodule.sub_mem_iff_left _ ?_).1 h
    refine eval_mem_pow (fun a => Ideal.mem_map_of_mem π (hx a)) fun d hd => ?_
    exact ker.2 (Ideal.mem_sup_right
      (Ideal.mem_map_of_mem C (hP d _ (coeff_approximation hU h0 P hd))))
  obtain ⟨⟨i, hi⟩, e⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I (π P)).1
    ((Submodule.mem_iInf _).2 fun n => by
      rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right n.le_succ (hI n))
  obtain ⟨i, hi0, rfl⟩ := (Ideal.mem_map_iff_of_surjective π onto).1 hi
  have e' : π ((1 - i) * P) = 0 := by
    rw [sub_mul, one_mul, map_sub, map_mul]; exact sub_eq_zero.2 e.symm
  obtain ⟨j, hj, N, hN, e⟩ := Submodule.mem_sup.1 (ker.1 e')
  refine ⟨1 - i, N, by simpa using hi0, mem_map_C_iff.1 hN, fun v hv => ?_⟩
  have hq : Ideal.span (Set.range q) ≤ RingHom.ker (eval₂Hom ψ v) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa [q, sub_eq_zero] using hv i)
  rw [← eval₂_mul, ← e, eval₂_add, show eval₂ ψ v j = 0 from hq hj, zero_add]

end algebra

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {ι : ℂ →+* ℂ_[p]} {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}
  {F : ThetaLaw ℂ_[p] g} {U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]} {M : ℝ} {P : MvPolynomial Φ.ι ℂ}

variable (ι) in
def integralAt : Subring ℂ := (integers (p := p) ⊤).comap ι

theorem mem_integralAt {c : ℂ} : c ∈ integralAt ι ↔ ‖ι c‖ ≤ 1 := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem exists_map_subtype {κ : Type} {R : Subring ℂ} {P : MvPolynomial κ ℂ}
    (h : ∀ d ∈ P.support, P.coeff d ∈ R) : ∃ Q : MvPolynomial κ R, Q.map R.subtype = P :=
  mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, h d hd⟩, rfl⟩

variable (Φ ι r y M P) in
structure IsLocalQuotient (N D : MvPolynomial Φ.ι ℂ) : Prop where
  norm_num : ∀ d, ‖ι (N.coeff d)‖ ≤ M
  norm_den : ∀ d, ‖ι (D.coeff d)‖ ≤ 1
  den_origin : eval (fun i => Φ.θ i y 0) D = 1
  mul_eq : ∀ u, form Φ r y none u ≠ 0 → eval (fun i => ratio Φ r y i u) D *
    eval (fun i => ratio Φ r y i u) P = eval (fun i => ratio Φ r y i u) N

theorem exists_isLocalQuotient_of_integral (G : IsGoodFibre Φ ι r y Z) (hF : IsModel Φ ι r y F U)
    (hP : ∀ d ∈ P.support, ‖ι (P.coeff d)‖ ≤ 1) (hM : BoundedBy M (aeval U (P.map ι))) :
    ∃ N D, IsLocalQuotient Φ ι r y M P N D := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨E, hE⟩ := exists_isQuadrics hΦ G.parameters
  let c : Φ.ι ⊕ (Φ.ι × Fin g) ⊕ (Φ.ι × Φ.ι × Φ.ι) ⊕ (Fin g × Φ.ι) ⊕ P.support → ℂ
    | .inl i => (E.origin i).1 y
    | .inr (.inl s) => (E.linear s.1 s.2).1 y
    | .inr (.inr (.inl s)) => (E.quadratic s.1 s.2).1 y
    | .inr (.inr (.inr (.inl s))) => r (some s.1) s.2
    | .inr (.inr (.inr (.inr d))) => P.coeff d.1
  obtain ⟨R, _, hR, hc⟩ : ∃ R : Subring ℂ, IsNoetherianRing R ∧ R ≤ integralAt ι ∧ ∀ s, c s ∈ R := by
    refine ⟨_, is_noetherian_subring_closure _ (Set.finite_range c), Subring.closure_le.2
      (Set.range_subset_iff.2 fun s => mem_integralAt.2 ?_), fun s => Subring.subset_closure ⟨s, rfl⟩⟩
    rcases s with s | s | s | s | s
    exacts [G.norm_le_one (E.origin s).2, G.norm_le_one (E.linear _ _).2,
      G.norm_le_one (E.quadratic _ _).2, G.norm_const_le_one _, hP _ s.2]
  let E' : Quadrics R Φ.ι g := ⟨fun i => ⟨_, hc (.inl i)⟩, fun i a => ⟨_, hc (.inr (.inl (i, a)))⟩,
    fun i s => ⟨_, hc (.inr (.inr (.inl (i, s))))⟩⟩
  have ho (i) : (E'.origin i : ℂ) = Φ.θ i y 0 := hE.origin_eq y G.integral.mem i
  have origin (H : MvPolynomial Φ.ι R) :
      R.subtype (eval E'.origin H) = eval₂ R.subtype (fun i => Φ.θ i y 0) H := by
    rw [eval₂_comp]; congr 1; exact funext ho
  let x (a : Fin g) : MvPolynomial Φ.ι R :=
    ∑ i, C ⟨r (some a) i, hc (.inr (.inr (.inr (.inl (a, i)))))⟩ * X i
  let 𝔞 : Ideal R :=
    { carrier := {a | ‖ι a‖ ≤ M}
      zero_mem' := by simpa using (norm_nonneg _).trans (hM 0)
      add_mem' := fun {a b} ha hb => by
        simpa using (IsUltrametricDist.norm_add_le_max (ι a) (ι b)).trans (max_le ha hb)
      smul_mem' := fun a b hb => by
        simpa using (mul_le_of_le_one_left (norm_nonneg _) (mem_integralAt.1 (hR a.2))).trans hb }
  obtain ⟨Q, hQ⟩ := exists_map_subtype (P := P) fun d hd => hc (.inr (.inr (.inr (.inr ⟨d, hd⟩))))
  obtain ⟨D, N, hD, hN, e⟩ := exists_mul_eq (E := E') (φ := ι.comp R.subtype) (U := U) R.subtype x
    (fun a => R.subtype_injective (by rw [origin]; simpa [x, form] using G.form_zero (some a)))
    (hF.solves G hE) (fun i => (hF.constantCoeff_ratio G i).trans (congrArg ι (ho i).symm)) 𝔞 Q
    fun d a ha => by rw [← map_map, hQ] at ha; exact (congrArg norm ha).ge.trans (hM d)
  refine ⟨N.map R.subtype, D.map R.subtype, fun d => ?_, fun d => ?_, ?_, fun u hu => ?_⟩
  · rw [coeff_map]; exact hN d
  · rw [coeff_map]; exact mem_integralAt.1 (hR (D.coeff d).2)
  · rw [eval_map, ← origin, hD, map_one]
  · have hx (a) : eval₂ R.subtype (fun i => ratio Φ r y i u) (x a) = parameter Φ r y a u := by
      simp [x, ratio, parameter, form, Finset.sum_div, mul_div_assoc]
    rw [← hQ, eval_map, eval_map, eval_map]
    refine e _ ?_
    simp only [hx]
    exact hE.solves y G.integral.mem u hu

theorem exists_isLocalQuotient (G : IsGoodFibre Φ ι r y Z) (hF : IsModel Φ ι r y F U)
    (hM : BoundedBy M (aeval U (P.map ι))) : ∃ N D, IsLocalQuotient Φ ι r y M P N D := by
  classical
  obtain ⟨c, -, hc⟩ := (insert 1 P.coeffs).exists_max_image (‖ι ·‖) (Finset.insert_nonempty _ _)
  have pos : 0 < ‖ι c‖ := lt_of_lt_of_le (by simp) (hc 1 (by simp))
  have ne : c ≠ 0 := by simpa using pos
  obtain ⟨N, D, h⟩ := exists_isLocalQuotient_of_integral (P := C c⁻¹ * P) (M := ‖ι c‖⁻¹ * M) G hF
    (fun d _ => by
      rw [coeff_C_mul, map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_one₀ pos]
      by_cases h : P.coeff d = 0
      · simp [h]
      · exact hc _ (Finset.mem_insert_of_mem (coeff_mem_coeffs d h)))
    fun d => by
      rw [map_mul, map_mul, map_C, aeval_C, ← Algebra.smul_def, map_smul, norm_smul, map_inv₀, norm_inv]
      gcongr
      exact hM d
  refine ⟨C c * N, D, fun d => ?_, h.norm_den, h.den_origin, fun u hu => ?_⟩
  · rw [coeff_C_mul, map_mul, norm_mul]
    exact (le_inv_mul_iff₀ pos).1 (h.norm_num d)
  · rw [map_mul, ← h.mul_eq u hu, map_mul, eval_C, eval_C]
    field_simp

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow.Krull
