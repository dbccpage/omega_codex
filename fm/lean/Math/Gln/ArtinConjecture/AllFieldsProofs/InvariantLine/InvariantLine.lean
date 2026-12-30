import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.Idempotent
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre

set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.LocalCharacterWeight.Line

open PadicHodge Filter Topology ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂
open ClassFieldsTheory.LA (ev_open ex_open ev_fix)
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)}

theorem mem_fix_iff {g : Γ p} :
    g ∈ (IntermediateField.adjoin ℚ_[p] {x : Qp p | x ^ (p ^ 2 - 1) = 1}).fixingSubgroup ↔ ArtinSoluble.P.Over 2 g 0 := by
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.1.pos
  simp only [ArtinSoluble.P.Over, ZMod.val_zero, pow_zero, pow_one]
  refine ⟨fun h x hx => ?_, fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_⟩
  · by_cases x0 : x = 0
    · simp [x0]
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x (IntermediateField.subset_adjoin _ _ ?_)
    exact (mul_eq_right₀ x0).1 (by rw [← pow_succ, Nat.sub_add_cancel h1]; exact hx)
  · induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h x (by rw [← Nat.sub_add_cancel h1, pow_succ, hx, one_mul])
    | algebraMap x => exact g.commutes x
    | add x y _ _ a b => rw [map_add, a, b]
    | inv x _ a => rw [map_inv₀, a]
    | mul x y _ _ a b => rw [map_mul, a, b]

theorem isOpen_fix :
    IsOpen ((IntermediateField.adjoin ℚ_[p] {x : Qp p | x ^ (p ^ 2 - 1) = 1}).fixingSubgroup : Set (Γ p)) := by
  have n0 : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.1.one_lt)
  have fin : {x : Qp p | x ^ (p ^ 2 - 1) = 1}.Finite :=
    (Polynomial.nthRootsFinset (p ^ 2 - 1) (1 : Qp p)).finite_toSet.subset fun x hx =>
      (Polynomial.mem_nthRootsFinset n0 (1 : Qp p)).2 hx
  have : Finite {x : Qp p | x ^ (p ^ 2 - 1) = 1} := fin
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {x : Qp p | x ^ (p ^ 2 - 1) = 1}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact IntermediateField.fixingSubgroup_isOpen _

theorem quad (hH : ∀ g, g ∈ H ↔ ArtinSoluble.P.Over 2 g 0) :
    (∀ s, ∀ g ∈ H, cj s g ∈ H) ∧ (∀ s, ArtinSoluble.P.Over 2 s 1 ↔ s ∉ H) ∧
      ∀ s t, s ∉ H → t ∉ H → s * t ∈ H ∧ s⁻¹ * t ∈ H ∧ t * s⁻¹ ∈ H := by
  obtain ⟨d, -, hd⟩ := exists_overHom p 2
  have m : ∀ g, g ∈ H ↔ d g = 1 := fun g => by rw [hH, hd, ofAdd_zero]
  have o : ∀ g, g ∉ H ↔ d g = .ofAdd 1 := fun g => by
    rw [m]; revert g; intro g
    generalize d g = a
    revert a; decide
  refine ⟨fun s g hg => ?_, fun s => by rw [hd, o], fun s t hs ht => ?_⟩
  · rw [m, cj, map_mul, map_mul, (m g).1 hg, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rw [o] at hs ht
    simp only [m, map_mul, map_inv, hs, ht]
    decide

theorem isChar_of_rep {u : Γ p → (Qp p)ˣ} (h : IsRepL H (dgL fun _ : Fin 1 => u)) : IsChar H u := by
  obtain ⟨_, m, c⟩ := h
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · have := congrArg (fun A : GL (Fin 1) (Qp p) => A.val 0 0) (m a ha b hb)
    simpa [dgL] using this
  · have := continuousOn_pi.1 (continuousOn_pi.1 c 0) 0
    simpa [dgL] using this

theorem isChar_conj₂ (hn : ∀ s, ∀ g ∈ H, cj s g ∈ H) {χ : Γ p → (Qp p)ˣ} (hχ : IsChar H χ) (s : Γ p) :
    IsChar H fun g => χ (cj s g) :=
  ⟨fun a ha b hb => by simp only [conj_map_mul₂]; exact hχ.1 _ (hn s a ha) _ (hn s b hb),
    hχ.2.comp (continuous_galois_conj s).continuousOn fun g hg => hn s g hg⟩

theorem wt_unr (ho : IsOpen (H : Set (Γ p))) {u : Γ p → (Qp p)ˣ} (hu : IsChar H u)
    (inert : ∀ g ∈ H, Deg g 0 0 → u g = 1) (s : Γ p) : ArtinSoluble.P.wt u s = 0 :=
  HasWt.wt_eq ((PadicPeriodWeights.isHom_log hu ho).hasWt_unram ho fun g hg d => by simp [logOf, inert g hg d])

theorem eta_facts (hH : ∀ g, g ∈ H ↔ ArtinSoluble.P.Over 2 g 0) (ho : IsOpen (H : Set (Γ p))) {χ u v : Γ p → (Qp p)ˣ}
    (hχ : IsRepL H (dgL fun _ : Fin 1 => χ))
    (ht : ∀ γ : Γ p, ∀ i : ℤ, ((γ ∈ H → i = -1) ∧ (γ ∉ H → i = 0)) → HasHT H (dgL fun _ : Fin 1 => χ) γ {i})
    (hu : IsRepL H (dgL fun _ : Fin 1 => u)) (iu : ∀ g ∈ H, Deg g 0 0 → u g = 1)
    (hv : IsRepL H (dgL fun _ : Fin 1 => v)) (iv : ∀ g ∈ H, Deg g 0 0 → v g = 1)
    {s₁ : Γ p} (hs₁ : s₁ ∉ H) (a b c : ℤ) (w : ℕ) {η : Γ p → (Qp p)ˣ}
    (fχ : ∀ t ∈ H, ∀ g ∈ H, t (χ g : Qp p) = χ g) (fu : ∀ t ∈ H, ∀ g ∈ H, t (u g : Qp p) = u g)
    (fv : ∀ t ∈ H, ∀ g ∈ H, t (v g : Qp p) = v g)
    (e : ∀ g, η g = (χ g * (χ (s₁⁻¹ * g * s₁))⁻¹) ^ a * (epsL g ^ b * u g * χ g ^ w) * (epsL g ^ c * v g)⁻¹) :
    IsChar H η ∧ ArtinSoluble.P.wt η s₁ = ((-a + b - c : ℤ) : Qp p) ∧ ∀ t ∈ H, ∀ g ∈ H, t (η g : Qp p) = η g := by
  obtain ⟨hn, -, h2⟩ := quad hH
  have cχ := isChar_of_rep hχ
  have cu := isChar_of_rep hu
  have cv := isChar_of_rep hv
  have e' : η = (χ * (fun g => χ (cj s₁⁻¹ g))⁻¹) ^ a * (epsL ^ b * u * χ ^ (w : ℤ)) * (epsL ^ c * v)⁻¹ :=
    funext fun g => by simp [e g, cj]
  have cb := isChar_conj₂ hn cχ s₁⁻¹
  have ce : IsChar H (epsL : Γ p → (Qp p)ˣ) := PadicPeriodWeights.isChar_eps
  have c1 := char_mul cχ (char_inv cb)
  have c2 := char_mul (char_mul (char_zpow ce b) cu) (char_zpow cχ (w : ℤ))
  have c3 := char_mul (char_zpow ce c) cv
  have t1 : ArtinSoluble.P.wt χ s₁ = 0 := by
    simpa using weight_eq_neg_of_hodgeTateWeight ho cχ (fun g _ => by simp [dgL]) (ht s₁ 0 ⟨fun h => absurd h hs₁, fun _ => rfl⟩)
  have t2 : ArtinSoluble.P.wt (fun g => χ (cj s₁⁻¹ g)) s₁ = 1 := by
    have m : s₁ * s₁ ∈ H := (h2 _ _ hs₁ hs₁).1
    have h1 : ArtinSoluble.P.wt χ (s₁ * s₁) = 1 := by
      simpa using weight_eq_neg_of_hodgeTateWeight ho cχ (fun g _ => by simp [dgL]) (ht _ (-1) ⟨fun _ => rfl, fun h => absurd m h⟩)
    rw [← h1]
    refine Eq.trans (congrArg (wtHom · s₁) (funext fun g => ?_)) (wtHom_conj (l := logOf χ) s₁)
    simp [logOf, cj]
  refine ⟨e' ▸ char_mul (char_mul (char_zpow c1 a) c2) (char_inv c3), ?_, fun t ht g hg => ?_⟩
  swap
  · have := fχ t ht (s₁⁻¹ * g * s₁) (by simpa [cj] using hn s₁⁻¹ g hg)
    simp [e g, map_zpow₀, fχ t ht g hg, fu t ht g hg, fv t ht g hg, this]
  rw [e', ArtinSoluble.P.wt_mul ho (char_mul (char_zpow c1 a) c2) (char_inv c3), ArtinSoluble.P.wt_mul ho (char_zpow c1 a) c2,
    ArtinSoluble.P.wt_zpow ho c1, ArtinSoluble.P.wt_mul ho cχ (char_inv cb), ArtinSoluble.P.wt_inv ho cb, ArtinSoluble.P.wt_inv ho c3,
    ArtinSoluble.P.wt_mul ho (char_mul (char_zpow ce b) cu) (char_zpow cχ (w : ℤ)), ArtinSoluble.P.wt_mul ho (char_zpow ce b) cu,
    ArtinSoluble.P.wt_mul ho (char_zpow ce c) cv, ArtinSoluble.P.wt_zpow ho ce, ArtinSoluble.P.wt_zpow ho ce, ArtinSoluble.P.wt_zpow ho cχ,
    wt_unr ho cu iu, wt_unr ho cv iv, wt_eps, t1, t2]
  push_cast; ring

theorem leadingTerm_sum {ι : Type} (T : Finset ι) {n : ℤ} {x : ι → BdR p} {Ω : ι → ℂ_[p]} (h : ∀ i, HasLeadingTerm₂ n (x i) (Ω i)) :
    HasLeadingTerm₂ n (∑ i ∈ T, x i) (∑ i ∈ T, Ω i) := by
  induction T using Finset.cons_induction with
  | empty => simpa using hasLeadingTerm_zero
  | cons i T _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem twistedConjugateAction_mul {χ : Γ p → (Qp p)ˣ} (hχ : IsChar H χ) {s g k : Γ p} (hg : g ∈ H) (hk : k ∈ H)
    (fix : cj s g (χ k : Qp p) = χ k) (y : BdR p) :
    al (χ (g * k) : Qp p) * σD (cj s (g * k)) y = al (χ g : Qp p) * σD (cj s g) (al (χ k : Qp p) * σD (cj s k) y) := by
  rw [hχ.1 g hg k hk, Units.val_mul, map_mul, map_mul, galois_al, fix, conj_map_mul₂, W.sD_mul, mul_assoc]

theorem exists_invariant (ho : IsOpen (H : Set (Γ p))) {χ : Γ p → (Qp p)ˣ} (hχ : IsChar H χ) {s : Γ p}
    (fix : ∀ g ∈ H, ∀ k ∈ H, cj s g (χ k : Qp p) = χ k) {n : ℤ} (hw : ArtinSoluble.P.wt χ s = -n) :
    ∃ z Ω, Ω ≠ 0 ∧ HasLeadingTerm₂ n z Ω ∧ ∀ g ∈ H, dd χ s g z = 0 := by
  classical
  obtain ⟨x, Ω, i, l, ne⟩ := exists_period ho hχ hw
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) _).1 (eventually_conj_nhds_one s⁻¹ ((ev_open ho).and i))
  have hE' : ∀ g : Γ p, (∀ a ∈ E, cj s g a = a) → g ∈ H ∧ dd χ s g x = 0 := fun g hg => by
    have := hE (show cj s g ∈ (E.fixingSubgroup : Set (Γ p)) from (IntermediateField.mem_fixingSubgroup_iff _ _).2 hg)
    simpa [← conj_mul_left] using this
  have := fE
  let r : Γ p → (E →ₐ[ℚ_[p]] Qp p) := fun g => (cj s g).toAlgHom.comp E.val
  let A : Γ p → BdR p := fun g => al (χ g : Qp p) * σD (cj s g) x
  have key : ∀ g ∈ H, ∀ k ∈ H, r g = r k → A g = A k := fun g hg k hk e => by
    have f : ∀ a ∈ E, cj s (g⁻¹ * k) a = a := fun a ha => by
      have e' : cj s g a = cj s k a := DFunLike.congr_fun e ⟨a, ha⟩
      rw [conj_map_mul₂, AlgEquiv.mul_apply, ← e', ← AlgEquiv.mul_apply, ← conj_map_mul₂, inv_mul_cancel]
      simp [cj]
    obtain ⟨m, d⟩ := hE' _ f
    have := twistedConjugateAction_mul hχ hg m (fix g hg _ m) x (s := s)
    rw [mul_inv_cancel_left] at this
    rw [twistedCoboundary_apply, sub_eq_zero] at d
    simp only [A, this, d]
  let T := {t : E →ₐ[ℚ_[p]] Qp p // ∃ g ∈ H, r g = t}
  have : Fintype T := Fintype.ofFinite T
  choose q qH qe using fun t : T => t.2
  have ind : ∃ a : E, ∑ t : T, toPadicComplex₂ (t.1 a) * (toPadicComplex₂ ((χ * epsL ^ n : Γ p → (Qp p)ˣ) (q t) : Qp p) * σC (cj s (q t)) Ω) ≠ 0 := by
    by_contra h
    push Not at h
    have li := (linearIndependent_monoidHom E ℂ_[p]).comp (fun t : T => (toPadicComplex₂.toMonoidHom).comp (t.1 : E →* Qp p))
      fun t t' e => Subtype.ext (AlgHom.ext fun a => toPadicComplex₂.injective (DFunLike.congr_fun e a))
    have z := Fintype.linearIndependent_iff.1 li
      (fun t => toPadicComplex₂ ((χ * epsL ^ n : Γ p → (Qp p)ˣ) (q t) : Qp p) * σC (cj s (q t)) Ω)
      (funext fun a => by simpa [mul_comm] using h a) ⟨r 1, 1, one_mem H, rfl⟩
    simp [ne] at z
    exact zpow_ne_zero _ (by simp) z
  obtain ⟨a, ha⟩ := ind
  have L : ∀ t : T, HasLeadingTerm₂ n (al (t.1 a) * A (q t))
      (toPadicComplex₂ (t.1 a) * (toPadicComplex₂ ((χ * epsL ^ n : Γ p → (Qp p)ˣ) (q t) : Qp p) * σC (cj s (q t)) Ω)) := fun t => by
    refine HasLeadingTerm₂.smul ?_ _
    simpa [A, cyclotomic_conj₂, mul_assoc] using (l.σ (cj s (q t))).smul (χ (q t) : Qp p)
  refine ⟨∑ t : T, al (t.1 a) * A (q t), _, ha, leadingTerm_sum _ L, fun g hg => ?_⟩
  let π : T → T := fun t => ⟨(cj s g).toAlgHom.comp t.1, g * q t, mul_mem hg (qH t), AlgHom.ext fun b => by
    simp [r, ← qe t, conj_map_mul₂]⟩
  have πi : π.Injective := fun t t' e => Subtype.ext (AlgHom.ext fun b =>
    (cj s g).injective (DFunLike.congr_fun (congrArg Subtype.val e) b))
  rw [twistedCoboundary_apply, sub_eq_zero, map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective π (Finite.injective_iff_bijective.1 πi) _ _ fun t => ?_
  have e : A (q (π t)) = al (χ g : Qp p) * σD (cj s g) (A (q t)) := by
    rw [key _ (qH _) _ (mul_mem hg (qH t)) ((qe (π t)).trans ?_)]
    · exact twistedConjugateAction_mul hχ hg (qH t) (fix g hg _ (qH t)) x
    · exact AlgHom.ext fun b => by simp [r, π, ← qe t, conj_map_mul₂]
  rw [e, map_mul, galois_al, show (π t).1 a = cj s g (t.1 a) from rfl]; ring

theorem exact_cob (ho : IsOpen (H : Set (Γ p))) {χ : Γ p → (Qp p)ˣ} (hχ : IsChar H χ) {s : Γ p}
    (fix : ∀ g ∈ H, ∀ k ∈ H, cj s g (χ k : Qp p) = χ k) {c : Γ p → Qp p}
    (hc : c ∈ Z1 H (ofChar χ)) (cfix : ∀ g ∈ H, ∀ k ∈ H, cj s g (c k) = c k) {n m : ℤ} (hw : ArtinSoluble.P.wt χ s = -n)
    (l : n < m) (m0 : 0 ≤ m) {y : BdR p} (hy : y ∈ Fil p 0) (inv : ∀ g ∈ H, dd χ s g y - al (c g) ∈ Fil p m) :
    ∃ u ∈ Fil p 0, ∀ g ∈ H, dd χ s g u = al (c g) := by
  have nw : ∀ k ≥ m, ArtinSoluble.P.wt χ s ≠ -(k : ℤ) := fun k hk e => by
    have : k = n := by simpa using e.symm.trans hw
    omega
  obtain ⟨U, C⟩ := exists_cocycle_germ ho hχ hc s
  obtain ⟨V, C, hV⟩ := (C.cocycle_sub_twistedCoboundary y).shrink (ev_open ho)
  obtain ⟨u, hu, e⟩ := C.cob (n := m) (fun g hg => by simpa using neg_mem (inv g (hV g hg))) nw
  refine ⟨y + u, add_mem hy (fil_le hu m0), fun g hg => ?_⟩
  let D : Γ p → BdR p := fun g => al (c g) - dd χ s g (y + u)
  have DF : D g ∈ Fil p m := mem_of_eq (sub_mem (neg_mem (inv g hg)) (dd_mem_filtration (χ := χ) (s := s) (g := g) hu))
    (by simp only [D, map_add]; ring)
  have mulD : ∀ a ∈ H, ∀ b ∈ H, D (a * b) = D a + al (χ a : Qp p) * σD (cj s a) (D b) := fun a ha b hb => by
    simp only [D, twistedCoboundary_apply, map_sub, map_mul, galois_al, cfix a ha b hb, (mem_cocycles_ofChar_iff.1 hc).1 a ha b hb, map_add,
      twistedConjugateAction_mul hχ ha hb (fix a ha b hb), fix a ha b hb]
    ring
  have D0 : ∀ v ∈ V, D v = 0 := fun v hv => by
    simp only [D, map_add]; linear_combination e v hv
  have per : IsPer χ s (D g) := by
    filter_upwards [ev_open C.isOpen, eventually_conj_nhds_one g⁻¹ (ev_open C.isOpen)] with v hv hv'
    have e2 : cj g⁻¹ v = g⁻¹ * v * g := by simp [cj]
    have e1 := mulD v (hV v hv) g hg
    rw [show v * g = g * cj g⁻¹ v by rw [e2]; group, mulD g hg _ (hV _ hv'), D0 _ hv, D0 _ hv', map_zero, mul_zero,
      add_zero, zero_add] at e1
    rw [twistedCoboundary_apply, ← e1, sub_self]
  refine (sub_eq_zero.1 (show D g = 0 from fil_sep (n := m) fun j => ?_)).symm
  refine InvMod.mem ho hχ (per.mod _) fun k _ hk _ => fil_le DF ?_
  have : k = n := by simpa using hk.symm.trans hw
  omega

theorem ker_of_cob (hH : ∀ g, g ∈ H ↔ ArtinSoluble.P.Over 2 g 0) {χ : Γ p → (Qp p)ˣ} {c : Γ p → Qp p}
    (fix : ∀ t ∈ H, ∀ g ∈ H, t (χ g : Qp p) = χ g) (cfix : ∀ t ∈ H, ∀ g ∈ H, t (c g) = c g)
    {s₁ : Γ p} (hs₁ : s₁ ∉ H) {u : BdR p} (hu : u ∈ Fil p 0) (e : ∀ g ∈ H, dd χ s₁ g u = al (c g)) :
    KerExpStar H (ofChar χ) (idem p 2 1) c := by
  obtain ⟨hn, h1, h2⟩ := quad hH
  refine ker_iff.2 ⟨idem p 2 1 * (1 ⊗ₜ σD s₁⁻¹ u), mem_plus.2 fun s => ?_, fun g hg => component_ext fun s => ?_⟩
  · rw [map_mul, component_idempotent two_pos, component_tmul]
    split_ifs
    · rw [one_mul]; exact fil_smul _ (fil_σ _ (fil_σ _ hu))
    · rw [zero_mul]; exact zero_mem _
  simp only [component_smul, component_coboundary, map_mul, component_idempotent two_pos, component_tmul, map_one, one_mul, over_mul ((hH g).1 hg)]
  have ov : ArtinSoluble.P.Over 2 (s * g) 1 ↔ ArtinSoluble.P.Over 2 s 1 := over_mul ((hH g).1 hg)
  by_cases hs : ArtinSoluble.P.Over 2 s 1
  · have m : s * s₁⁻¹ ∈ H := (h2 _ _ hs₁ ((h1 s).1 hs)).2.2
    have := congrArg (σD (s * s₁⁻¹)) (e g hg)
    rw [twistedCoboundary_apply, map_sub, map_mul, galois_al, galois_al, fix _ m g hg, cfix _ m g hg, ← W.sD_mul] at this
    rw [if_pos hs, if_pos (ov.2 hs), mul_one, one_mul, one_mul, ← W.sD_mul, ← W.sD_mul, ← this,
      show s * s₁⁻¹ * cj s₁ g = s * g * s₁⁻¹ by unfold cj; group]
  · simp [hs, ov]

end ArtinAllFieldsProofs.LocalCharacterWeight.Line
