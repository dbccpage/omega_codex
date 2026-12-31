import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.Chow.Part04
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Variety
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' : (J → ℂ) → ℂ} {U U' : Set (J → ℂ)} {G : (J → ℂ) → ℂ}

open MvPolynomial

variable (L H) in
structure Emb where
  M : ℕ
  θ : Fin M → (J → ℂ) → ℂ
  mem : ∀ i, θ i ∈ theta L H
  gen : ∀ j : ℕ, ∀ f ∈ theta L (j • H), ∃ P : MvPolynomial (Fin M) ℂ, P.IsHomogeneous j ∧ ∀ v, f v = eval (θ · v) P
  onto : ∀ x : Fin M → ℂ, (∀ j (P : MvPolynomial (Fin M) ℂ), P.IsHomogeneous j → (∀ v, eval (θ · v) P = 0) →
    eval x P = 0) → ∃ (v : J → ℂ) (c : ℂ), ∀ i, x i = c * θ i v

theorem mem_theta_iff : θ ∈ theta L H ↔ (∀ z, AnalyticAt ℂ θ z) ∧
    ∀ a ∈ L, ∀ z, θ (z + a) = Complex.exp (π * herm H z a + π * herm H a a / 2) * θ z :=
  ⟨fun h => ⟨h.1, fun _ => theta_add_period h⟩, fun h => ⟨h.1, fun a ha => _root_.funext fun z => by
    rw [shift_apply, h.2 a ha, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]⟩⟩

theorem exists_one (h : IsPol L H) (m : ℕ) (z : J → ℂ) : ∃ θ ∈ theta L (m • H), θ z = 1 := by
  obtain ⟨θ, hθ, h0⟩ := h.exists_ne_zero z
  exact ⟨_, pow_mem_theta (Submodule.smul_mem _ (θ z)⁻¹ hθ) m, by simp [h0]⟩

theorem exists_emb (h : IsPol L H) : ∃ N : ℕ, N ≠ 0 ∧ Nonempty (Emb L (N • H)) := by
  obtain ⟨g, hg⟩ : ∃ g, Fintype.card J = g := ⟨_, rfl⟩
  have e : (Fin g → ℂ) ≃L[ℂ] (J → ℂ) := .ofFinrankEq (by simp [hg])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Submodule ℤ (Fin g → ℂ), ∀ a, a ∈ Λ ↔ e a ∈ L :=
    ⟨L.comap (e.toLinearMap.restrictScalars ℤ), fun _ => Iff.rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, ∀ v a, ThetaChow.herm E v a = 2 * herm H (e v) (e a) :=
    ⟨fun a => LinearMap.toContinuousLinearMap ⟨⟨fun v => 2 * herm H (e v) (e a), by simp [mul_add]⟩,
      by simp [mul_left_comm]⟩, fun _ _ => rfl⟩
  have h4 := h.nsmul four_ne_zero
  have k1 : ∀ {m : ℕ} {f}, f ∈ theta L (m • 4 • H) → ThetaChow.IsTheta Λ E m (f ∘ e) := fun {m f} hf => by
    have an := fun v => (hf.1 _).comp (e.analyticAt v)
    refine ⟨fun v => (an v).differentiableAt, fun a ha v => ?_, an⟩
    simp only [Function.comp, map_add, theta_add_period hf ((hΛ a).1 ha), herm_nsmul, hE]
    congr 2; push_cast; ring
  have k2 : ∀ {m : ℕ} {f}, ThetaChow.IsTheta Λ E m f → f ∘ e.symm ∈ theta L (m • 4 • H) := fun {m f} hf => by
    refine mem_theta_iff.2 ⟨fun v => (hf.3 _).comp (e.symm.analyticAt v), fun a ha v => ?_⟩
    simp only [Function.comp, map_add, hf.2 (e.symm a) (by simpa [hΛ]), herm_nsmul, hE, e.apply_symm_apply]
    congr 2; push_cast; ring
  have := h.lat.discrete
  have : IsZLattice ℝ L := ⟨h.lat.span⟩
  have lat : ThetaChow.IsLat Λ := by
    constructor
    · let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
      refine ⟨‖e.symm.toContinuousLinearMap‖ * ∑ i, ‖b i‖, fun v => ⟨-e.symm (ZSpan.floor b (e v)), neg_mem ?_, ?_⟩⟩
      · rw [hΛ, e.apply_symm_apply]
        exact (Module.Basis.ofZLatticeBasis_span ℝ L _).le (ZSpan.floor b _).2
      · simpa [ZSpan.fract_apply, sub_eq_add_neg] using
          e.symm.toContinuousLinearMap.le_opNorm_of_le (ZSpan.norm_fract_le b (e v))
    · rw [show (Λ : Set _) = e ⁻¹' L from Set.ext hΛ]
      exact (@AddSubgroup.isClosed_of_discrete _ _ _ _ _ L.toAddSubgroup h.lat.discrete).preimage e.continuous
  have sieg : ThetaChow.Sieg Λ E := by
    refine ⟨Module.finrank ℂ (theta L (4 • H)) + 1, fun m n f hf hi => ?_⟩
    rcases eq_or_ne m 0 with rfl | hm
    · have : LinearIndependent ℂ fun i => f i 0 := .of_comp (Algebra.linearMap ℂ ((Fin g → ℂ) → ℂ)) (by
        rwa [show f = fun i _ => f i 0 from funext₂ fun i => ThetaChow.Th.const lat (hf i)] at hi)
      have := this.fintype_card_le_finrank
      simp only [Fintype.card_fin, Module.finrank_self] at this
      simp only [zero_add, one_pow]; omega
    have := (h4.nsmul hm).finite
    have : LinearIndependent ℂ fun i => (⟨_, k2 (hf i)⟩ : theta L (m • 4 • H)) :=
      .of_comp (LinearMap.funLeft ℂ ℂ e ∘ₗ Submodule.subtype _) (by convert hi; ext; simp)
    have := this.fintype_card_le_finrank
    rw [h4.finrank_smul hm, Fintype.card_fin, hg, mul_comm] at this
    exact this.trans (by gcongr <;> omega)
  obtain ⟨m, M, θ, hm, hθ, gen, onto⟩ := ThetaChow.main lat sieg (fun v w hvw => ⟨1, fun m hm => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      obtain ⟨f, hf, f1, f2⟩ := h.separate (z := e v) (w := e w) (by simpa [hΛ] using hvw)
      obtain ⟨u, hu, u1⟩ := exists_one h4 m (e v)
      exact ⟨_, k1 (f := u * f) (by rw [succ_nsmul]; exact mul_mem_theta hu hf), by simp [u1, f1, f2]⟩⟩)
    (fun m _ v => let ⟨u, hu, u1⟩ := exists_one h4 m (e v); ⟨_, k1 hu, by simp [u1]⟩)
    fun m hm l => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      obtain ⟨f, hf, f1, f2⟩ := h.tangent 0 (l.comp e.symm.toContinuousLinearMap)
      obtain ⟨u, hu, u1⟩ := exists_one h4 m 0
      refine ⟨_, k1 (f := u * f) (by rw [succ_nsmul]; exact mul_mem_theta hu hf), by simp [f1], ?_⟩
      rw [e.comp_right_fderiv, fderiv_mul (hu.1 _).differentiableAt (hf.1 _).differentiableAt]
      ext; simp [u1, f1, f2]
  refine ⟨m * 4, by positivity, ?_⟩
  rw [mul_smul]
  refine ⟨⟨M, _, fun i => k2 (hθ i), fun j f hf => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨P, hP, eq⟩ := gen j (f ∘ e) (k1 (by rwa [mul_smul]))
    exact ⟨P, hP, fun v => by simpa using eq (e.symm v)⟩
  · obtain ⟨v, c, hv⟩ := onto x fun j P hP h0 => hx j P hP fun v => h0 _
    exact ⟨e v, c, by simpa using hv⟩

theorem exists_posDef_sub (h : H.PosDef) (h' : H'.IsHermitian) : ∃ m : ℕ, (m • H - H').PosDef := by
  let q (A : Matrix J J ℂ) (x : J → ℂ) : ℝ := (star x ⬝ᵥ A *ᵥ x).re
  have hc : ∀ A, Continuous (q A) := fun A => by unfold q; fun_prop
  have hp : ∀ x, x ≠ 0 → 0 < q H x := fun x hx => h.re_dotProduct_pos hx
  have hs : ∀ A (r : ℝ) x, q A (r • x) = r * r * q A x := fun A r x => by simp [q, mulVec_smul, mul_assoc]
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : J → ℂ) 1).bddAbove_image (f := fun x => q H' x / q H x)
    ((hc _).continuousOn.div (hc _).continuousOn fun x hx => (hp x (by rintro rfl; simp at hx)).ne')
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have he : (m • H - H').IsHermitian := IsHermitian.sub (by rw [IsHermitian, conjTranspose_nsmul, h.1]) h'
  refine ⟨m, .of_dotProduct_mulVec_pos he fun x hx => Complex.pos_iff.2 ⟨?_, (he.im_star_dotProduct_mulVec_self x).symm⟩⟩
  have := (hC ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx], rfl⟩).trans_lt hm
  simp only [hs] at this
  rw [mul_div_mul_left _ _ (by simpa), div_lt_iff₀ (hp x hx)] at this
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]
  simpa [q] using this

theorem exists_isPol_sub (h : IsPol L H) (h' : IsPol L H') : ∃ m : ℕ, IsPol L (m • H - H') := by
  obtain ⟨m, hm⟩ := exists_posDef_sub h.pos h'.pos.1
  refine ⟨m, h.lat, hm, fun a ha b hb => ?_⟩
  obtain ⟨r, e⟩ := h.even a ha b hb; obtain ⟨r', e'⟩ := h'.even a ha b hb
  refine ⟨m * r - r', ?_⟩
  rw [sub_eq_add_neg, ← neg_one_smul ℂ H', herm_add, herm_nsmul, herm_smul]
  simp [e, e']; ring

theorem Emb.pow_mem (e : Emb L H) (hθ : θ ∈ theta L H) (S : ℕ → AddSubmonoid ((J → ℂ) → ℂ))
    (hS : ∀ a b : ℕ, ∀ f ∈ theta L (a • H), ∀ g ∈ S b, f * g ∈ S (a + b))
    (hz : ∀ z, θ z ≠ 0 → ∃ j : ℕ, ∃ f ∈ theta L (j • H), f ∈ S j ∧ f z ≠ 0) : ∃ m, θ ^ m ∈ S m := by
  let Ψ : MvPolynomial (Fin e.M) ℂ →ₐ[ℂ] Polynomial ((J → ℂ) → ℂ) := aeval fun i => .C (e.θ i) * .X
  have hΨ : ∀ P j, (Ψ P).coeff j ∈ theta L (j • H) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      rintro (_ | j)
      · rw [zero_smul]; convert Submodule.smul_mem _ a (one_mem_theta (L := L)); ext; simp [Ψ]
      · simp [Ψ]
    | add P Q a b => intro j; rw [map_add, Polynomial.coeff_add]; exact add_mem (a j) (b j)
    | mul_X P i a =>
      rw [map_mul, show Ψ (X i) = _ from aeval_X _ _, ← mul_assoc]
      rintro (_ | j)
      · simp
      · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, succ_nsmul]; exact mul_mem_theta (a j) (e.mem i)
  have hom : ∀ {j P} {f : (J → ℂ) → ℂ}, IsHomogeneous P j → (∀ v, f v = eval (e.θ · v) P) → Ψ P = .monomial j f := by
    intro j P f hP hf
    obtain rfl : f = aeval e.θ P := by ext v; rw [hf, ThetaChow.aeval_apply']
    simp only [Ψ, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hP.degree_eq_sum_deg_support hd,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, mul_assoc]
  let I : Ideal (MvPolynomial (Fin e.M) ℂ) :=
    { carrier := {P | ∀ j, (Ψ P).coeff j ∈ S j}
      zero_mem' := by simp
      add_mem' := fun a b j => by rw [map_add, Polynomial.coeff_add]; exact add_mem (a j) (b j)
      smul_mem' := fun P Q hQ j => by
        rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
        exact sum_mem fun x hx => Finset.HasAntidiagonal.mem_antidiagonal.1 hx ▸ hS _ _ _ (hΨ _ _) _ (hQ _) }
  have hI : ∀ {j P f}, IsHomogeneous P j → f ∈ S j → (∀ v, f v = eval (e.θ · v) P) → P ∈ I := fun hP hf eq i => by
    rw [hom hP eq, Polynomial.coeff_monomial]; split_ifs with hi; exacts [hi ▸ hf, zero_mem _]
  obtain ⟨P, hP, eq⟩ := e.gen 1 θ (by rwa [one_smul])
  obtain ⟨m, hm⟩ : P ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    replace hx : ∀ Q ∈ I, eval x Q = 0 := hx
    obtain ⟨v, c, hv⟩ := e.onto x fun j Q hQ h0 => hx _ (hI hQ (zero_mem _) fun v => (h0 v).symm)
    obtain rfl := _root_.funext hv
    change eval _ P = 0
    rw [ThetaChow.eval_smul_hom hP, ← eq, pow_one]
    by_contra h0
    obtain ⟨j, f, hf, hs, f0⟩ := hz v (right_ne_zero_of_mul h0)
    obtain ⟨Q, hQ, eq⟩ := e.gen j f hf
    have := hx _ (hI hQ hs eq)
    rw [ThetaChow.eval_smul_hom hQ, ← eq] at this
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul h0)) f0 this
  exact ⟨m, by simpa [hom hP eq] using hm m⟩

theorem nullstellensatz (h : IsPol L H) (hθ : θ ∈ theta L H) {I : Type} (H' : I → Matrix J J ℂ)
    (θ' : I → (J → ℂ) → ℂ) (h' : ∀ i, IsPol L (H' i) ∧ θ' i ∈ theta L (H' i)) (hz : ∀ z, θ z ≠ 0 → ∃ i, θ' i z ≠ 0) :
    ∃ (m : ℕ) (s : Finset I) (g : I → (J → ℂ) → ℂ), (∀ i, g i ∈ theta L (m • H - H' i)) ∧
      θ ^ m = ∑ i ∈ s, g i * θ' i := by
  classical
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_emb h
  obtain ⟨m, g, hg, eq⟩ := e.pow_mem (pow_mem_theta hθ N) (fun j =>
    { carrier := {f | ∃ g : I →₀ (J → ℂ) → ℂ, (∀ i, g i ∈ theta L (j • N • H - H' i)) ∧ f = Finsupp.linearCombination _ θ' g}
      zero_mem' := ⟨0, fun _ => zero_mem _, by simp⟩
      add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, fun i => add_mem (ha i) (hb i), by simp⟩ })
    (by
      rintro a b f hf _ ⟨g, hg, rfl⟩
      exact ⟨f • g, fun i => by rw [add_smul, add_sub_assoc]; exact mul_mem_theta hf (hg i), by simp⟩)
    fun z h0 => by
      obtain ⟨i, hi⟩ := hz z (by simpa [hN] using h0)
      obtain ⟨j, hj⟩ := exists_isPol_sub (h.nsmul hN) (h' i).1
      obtain ⟨u, hu, u0⟩ := hj.exists_ne_zero z
      refine ⟨j, u * θ' i, by simpa only [sub_add_cancel] using mul_mem_theta hu (h' i).2,
        ⟨.single i u, fun k => ?_, by simp⟩, mul_ne_zero u0 hi⟩
      rw [Finsupp.single_apply]; split_ifs with hk; exacts [hk ▸ hu, zero_mem _]
  exact ⟨m * N, g.support, g, by simpa only [mul_smul] using hg, by rw [pow_mul', eq]; rfl⟩

theorem isReg_iff (h : IsPol L H) (hθ : θ ∈ theta L H) :
    IsReg L {z | θ z ≠ 0} G ↔ ∃ m : ℕ, ∃ θ₁ ∈ theta L (m • H), ∀ z, θ z ≠ 0 → G z = θ₁ z / θ z ^ m := by
  constructor
  · rintro ⟨H', h', a, ha, b, hb, e⟩
    obtain ⟨m, s, g, hg, eq⟩ := nullstellensatz h hθ (fun _ : Unit => H') (fun _ => a) (fun _ => ⟨h', ha⟩)
      fun z hz => ⟨(), (e z hz).1⟩
    rw [← Finset.sum_mul] at eq
    refine ⟨m, (∑ i ∈ s, g i) * b, by
      simpa only [sub_add_cancel] using mul_mem_theta (sum_mem fun i (_ : i ∈ s) => hg i) hb, fun z hz => ?_⟩
    rw [(e z hz).2, div_eq_div_iff (e z hz).1 (pow_ne_zero _ hz), ← Pi.pow_apply, eq, Pi.mul_apply, Pi.mul_apply]; ring
  · rintro ⟨m, a, ha, e⟩
    exact ⟨_, h.nsmul m.succ_ne_zero, _, pow_mem_theta hθ (m + 1), a * θ, by rw [succ_nsmul]; exact mul_mem_theta ha hθ,
      fun z hz => ⟨pow_ne_zero _ hz, by rw [e z hz, pow_succ]; exact (mul_div_mul_right _ _ hz).symm⟩⟩

theorem isReg_eventually (h : IsPol L H) (hθ : θ ∈ theta L H) (hG : IsReg L {z | θ z ≠ 0} G) :
    ∀ᶠ m : ℕ in atTop, ∃ θ₁ ∈ theta L (m • H), ∀ z, θ z ≠ 0 → G z = θ₁ z / θ z ^ m := by
  obtain ⟨m, a, ha, e⟩ := (isReg_iff h hθ).1 hG
  filter_upwards [eventually_ge_atTop m] with k hk
  obtain ⟨k, rfl⟩ := exists_add_of_le hk
  exact ⟨a * θ ^ k, by rw [add_smul]; exact mul_mem_theta ha (pow_mem_theta hθ k), fun z hz => by
    rw [e z hz, pow_add]; exact (mul_div_mul_right _ _ (pow_ne_zero _ hz)).symm⟩

theorem finite_subcover {I : Type} {U : I → Set (J → ℂ)} (h : ∀ i, IsAff L (U i)) :
    ∃ s : Finset I, ⋃ i ∈ s, U i = ⋃ i, U i := by
  rcases isEmpty_or_nonempty I with _ | ⟨⟨i₀⟩⟩
  · exact ⟨∅, by simp⟩
  choose H h θ hθ hU using h
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_emb (h i₀)
  let K (i : I) : Ideal (MvPolynomial (Fin e.M) ℂ) := ⨅ z ∉ U i, RingHom.ker (eval (e.θ · z))
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact (⨆ i, K i)).1 (IsNoetherian.noetherian _)) K le_rfl
  refine ⟨s, (iUnion₂_subset_iUnion _ _).antisymm (iUnion_subset fun i z hz => ?_)⟩
  by_contra hn
  have : K i ≤ RingHom.ker (eval (e.θ · z)) :=
    (le_iSup K i).trans (hs.trans (iSup₂_le fun j hj => iInf₂_le z fun h => hn (mem_iUnion₂.2 ⟨j, hj, h⟩)))
  obtain ⟨j, hj⟩ := exists_isPol_sub ((h i₀).nsmul hN) (h i)
  obtain ⟨u, hu, u0⟩ := hj.exists_ne_zero z
  obtain ⟨P, -, eq⟩ := e.gen j (u * θ i) (by simpa only [sub_add_cancel] using mul_mem_theta hu (hθ i))
  rw [hU] at hz
  exact mul_ne_zero u0 hz ((eq z).trans (@this P (by simp +contextual [K, ← eq, hU])))

def mk (h : IsReg L U G) : regRing L U := ⟨fun z => G z, Algebra.subset_adjoin ⟨G, h, rfl⟩⟩

@[simp] theorem mk_apply (h : IsReg L U G) (z : U) : (mk h).1 z = G z := rfl

theorem exists_mk (h : IsAff L U) (g : regRing L U) : ∃ G, ∃ hG : IsReg L U G, mk hG = g :=
  let ⟨G, hG, e⟩ := h.mem_regRing.1 g.2; ⟨G, hG, Subtype.ext e⟩

variable (L) in
def ev (x : U) : regRing L U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ x).comp (regRing L U).val

theorem ev_apply (x : U) (g : regRing L U) : ev L x g = g.1 x := rfl

theorem finiteType (hU : IsAff L U) : Algebra.FiniteType ℂ (regRing L U) := by
  obtain ⟨H, h, θ, hθ, rfl⟩ := id hU
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_emb h
  have hr : ∀ i, IsReg L {z | θ z ≠ 0} fun z => (θ z ^ N)⁻¹ * e.θ i z := fun i =>
    (isReg_iff h hθ).2 ⟨N, _, e.mem i, fun _ _ => inv_mul_eq_div _ _⟩
  refine .of_surjective (aeval (R := ℂ) fun i => mk (hr i)) fun g => ?_
  obtain ⟨G, hG, rfl⟩ := exists_mk hU g
  obtain ⟨m, hm⟩ := eventually_atTop.1 (isReg_eventually h hθ hG)
  obtain ⟨a, ha, ea⟩ := hm (m * N) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨P, hP, eq⟩ := e.gen m a (by rwa [← mul_smul])
  refine ⟨P, ?_⟩
  ext z
  rw [← ev_apply, comp_aeval_apply, mk_apply, ea z z.2, eq, pow_mul', ← inv_mul_eq_div, ← inv_pow,
    ← ThetaChow.eval_smul_hom hP]
  rfl

theorem eq_top (hU : IsAff L U) (I : Ideal (regRing L U)) (hI : ∀ z : U, ∃ g ∈ I, g.1 z ≠ 0) : I = ⊤ := by
  choose g hg g0 using hI
  choose G hG eG using fun z => exists_mk hU (g z)
  choose H' h' a ha b hb e using id hG
  obtain ⟨H, h, θ, hθ, rfl⟩ := id hU
  obtain ⟨m, s, c, hc, eq⟩ := nullstellensatz h hθ H' b (fun i => ⟨h' i, hb i⟩) fun z hz =>
    ⟨⟨z, hz⟩, fun h0 => g0 ⟨z, hz⟩ (by rw [← eG, mk_apply, (e _ z hz).2, h0, zero_div])⟩
  have hr : ∀ i, IsReg L {z | θ z ≠ 0} fun z => (c i * a i) z / θ z ^ m := fun i =>
    (isReg_iff h hθ).2 ⟨m, c i * a i, by simpa only [sub_add_cancel] using mul_mem_theta (hc i) (ha i), fun _ _ => rfl⟩
  rw [Ideal.eq_top_iff_one]
  convert I.sum_mem fun i (_ : i ∈ s) => I.mul_mem_left (mk (hr i)) (hg i)
  ext z
  rw [← ev_apply, ← ev_apply, map_one, map_sum, ← div_self (pow_ne_zero m z.2)]
  conv_lhs => arg 1; rw [← Pi.pow_apply, eq, Finset.sum_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (e i z z.2).1
  rw [map_mul, ← eG, ev_apply, ev_apply, mk_apply, mk_apply, (e i z z.2).2, Pi.mul_apply, Pi.mul_apply]
  field_simp

theorem points (h : IsAff L U) (f : regRing L U →ₐ[ℂ] ℂ) : ∃ z : U, ∀ G, f G = G.1 z := by
  by_contra! hn
  refine RingHom.ker_ne_top f (eq_top h _ fun z => ?_)
  obtain ⟨g, hg⟩ := hn z
  exact ⟨algebraMap ℂ _ (f g) - g, by simp, sub_ne_zero.2 hg⟩

end ArtinSoluble.Z.K.Variety
