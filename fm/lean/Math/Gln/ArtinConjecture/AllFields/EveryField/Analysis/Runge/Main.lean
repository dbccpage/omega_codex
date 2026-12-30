import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.Approximation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.Coordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UniversalSite
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.Runge
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G C V : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {π : Kˣ →ₜ* G} {T : Finset (Emb p K)}
  [NormedAddCommGroup V] [NormedSpace C V] [IsUltrametricDist V] {l : G → PadicAlgCl p} {m : Emb p K → ℤ}
attribute [local instance] Vec.CoefficientExtension₂.ultra
local notation "ι" => algebraMap (PadicAlgCl p) C

theorem padicLog_up_eq_map (χ : Chars G (PadicAlgCl p)) (g) : padicLogarithm (up C χ g : C) = ι (padicLogarithm (χ g).val) := (HasLog.of_compact p χ g).padicLog_map ι (continuous_algebraMap _ _)

variable (π T l m) in
structure Gen : Prop where
  cont : Continuous l
  add : ∀ a b, l (a * b) = l a + l b
  unit : ∀ u : Kˣ, ‖(u : K)‖ = 1 → l (π u) = ∑ σ ∈ T, m σ * σ (padicLogarithm (u : K))

variable (T m) in
theorem Frame.gen (F : Frame C π) : Gen π T (fun g => ∑ σ ∈ T, m σ * σ (F.la g)) m :=
  ⟨continuous_finset_sum _ fun σ _ => (σ.toLinearMap.continuous_of_finiteDimensional.comp F.cl).const_mul _,
    by simp [F.al, mul_add, Finset.sum_add_distrib], fun u h => by rw [(F.unit u h).1]⟩

theorem Gen.hyp (h : Gen π Tᶜ l m) {χ : Chars G C} {x : C} (e : ∀ g, padicLogarithm (χ g : C) = x * ι (l g)) : χ ∈ hyp C π T 0 := fun σ s => by
  refine (wt_eq_of_plog_eq_sum χ π (fun σ => if σ ∈ Tᶜ then x * m σ else 0) fun u k => (e (π u)).trans ?_).trans (by simp [s])
  simp only [h.unit u k, smul_ite, smul_zero, Fintype.sum_ite_mem, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [map_mul, map_intCast, Algebra.smul_def]; ring

variable (π T) in
def Alg (n : ℕ) (ν : Chars G C) : Prop := ∃ k : Emb p K → ℕ, (∀ σ, n ≤ k σ) ∧ ∀ u : Kˣ, ‖(u : K)‖ = 1 → (ν (π u) : C) = ∏ σ ∈ T, embIn C σ u ^ k σ

theorem Alg.mul {n} {ν ν' : Chars G C} : Alg π T n ν → Alg π T 0 ν' → Alg π T n (ν * ν') := fun ⟨k, a, b⟩ ⟨k', _, b'⟩ =>
  ⟨k + k', fun σ => le_add_right (a σ), fun u h => by simp [b u h, b' u h, pow_add, Finset.prod_mul_distrib]⟩

theorem Alg.hyp {n} {ν : Chars G C} : Alg π Tᶜ n ν → ν ∈ hyp C π T 0 := fun ⟨_, _, h⟩ => hyp_compl (hyp_of_pow h)

variable (C) in
theorem Gen.alg {k : Emb p K → ℕ} (h : Gen π T l (k ·)) {n} (le : ∀ σ, n ≤ k σ) {ε : ℝ} (e : 0 < ε) : ∃ N : C, N ≠ 0 ∧ ∀ᶠ j : ℕ in atTop,
    expChar ((p : C) ^ j • fun g => N * ι (l g)) ∈ {ν ∈ Chars.ball C .univ ε | Alg π T n ν} := by
  have := Algebra.charZero_of_charZero ℚ_[p] C
  obtain ⟨N, N0, H⟩ := exists_exponent K C
  refine ⟨N, Nat.cast_ne_zero.2 N0, ?_⟩
  filter_upwards [(tendsto_p p C).eventually (ev_exp (((continuous_algebraMap _ C).comp' h.cont).const_mul (N : C)) (by simp [h.add, mul_add]) e)] with j ⟨a, b⟩
  refine ⟨a, fun σ => N * (p ^ j * k σ), fun σ => le_mul_of_one_le_of_le (by omega) (le_mul_of_one_le_of_le NeZero.one_le (le σ)),
    fun u m => H _ _ _ _ m (b _).1 ?_⟩
  simp only [(b _).2, h.unit u m, map_sum, Finset.mul_sum, map_mul, Int.cast_natCast, map_natCast]
  exact Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_mul, Nat.cast_pow]; ring

variable (C) in
theorem gen_lims (hπ : Faithful π) (hT : T ≠ .univ) {r₀ : ℝ} (h0 : r₀ < 1) : ∃ (I : Type) (l : I → G → PadicAlgCl p), (∀ i, ∃ k : Emb p K → ℕ, Gen π Tᶜ (l i) (k ·)) ∧
    ∀ᶠ r in 𝓝[<] 1, ∀ χ ∈ cut (hyp C π T 0) r₀, fn χ ∈ lims p (cut (hyp C π T 0) r) (.range fun i g => ι (l i g)) := by
  obtain ⟨F⟩ := nonempty_frame C hπ
  refine ⟨Fin F.n ⊕ (Tᶜ : Finset _), Sum.elim (fun i g => algebraMap _ _ (F.t g i)) fun σ g => σ.1 (F.la g), (and_iff_left_of_imp fun H => ?_).2 ?_⟩
  swap
  · rintro (i | σ)
    · exact ⟨0, (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp ((continuous_apply i).comp F.ct), by simp [F.ad], fun u h => by simp [F.unit u h]⟩
    · refine ⟨fun τ => if τ = σ.1 then 1 else 0, ?_⟩
      convert F.gen Tᶜ _ using 2
      simp [Finset.mem_compl.1 σ.2]
  choose k H using H
  have af := (Chars.affinoid_ball h0).mono (Set.inter_subset_right (s := hyp C π T 0))
  refine char_lims hyp_fin (fun i => (continuous_algebraMap _ C).comp' (H i).cont) (fun i => log_good hyp_fin (fun a b => by rw [(H i).add, map_add]) fun j => ?_)
    (fun a b e => ?_) (fun i a b => by rw [(H i).add, map_add]) af (a := Sum.elim (fun i χ => padicLogarithm (χ (F.b i) : C)) fun σ χ => wt (χ.comp π) σ.1) ?_ fun χ m g => ?_
  · obtain ⟨r, lt, h⟩ := exists_circle ((H i).cont.const_mul ((p : PadicAlgCl p) ^ j)⁻¹) (fun a b => by rw [(H i).add, mul_add]) ‹IsFiniteZpModule p G›
    refine ⟨r, lt, fun x e => ?_⟩
    obtain ⟨χ, m, e⟩ := h x e
    have := padicLog_up_eq_map (C := C) χ
    simp only [e, map_mul, map_inv₀, map_pow, map_natCast, ← mul_assoc] at this
    exact ⟨up C χ, ⟨(H i).hyp this, by simpa using m⟩, this⟩
  · obtain ⟨σ, s⟩ := not_forall.1 (mt Finset.eq_univ_of_forall hT)
    exact F.inj a b (σ.injective ((ι).injective (e (.inr ⟨σ, Finset.mem_compl.2 s⟩))))
      (funext fun i => (algebraMap ℚ_[p] (PadicAlgCl p)).injective ((ι).injective (e (.inl i))))
  · rintro (i | σ)
    exacts [(Chars.hol_padicLog_apply p (.of_compact (F.b i))).bdd af, ((hol_wt (C := C) σ.1).comp π).bdd af]
  have := LocalCharacterWeights.tower p C
  rw [F.log, Fintype.sum_sum_type, ← Finset.sum_subset Tᶜ.subset_univ fun σ _ s => by rw [m.1 σ (by simpa using s)]; simp, ← Tᶜ.sum_coe_sort]
  simp only [Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm]

variable (C V) in
theorem runge_zero (hπ : Faithful π) (hT : T ≠ .univ) {r₀ : ℝ} (h0 : r₀ < 1) : ∃ r < 1, r₀ ≤ r ∧ ∀ f : Chars G C → V, Chars.Approx (cut (hyp C π T 0) r) f →
    ∀ ε > 0, ε ≤ r → (∀ ν ∈ Chars.ball C .univ ε, Alg π Tᶜ 0 ν → f ν = 0) → ∀ χ ∈ cut (hyp C π T 0) r₀, f χ = 0 := by
  obtain ⟨I, l, gen, H⟩ := gen_lims C hπ hT h0
  obtain ⟨r, H, le, lt⟩ := (H.and (Ico_mem_nhdsLT h0)).exists
  refine ⟨r, lt, le, fun f h ε e0 e1 z χ m => ?_⟩
  have o : 1 ∈ cut (hyp C π T 0) r := ⟨hyp_fin _ .one, Chars.one_mem_ball (e0.le.trans e1)⟩
  let N : Submonoid (Chars G C) := ⟨⟨{ν ∈ Chars.ball C .univ ε | Alg π Tᶜ 0 ν}, fun a b => ⟨Chars.mul_mem_ball (e1.trans_lt lt) a.1 b.1, a.2.mul b.2⟩⟩,
    Chars.one_mem_ball e0.le, 0, by simp⟩
  suffices k : ∀ i, (fun g => ι (l i g)) ∈ lims p (cut (hyp C π T 0) r) (N.map fn) from
    zero_of_lims (p := p) (Y := ⟨⟨cut (hyp C π T 0) r, fun a b => ⟨hyp_shift a.1 b.1, Chars.mul_mem_ball lt a.2 b.2⟩⟩, o⟩) (N := N) h
      ((Chars.affinoid_ball lt).mono fun _ h => h.2) (fun ν h => ⟨h.2.hyp, Chars.ball_mono e1 h.1⟩) (fun ν h => z ν h.1 h.2) ⟨m.1, Chars.ball_mono le m.2⟩
      (clo_le_clo_of_le (adjoin_le (const_lims o) (Set.range_subset_iff.2 k)) (H χ m))
  intro i
  obtain ⟨k, g⟩ := gen i
  obtain ⟨c, c0, ev⟩ := g.alg C (fun _ => Nat.zero_le _) e0
  have hc := ((continuous_algebraMap _ C).comp' g.cont).const_mul c
  rw [← inv_smul_smul₀ c0 fun g => ι (l i g)]
  exact smul_lims o _ (log_lims o hc (by simp [g.add, mul_add]) ((ev_exp hc (by simp [g.add, mul_add]) (e0.trans_le e1)).mono fun x h =>
    ⟨g.hyp fun g => (h.2 g).2.trans (mul_assoc _ _ _).symm, h.1⟩) (ev.mono fun j h => ⟨_, h, rfl⟩))

variable (C m) in
theorem exists_hyp (hπ : Faithful π) : ∃ η : Chars G (PadicAlgCl p), up C η ∈ hyp C π .univ m := by
  have g := (nonempty_frame C hπ).some.gen .univ m
  obtain ⟨η, h⟩ := Chars.exists_char_padicLog_eq g.cont g.add
  exact ⟨η, by simpa using hyp_of_log (π := π) (χ := up C η) (T := .univ) (m := m) fun u e => by rw [padicLog_up_eq_map, (h _).1, g.unit u e]⟩

variable [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] {E : Edge p G} {S : Vec.Site K E} (hS : IsAlone S)
include hS

theorem exists_lifts {δ : Chars G C} (h : δ ∈ hyp C S.π .univ m) : ∃ χ, IsAlg χ ∧ integerWeights χ = m ∧ S.Lifts δ χ := by
  have := E.zpFinite
  obtain ⟨η, k⟩ := exists_hyp C m hS.inj
  obtain ⟨ψ, f, e⟩ := Chars.exists_map_eq_of_finOrder ι (norm_algebraMap' C) (χ := (δ / up C η).comp E.incl) <| Chars.isOfFinOrder_of_padicLog_eq_zero p fun ⟨g, d⟩ => by
    obtain ⟨u, e, rfl⟩ := hS.onto g d
    exact (plog_char_unit_eq_sum_wt (δ / up C η) S.π e).trans (Finset.sum_eq_zero fun σ s => by rw [hyp_div h k σ s]; simp)
  obtain ⟨ψ, rfl, -⟩ := Chars.exists_extend_of_injective (φ := E.incl) Subtype.val_injective ψ
  have eq (u : Kˣ) (hu : ‖(u : K)‖ = 1) : δ (S.π u) = up C (ψ * η) (S.π u) := by
    rw [map_mul]; exact div_eq_iff_eq_mul.1 (DFunLike.congr_fun e ⟨_, S.mem u hu⟩).symm
  generalize ψ * η = ν at eq
  have w : up ℂ_[p] ν ∈ hyp ℂ_[p] S.π .univ m := by
    simpa using hyp_of_log (π := S.π) (χ := up ℂ_[p] ν) (T := .univ) (m := m) fun u e => (padicLog_up_eq_map ν _).trans <| congrArg _ <| (ι).injective <| by
      rw [← padicLog_up_eq_map, ← eq u e, map_sum]
      exact (plog_char_unit_eq_sum_wt δ S.π e).trans (Finset.sum_congr rfl fun σ s => by rw [h σ s]; simp [Algebra.smul_def, mul_comm])
  have w := isAlg_of_wt fun σ => w σ (Finset.mem_univ _)
  exact ⟨_, w.1, w.2, fun u e => by rw [eq u e]; exact IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C _⟩

theorem exists_theta {𝔈 : Curve p} {Q : Vec.Pt K × Chars G C → Prop} (h : ∀ᶠ y in S.far 𝔈 C, Q y) {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, Even n → ∃ ξ : Chars G C, IsOfFinOrder ξ ∧
      (∀ u : Kˣ, ‖(u : K)‖ = 1 → (ξ (S.π u) : C) = algebraMap _ C (Vec.ex 𝔈 (Vec.logNorm (u : K) / (p : ℚ_[p]) ^ n))) ∧
      ∀ δ ∈ Chars.ball C E.D r, ∀ χ, IsAlg χ → S.Lifts (ξ * δ) χ → Q (⟨n, 1, χ⟩, ξ * δ) := by
  obtain ⟨F⟩ := nonempty_frame C hS.inj
  obtain ⟨ℓ, e⟩ : ∃ ℓ : G →ₜ* Multiplicative ℚ_[p], ∀ u : Kˣ, ‖(u : K)‖ = 1 → (ℓ (S.π u)).toAdd = Vec.logNorm (u : K) := by
    refine ⟨⟨.mk' (fun g => .ofAdd (Algebra.trace ℚ_[p] K (F.la g))) (by simp [F.al]),
      continuous_ofAdd.comp ((Algebra.trace ℚ_[p] K).continuous_of_finiteDimensional.comp F.cl)⟩, fun u h => (algebraMap _ (PadicAlgCl p)).injective ?_⟩
    rw [Vec.logNorm, LocalCharacterWeights.padicLog_algebraNorm_eq_sum h, ← (F.unit u h).1]
    exact trace_eq_sum_embeddings (PadicAlgCl p)
  have ker (d) (m : d ∈ E.D) : ℓ d = 1 ↔ E.ℓ d = 1 := by
    obtain ⟨u, h, rfl⟩ := hS.onto d m
    rw [S.ker u h, ← e u h]; rfl
  let E' : Edge p G := .of ℓ E.D E.zpFinite ⟨_, E.γ_mem, mt (ker _ E.γ_mem).1 E.ℓ_γ⟩
  let S' : Vec.Site K E' := ⟨S.π, S.mem, fun u h => (ker _ (S.mem u h)).trans (S.ker u h)⟩
  have le : S'.far 𝔈 C ≤ S.far 𝔈 C := inf_le_inf_right _ (prod_mono_right _ (Edge.IsHom.near_le (E := E) (E' := E') C ⟨fun _ h => h, ker⟩))
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 1
  filter_upwards [S'.far_of 1 (fun u h => (e u h).trans (by simp)) (h.filter_mono le) r hr] with n H ev
  refine ⟨E'.θ (z.map (algebraMap _ C)) n, E'.isOfFinOrder_θ _ _, fun u h => ?_, fun δ m χ a l => ?_⟩
  · rw [E'.θ_apply, Roots.map_e, hz, ← e u h, Units.val_one, PadicInt.coe_one, one_mul]; rfl
  · simpa only [mul_one] using H ev δ m (z.map (algebraMap _ C)) 1 (fun x => by rw [Roots.map_e, hz]) χ a l

end ArtinAllFields.EF.An.Runge
