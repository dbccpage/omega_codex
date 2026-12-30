import Gln.GaussianModel.AllRanks.ShtukaField.Genericity
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.LargePrimeLattice

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Grand.𝔸 Matrix RankTwoForms.Planes Finset
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open scoped NumberField

variable {τ : Scale} {L Ω : Lin} [World L] (W : AllFields τ L) {n m : ℕ} {I : Type} {δ ε H : ℝ}

def Congruent (V : L.Div) (δ H : ℝ) (T T' : I → L.Sub Unit) : Prop :=
  ∃ K K', Akin δ K T ∧ Alike K' T' ∧ ∀ i, Bdl (K i) ∧ ht (K i) ≤ H ∧ distAt V (K' i) (K i) ≤ 3 * δ

theorem value_le_of_congruent {B Λ : Type} (t : RankTest (Const L) B Λ) {T T' : B → Λ → L.Sub Unit} {V : L.Div} {H : t.Frames → ℝ} (v : PosDiv V)
    (h : ∀ a, Congruent V δ (H a) (T (t.kind a) <| t.label ·) (T' (t.kind a) <| t.label ·)) : t.value (constants L).incl T' ≤ t.value (constants L).incl T +
      (weightOf ((constants L).incl t.coeff) + 3 * Fintype.card t.Slots) * δ + (∑ s, H (t.frame s) + ht ((constants L).incl t.coeff)) / ddeg V := by
  choose K K' akin alike cong using h
  have x (a) (s : {s // t.frame s = a}) : t.frame s = a := s.2
  have a := solCount_le_of_below (ε := 0) t.frame ((constants L).incl t.coeff) (K := t.kernels T') (K' := fun s => K' (t.frame s) s)
    fun a => by simp only [Layout.kernels, x a]; exact (alike a).ge.comp (Subtype.val (p := (t.frame · = a)))
  have b := solCount_le_of_below (ε := δ) t.frame ((constants L).incl t.coeff) (K' := t.kernels T) (K := fun s => K (t.frame s) s)
    fun a => by simp only [Layout.kernels, x a]; exact (akin a).le.comp (Subtype.val (p := (t.frame · = a)))
  have c := solCount_le_of_distAt t.frame (K := fun s => K (t.frame s) s) (fun s => K' (t.frame s) s) v ((constants L).incl_mem t.coeff).1 fun s => (cong ..).1
  have := v.pos
  grw [sum_le_sum fun s _ => (cong (t.frame s) s).2.1, sum_le_sum fun s _ => (cong (t.frame s) s).2.2] at c
  simp only [sum_const, card_univ, nsmul_eq_mul] at c
  simp only [RankTest.value]; linarith

theorem eventually_congruent [HasField n] [Finite I] (l : I → Cond n) (w : Pos) (d : 0 < δ) : ∀ᶠ g in recedingFilter n, ∀ α : Fin n → Fld n, ∃ H, ∀ D > (0 : ℝ), ∀ K, IsCompact K →
    ∀ᶠ z : _ × FPrime (Fld n) in comap Units.val (𝓝 g.1) ×ˢ cofinite, realGL z.1 = realGL g → ∀ v, finite (address z.1 v) ∈ K →
      density z.1 < 2 * ‖z.2.hom (∑ i, v i * α i)‖ * density g → Congruent (D • (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)).div z.2) δ H
        (FarPoint.model W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ w <| l ·) (FarPoint.model W ⟨z.1, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ w <| l ·) := by
  obtain ⟨N, z, h⟩ := (divisible_ne_zero.and (eventually_clusters W l w.2 d)).exists
  filter_upwards [h.recedingFilter_rat] with g h α
  obtain ⟨ρ, int⟩ := exists_mul_mem_integralGL (finiteGL g)
  obtain ⟨N₁, z₁, whole⟩ := (divisible_ne_zero.and (eventually_all.2 fun i => eventually_isIntegral ((α ᵥ* ρ.1.map (↑)) i))).exists
  obtain ⟨β, b⟩ : ∃ β : Fin n → 𝓞 (Fld n), ∀ i, (β i : Fld n) = N₁ * (α ᵥ* ρ.1.map (↑)) i := ⟨fun i => ⟨_, whole i⟩, fun _ => rfl⟩
  have scale (x : FarPoint n) {a : ℕ} (ne : a ≠ 0) : Alike (FarPoint.model W ⟨x.g, (a : Qbar) • x.α⟩ w <| l ·) (x.model W w <| l ·) :=
    (x.alike_smul _ (Nat.cast_ne_zero.2 ne) (by simp) (by simp) (by simp)).symm
  have same (g : GL (Fin n) 𝔸) : Alike (FarPoint.model W ⟨g * ratGL ρ, intDir β⟩ w <| l ·) (FarPoint.model W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ w <| l ·) := by
    rw [← FarPoint.model_mul_rat W ⟨g, _⟩ ρ, show intDir β = (N₁ : Qbar) • (embeddingInAlgebraicClosure₂ n <| α ·) ᵥ* ρ.1.map (↑) by ext i; rw [intDir, b]; simp [vecMul, dotProduct]]
    exact scale ⟨_, _⟩ z₁
  obtain ⟨H, h⟩ := h ρ β
  have s (g : GL (Fin n) 𝔸) : 0 < w * density g := mul_pos w.2 (density_pos g)
  refine ⟨w * density (g * ratGL ρ) * H, fun D deep K k => ?_⟩
  obtain ⟨N₀, z₀, den⟩ := (divisible_ne_zero.and (eventually_subset_lattice k)).exists
  have near : ∀ᶠ X in 𝓝 g.1, ∀ i j, ((X * (ratGL ρ).1 - g.1 * (ratGL ρ).1 : Matrix _ _ 𝔸) i j).2 ∈ 𝔸.multiples N := eventually_all.2 fun i => eventually_all.2 fun j =>
    (continuous_snd.comp (.matrix_elem (by fun_prop) i j)).continuousAt.eventually_mem ((isOpen_multiples (Nat.cast_ne_zero.2 z)).mem_nhds (by simp))
  have prime {N : ℕ} (z : N ≠ 0) : ∀ᶠ 𝔭 : FPrime (Fld n) in cofinite, ¬(𝔭.p : ℕ) ∣ N :=
    (FPrime.tendsto_p.eventually_gt_atTop N).mono fun _ => Nat.not_dvd_of_pos_of_lt z.bot_lt
  filter_upwards [(tendsto_comap.eventually near).prod_mk ((prime z).and <| (prime z₀).and <| (prime z₁).and <|
    (FPrime.tendsto_log.const_mul_atTop (mul_pos d (s (g * ratGL ρ)))).eventually_ge_atTop (D * fdeg n))]
  rintro ⟨g', 𝔭⟩ ⟨near, co, co₀, co₁, depth⟩ re v mem lt
  obtain ⟨γ, M, e, r⟩ := exists_refines_of_near (g := g * ratGL ρ) (g' := g' * ratGL ρ) (N := N) (by rwa [map_mul]) (by simpa using re) near
  obtain ⟨v, rfl⟩ := ((mulVec_surjective_iff_isUnit.2 ρ.isUnit).comp (mulVec_surjective_iff_isUnit.2 γ.isUnit)) v
  replace mem := den _ mem
  rw [Function.comp_apply, ← address_mul_rat, ← address_mul_rat, finite_address_eq, integralGL_mem_iff r.2] at mem
  obtain ⟨q, β', c, e⟩ := exists_fieldCyclic e β co₀ mem <| by
    have : density g' = M.det.natAbs * density g := by simpa [density] using r.density_eq
    rw [Function.comp_apply, sum_mulVec_mul, this, mul_lt_mul_iff_left₀ (density_pos g)] at lt
    simp only [b, mul_left_comm _ (N₁ : Fld n), ← Finset.mul_sum]
    rwa [map_mul, norm_mul, map_natCast, Padic.norm_natCast_eq_one_iff.2 (𝔭.p.2.coprime_iff_not_dvd.2 co₁), one_mul]
  obtain ⟨K, K', akin, alike, height, cong⟩ := h r c co ((levels W).frame (w * density (g * ratGL ρ))) ((levels W).frame (w * density (g' * ratGL ρ * ratGL γ)))
    (((levels W).scale_width (s _)).symm ▸ s _) (by rw [Levels.scale_width _ (s _), Levels.scale_width _ (s _), r.density_eq, c.det_eq]; ring)
  simp only [Levels.scale_width _ (s _)] at height cong
  refine ⟨K, K', akin.trans_alike (same g), alike.trans (.trans ?_ (same g')), fun i => ⟨(height i).1, (height i).2, (cong (Reduction.posDiv_prime _ 𝔭 deep) d.le
    ((smul_smul ..).trans_le (smul_le_smul_of_nonneg_right depth (𝔭.div_nonneg W _))) i).trans_eq (by ring)⟩⟩
  rw [← FarPoint.model_mul_rat W ⟨g' * ratGL ρ, _⟩ γ, e]
  exact scale ⟨_, _⟩ c.pos.ne'

def joint (T : FarModel Ω n) (T' : FarModel Ω m) (b : Pos ⊕ Pos) (l : Cond n × Cond m) : Ω.Sub Unit := b.elim (T · l.1) (T' · l.2)

variable (L n m) in
abbrev JointTest := RankTest (Const L) (Pos ⊕ Pos) (Cond n × Cond m)

def jointCount (t : JointTest L n m) (x : FarPoint n) (y : FarPoint m) : ℝ := t.value (constants L).incl (joint (x.model W) (y.model W))

theorem lineOpen_jointCount (t : JointTest L n m) (g : GL (Fin n) 𝔸) (y : FarPoint m) (r : ℝ) : LineOpen fun α => jointCount W t ⟨g, α⟩ y < r := fun α lt β => by
  have pencil (k : Pos ⊕ Pos) (l : Cond n × Cond m) : ∃ (A : Type) (r : Pos) (w : ℝ) (S : Finset A) (a b : A → Qbar) (ψ : A → ℝ), ∀ c : Qbar,
      joint (FarPoint.model W ⟨g, α + c • β⟩) (y.model W) k l = ((levels W).frame r).model w S (fun t => a t + c * b t) ψ := by
    obtain w | w := k
    · refine ⟨_, ⟨_, mul_pos w.2 (density_pos g)⟩, l.1.2 / w, vectors g l.1.1, FarPoint.site ⟨g, α⟩, FarPoint.site ⟨g, β⟩, fun t => l.1.1 (address g t) / (w * density g),
        fun c => Acts.model_congr (w := l.1.2 / w) _ (fun _ _ => ?_) fun _ _ => rfl⟩
      simp [FarPoint.site, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    · exact ⟨_, ⟨_, mul_pos w.2 (density_pos y.g)⟩, l.2.2 / w, vectors y.g l.2.1, y.site, 0, fun t => l.2.1 (address y.g t) / (w * density y.g),
        fun c => by simp only [Pi.zero_apply, mul_zero, add_zero]; rfl⟩
  choose A ρ w S a b ψ e using fun s => pencil (t.kind (t.frame s)) (t.label s)
  filter_upwards [Pencil.eventually_countAt_lt (fun s => (levels W).frame (ρ s)) (fun s => ((levels W).scale_width (ρ s).2).symm ▸ (ρ s).2) t.frame
    ((constants L).incl t.coeff) w S a b ψ (sub_pos.2 lt)] with c h
  have := h 0
  simp only [Pencil.countAt, ← e, zero_smul, add_zero α] at this
  exact this.trans_eq (add_sub_cancel ..)

theorem exists_test {ι : Type} [Finite ι] (e : FarFormula L n ι) (e' : FarFormula L m ι) : ∃ (t : JointTest L n m) (c : ℝ),
    ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding (Const L) Ω) (T T') (X Y : Ω.Sub ι),
      |rk (X ⊓ Y) - (t.value j (joint T T') - (e.kernel.value j T + e'.kernel.value j T') + c)| ≤ e.gap j T X + e'.gap j T' Y := by
  let a : Formula _ (Pos ⊕ Pos) (Cond n × Cond m) ι := e.relabel .inl fun _ => (·, 0)
  let b : Formula _ (Pos ⊕ Pos) (Cond n × Cond m) ι := e'.relabel .inr fun _ => (0, ·)
  refine ⟨(a.inf b).domain, rk ((a.inf b).rel.comap .inr), fun j T T' X Y => ?_⟩
  have h := ((a.inf b).abs_rank_sub_le j (joint T T') (X ⊓ Y)).trans (a.gap_inf_le b ..)
  have sum (a b : Formula (Const L) (Pos ⊕ Pos) (Cond n × Cond m) ι) : (a.inf b).kernel = a.kernel.sum b.kernel :=
    congrArg (RankTest.mk (a.toLayout.sum b.toLayout)) (SetLike.ext fun v => by
      have e : (a.inf b).rel.Rel v 0 ↔ a.rel.Rel (v ∘ .inl) 0 ∧ b.rel.Rel (v ∘ .inr) 0 := by simp [Function.comp_def, Pi.zero_def]
      simpa [Lin.Sub.Rel, Function.comp_def] using e)
  rwa [Formula.rank, sum, RankTest.value_sum] at h

end FormsAsCovers.Powers.Points
