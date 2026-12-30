import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.PadicLogarithm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.SenCocharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.IntegerRing
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.FundamentalLemma
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
section
open Filter Topology WeilDeligneTheory.S
open PadicHodge hiding io
open scoped Classical
noncomputable section
namespace ClassFieldsTheory.LA
variable {p : ℕ} [Fact p.Prime] {φ φ' : Γ p → Qp p} {α β : Γ p → ℂ_[p]} {H : Subgroup (Γ p)}
lemma norm_padicComplexEmbedding (a : Qp p) : ‖io a‖ = ‖a‖ := PadicComplex.norm_extends p a
lemma norm_padicComplexEmbedding_sub_one (a : Qp p) : ‖io a - 1‖ = ‖a - 1‖ := by rw [← map_one io, ← map_sub, norm_padicComplexEmbedding]
lemma ev_open (h : IsOpen (H : Set (Γ p))) : ∀ᶠ g in 𝓝 1, g ∈ H := h.mem_nhds H.one_mem
lemma ev_fix (a : Qp p) : ∀ᶠ g : Γ p in 𝓝 1, g a = a := ev_open (open_stab a)
lemma ex_open {P : Γ p → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, P g := by
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  exact ⟨_, E.fixingSubgroup_isOpen, h⟩
lemma alg_of {c : ℂ_[p]} (h : ∀ᶠ g in 𝓝 1, σC g c = c) : ∃ a, io a = c := by
  obtain ⟨U, h1, h2⟩ := ex_open h
  obtain ⟨a, -, e⟩ := (tate U h1 c).1 h2
  exact ⟨a, e.symm⟩
def Per (φ : Γ p → Qp p) : Prop := ∃ t : ℂ_[p], t ≠ 0 ∧ ∀ᶠ g in 𝓝 1, σC g t = io (φ g) * t
def Cob (α : Γ p → ℂ_[p]) : Prop := ∃ c : ℂ_[p], ∀ᶠ g in 𝓝 1, α g = σC g c - c
lemma Per.congr (h : Per φ) (e : ∀ᶠ g in 𝓝 1, φ g = φ' g) : Per φ' :=
  h.imp fun _ h => ⟨h.1, (h.2.and e).mono fun _ a => a.2 ▸ a.1⟩
lemma Per.mul (h : Per φ) (h' : Per φ') : Per fun g => φ g * φ' g := by
  obtain ⟨t, a, b⟩ := h
  obtain ⟨s, c, d⟩ := h'
  exact ⟨t * s, mul_ne_zero a c, (b.and d).mono fun g e => by rw [map_mul, e.1, e.2, map_mul]; ring⟩
lemma Per.inv (h : Per φ) : Per fun g => (φ g)⁻¹ := by
  obtain ⟨t, a, b⟩ := h
  exact ⟨t⁻¹, inv_ne_zero a, b.mono fun g e => by rw [map_inv₀, e, map_inv₀, mul_inv]⟩
lemma per_one : Per fun _ : Γ p => 1 := ⟨1, one_ne_zero, .of_forall fun g => by simp⟩
lemma per_prod {I : Type} (s : Finset I) (f : I → Γ p → Qp p) (h : ∀ i ∈ s, Per (f i)) :
    Per fun g => ∏ i ∈ s, f i g := by
  induction s using Finset.induction_on with
  | empty => simpa using per_one
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Cob.congr (h : Cob α) (e : ∀ᶠ g in 𝓝 1, α g = β g) : Cob β :=
  h.imp fun _ h => (h.and e).mono fun _ a => a.2 ▸ a.1
lemma Cob.add (h : Cob α) (h' : Cob β) : Cob fun g => α g + β g := by
  obtain ⟨t, b⟩ := h
  obtain ⟨s, d⟩ := h'
  exact ⟨t + s, (b.and d).mono fun g e => by beta_reduce; rw [map_add, e.1, e.2]; ring⟩
lemma Cob.smul (h : Cob α) (a : Qp p) : Cob fun g => io a * α g := by
  obtain ⟨t, b⟩ := h
  exact ⟨io a * t, (b.and (ev_fix a)).mono fun g e => by beta_reduce; rw [map_mul, e.1, galois_action_embedding_comm, e.2]; ring⟩
lemma cob_sum {I : Type} (s : Finset I) (f : I → Γ p → ℂ_[p]) (h : ∀ i ∈ s, Cob (f i)) :
    Cob fun g => ∑ i ∈ s, f i g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma approx (c : ℂ_[p]) {r : ℝ} (h : 0 < r) : ∃ a, ‖c - io a‖ < r := by
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := Qp p)) c r h
  exact ⟨a, by rwa [dist_eq_norm] at ha⟩
lemma Per.cob (h : Per φ) : Cob fun g => lg (io (φ g)) := by
  obtain ⟨t, t0, h⟩ := h
  obtain ⟨a, ha⟩ := approx t (mul_pos (norm_pos_iff.2 t0) (p_pos (p := p)))
  have h1 : ‖io a‖ = ‖t‖ := norm_of_sub ((norm_sub_rev _ _).trans_lt (ha.trans_le
    (mul_le_of_le_one_right (norm_nonneg _) norm_p_lt.le)))
  have a0 : io a ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ norm_ne_zero_iff.2 t0)
  have nr : Nr (t / io a) := by
    rw [Nr, div_sub_one a0, norm_div, h1, div_lt_iff₀' (norm_pos_iff.2 t0)]; exact ha
  refine ⟨lg (t / io a), (h.and (ev_fix a)).mono fun g e => ?_⟩
  have : σC g (t / io a) * (t / io a)⁻¹ = io (φ g) := by
    rw [map_div₀, e.1, galois_action_embedding_comm, e.2, mul_div_assoc, mul_inv_cancel_right₀ nr.ne]
  beta_reduce
  rw [← this, padicLog_mul₃ (nr.σ g) nr.inv, padicLog_inv nr, sigmaC_lg_eq_lg_sigmaC nr, sub_eq_add_neg]
abbrev ep (g : Γ p) : Qp p := epsL g
lemma tend_nr (h : Tendsto φ (𝓝 1) (𝓝 1)) {r : ℝ} (hr : 0 < r) : ∀ᶠ g in 𝓝 1, ‖φ g - 1‖ < r := by
  simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 h r hr
lemma continuous_padicCyclotomicChar₂ : Continuous (ep : Γ p → Qp p) := by simpa using W.cont_eps (p := p) 1
lemma eventually_near_one_padicCyclotomicChar : ∀ᶠ g : Γ p in 𝓝 1, Nr (io (ep g)) :=
  (tend_nr (continuous_padicCyclotomicChar₂.tendsto' 1 1 (by simp [cyclotomicCharacter_map_one])) p_pos).mono fun _ h => (norm_padicComplexEmbedding_sub_one _).trans_lt h
lemma not_cob {a : Qp p} (h : Cob fun g => io a * lg (io (ep g))) : a = 0 := by
  by_contra a0
  obtain ⟨c, h⟩ := h.smul a⁻¹
  obtain ⟨b, hb⟩ := approx c (p_pos (p := p))
  obtain ⟨t, nr, ht⟩ := exists_padicLog_eq₂ hb
  obtain ⟨U, h1, h2⟩ := ex_open ((h.and (ev_fix b)).and eventually_near_one_padicCyclotomicChar)
  refine nr.ne ((tate U h1 t).2 1 one_ne_zero fun g hg => ?_)
  obtain ⟨⟨e1, e2⟩, e3⟩ := h2 g hg
  beta_reduce at e1
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ a0, map_one, one_mul] at e1
  rw [zpow_one]
  refine eq_of_padicLog_eq₂ (nr.σ g) (e3.mul nr) (Eq.trans ?_ (padicLog_mul₃ e3 nr).symm)
  rw [← sigmaC_lg_eq_lg_sigmaC nr, e1, ht, map_sub, galois_action_embedding_comm, e2]; ring
lemma per_ht (ho : IsOpen (H : Set (Γ p))) {ρ : LRep p 1} {δ M} (h : HasHT H ρ δ M) (hM : M.card = 1) :
    ∃ i ∈ M, Per fun g => δ⁻¹ ((ρ g).val 0 0) * ep g ^ i := by
  obtain ⟨a, x, h1, h2, h3⟩ := ht_core tate ho h hM
  obtain ⟨U, o, -, e⟩ := nu_eig ho a x h2
  refine ⟨a 0, h1 ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val _), (nu δ⁻¹ (x 0 0))⁻¹, inv_ne_zero fun z =>
    h3.ne_zero 0 (funext fun l => by rw [Subsingleton.elim l 0]; exact z), (ev_open o).mono fun g hg => ?_⟩
  have := congrFun (e g hg 0) 0
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Matrix.map_apply,
    smul_eq_mul, Fin.default_eq_zero, Units.val_zpow_eq_zpow_val] at this
  have n1 : io (ep g ^ a 0) ≠ 0 := (map_ne_zero _).2 (zpow_ne_zero _ (Units.ne_zero _))
  have n2 : io (δ⁻¹ ((ρ g).val 0 0)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 (by
    simpa using (ρ g).det_ne_zero))
  conv_rhs => rw [← this]
  rw [map_inv₀, map_mul]
  field_simp
structure Ch (H : Subgroup (Γ p)) (φ : Γ p → Qp p) : Prop where
  one : φ 1 = 1
  mul : ∀ a ∈ H, ∀ b ∈ H, φ (a * b) = φ a * φ b
  cont : ContinuousOn φ H
lemma Ch.ne (h : Ch H φ) {g} (hg : g ∈ H) : φ g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := φ g⁻¹) (by rw [← h.mul _ hg _ (inv_mem hg), mul_inv_cancel, h.one])
lemma Ch.mul' (h : Ch H φ) (h' : Ch H φ') : Ch H fun g => φ g * φ' g :=
  ⟨by simp [h.one, h'.one], fun a ha b hb => by rw [h.mul a ha b hb, h'.mul a ha b hb]; ring, h.cont.mul h'.cont⟩
lemma Ch.inv (h : Ch H φ) : Ch H fun g => (φ g)⁻¹ :=
  ⟨by simp [h.one], fun a ha b hb => by rw [h.mul a ha b hb, mul_inv], h.cont.inv₀ fun _ => h.ne⟩
lemma Ch.mono (h : Ch H φ) {U} (l : U ≤ H) : Ch U φ := ⟨h.one, fun a ha b hb => h.mul a (l ha) b (l hb), h.cont.mono l⟩
lemma Ch.gal (h : Ch H φ) (δ : Γ p) : Ch H fun g => δ (φ g) :=
  ⟨by simp [h.one], fun a ha b hb => by rw [h.mul a ha b hb, map_mul],
    (isometry_gal δ).continuous.comp_continuousOn h.cont⟩
lemma isContinuousCharacterOn_prod {I : Type} (s : Finset I) (f : I → Γ p → Qp p) (h : ∀ i ∈ s, Ch H (f i)) :
    Ch H fun g => ∏ i ∈ s, f i g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, continuousOn_const⟩
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using (h a (Finset.mem_insert_self _ _)).mul'
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Ch_holds_ep : Ch H ep := ⟨by simp [cyclotomicCharacter_map_one], fun a _ b _ => congrArg Units.val (cyclotomicCharacter_map_mul a b), continuous_padicCyclotomicChar₂.continuousOn⟩
lemma Ch.tend (h : Ch H φ) (ho : IsOpen (H : Set (Γ p))) : Tendsto φ (𝓝 1) (𝓝 1) :=
  h.one ▸ h.cont.continuousAt (ev_open ho)
lemma Ch.rep (h : Ch H φ) (ho : IsOpen (H : Set (Γ p))) :
    ∃ ρ : LRep p 1, IsRepL H ρ ∧ ∀ g ∈ H, (ρ g).val = Matrix.scalar _ (φ g) := by
  let ρ : LRep p 1 := fun g => if h : φ g = 0 then 1 else Units.map (Matrix.scalar _).toMonoidHom (Units.mk0 _ h)
  have e : ∀ g ∈ H, (ρ g).val = Matrix.scalar _ (φ g) := fun g hg => by simp [ρ, h.ne hg]
  refine ⟨ρ, ⟨ho, fun a ha b hb => Units.ext ?_, ContinuousOn.congr ?_ e⟩, e⟩
  · rw [Units.val_mul, e _ (mul_mem ha hb), e _ ha, e _ hb, h.mul a ha b hb, map_mul]
  · exact ((continuous_pi fun _ : Fin 1 => continuous_id (X := Qp p)).matrix_diagonal
      ).comp_continuousOn h.cont
lemma Ch.unr (h : Ch H φ) (ho : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, Deg g 0 0 → φ g = 1) : Per φ := by
  obtain ⟨ρ, h1, h2⟩ := h.rep ho
  obtain ⟨i, hi, a⟩ := per_ht ho (((local_admissibility_laws p).unr 1 H ρ h1 fun g a b => Units.ext (by
    rw [h2 g a, e g a b]; simp)).2 1) (by simp)
  obtain rfl := Multiset.eq_of_mem_replicate hi
  exact a.congr ((ev_open ho).mono fun g hg => by simp [h2 g hg])
lemma Per.ine (h : Per φ) (ho : IsOpen (H : Set (Γ p))) (c : Ch H φ) (c' : Ch H φ')
    (e : ∀ g ∈ H, Deg g 0 0 → φ g = φ' g) : Per φ' :=
  (((c'.mul' c.inv).unr ho fun g a b => by rw [← e g a b, mul_inv_cancel₀ (c.ne a)]).mul h).congr
    ((ev_open ho).mono fun g a => inv_mul_cancel_right₀ (c.ne a) _)
lemma Ch.fix (h : Ch H φ) (ho : IsOpen (H : Set (Γ p))) : ∀ᶠ g : Γ p in 𝓝 1, ∀ u ∈ H, g (φ u) = φ u := by
  obtain ⟨ρ, h1, h2⟩ := h.rep ho
  obtain ⟨U, o, e⟩ := fix_fld (trans p) h1
  exact (ev_open o).mono fun g hg u hu => by simpa [h2 u hu] using congrFun (congrFun (e g hg u hu) 0) 0
end ClassFieldsTheory.LA
end
end
section
open Filter Topology WeilDeligneTheory.S
open PadicHodge hiding io
open scoped Classical
noncomputable section
namespace ClassFieldsTheory.LA
variable {p : ℕ} [Fact p.Prime] {M : IntermediateField ℚ_[p] (Qp p)}
lemma mem_M {c : ℂ_[p]} [FiniteDimensional ℚ_[p] M] (h : ∀ g ∈ M.fixingSubgroup, σC g c = c) :
    ∃ a : M, io a.1 = c := by
  obtain ⟨a, h, e⟩ := (tate _ M.fixingSubgroup_isOpen c).1 h
  refine ⟨⟨a, ?_⟩, e.symm⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup M]; exact fun g => h g g.2
lemma ext_hom (τ : M →ₐ[ℚ_[p]] Qp p) : ∃ δ : Γ p, ∀ a : M, δ a = τ a :=
  ⟨AlgEquiv.ofBijective (τ.liftNormal (Qp p)) (AlgHom.normal_bijective _ _ _ _), τ.liftNormal_commutes (Qp p)⟩
lemma lin_comb [FiniteDimensional ℚ_[p] M] (L : M →+ Qp p) (h : Continuous L) :
    ∃ a : (M →ₐ[ℚ_[p]] Qp p) → Qp p, ∀ y, L y = ∑ τ, a τ * τ y := by
  let L' : M →ₗ[ℚ_[p]] Qp p :=
    { L with
      map_smul' := fun c y => (Padic.denseRange_ratCast p).induction_on c
        (isClosed_eq (h.comp (continuous_id.smul continuous_const)) (continuous_id.smul continuous_const))
        fun q => map_ratCast_smul L ℚ_[p] ℚ_[p] q y }
  have := (linearIndependent_toLinearMap ℚ_[p] M (Qp p)).span_eq_top_of_card_eq_finrank' (by
    rw [AlgHom.card, Module.finrank_linearMap_self])
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (this ▸ Submodule.mem_top (x := L'))
  exact ⟨a, fun y => (DFunLike.congr_fun ha y).symm.trans (by simp)⟩
lemma log_lin [FiniteDimensional ℚ_[p] M] (μ : Mˣ →* Qp p)
    (hs : ∀ ε > 0, ∃ r > 0, ∀ u : Mˣ, ‖(u.1 : Qp p) - 1‖ < r → ‖μ u - 1‖ < ε)
    (hf : ∀ u : Mˣ, Nr (io (u.1 : Qp p)) → ∀ᶠ g : Γ p in 𝓝 1, g (μ u) = μ u) :
    ∃ (a : (M →ₐ[ℚ_[p]] Qp p) → Qp p) (r : ℝ), 0 < r ∧ r ≤ ‖(p : ℂ_[p])‖ ∧ ∀ u : Mˣ, ‖(u.1 : Qp p) - 1‖ < r →
      Nr (io (μ u)) ∧ lg (io (μ u)) = ∑ τ, io (a τ) * lg (io (τ u)) := by
  obtain ⟨r, r0, hr⟩ := hs _ (p_pos (p := p))
  wlog r1 : r ≤ ‖(p : ℂ_[p])‖ generalizing r
  · exact this _ p_pos (fun u h => hr u (h.trans (not_le.1 r1))) le_rfl
  replace hr : ∀ u : Mˣ, ‖(u.1 : Qp p) - 1‖ < r → Nr (io (μ u)) := fun u h => (norm_padicComplexEmbedding_sub_one _).trans_lt (hr u h)
  let B : AddSubgroup M :=
    { carrier := {y | ‖(y : Qp p)‖ < r}
      zero_mem' := by simpa
      add_mem' := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
      neg_mem' := fun a => by simpa using a }
  have h1 : ∀ y : B, ∃ u : Mˣ, Nr (io (u.1 : Qp p)) ∧ lg (io (u.1 : Qp p)) = io (y.1 : Qp p) := fun y => by
    obtain ⟨v, a, b⟩ := exists_padicLog_eq₂ (y := io (y.1 : Qp p)) ((norm_padicComplexEmbedding _).trans_lt (y.2.trans_le r1))
    obtain ⟨u, rfl⟩ := mem_M (M := M) (c := v) fun g hg => eq_of_padicLog_eq₂ (a.σ g) a (by
      rw [← sigmaC_lg_eq_lg_sigmaC a, b, galois_action_embedding_comm]; exact congrArg io (hg y.1))
    exact ⟨Units.mk0 u (by rintro rfl; simpa using a.ne), a, b⟩
  choose ex e1 e2 using h1
  have e3 : ∀ y, ‖((ex y).1 : Qp p) - 1‖ = ‖(y.1 : Qp p)‖ := fun y => by
    rw [← norm_padicComplexEmbedding_sub_one, ← norm_padicLog₃ (e1 y), e2, norm_padicComplexEmbedding]
  have e4 : ∀ y, Nr (io (μ (ex y))) := fun y => hr _ ((e3 y).trans_lt y.2)
  have inj : ∀ {u v : Mˣ}, io (u.1 : Qp p) = io (v.1 : Qp p) → u = v := fun h =>
    Units.ext (Subtype.ext (io.injective h))
  have h2 : ∀ y, ∃ a, io a = lg (io (μ (ex y))) := fun y =>
    alg_of ((hf _ (e1 y)).mono fun g hg => by rw [sigmaC_lg_eq_lg_sigmaC (e4 y), galois_action_embedding_comm, hg])
  choose L0 e5 using h2
  let L1 : B →+ Qp p := AddMonoidHom.mk' L0 fun a b => io.injective (by
    have : ex (a + b) = ex a * ex b := inj (eq_of_padicLog_eq₂ (e1 _) (by simpa using (e1 a).mul (e1 b)) (by
      simp [padicLog_mul₃ (e1 a) (e1 b), e2]))
    rw [map_add, e5, e5, e5, this, map_mul, map_mul, padicLog_mul₃ (e4 a) (e4 b)])
  let _ : DivisibleBy (Qp p) ℤ := ⟨fun a n => a / n, by simp, fun a h => by
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 h)]⟩
  obtain ⟨L, hL⟩ := (Module.Baer.of_divisible (Qp p)).extension_property_addMonoidHom B.subtype
    Subtype.val_injective L1
  replace hL : ∀ y : B, io (L y) = lg (io (μ (ex y))) := fun y => by
    rw [← e5]; exact congrArg io (DFunLike.congr_fun hL y)
  obtain ⟨a, ha⟩ := lin_comb L (continuous_of_continuousAt_zero L (Metric.continuousAt_iff.2 fun ε h => by
    obtain ⟨s, s0, hs⟩ := hs ε h
    refine ⟨min r s, lt_min r0 s0, fun y hy => ?_⟩
    rw [dist_zero_right, lt_min_iff] at hy
    rw [map_zero, dist_zero_right, ← norm_padicComplexEmbedding, hL ⟨y, hy.1⟩, norm_padicLog₃ (e4 _), norm_padicComplexEmbedding_sub_one]
    exact hs _ ((e3 _).trans_lt hy.2)))
  refine ⟨a, r, r0, r1, fun u hu => ⟨hr u hu, ?_⟩⟩
  have nr : Nr (io (u.1 : Qp p)) := (norm_padicComplexEmbedding_sub_one _).trans_lt (hu.trans_le r1)
  obtain ⟨y, hy⟩ := mem_M (M := M) (c := lg (io (u.1 : Qp p))) fun g hg => by
    rw [sigmaC_lg_eq_lg_sigmaC nr, galois_action_embedding_comm]; exact congrArg (fun z => lg (io z)) (hg u.1)
  have yB : y ∈ B := by
    change ‖_‖ < r
    rwa [← norm_padicComplexEmbedding, hy, norm_padicLog₃ nr, norm_padicComplexEmbedding_sub_one]
  have : ex ⟨y, yB⟩ = u := inj (eq_of_padicLog_eq₂ (e1 _) nr ((e2 _).trans hy))
  have h3 := hL ⟨y, yB⟩
  rw [this] at h3
  rw [← h3, ha, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  obtain ⟨δ, hδ⟩ := ext_hom τ
  rw [map_mul, ← hδ, ← hδ, ← galois_action_embedding_comm, ← galois_action_embedding_comm, hy, sigmaC_lg_eq_lg_sigmaC nr]
theorem main [FiniteDimensional ℚ_[p] M] (μ : Mˣ →* Qp p)
    (hs : ∀ ε > 0, ∃ r > 0, ∀ u : Mˣ, ‖(u.1 : Qp p) - 1‖ < r → ‖μ u - 1‖ < ε)
    (hf : ∀ u : Mˣ, Nr (io (u.1 : Qp p)) → ∀ᶠ g : Γ p in 𝓝 1, g (μ u) = μ u)
    (ψ : Γ p → Mˣ) (h0 : Tendsto (fun g => ((ψ g).1 : Qp p)) (𝓝 1) (𝓝 1))
    (h1 : ∀ δ : Γ p, ∃ i : ℤ, Per fun g => δ (μ (ψ g)) * ep g ^ i)
    (h2 : ∀ τ : M →ₐ[ℚ_[p]] Qp p, τ ≠ M.val → Per fun g => τ (ψ g))
    (h3 : Per fun g => (ep g * ((ψ g).1 : Qp p)⁻¹) ^ 2) :
    ∃ (n : (M →ₐ[ℚ_[p]] Qp p) → ℤ) (r : ℝ), 0 < r ∧ r ≤ 1 ∧ ∀ u : Mˣ, ‖(u.1 : Qp p) - 1‖ < r → μ u = ∏ τ, τ u ^ n τ := by
  obtain ⟨a, r, r0, r1, ha⟩ := log_lin μ hs hf
  have nr : ∀ u : Mˣ, ‖(u.1 : Qp p) - 1‖ < r → ∀ τ : M →ₐ[ℚ_[p]] Qp p, Nr (io (τ u)) := fun u hu τ => by
    obtain ⟨δ, hδ⟩ := ext_hom τ
    rw [← hδ, ← galois_action_embedding_comm]; exact Nr.σ ((norm_padicComplexEmbedding_sub_one _).trans_lt (hu.trans_le r1)) δ
  have ev := (tend_nr h0 r0).and eventually_near_one_padicCyclotomicChar
  have key : ∀ τ, ∃ n : ℤ, a τ = n := fun τ₀ => by
    obtain ⟨δ, hδ⟩ := ext_hom τ₀
    obtain ⟨i, hi⟩ := h1 δ⁻¹
    have c1 := cob_sum (Finset.univ.erase τ₀) _ fun τ hτ => (h2 (δ⁻¹.toAlgHom.comp τ) fun e =>
      Finset.ne_of_mem_erase hτ (AlgHom.ext fun y => by
        rw [← hδ]; exact δ.symm_apply_eq.1 (DFunLike.congr_fun e y))).cob.smul (-δ⁻¹ (a τ))
    have := not_cob (a := δ⁻¹ (a τ₀) + (i : Qp p)) (((hi.cob.add c1).add (h3.cob.smul (δ⁻¹ (a τ₀) / 2))).congr
      (ev.mono fun g ⟨e1, e2⟩ => by
        obtain ⟨n1, e3⟩ := ha _ e1
        have n2 := nr _ e1 M.val
        have e4 : δ⁻¹ (τ₀ (ψ g)) = (ψ g).1 := by rw [← hδ]; exact δ.symm_apply_apply _
        change Nr (io ((ψ g).1 : Qp p)) at n2
        have e5 := (padicLog_zpow₃ (e2.mul n2.inv) 2).2
        rw [zpow_ofNat, padicLog_mul₃ e2 n2.inv, padicLog_inv n2] at e5
        beta_reduce
        rw [map_mul, map_zpow₀, ← galois_action_embedding_comm, padicLog_mul₃ (n1.σ _) (padicLog_zpow₃ e2 i).1, (padicLog_zpow₃ e2 i).2, ← sigmaC_lg_eq_lg_sigmaC n1, e3, map_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀), map_pow, map_mul io, map_inv₀, e5]
        simp only [map_mul, sigmaC_lg_eq_lg_sigmaC (nr _ e1 _), galois_action_embedding_comm, e4, map_neg, neg_mul, Finset.sum_neg_distrib, map_add,
          map_div₀, map_intCast, map_ofNat, AlgHom.comp_apply, AlgHom.coe_coe]
        push_cast; ring))
    exact ⟨-i, by simpa using δ.symm_apply_eq.1 (eq_neg_of_add_eq_zero_left this)⟩
  choose n hn using key
  refine ⟨n, r, r0, r1.trans norm_p_lt.le, fun u hu => io.injective ?_⟩
  have := padicLog_prod₄ Finset.univ (fun τ => io (τ u) ^ n τ) fun τ _ => (padicLog_zpow₃ (nr u hu τ) _).1
  simp only [map_prod, map_zpow₀]
  refine eq_of_padicLog_eq₂ (ha u hu).1 this.1 ?_
  rw [this.2, (ha u hu).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [(padicLog_zpow₃ (nr u hu τ) _).2, hn, map_intCast]
end ClassFieldsTheory.LA
end
end
section
open scoped NumberField IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain WithZero
noncomputable section
namespace ClassFieldsTheory.LT
variable {l : ℕ} [Fact l.Prime] {x y : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}
lemma cont_gal (γ : PadicHodge.Γ l) : Continuous γ := (PadicHodge.isometry_gal γ).continuous
lemma rng (h : Continuous e) (r : ℚ_[l]) : ∃ a, e a = algebraMap _ _ r := by
  have h1 : ∀ r : ℤ_[l], algebraMap ℚ_[l] (Ql l) r ∈ e '' {a | Valued.v a ≤ 1} := fun r =>
    PadicInt.denseRange_natCast.induction_on r
      (((compact_O x.v).image h).isClosed.preimage ((continuous_algebraMap _ _).comp continuous_subtype_val))
      fun n => ⟨n, by simpa using valued_integerInclusion_le_one (x := x) n, by simp⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[l]) r
  obtain ⟨a', -, ha⟩ := h1 a
  obtain ⟨b', -, hb⟩ := h1 b
  exact ⟨a' / b', by rw [map_div₀, map_div₀, ha, hb]; rfl⟩
lemma mem_of_fix (h : Continuous e) (L : Subfield (Ql l)) (hL : ∀ a, e a ∈ L) {s : Ql l}
    (hs : ∀ γ : PadicHodge.Γ l, (∀ z ∈ L, γ z = z) → γ s = s) : s ∈ L := by
  let M : IntermediateField ℚ_[l] (Ql l) := L.toIntermediateField fun r => by
    obtain ⟨a, ha⟩ := rng h r
    exact ha ▸ hL a
  change s ∈ M
  rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
  exact fun γ hγ => hs γ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ)
lemma exists_conj (h : Continuous e) {P : Polynomial x.K} (hP : Irreducible P) {s t : Ql l}
    (ht : P.eval₂ e t = 0) (hs : P.eval₂ e s = 0) : ∃ γ : PadicHodge.Γ l, (∀ a, γ (e a) = e a) ∧ γ t = s := by
  choose g hg using rng h
  let g' : ℚ_[l] →+* x.K :=
    { toFun := g
      map_one' := e.injective (by simp [hg])
      map_zero' := e.injective (by simp [hg])
      map_mul' := fun _ _ => e.injective (by simp [hg])
      map_add' := fun _ _ => e.injective (by simp [hg]) }
  let _ := e.toAlgebra
  let _ := g'.toAlgebra
  have : IsScalarTower ℚ_[l] x.K (Ql l) := .of_algebraMap_eq fun r => (hg r).symm
  have : Normal x.K (Ql l) := Normal.tower_top_of_normal ℚ_[l] x.K (Ql l)
  have e1 := minpoly.eq_of_irreducible hP (x := t) ht
  have e2 := minpoly.eq_of_irreducible hP (x := s) hs
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (Ql l)).1 (e2.symm.trans e1)
  exact ⟨σ.restrictScalars ℚ_[l], fun a => σ.commutes a, hσ⟩
lemma mem_decompositionSubgroup_iff_fixes (h : T.Emb x j e) {γ : PadicHodge.Γ l} : γ ∈ PadicHodge.localGaloisComap j x.k x.P ↔ ∀ a, γ (e a) = e a := by
  rw [LarsenPink.mem_localGaloisSubgroup_iff h.1, mem_Gal]
  refine ⟨fun H => dense_ext ((cont_gal γ).comp h.2.1) h.2.1 fun a => ?_, fun H a ha => j.injective ?_⟩
  · rw [h.2.2, ← PadicHodge.res_spec, H _ a.2]
  · rw [PadicHodge.res_spec]
    exact h.2.2 ⟨a, ha⟩ ▸ H _
lemma exists_emb (h : PadicHodge.Ind j y.P) : ∃ e, T.Emb y j e := by
  obtain ⟨v, τ, H⟩ := R.exists_ellAdicCharacterLocal (j.comp (algebraMap y.k Qb))
  obtain rfl : v = y.v := HeightOneSpectrum.ext (v.isMaximal.eq_of_le y.v.isPrime.ne_top fun a ha => by
    rw [← y.ov]; exact (h _).2 (H.lt ha))
  exact ⟨τ, h, H.1, fun a => DFunLike.congr_fun H.2 a⟩
lemma emb_comp (h : T.Emb x j e) {e'} (h' : T.Emb y j e') (hl : x.k ≤ y.k) {f} (hf : Ex (inc hl) f) (a : x.K) :
    e' (f a) = e a :=
  dense_ext (h'.2.1.comp hf.1) h.2.1 (fun a => by rw [Function.comp, hf.2, h'.2.2, h.2.2]; rfl) a
lemma exists_y (h : T.Emb x j e) (t : Ql l) : ∃ y, x.IsLocalExtension y ∧
    ∀ γ, γ ∈ PadicHodge.localGaloisComap j y.k y.P ↔ γ ∈ PadicHodge.localGaloisComap j x.k x.P ∧ γ t = t := by
  obtain ⟨k, h1, h2, h3⟩ := PadicHodge.exact_fld h.1 x.k (MulAction.stabilizer (PadicHodge.Γ l) t)
    (stabilizer_isOpen_of_isIntegral t)
  exact ⟨ptP k h2 x.P x.max, ⟨h1, rfl⟩, fun γ => SetLike.ext_iff.1 h3 γ⟩
lemma norm_t (h : T.Emb x j e) {t : Ql l} (hl : x.IsLocalExtension y)
    (hy : ∀ γ, γ ∈ PadicHodge.localGaloisComap j y.k y.P ↔ γ ∈ PadicHodge.localGaloisComap j x.k x.P ∧ γ t = t) {P : Polynomial x.K}
    (hP : Irreducible P) (hm : P.Monic) (ht : P.eval₂ e t = 0) : ∃ b, x.nm y b = P.coeff 0 := by
  obtain ⟨e', h'⟩ := exists_emb (hl.2 ▸ h.1 : PadicHodge.Ind j y.P)
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
  have ec := emb_comp h h' hl.1 hf
  obtain ⟨b, rfl⟩ : t ∈ e'.fieldRange := mem_of_fix h'.2.1 e'.fieldRange (fun a => ⟨a, rfl⟩) fun γ H =>
    ((hy γ).1 ((mem_decompositionSubgroup_iff_fixes h').2 fun a => H _ ⟨a, rfl⟩)).2
  let _ := f.toAlgebra
  have : Module.Free x.K y.K := Module.Free.of_divisionRing _ _
  have := hf.fin
  have top : x.K⟮b⟯ = ⊤ := eq_top_iff.2 fun c _ => by
    obtain ⟨c', h1, h2⟩ : e' c ∈ x.K⟮b⟯.toSubfield.map e' := mem_of_fix h.2.1 (x.K⟮b⟯.toSubfield.map e')
      (fun a => ⟨f a, IntermediateField.algebraMap_mem _ a, ec a⟩) fun γ H =>
      (mem_decompositionSubgroup_iff_fixes h').1 ((hy γ).2 ⟨(mem_decompositionSubgroup_iff_fixes h).2 fun a => H _ ⟨f a, IntermediateField.algebraMap_mem _ a, ec a⟩,
        H _ ⟨b, IntermediateField.mem_adjoin_simple_self _ b, rfl⟩⟩) c
    exact e'.injective h2 ▸ h1
  have hb : IsIntegral x.K b := Algebra.IsIntegral.isIntegral b
  let pb := (IntermediateField.adjoin.powerBasis hb).map
    ((IntermediateField.equivOfEq top).trans IntermediateField.topEquiv)
  have e1 : P = minpoly x.K pb.gen := minpoly.eq_of_irreducible_of_monic hP (e'.injective (by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, ← ht]
    congr 1; exact RingHom.ext ec)) hm
  refine ⟨algebraMap x.K y.K (-1) * pb.gen, ?_⟩
  rw [localNorm_eq₂ hl.1 hf, map_mul, Algebra.norm_algebraMap, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    pb.finrank, ← mul_assoc, ← mul_pow, ← e1]
  simp
lemma root_mem {P : Polynomial (Ql l)} (hP : P ≠ 0) {z : ℂ_[l]} (h : P.eval₂ (cC l) z = 0) : ∃ s, cC l s = z :=
  (IsAlgClosed.splits P).mem_range_of_isRoot hP (by rwa [Polynomial.IsRoot, Polynomial.eval_map])
lemma reps {p : O x} (h : x.Unif (inO x p)) : ∃ r : Fin x.q → O x, ∀ i j, p ∣ r i - r j → i = j := by
  have : Finite (IsLocalRing.ResidueField (O x)) :=
    Nat.finite_of_card_ne_zero (by rw [card_q]; have := two_le x; omega)
  let g := (Finite.equivFinOfCardEq (card_q x)).symm
  choose r hr using fun i => IsLocalRing.residue_surjective (g i)
  exact ⟨r, fun i j H => g.injective (by rwa [dvd_iff_res h, map_sub, hr, hr, sub_eq_zero] at H)⟩

theorem ltAb : T.LubinTateAbelian := fun l _ x j e π t n h hπ ht => by
  obtain ⟨p, hp⟩ := exO (unif_le hπ)
  rw [← hp] at hπ ht
  have L := lr hπ
  have hz := (tow ht).lt (norm_io_lt_one_of_unif h.2.1 hπ) (two_le x)
  have fx : ∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, ∀ r, PadicHodge.σC γ (io e r) = io e r := fun γ H r =>
    (PadicHodge.σC_coe γ _).trans (congrArg (cC l) ((mem_decompositionSubgroup_iff_fixes h).1 H _))
  obtain ⟨y, hl, hy⟩ := exists_y h (t n)
  have h3 : ∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, PadicHodge.res j γ ∈ y.D ↔ γ (t n) = t n := fun γ H =>
    (hy γ).trans (and_iff_right H)
  have irr := fun m => ((PP_isMonicOfDegree (two_le x) m).2.irreducible_iff_irreducible_map_fraction_map (K := x.K)).1 (L.irr m)
  have rt : ∀ m (s : Ql l), (PP p x.q m).eval₂ (io e) (cC l s) = 0 →
      ((PP p x.q m).map (algebraMap _ x.K)).eval₂ e s = 0 := fun m s H => (cC l).injective (by
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, map_zero, ← H]; rfl)
  refine ⟨y, ⟨hl, fun a ha b hb => ?_⟩, ?_, h3, fun a c ha hc => ?_⟩
  · obtain ⟨γ, rfl⟩ := LarsenPink.res_surj x.max h.1 ha.1
    obtain ⟨δ, rfl⟩ := LarsenPink.res_surj x.max h.1 hb.1
    have ha : γ ∈ PadicHodge.localGaloisComap j x.k x.P := ha
    have hb : δ ∈ PadicHodge.localGaloisComap j x.k x.P := hb
    obtain ⟨r, hr⟩ := reps hπ
    have := (tow ht).comm (norm_integerEmbedding_le_one h.2.1) L r hr hz _ _ (PadicHodge.norm_σC γ⁻¹) (fx _ (inv_mem ha))
      (PadicHodge.norm_σC δ⁻¹) (fx _ (inv_mem hb)) n
    rw [← PadicHodge.σC_mul, ← PadicHodge.σC_mul] at this
    have := (cC l).injective (((PadicHodge.σC_coe _ _).symm.trans this).trans (PadicHodge.σC_coe _ _))
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
      h3 _ (mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)), mul_assoc, AlgEquiv.mul_apply, this,
      ← AlgEquiv.mul_apply]
    simp
  · cases n with
    | zero =>
      obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
      have d := locDeg hl ((isExt_iff hl.1).2 hf)
      rw [Subgroup.relIndex_eq_one.2 fun g hg => by
        obtain ⟨γ, rfl⟩ := LarsenPink.res_surj x.max h.1 hg.1
        exact (h3 γ hg).2 (by simp [ht.1])] at d
      let _ := f.toAlgebra
      have : Module.Free x.K y.K := Module.Free.of_divisionRing _ _
      refine ⟨Units.map f.toMonoidHom π, ?_⟩
      rw [localNorm_eq₂ hl.1 hf]
      exact ((Algebra.norm_algebraMap (π : x.K)).trans (by rw [d, pow_one])).symm
    | succ m =>
      obtain ⟨b, hb⟩ := norm_t h hl hy (irr m) ((PP_isMonicOfDegree (two_le x) m).2.map _) (rt m _ ((tow ht).root (two_le x) m))
      rw [Polynomial.coeff_map, lubinTateDivisionPoly_coeff_zero (two_le x)] at hb
      replace hb := hb.trans hp
      have : b ≠ 0 := by
        rintro rfl
        obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
        let _ := f.toAlgebra
        have : Module.Free x.K y.K := Module.Free.of_divisionRing _ _
        have := hf.fin
        rw [localNorm_eq₂ hl.1 hf, Algebra.norm_zero] at hb
        exact π.ne_zero hb.symm
      exact ⟨Units.mk0 b this, hb.symm⟩
  · rw [← hp] at hc
    obtain ⟨a, rfl⟩ := exO ha.le
    replace hc := isBr_inO_iff_exists_map_eq.1 hc
    obtain ⟨c, hc, rfl⟩ := hc
    have T := (tow ht).br (norm_integerEmbedding_le_one h.2.1) (two_le x) hz hc (unit_iff.2 ha)
    have ee : ev e (c.map (inO x)) (t n) = _ := ev_eq h.2.1 c (hz n)
    rw [ee]
    cases n with
    | zero => exact ⟨1, one_mem _, T.1.trans (by simp [ht.1])⟩
    | succ m =>
      have r := T.root (two_le x) m
      obtain ⟨s, hs⟩ := root_mem ((PP_isMonicOfDegree (two_le x) m).2.map (e.comp (inO x))).ne_zero
        (by rw [Polynomial.eval₂_map]; exact r)
      obtain ⟨γ, h1, h2⟩ := exists_conj h.2.1 (irr m) (rt m _ ((tow ht).root (two_le x) m))
        (rt m s (by rw [hs]; exact r))
      exact ⟨γ, (mem_decompositionSubgroup_iff_fixes h).2 h1, by rw [h2]; exact hs.symm⟩
end ClassFieldsTheory.LT
end
end
section
open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain WithZero
noncomputable section
namespace ClassFieldsTheory.LocalFieldAnalysis
open _root_.ClassFieldsTheory.LT
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}
lemma exists_algebraic_norm_sub_lt_one (j : Qb →+* Ql l) (z : ℂ_[l]) : ∃ y, ‖z - cC l (j y)‖ < 1 := by
  obtain ⟨b, hb⟩ := (UniformSpace.Completion.denseRange_coe (α := Ql l)).exists_dist_lt z one_pos
  obtain ⟨y, hy, -⟩ := LarsenPink.dense j b one_pos
  rw [dist_eq_norm] at hb
  exact ⟨y, tri (cC l b) hb (by rwa [← map_sub, cC_norm])⟩
lemma zb {P : Ideal Zb} (hP : P.IsMaximal) (h : PadicHodge.Ind j P) {z : ℂ_[l]} (hz : ‖z‖ ≤ 1) :
    ∃ a : Zb, ‖z - cC l (j a)‖ < 1 := by
  obtain ⟨y, hy⟩ := exists_algebraic_norm_sub_lt_one j z
  have := le_of (norm_sub_rev z _ ▸ hy) hz
  rw [cC_norm] at this
  rcases this.lt_or_eq with h1 | h1
  · exact ⟨0, tri _ hy (by simpa [← cC_norm] using h1)⟩
  obtain ⟨B, C, hB, H⟩ := LarsenPink.frac hP h h1
  obtain ⟨D, c, hc, k⟩ := hP.exists_inv hB
  refine ⟨D * C, tri _ hy ?_⟩
  have k' : (D : Qb) * B + c = 1 := congrArg Subtype.val k
  rw [← map_sub, ← map_sub, cC_norm, show y - (D * C : Zb) = y * c by
    change y - D * C = _; rw [← H]; linear_combination (-y) * k', map_mul, norm_mul, h1, one_mul]
  exact (h c).1 hc
lemma st (h : T.Emb x j e) {p : O x} (hp : x.Unif (inO x p)) {δ : PadicHodge.Γ l} (hδ : IsFrob x.k x.P (PadicHodge.res j δ)) :
    IsLubinTateFrobenius (io e) p x.q (PadicHodge.σC δ) where
  lr := lr hp
  le := norm_integerEmbedding_le_one h.2.1
  ne := fun H => exp_ne_zero (hp.symm.trans (by
    rw [(map_eq_zero ((cC l).comp e)).1 H, map_zero]))
  lt := norm_io_lt_one_of_unif h.2.1 hp
  iso := PadicHodge.norm_σC δ
  fix r := (PadicHodge.σC_coe δ _).trans (congrArg (cC l) ((mem_decompositionSubgroup_iff_fixes h).1 ((LarsenPink.mem_localGaloisSubgroup_iff h.1).2 hδ.1) _))
  fr z hz := by
    obtain ⟨a, ha⟩ := zb x.max h.1 hz
    refine tri (PadicHodge.σC δ (cC l (j a))) (by rwa [← map_sub, PadicHodge.norm_σC]) (tri (cC l (j a) ^ x.q) ?_
      ((np (by rw [cC_norm]; exact LarsenPink.norm_j j a) hz _).trans_lt (by rwa [norm_sub_rev])))
    have := (h.1 _).1 (hδ.2 a)
    rw [show PadicHodge.σC δ (cC l (j a)) = cC l (δ (j a)) from PadicHodge.σC_coe δ _, ← PadicHodge.res_spec, ← map_pow, ← map_sub,
      ← map_pow, ← map_sub, cC_norm]
    exact this
  per z _ := by
    obtain ⟨y, hy⟩ := exists_algebraic_norm_sub_lt_one j z
    have := Subgroup.quotient_finite_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := ℚ_[l]) (j y))
    obtain ⟨f, hf, -, H⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer (PadicHodge.Γ l) (j y))) δ
    have k : ∀ n, (PadicHodge.σC δ)^[n] (cC l (j y)) = cC l ((δ ^ n) (j y)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; exact PadicHodge.σC_coe δ _
    exact ⟨_, f, hf, hy, (k f).trans (congrArg (cC l) H)⟩
lemma fixes (hc : CFT) (h : T.Emb x j e) {π : x.Kˣ} (hπ : x.Unif π) {t} (ht : IsTow e π t) {δ : PadicHodge.Γ l}
    {g : x.D} (hg : (g : G) = PadicHodge.res j δ) (H : localArtinMap₂ x π = toAb g) (n) : δ (t n) = t n := by
  obtain ⟨y, h1, h2, h3, -⟩ := ltAb l x j e π t n h hπ ht
  exact (h3 δ (show PadicHodge.res j δ ∈ x.D from hg ▸ g.2)).1 (hg ▸ (((phi_spec hc.lr x).2 y h1).1 π g H).2 h2)
lemma lift {p : O x} {s : ℕ → ℂ_[l]} (h : Tow (io e p) x.q s) :
    ∃ t, IsTow e (inO x p) t ∧ ∀ n, cC l (t n) = s n := by
  have : ∀ n : ℕ, ∃ a : Ql l, cC l a = s n := by
    intro n
    cases n with
    | zero => exact ⟨0, by simp [h.1]⟩
    | succ m =>
      exact root_mem ((PP_isMonicOfDegree (π := p) (two_le x) m).2.map (e.comp (inO x))).ne_zero
        (by rw [Polynomial.eval₂_map]; exact h.root (two_le x) m)
  choose t ht using this
  exact ⟨t, ⟨(cC l).injective (by rw [ht, h.1, map_zero]), fun H => h.2.1 (by rw [← ht, H, map_zero]),
    fun n => (cC l).injective (by rw [map_add, map_mul, map_pow, ht, ht]; exact h.2.2 n)⟩, ht⟩
end ClassFieldsTheory.LocalFieldAnalysis
namespace ClassFieldsTheory
open LocalFieldAnalysis _root_.ClassFieldsTheory.LT
theorem ltRec (hc : WeilDeligneTheory.CFT) : T.LubinTateReciprocity := fun l _ x j e π t h hπ ht γ w c hw hI hb n => by
  have R := rec' hc weil
  have v1 : Valued.v (weilReciprocityMap x w : x.K) = 1 := by
    rw [R.val, ((weil.ker x w w.2).1).2 hI, exp_zero]
  obtain ⟨p, rfl⟩ := exO (unif_le hπ)
  obtain ⟨u, hu⟩ := exO v1.le
  rw [← hu] at hb v1
  replace hb := isBr_inO_iff_exists_map_eq.1 hb
  obtain ⟨c, hb, rfl⟩ := hb
  let π : x.Kˣ := Units.mk0 (inO x p) fun H => exp_ne_zero (hπ.symm.trans (by rw [H, map_zero]))
  obtain ⟨g, hg⟩ := toAb_surj (localArtinMap₂ x π)
  obtain ⟨δ, hδ⟩ := LarsenPink.res_surj x.max h.1 g.2.1
  let w' : x.D := ⟨w, (weil.le x).2 w.2⟩
  have e1 : ((weilReciprocityMap x w * π : x.Kˣ) : x.K) = inO x (u * p) := by rw [map_mul, hu]; rfl
  have u1 : x.Unif (weilReciprocityMap x w * π : x.Kˣ) := by
    rw [e1, Pt.Unif, map_mul, map_mul, v1, one_mul]; exact hπ
  have H : localArtinMap₂ x (weilReciprocityMap x w * π) = toAb (w'⁻¹ * g) := by
    rw [map_mul, R.spec x w w' rfl, hg]; rfl
  have r : ((w'⁻¹ * g : x.D) : G) = PadicHodge.res j (γ⁻¹ * δ) := by rw [map_mul, map_inv, hδ, ← hw]; rfl
  have S := st h hπ (r ▸ (phi_spec hc.lr x).1 _ _ u1 H)
  obtain ⟨s, hs, k⟩ := S.main (unit_iff.2 v1) hb (tow ht)
  obtain ⟨s', hs', k'⟩ := lift hs
  have hz := (tow ht).lt S.lt (two_le x) n
  have k := k n (by
    rw [← k']; exact (PadicHodge.σC_coe _ _).trans (congrArg (cC l) (fixes hc h u1 (e1 ▸ hs') r H n)))
    ((S.iso _).trans_lt hz)
  have fx : ∀ r, PadicHodge.σC γ (io e r) = io e r := fun r =>
    (PadicHodge.σC_coe γ _).trans (congrArg (cC l) ((mem_decompositionSubgroup_iff_fixes h).1 ((LarsenPink.mem_localGaloisSubgroup_iff h.1).2 (hw ▸ hI.2)) _))
  have k := congrArg (PadicHodge.σC γ) k
  rw [E_map S.le _ _ (PadicHodge.norm_σC γ) fx] at k
  refine ((PadicHodge.σC_coe γ _).symm.trans k.symm).trans ((E_congr S.le ?_ _ hz c).trans (ev_eq h.2.1 c hz).symm)
  rw [← PadicHodge.σC_mul, mul_inv_cancel_left]
  exact (PadicHodge.σC_coe _ _).trans (congrArg (cC l) (fixes hc h (π := π) hπ ht hδ.symm hg n))
end ClassFieldsTheory
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain PowerSeries WithZero ClassFieldsTheory.LT Filter Topology
noncomputable section
namespace ClassFieldsTheory.LA
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e τ : x.K →+* Ql l} {p : O x}
lemma norm_integerEmbedding_eq (r : O x) : ‖io τ r‖ = ‖τ (inO x r)‖ := cC_norm _
lemma dvd_le (h : Continuous τ) {r : O x} {n : ℕ} (d : p ^ n ∣ r) : ‖io τ r‖ ≤ ‖io τ p‖ ^ n := by
  obtain ⟨k, rfl⟩ := d
  rw [map_mul, map_pow]; exact nmul (norm_pow _ _).le (norm_integerEmbedding_le_one h k)
lemma ex_unif (x : Pt) : ∃ p : O x, x.Unif (inO x p) := by
  obtain ⟨π, h⟩ := ex_pi x.v
  obtain ⟨p, hp⟩ := exO (unif_le (completion_ord_eq_iff.1 h))
  exact ⟨p, hp ▸ completion_ord_eq_iff.1 h⟩
lemma unit_of (h : Continuous τ) {r : O x} : IsUnit r ↔ ‖io τ r‖ = 1 := by
  obtain ⟨p, hp⟩ := ex_unif x
  refine ⟨fun a => ?_, fun a => by_contra fun b => ?_⟩
  · obtain ⟨d, hd⟩ := a.exists_right_inv
    have := congrArg (fun c => ‖io τ c‖) hd
    simp only [map_mul, norm_mul, map_one, norm_one] at this
    nlinarith [norm_integerEmbedding_le_one h r, norm_integerEmbedding_le_one h d, norm_nonneg (io τ r), norm_nonneg (io τ d)]
  · exact ((dvd_le h (n := 1) (by simpa using (dvd_iff_nu hp).2 b)).trans_lt (by simpa using norm_io_lt_one_of_unif h hp)).ne a
lemma le_of (h : Continuous τ) {a : x.K} (ha : ‖τ a‖ ≤ 1) : Valued.v a ≤ 1 := by
  by_contra! hn
  have a0 : a ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨r, hr⟩ := exO (a := a⁻¹) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hn.le)
  have := unit_iff.1 ((unit_of h).2 ((norm_integerEmbedding_le_one h r).antisymm (by
    rw [norm_integerEmbedding_eq, hr, map_inv₀, norm_inv]; exact one_le_inv₀ (by simpa) |>.2 ha)))
  rw [hr, map_inv₀, inv_eq_one] at this
  exact hn.ne' this
lemma eq_of_dvd (h : Continuous τ) (hp : x.Unif (inO x p)) {a b : O x} (d : ∀ n, p ^ n ∣ a - b) : a = b :=
  integerInclusion_injective (τ.injective ((cC l).injective (sub_eq_zero.1 ((map_sub (io τ) a b).symm.trans (norm_le_zero_iff.1
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_io_lt_one_of_unif h hp)) fun n => dvd_le h (d n)))))))
lemma p_ne (hp : x.Unif (inO x p)) : inO x p ≠ 0 := fun H => exp_ne_zero (hp.symm.trans (by rw [H, map_zero]))
lemma ex_tow (hp : x.Unif (inO x p)) : ∃ t, IsTow e (inO x p) t := by
  have h2 := two_le x
  have : ∀ (k : ℕ) (a b : Ql l), 2 ≤ k → ∃ z, a * z + z ^ k = b := fun k a b hk => by
    have m : (Polynomial.X ^ k + (Polynomial.C a * Polynomial.X - Polynomial.C b)).IsMonicOfDegree k :=
      (Polynomial.isMonicOfDegree_X_pow _ k).add_right (lt_of_le_of_lt (by compute_degree) hk)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (Polynomial.degree_ne_of_natDegree_ne (n := 0) (by rw [m.1]; omega))
    exact ⟨z, by simp at hz; linear_combination hz⟩
  choose f hf using fun b => this _ (e (inO x p)) b h2
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-e (inO x p)) (show 0 < x.q - 1 by omega)
  refine ⟨fun n => Nat.casesOn n 0 fun m => f^[m] z, rfl, fun h => ?_, fun n => ?_⟩
  · have h : z = 0 := h
    rw [h, zero_pow (by omega), eq_comm, neg_eq_zero, _root_.map_eq_zero] at hz
    exact p_ne hp hz
  · cases n with
    | zero =>
      change _ * z + z ^ _ = 0
      rw [show x.q = x.q - 1 + 1 by omega, pow_succ, hz]; ring
    | succ n => simpa only [Function.iterate_succ_apply'] using hf _
lemma exists_lubinTateEndomorphism_tower_eq (h : Continuous τ) (hp : x.Unif (inO x p)) {t s : ℕ → ℂ_[l]} (T : Tow (io τ p) x.q t)
    (ht : ∀ n, ‖t n‖ < 1) (S : Tow (io τ p) x.q s) : ∃ a c, Br p x.q a c ∧ ∀ n, s n = E (norm_integerEmbedding_le_one h) (ht n) c := by
  have L := lr hp
  obtain ⟨r, hr⟩ := reps hp
  choose a c hc e using T.surj (norm_integerEmbedding_le_one h) L r hr ht S
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => {z : x.K | Valued.v z ≤ 1} ∩ (· - inO x (a n)) ⁻¹' {z | Valued.v z ≤ exp (-(n : ℤ))})
    (fun n z hz => ⟨hz.1, by
      obtain ⟨b, rfl⟩ := exO hz.1
      have h1 := (pow_dvd_iff hp _).2 (show Valued.v (inO x (b - a (n + 1))) ≤ exp (-(n + 1 : ℕ) : ℤ) from hz.2)
      have h2 := (T.inj (norm_integerEmbedding_le_one h) L ht n (hc (n + 1)) (hc n)).1 (by
        rw [(hc _).ev_f (norm_integerEmbedding_le_one h) L.two (ht _) _ (T.2.2 n), ← e, ← e, S.2.2])
      have := (pow_dvd_iff hp _).1 (((pow_dvd_pow p n.le_succ).trans h1).add h2)
      rwa [sub_add_sub_cancel, map_sub] at this⟩)
    (fun n => ⟨_, valued_integerInclusion_le_one (a n), by simp⟩)
    ((compact_O x.v).inter_right ((closed_le _ _).preimage (continuous_sub_right _)))
    fun n => (closed_le _ _).inter ((closed_le _ _).preimage (continuous_sub_right _))
  rw [Set.mem_iInter] at hz
  obtain ⟨b, rfl⟩ := exO (hz 0).1
  obtain ⟨d, hd⟩ := L.ex b
  exact ⟨b, d, hd, fun n => (e n).trans ((T.inj (norm_integerEmbedding_le_one h) L ht n hd (hc n)).2 ((pow_dvd_iff hp _).2
    ((map_sub (inO x) _ _).symm ▸ (hz n).2))).symm⟩
lemma frob_rel (h : Continuous e) (hp : x.Unif (inO x p)) (σ : O x →+* O x) (hσ : p ∣ σ p) :
    p ∣ l ∧ ∃ i : ℕ, ∀ r, p ∣ σ r - r ^ l ^ i := by
  have h1 : p ∣ l := (dvd_iff_nu hp).2 fun a => (PadicHodge.norm_p_lt (p := l)).ne (by simpa using (unit_of h).1 a)
  let k := IsLocalRing.ResidueField (O x)
  have : Finite k := Nat.finite_of_card_ne_zero (by rw [card_q]; have := two_le x; omega)
  have : CharP k l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using (dvd_iff_res hp).1 h1)
  have : IsLocalHom σ := ⟨fun r a => by_contra fun b => (dvd_iff_nu hp).1
    (hσ.trans (map_dvd σ ((dvd_iff_nu hp).2 b))) a⟩
  let _ := ZMod.algebra k l
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod l) k).2
    ⟨IsLocalRing.ResidueField.map σ, RingHom.congr_fun (RingHom.ext_zmod
      ((IsLocalRing.ResidueField.map σ).comp (algebraMap _ _)) _)⟩
  refine ⟨h1, i, fun r => (dvd_iff_res hp).2 ?_⟩
  have := DFunLike.congr_fun hi (IsLocalRing.residue _ r)
  beta_reduce at this
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] at this
  rw [map_sub, map_pow, sub_eq_zero]; exact this.symm
lemma exists_inertia_reciprocity_eq_unit (hc : CFT) (h : T.Emb x j e) {u : x.K} (hu : Valued.v u = 1) :
    ∃ (γ : PadicHodge.Γ l) (w : x.W), (w : G) = PadicHodge.res j γ ∧ (w : G) ∈ LocalInertiaGroup x.k x.P ∧ (weilReciprocityMap x w : x.K) = u := by
  obtain ⟨w, hw⟩ := rec_surj hc x (Units.mk0 u (by rintro rfl; simp at hu))
  obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w.2).1
  refine ⟨γ, w, hγ.symm, ((weil.ker x w w.2).1).1 (exp_injective ?_), by rw [hw]; rfl⟩
  rw [← rec_val hc, hw]; exact hu
lemma lubinTateAction_eq_reciprocity (hc : CFT) (h : T.Emb x j e) (hp : x.Unif (inO x p)) {t} (ht : IsTow e (inO x p) t)
    (hz : ∀ n, ‖cC l (t n)‖ < 1) {γ} {w : x.W} (hw : (w : G) = PadicHodge.res j γ) (hI : (w : G) ∈ LocalInertiaGroup x.k x.P) {a c}
    (hb : Br p x.q a c) (act : ∀ n, PadicHodge.σC γ (cC l (t n)) = E (norm_integerEmbedding_le_one h.2.1) (hz n) c) : inO x a = weilReciprocityMap x w := by
  obtain ⟨u, hu⟩ := exO (a := (weilReciprocityMap x w : x.K)) (by rw [rec_val hc, ((weil.ker x w w.2).1).2 hI, exp_zero])
  obtain ⟨d, hd⟩ := (lr hp).ex u
  rw [← hu, eq_of_dvd h.2.1 hp fun n => ((tow ht).inj (norm_integerEmbedding_le_one h.2.1) (lr hp) hz n hb hd).1 ?_]
  exact (act n).symm.trans ((PadicHodge.σC_coe _ _).trans ((ltRec hc l x j e _ t h hp ht γ w _ hw hI
    (hu ▸ isBr_inO_iff_exists_map_eq.2 ⟨d, hd, rfl⟩) n).trans (ev_eq h.2.1 d (hz n))))
lemma galois_fixes_integerEmbedding (h : T.Emb x j e) {γ} (H : γ ∈ PadicHodge.localGaloisComap j x.k x.P) (r) : PadicHodge.σC γ (io e r) = io e r :=
  (PadicHodge.σC_coe γ _).trans (congrArg (cC l) ((mem_decompositionSubgroup_iff_fixes h).1 H _))
lemma per_conj (hc : CFT) (h : T.Emb x j e) (hp : x.Unif (inO x p)) {t} (ht : IsTow e (inO x p) t)
    (hz : ∀ n, ‖cC l (t n)‖ < 1) (a : PadicHodge.Γ l → O x) (c : PadicHodge.Γ l → (O x)⟦X⟧) (hb : ∀ γ, Br p x.q (a γ) (c γ))
    (act : ∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, ∀ n, PadicHodge.σC γ (cC l (t n)) = E (norm_integerEmbedding_le_one h.2.1) (hz n) (c γ))
    (rc : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → (w : G) ∈ LocalInertiaGroup x.k x.P → inO x (a γ) = weilReciprocityMap x w)
    (δ : PadicHodge.Γ l) (σ : x.K →+* x.K) (h1 : ∀ a, δ (e a) = e (σ a)) (h2 : σ ≠ RingHom.id _) :
    Per fun γ => δ (e (inO x (a γ))) := by
  have L := lr hp
  have T := tow ht
  have nσ : ∀ a, ‖e (σ a)‖ = ‖e a‖ := fun a => by rw [← h1, PadicHodge.norm_gal]
  obtain ⟨s, hs⟩ : ∃ s : O x →+* O x, ∀ r, inO x (s r) = σ (inO x r) := ⟨(σ.comp (inO x)).codRestrict _ fun r =>
    le_of h.2.1 ((nσ _).trans_le ((norm_integerEmbedding_eq r).symm.trans_le (norm_integerEmbedding_le_one h.2.1 r))), fun _ => rfl⟩
  have ns : ∀ r, ‖io e (s r)‖ = ‖io e r‖ := fun r => by rw [norm_integerEmbedding_eq, norm_integerEmbedding_eq, hs]; exact nσ _
  have p0 : io e p ≠ 0 := by simpa [io] using p_ne hp
  have d1 : p ∣ s p := (dvd_iff_nu hp).2 fun u => (norm_io_lt_one_of_unif h.2.1 hp).ne ((ns p).symm.trans ((unit_of h.2.1).1 u))
  have up : x.Unif (inO x (s p)) := by
    obtain ⟨k, hk⟩ := d1
    have := ns p
    rw [hk, map_mul, norm_mul, mul_eq_left₀ (norm_ne_zero_iff.2 p0)] at this
    rw [hk, Pt.Unif, map_mul, map_mul, unit_iff.1 ((unit_of h.2.1).2 this), mul_one]; exact hp
  obtain ⟨d2, i, d3⟩ := frob_rel h.2.1 hp s d1
  have le1 : ∀ {r}, p ∣ r → ‖io e r‖ ≤ ‖io e p‖ := fun d => by simpa using dvd_le h.2.1 (n := 1) (by simpa using d)
  have hι' : ∀ r, ‖((io e).comp s) r‖ ≤ 1 := fun r => norm_integerEmbedding_le_one h.2.1 _
  have a1 : (io e).comp s p ≠ 0 := norm_ne_zero_iff.1 ((ns p).trans_ne (norm_ne_zero_iff.2 p0))
  have a2 : ‖(l : ℂ_[l])‖ ≤ ‖io e p‖ := by have := le1 d2; rwa [map_natCast] at this
  have a3 : ∀ r, ‖(io e).comp s r - io e r ^ l ^ i‖ ≤ ‖io e p‖ := fun r => by
    have := le1 (d3 r); rwa [map_sub, map_pow] at this
  have a4 : ‖(io e).comp s p‖ ≤ ‖io e p‖ := (ns p).le
  have a5 : ∀ (γ : PadicHodge.localGaloisComap j x.k x.P) r, PadicHodge.σC γ ((io e).comp s r) = (io e).comp s r := fun γ r => galois_fixes_integerEmbedding h γ.2 _
  have key := per_or_tow (ι := io e) (ι' := (io e).comp s) (ρ := ‖io e p‖) (norm_integerEmbedding_le_one h.2.1) hι' L (M := l ^ i)
    (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) (norm_io_lt_one_of_unif h.2.1 hp) a1 le_rfl a4
    (fun _ _ => frob_add (Fact.out : l.Prime) a2 i) a3 T hz (fun γ : PadicHodge.localGaloisComap j x.k x.P => PadicHodge.σC γ.1)
    (fun γ => PadicHodge.norm_σC γ.1) a5 (fun γ => a γ) (fun γ => c γ) (fun γ => hb γ) fun γ => act γ γ.2
  obtain ⟨z, z0, hz'⟩ | ⟨u, U, hu⟩ := key
  · exact ⟨z, z0, (ev_open (LarsenPink.isOpen_localGaloisSubgroup h.1 x.k)).mono fun γ m => (hz' ⟨γ, m⟩).trans (by beta_reduce; rw [h1, ← hs]; rfl)⟩
  obtain ⟨u, U', rfl⟩ : ∃ u', IsTow e (inO x (s p)) u' ∧ (fun n => cC l (u' n)) = u :=
    (LocalFieldAnalysis.lift U).imp fun _ a => ⟨a.1, funext a.2⟩
  choose u1 u2 using hu
  have k1 : ∀ b, Valued.v b = 1 → σ b = b := fun b hb' => by
    obtain ⟨γ, w, e1, e2, rfl⟩ := exists_inertia_reciprocity_eq_unit hc h hb'
    exact (congrArg σ (rc γ w e1 e2).symm).trans <| (hs _).symm.trans (lubinTateAction_eq_reciprocity hc h up U' u1 e1 e2 ((hb γ).map s L.two) fun n =>
      (u2 n ⟨γ, (LarsenPink.mem_localGaloisSubgroup_iff h.1).2 (e1 ▸ e2.2)⟩).trans (LocalFieldAnalysis.E_comp _ s hι' (fun _ => rfl) _ _).symm)
  have k2 : ∀ b, Valued.v b < 1 → σ b = b := fun b hb' => by
    simpa using k1 (1 + b) (Valuation.map_one_add_of_lt _ hb')
  exfalso
  apply h2
  ext1 b
  change σ b = b
  rcases lt_trichotomy (Valued.v b) 1 with h3 | h3 | h3
  exacts [k2 b h3, k1 b h3, by simpa using k2 b⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h3)]
theorem ex_psi (hc : CFT) (h : T.Emb x j e) : ∃ ψ : PadicHodge.Γ l → x.K,
    (∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, Valued.v (ψ γ) = 1) ∧
    (∀ τ : x.K →+* Ql l, Continuous τ → Ch (PadicHodge.localGaloisComap j x.k x.P) fun γ => τ (ψ γ)) ∧
    (∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → (w : G) ∈ LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) ∧
    ∀ (δ : PadicHodge.Γ l) (σ : x.K →+* x.K), (∀ a, δ (e a) = e (σ a)) → σ ≠ RingHom.id _ → Per fun γ => δ (e (ψ γ)) := by
  obtain ⟨p, hp⟩ := ex_unif x
  obtain ⟨t, ht⟩ := ex_tow (e := e) hp
  have L := lr hp
  have T := tow ht
  have hz := T.lt (norm_io_lt_one_of_unif h.2.1 hp) (two_le x)
  set H := PadicHodge.localGaloisComap j x.k x.P
  have fx : ∀ γ ∈ H, ∀ r, PadicHodge.σC γ (io e r) = io e r := fun γ => galois_fixes_integerEmbedding h
  have : ∀ γ, ∃ a c, Br p x.q a c ∧ (γ ∈ H → ∀ n, PadicHodge.σC γ (cC l (t n)) = E (norm_integerEmbedding_le_one h.2.1) (hz n) c) := fun γ => by
    by_cases m : γ ∈ H
    · obtain ⟨a, c, h1, h2⟩ := exists_lubinTateEndomorphism_tower_eq h.2.1 hp T hz (s := fun n => PadicHodge.σC γ (cC l (t n)))
        ⟨by simp [ht.1], by simpa using T.2.1, fun n => by
          have := congrArg (PadicHodge.σC γ) (T.2.2 n)
          rwa [map_add, map_mul, map_pow, fx γ m] at this⟩
      exact ⟨a, c, h1, fun _ => h2⟩
    · exact ⟨_, _, isLubinTateEndomorphism_one_X L.two, fun a => (m a).elim⟩
  choose a c hb act using this
  have one : a 1 = 1 := eq_of_dvd h.2.1 hp fun n => (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb 1) (isLubinTateEndomorphism_one_X L.two)).1 (by
    rw [← act 1 H.one_mem, PadicHodge.σC_one, E_X])
  have mul : ∀ γ ∈ H, ∀ δ ∈ H, a (γ * δ) = a γ * a δ := fun γ h1 δ h2 => by
    obtain ⟨d, hd⟩ := L.ex (a δ * a γ)
    rw [mul_comm (a γ)]
    refine eq_of_dvd h.2.1 hp fun n => (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb _) hd).1 ?_
    rw [← act _ (mul_mem h1 h2), PadicHodge.σC_mul, act δ h2, E_map _ _ _ (PadicHodge.norm_σC γ) (fx γ h1),
      (hb δ).ev_mul (norm_integerEmbedding_le_one h.2.1) L (hb γ) hd]
    exact E_congr _ (act γ h1 n) _ _ _
  have rc : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → (w : G) ∈ LocalInertiaGroup x.k x.P → inO x (a γ) = weilReciprocityMap x w :=
    fun γ w h1 h2 => lubinTateAction_eq_reciprocity hc h hp ht hz h1 h2 (hb γ) (act γ ((LarsenPink.mem_localGaloisSubgroup_iff h.1).2 (h1 ▸ h2.2)))
  refine ⟨fun γ => inO x (a γ), fun γ m => unit_iff.1 (.of_mul_eq_one (a γ⁻¹) (by
    rw [← mul _ m _ (inv_mem m), mul_inv_cancel, one])), fun τ hτ => ⟨by simp [one], fun γ h1 δ h2 => by
      simp [mul γ h1 δ h2], fun γ m => Metric.tendsto_nhds.2 fun ε h0 => ?_⟩, rc, fun δ σ h1 h2 => ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (norm_io_lt_one_of_unif hτ hp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul γ⁻¹).tendsto' γ 1
      (inv_mul_cancel γ)).eventually (ev_fix (t n)))] with g h1 h2
    have := (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb g) (hb γ)).1 (by
      rw [← act g h1, ← act γ m]
      exact (PadicHodge.σC_coe _ _).trans ((congrArg (cC l) (γ.symm_apply_eq.1 h2)).trans (PadicHodge.σC_coe _ _).symm))
    rw [dist_eq_norm, ← map_sub, ← map_sub, ← norm_integerEmbedding_eq]
    exact (dvd_le hτ this).trans_lt hn
  · exact per_conj hc h hp ht hz a c hb act rc δ σ h1 h2
end ClassFieldsTheory.LA
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain WithZero ClassFieldsTheory.LT Filter Topology NumberField
noncomputable section
namespace ClassFieldsTheory.LA
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {φ : PadicHodge.Γ l → Ql l}
lemma val_one (h : Continuous e) {a : x.K} (ha : ‖e a - 1‖ < 1) : Valued.v a = 1 := by
  have h1 : ‖e a‖ = 1 := by simpa using norm_of_sub (x := e a) (y := 1) (by simpa)
  have a0 : a ≠ 0 := by rintro rfl; simp at h1
  have := le_of h (a := a⁻¹) (by simp [h1])
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 a0))] at this
  exact (le_of h h1.le).antisymm this
lemma isContinuousCharacterOn_of_tendsto {p : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {φ : PadicHodge.Γ p → PadicHodge.Qp p} (ho : IsOpen (H : Set (PadicHodge.Γ p)))
    (one : φ 1 = 1) (mul : ∀ a ∈ H, ∀ b ∈ H, φ (a * b) = φ a * φ b) (h : Tendsto φ (𝓝 1) (𝓝 1)) : Ch H φ := by
  refine ⟨one, mul, fun g hg => ContinuousAt.continuousWithinAt ?_⟩
  have := (h.comp ((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g))).const_mul (φ g)
  rw [mul_one] at this
  exact this.congr' ((ho.eventually_mem hg).mono fun a ha => by
    simp [← mul g hg _ (mul_mem (inv_mem hg) ha)])
lemma ex_mu (hc : CFT) (h : T.Emb x j e) (c : Ch (PadicHodge.localGaloisComap j x.k x.P) φ) : ∃ μ : x.Kˣ →* Ql l,
    (∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → μ (weilReciprocityMap x w) = φ γ) ∧
    ∀ ε > 0, ∃ r > 0, ∀ u : x.Kˣ, ‖e u - 1‖ < r → ‖μ u - 1‖ < ε := by
  have emb : IsClosedEmbedding (PadicHodge.res j) := (((PadicHodge.trans l).inj j).2.1).isClosedEmbedding (((PadicHodge.trans l).inj j).1)
  choose s hs using fun g : x.D => LarsenPink.res_surj x.max h.1 g.2.1
  have sH : ∀ g, s g ∈ PadicHodge.localGaloisComap j x.k x.P := fun g => show PadicHodge.res j _ ∈ x.D from hs g ▸ g.2
  have sc : Continuous fun g => φ (s g) := c.cont.comp_continuous (emb.isInducing.continuous_iff.2
    (continuous_subtype_val.congr fun g => (hs g).symm)) sH
  let χ : x.D →* Ql l :=
    { toFun := fun g => φ (s g)
      map_one' := by rw [show s 1 = 1 from ((PadicHodge.trans l).inj j).1 (by simp [hs]), c.one]
      map_mul' := fun a b => by
        rw [show s (a * b) = s a * s b from ((PadicHodge.trans l).inj j).1 (by simp [hs]), c.mul _ (sH a) _ (sH b)] }
  obtain ⟨F, -, hF⟩ := ab_lift χ.toHomUnits (Units.continuous_iff.2 ⟨sc, (sc.comp continuous_inv).congr fun g => rfl⟩)
  let μ : x.Kˣ →* Ql l := (Units.coeHom _).comp (F.comp (localArtinMap₂ x))⁻¹
  have h1 : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → μ (weilReciprocityMap x w) = φ γ := fun γ w hw => by
    have : s (weilGroupInclusion x w) = γ := ((PadicHodge.trans l).inj j).1 ((hs _).trans hw)
    simp only [μ, MonoidHom.comp_apply, MonoidHom.inv_apply, rec_spec hc x w (weilGroupInclusion x w) rfl, map_inv, inv_inv, hF]
    exact congrArg φ this
  refine ⟨μ, h1, fun ε h0 => ?_⟩
  obtain ⟨ψ, -, p1, p2, -⟩ := ex_psi hc h
  have sub : PadicHodge.res j ⁻¹' LocalInertiaGroup x.k x.P ⊆ PadicHodge.localGaloisComap j x.k x.P := fun g hg => (LarsenPink.mem_localGaloisSubgroup_iff h.1).2 hg.2
  have cl : IsClosed (PadicHodge.res j ⁻¹' LocalInertiaGroup x.k x.P) := (isCompact_localInertiaGroup _ _).isClosed.preimage (((PadicHodge.trans l).inj j).2.1)
  obtain ⟨r, r0, hr⟩ := (((c.cont.mono sub).sub (continuousOn_const (c := 1))).norm.preimage_isClosed_of_isClosed cl
    (isClosed_Ici (a := ε))).isCompact.exists_forall_le' (f := fun γ => ‖e (ψ γ) - 1‖) (a := 0)
    (((p1 e h.2.1).cont.mono fun g hg => sub hg.1).sub continuousOn_const).norm fun γ hγ => norm_pos_iff.2 fun z => by
      let w : x.W := ⟨_, (weil.le x).1 hγ.1⟩
      have : weilReciprocityMap x w = 1 := Units.ext ((p2 γ w rfl hγ.1).symm.trans (e.injective (by simpa [sub_eq_zero] using z)))
      have : φ γ = 1 := by rw [← h1 γ w rfl, this, map_one]
      have h3 : ε ≤ ‖φ γ - 1‖ := hγ.2
      exact h0.not_ge (by simpa [this] using h3)
  refine ⟨min r 1, lt_min r0 one_pos, fun u hu => lt_of_not_ge fun hn => ?_⟩
  obtain ⟨γ, w, a, b, d⟩ := exists_inertia_reciprocity_eq_unit hc h (val_one h.2.1 (lt_min_iff.1 hu).2)
  obtain rfl := Units.ext d
  have := hr γ ⟨show PadicHodge.res j γ ∈ LocalInertiaGroup _ _ from a ▸ b, show ε ≤ ‖φ γ - 1‖ from h1 γ w a ▸ hn⟩
  rw [p2 γ w a b] at this
  exact this.not_gt (lt_min_iff.1 hu).1
lemma cont_mu (h : Continuous e) {μ : x.Kˣ →* Ql l}
    (hs : ∀ ε > 0, ∃ r > 0, ∀ u : x.Kˣ, ‖e u - 1‖ < r → ‖μ u - 1‖ < ε) : Continuous μ := by
  have h1 : Tendsto μ (𝓝 1) (𝓝 1) := Metric.tendsto_nhds.2 fun ε h0 => by
    obtain ⟨r, r0, hr⟩ := hs ε h0
    filter_upwards [Metric.tendsto_nhds.1 ((h.comp Units.continuous_val).tendsto' 1 1 (by simp)) r r0] with u hu
    rw [dist_eq_norm] at hu ⊢; exact hr u hu
  refine continuous_iff_continuousAt.2 fun g => ?_
  have := (h1.comp ((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g))).const_mul (μ g)
  rw [mul_one] at this
  exact this.congr fun a => by simp [← map_mul]
lemma prod_f {k : Type} [Field k] [NumberField k] (u : kˣ) (T : Finset (Pl k))
    (h : ∀ v ∉ T, od (evI v (principalIdele₄ k u)) = 0) :
    ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℚ) ^ (-od (evI v (principalIdele₄ k u))) = |Algebra.norm ℚ (u : k)|⁻¹ := by
  have := FinitePlace.prod_eq_inv_abs_norm u.ne_zero
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at this
  have e : ∀ v : Pl k, ‖FinitePlace.embedding v (u : k)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-od (evI v (principalIdele₄ k u))) := fun v => by
    rw [FinitePlace.norm_def, show Valued.v (FinitePlace.embedding v (u : k)) = _ from completion_valued_eq_exp_neg_ord₂ (evI v (principalIdele₄ k u)),
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    rw [NNReal.coe_zpow, NNReal.coe_natCast]; rfl
  simp only [e] at this
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun n => hv (by simp [h v n])] at this
  exact Rat.cast_injective (α := ℝ) (by rw [← this]; simp)
theorem eps_rec (hc : CFT) (h : T.Emb x j e) (hk : x.k = ⊥) {γ} {w : x.W} (h1 : (w : G) = PadicHodge.res j γ)
    (h2 : (w : G) ∈ LocalInertiaGroup x.k x.P) : ep γ ^ 2 = e (weilReciprocityMap x w) ^ 2 := by
  obtain ⟨μ, m1, m2⟩ := ex_mu hc h Ch_holds_ep
  have rat : ∀ a : x.k, ∃ r : ℚ, (r : x.k) = a := fun ⟨a, ha⟩ => by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 (hk ▸ ha)
    exact ⟨r, Subtype.ext (by simp)⟩
  have rk : Module.finrank ℚ x.k = 1 := by rw [hk]; exact IntermediateField.finrank_bot
  let χ : Gal x.k →* (Ql l)ˣ := MonoidHom.toHomUnits ⟨⟨fun g => eps l g, GaloisComparison.eps_one l⟩, fun a b => R.eps_mul' _ _⟩
  have cχ : Continuous χ := R.cont_units (eps_cont.comp continuous_subtype_val)
  obtain ⟨c1, c2, -⟩ := (hecke' hc weil).spec x.k _ χ cχ
  have loc : ∀ v P hP ho (w : WW x.k P), (hecke x.k χ (R.atF v (weilReciprocityMap ⟨x.k, x.fd, v, P, hP, ho⟩ w)) : Ql l) = eps l w :=
    fun v P hP ho w => by
      have := hP
      rw [R.loc_rec hc cχ, R.ext1_mem _ (weilGroup_le_loc w.2).2]; rfl
  have l1 : ∀ b, (hecke x.k χ (R.atF x.v b) : Ql l) = μ b := fun b => by
    obtain ⟨w, rfl⟩ := rec_surj hc x b
    obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w.2).1
    rw [m1 γ w hγ.symm, loc x.v x.P x.max x.ov w, ← hγ, (PadicHodge.trans l).eps]
  have l2 : ∀ v, v ≠ x.v → ∀ b, (hecke x.k χ (R.atF v b) : Ql l) = (Ideal.absNorm v.asIdeal : Ql l) ^ (-od b) :=
    fun v hv b => by
      obtain ⟨P, hP, ho⟩ := exists_over x.k v
      obtain ⟨w, rfl⟩ := rec_surj hc ⟨x.k, x.fd, v, P, hP, ho⟩ b
      rw [loc, ord_weilReciprocityMap hc ⟨x.k, x.fd, v, P, hP, ho⟩, neg_neg, ← (weil.phi ⟨x.k, x.fd, v, P, hP, ho⟩).2.2.2]
      refine eps_W (fun hl => hv (HeightOneSpectrum.ext (Ideal.ext fun a => ?_))) w.2
      obtain ⟨j', hj⟩ := (PadicHodge.trans l).ex P hP hl
      obtain ⟨r, hr⟩ := rat a
      rw [← ho, ← x.ov]
      refine (hj _).trans (Iff.trans ?_ (h.1 _).symm)
      change ‖j' ((a : x.k) : Qb)‖ < 1 ↔ ‖j ((a : x.k) : Qb)‖ < 1
      simp [← hr]
  have key : ∀ u : x.kˣ, od (evI x.v (principalIdele₄ _ u)) = 0 → μ (evI x.v (principalIdele₄ _ u)) ^ 2 = e (evI x.v (principalIdele₄ _ u)) ^ 2 :=
    fun u hu => by
      obtain ⟨S, hS⟩ := R.exists_finset_ideleComponent_mem_units₂ (principalIdele₄ _ u)
      have hS' : ∀ v ∉ S.erase x.v, od (evI v (principalIdele₄ _ u)) = 0 := fun v hv => by
        by_cases h : v = x.v
        exacts [h ▸ hu, hS v fun a => hv (Finset.mem_erase.2 ⟨h, a⟩)]
      have := R.prod_formula (μ := hecke x.k χ ^ 2) (c1.pow 2) (insert x.v (S.erase x.v)) (a := principalIdele₄ _ u)
        (R.hecke_sq hc.gr _ cχ _) fun v hv => Units.ext (by
          rw [Finset.mem_insert, not_or] at hv
          simp [l2 v hv.1, hS' v hv.2])
      have := congrArg Units.val this
      rw [Finset.prod_insert (Finset.notMem_erase _ _)] at this
      simp only [MonoidHom.pow_apply, c2, one_pow, Units.val_one, Units.val_mul, Units.val_pow_eq_pow_val, l1,
        Units.coe_prod, Finset.prod_pow] at this
      rw [Finset.prod_congr rfl fun v hv => l2 v (Finset.ne_of_mem_erase hv) _] at this
      have pf := congrArg (fun z : ℚ => (z : Ql l) ^ 2) (prod_f u _ hS')
      obtain ⟨r, hr⟩ := rat u
      have r0 : (r : Ql l) ≠ 0 := by
        rintro h; rw [Rat.cast_eq_zero.1 h] at hr; exact u.ne_zero (by simpa using hr.symm)
      have n : Algebra.norm ℚ (u : x.k) = r := by
        rw [← hr, show (r : x.k) = algebraMap ℚ _ r from rfl, Algebra.norm_algebraMap, rk, pow_one]
      rw [n, ← Rat.cast_pow (_⁻¹), inv_pow, sq_abs] at pf
      push_cast at pf
      rw [pf, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ r0), one_mul] at this
      rw [← this]
      change _ = e (algebraMap x.k x.K u) ^ 2
      rw [← hr]; simp
  rw [← m1 γ w h1]
  have d : Dense (Set.range fun u : x.kˣ => evI x.v (principalIdele₄ _ u)) :=
    ((HeightOneSpectrum.denseRange_algebraMap x.k x.v).preimage Units.isOpenMap_val).mono fun b hb => by
      obtain ⟨a, ha⟩ := Set.mem_range.1 (Set.mem_preimage.1 hb)
      exact ⟨Units.mk0 a (by rintro rfl; exact b.ne_zero (ha.symm.trans (map_zero _))), Units.ext ha⟩
  exact closure_minimal (t := {b : x.Kˣ | μ b ^ 2 = e b ^ 2}) (by rintro _ ⟨a, u, rfl⟩; exact key u a)
    (isClosed_eq ((cont_mu h.2.1 m2).pow 2) ((h.2.1.comp Units.continuous_val).pow 2))
    (d.open_subset_closure_inter (isOpen_completionUnits x.v) (show od _ = 0 by
      rw [ord_weilReciprocityMap hc, ((weil.ker x w w.2).1).2 h2, neg_zero]))
end ClassFieldsTheory.LA
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain WithZero ClassFieldsTheory.LT Filter Topology NumberField
noncomputable section
namespace ClassFieldsTheory.LA
variable {l : ℕ} [Fact l.Prime] {x y : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {e' : y.K →+* Ql l}
lemma opH (h : T.Emb x j e) : IsOpen (PadicHodge.localGaloisComap j x.k x.P : Set (PadicHodge.Γ l)) := LarsenPink.isOpen_localGaloisSubgroup h.1 x.k
lemma ex_M (h : T.Emb x j e) : ∃ M : IntermediateField ℚ_[l] (Ql l), FiniteDimensional ℚ_[l] M ∧
    ∃ E : x.K ≃+* M, ∀ a, (E a : Ql l) = e a := by
  let M : IntermediateField ℚ_[l] (Ql l) := e.fieldRange.toIntermediateField (rng h.2.1)
  refine ⟨M, (InfiniteGalois.isOpen_iff_finite M).1 (Subgroup.isOpen_mono (H₂ := M.fixingSubgroup)
    (fun g hg => ?_) (opH h)), RingEquiv.ofBijective (e.codRestrict M fun a => ⟨a, rfl⟩)
      ⟨RingHom.injective _, fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩, fun _ => rfl⟩
  rintro ⟨_, a, rfl⟩
  exact (mem_decompositionSubgroup_iff_fixes h).1 hg a
lemma ext_emb (h : T.Emb x j e) (σ : x.K →+* Ql l) (H : ∀ a r, e a = algebraMap ℚ_[l] _ r → σ a = e a) :
    ∃ δ : PadicHodge.Γ l, ∀ a, σ a = δ (e a) := by
  obtain ⟨M, -, E, hE⟩ := ex_M h
  obtain ⟨δ, hδ⟩ := ext_hom (M := M) ⟨σ.comp E.symm.toRingHom, fun r => by
    have : e (E.symm (algebraMap _ _ r)) = algebraMap _ _ r := by rw [← hE, E.apply_symm_apply]; rfl
    exact (H _ r this).trans this⟩
  exact ⟨δ, fun a => by rw [← hE, hδ]; simp⟩
lemma norm_eq_prod_embeddings₂ (h : T.Emb x j e) (h' : T.Emb y j e') (hl : x.IsLocalExtension y) (δ : PadicHodge.Γ l) :
    ∃ (I : Type) (_ : Fintype I) (d : I → PadicHodge.Γ l), (∀ b, δ (e (x.nm y b)) = ∏ i, d i (e' b)) ∧
      (∀ i i', (∀ b, d i (e' b) = d i' (e' b)) → i = i') ∧
      ((∀ a, δ (e a) = e a) ↔ ∃ i, ∀ b, d i (e' b) = e' b) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
  have ec := emb_comp h h' hl.1 hf
  let _ := f.toAlgebra
  have := hf.fin
  let _ : Algebra x.K (Ql l) := ((δ : Ql l →+* Ql l).comp e).toAlgebra
  have : CharZero x.K := e.charZero
  have : ∀ σ : y.K →ₐ[x.K] Ql l, ∃ d : PadicHodge.Γ l, ∀ b, σ b = d (e' b) := fun σ =>
    ext_emb h' σ.toRingHom fun b r hb => by
      obtain ⟨a, ha⟩ := rng h.2.1 r
      obtain rfl : f a = b := e'.injective (by rw [ec, ha, hb])
      refine (σ.commutes a).trans ?_
      change δ (e a) = _
      rw [ec, ha, δ.commutes]
  choose d hd using this
  refine ⟨_, inferInstance, d, fun b => ?_, fun i i' H => AlgHom.ext fun b => by rw [hd, hd, H],
    fun H => ⟨⟨e', fun a => (ec a).trans (H a).symm⟩, fun b => (hd _ b).symm⟩, fun ⟨i, H⟩ a => ?_⟩
  · rw [localNorm_eq₂ hl.1 hf]
    exact (Algebra.norm_eq_prod_embeddings x.K (Ql l) b).trans (Finset.prod_congr rfl fun σ _ => hd σ b)
  · exact (i.commutes a).symm.trans ((hd _ _).trans ((H _).trans (ec a)))
lemma ine (h : T.Emb x j e) {γ} (m : γ ∈ PadicHodge.localGaloisComap j x.k x.P) (d : PadicHodge.Deg γ 0 0) :
    ∃ w : x.W, (w : G) = PadicHodge.res j γ ∧ (w : G) ∈ LocalInertiaGroup x.k x.P :=
  have a : PadicHodge.res j γ ∈ LocalInertiaGroup x.k x.P := ⟨((PadicHodge.trans l).ine _ j γ h.1).2 d, m.2⟩
  ⟨⟨_, (weil.le x).1 a⟩, rfl, a⟩
lemma decompositionSubgroup_antitone (hl : x.IsLocalExtension y) : PadicHodge.localGaloisComap j y.k y.P ≤ PadicHodge.localGaloisComap j x.k x.P := fun _ m => ⟨hl.2 ▸ m.1, Gal_anti hl.1 m.2⟩
lemma per_tau (hc : CFT) (h : T.Emb x j e) {ψ : PadicHodge.Γ l → x.K} (c : Ch (PadicHodge.localGaloisComap j x.k x.P) fun γ => e (ψ γ))
    (rc : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → (w : G) ∈ LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) (δ : PadicHodge.Γ l)
    (hδ : ¬ ∀ a, δ (e a) = e a) : Per fun γ => δ (e (ψ γ)) := by
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨Subgroup.isClosed_of_isOpen _ (opH h), opH h⟩ (Subgroup.one_mem _)
  obtain ⟨k, k1, k2, k3⟩ := PadicHodge.exact_fld h.1 x.k N.toSubgroup N.isOpen
  let y := ptP k k2 x.P x.max
  have hl : x.IsLocalExtension y := ⟨k1, rfl⟩
  have hy : PadicHodge.localGaloisComap j y.k y.P = N.toSubgroup := k3.trans (inf_eq_right.2 hN)
  obtain ⟨e', h'⟩ := exists_emb (y := y) h.1
  obtain ⟨ψ', -, p1, p2, p3⟩ := ex_psi hc h'
  obtain ⟨I, _, d, d1, -, d3⟩ := norm_eq_prod_embeddings₂ h h' hl δ
  refine (per_prod Finset.univ (fun i γ => d i (e' (ψ' γ))) fun i _ => ?_).ine (opH h')
    (isContinuousCharacterOn_prod _ _ fun i _ => (p1 e' h'.2.1).gal _) ((c.gal δ).mono (decompositionSubgroup_antitone hl)) fun γ m a => ?_
  · have : ∀ b, ∃ b', e' b' = d i (e' b) := fun b => mem_of_fix h'.2.1 e'.fieldRange (fun a => ⟨a, rfl⟩) fun γ H => by
      have := (mem_decompositionSubgroup_iff_fixes h').2 fun a => H _ ⟨a, rfl⟩
      rw [hy] at this
      have := (mem_decompositionSubgroup_iff_fixes h').1 (hy ▸ N.isNormal'.conj_mem _ this (d i)⁻¹) b
      exact (d i).symm_apply_eq.1 this
    choose s hs using this
    refine p3 (d i) ⟨⟨⟨s, e'.injective (by simp [hs])⟩, fun a b => e'.injective (by simp [hs])⟩,
      e'.injective (by simp [hs]), fun a b => e'.injective (by simp [hs])⟩ (fun a => (hs a).symm) fun H =>
        hδ (d3.2 ⟨i, fun b => (hs b).symm.trans (congrArg e' (DFunLike.congr_fun H b))⟩)
  · obtain ⟨w, w1, w2⟩ := ine h (decompositionSubgroup_antitone hl m) a
    obtain ⟨w', w3, w4⟩ := ine h' m a
    rw [rc γ w w1 w2, p2 γ w' w3 w4, rec_norm hc x y hl w w' (w1.trans w3.symm), d1]
lemma per_eps (hc : CFT) (h : T.Emb x j e) {ψ : PadicHodge.Γ l → x.K} (c : Ch (PadicHodge.localGaloisComap j x.k x.P) fun γ => e (ψ γ))
    (rc : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → (w : G) ∈ LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) :
    Per fun γ => (ep γ * (e (ψ γ))⁻¹) ^ 2 := by
  let y := ptP ⊥ inferInstance x.P x.max
  have hl : y.IsLocalExtension x := ⟨bot_le, rfl⟩
  obtain ⟨e', h'⟩ := exists_emb (y := y) h.1
  obtain ⟨I, _, d, d1, d2, d3⟩ := norm_eq_prod_embeddings₂ h' h hl 1
  obtain ⟨i, hi⟩ := d3.1 fun _ => rfl
  have a1 := per_prod (Finset.univ.erase i) (fun i γ => d i (e (ψ γ))) fun i' m => per_tau hc h c rc _ fun H =>
    Finset.ne_of_mem_erase m (d2 _ _ fun b => (H b).trans (hi b).symm)
  have a2 := isContinuousCharacterOn_prod (Finset.univ.erase i) (fun i γ => d i (e (ψ γ))) fun i' _ => c.gal _
  have a3 := Ch_holds_ep.mul' c.inv
  simp only [sq]
  refine (a1.mul a1).ine (opH h) (a2.mul' a2) (a3.mul' a3) fun γ m a => ?_
  obtain ⟨w, w1, w2⟩ := ine h' (decompositionSubgroup_antitone hl m) a
  obtain ⟨w', w3, w4⟩ := ine h m a
  have := eps_rec hc h' rfl w1 w2
  rw [rec_norm hc y x hl w w' (w1.trans w3.symm), ← rc γ w' w3 w4, show e' _ = _ from d1 _,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi] at this
  have n := c.ne m
  rw [← sq, ← sq, mul_pow, this]
  field_simp
theorem locAlg (hc : CFT) : LocAlg := fun l _ x χ hl hχ => by
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex _ x.max hl
  obtain ⟨e, h⟩ := exists_emb hj
  obtain ⟨⟨ho, r1, r2⟩, ht⟩ := hχ j hj
  have cm : ∀ a ∈ PadicHodge.localGaloisComap j x.k x.P, ∀ b ∈ PadicHodge.localGaloisComap j x.k x.P,
      (χ (PadicHodge.res j (a * b)) : Ql l) = χ (PadicHodge.res j a) * χ (PadicHodge.res j b) := fun a ha b hb => by
    simpa [TensorProductLifting.dg] using congrArg (fun z => z.val 0 0) (r1 a ha b hb)
  have c : Ch (PadicHodge.localGaloisComap j x.k x.P) fun γ => (χ (PadicHodge.res j γ) : Ql l) :=
    ⟨mul_left_cancel₀ (χ (PadicHodge.res j 1)).ne_zero (by rw [← cm 1 (one_mem _) 1 (one_mem _), mul_one, mul_one]), cm,
      ((continuous_apply_apply 0 0).comp_continuousOn r2).congr fun g _ => by simp [TensorProductLifting.dg, Function.comp]⟩
  obtain ⟨μ, m1, m2⟩ := ex_mu hc h c
  obtain ⟨ψ, p0, p1, p2, -⟩ := ex_psi hc h
  obtain ⟨M, _, E, hE⟩ := ex_M h
  have hE' : ∀ a : M, e (E.symm a) = a := fun a => by rw [← hE, E.apply_symm_apply]
  have cψ := p1 e h.2.1
  let Ψ : PadicHodge.Γ l → x.Kˣ := fun γ => if z : ψ γ = 0 then 1 else Units.mk0 _ z
  have hΨ : ∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, (Ψ γ : x.K) = ψ γ := fun γ m => by
    have : ψ γ ≠ 0 := fun z => cψ.ne m (by simp [z])
    simp [Ψ, this]
  have ev : ∀ᶠ γ in 𝓝 1, (Ψ γ : x.K) = ψ γ := (ev_open ho).mono hΨ
  have one : Ψ 1 = 1 := Units.ext (e.injective (by rw [hΨ 1 (one_mem _), cψ.one]; simp))
  have c' : Ch (PadicHodge.localGaloisComap j x.k x.P) fun γ => μ (Ψ γ) := isContinuousCharacterOn_of_tendsto ho (by rw [one, map_one]) (fun a ha b hb => by
    rw [← map_mul]; congr 1
    exact Units.ext (e.injective (by
      rw [Units.val_mul, hΨ _ (mul_mem ha hb), hΨ a ha, hΨ b hb, map_mul]; exact cψ.mul a ha b hb)))
    (Metric.tendsto_nhds.2 fun ε h0 => by
      obtain ⟨r, r0, hr⟩ := m2 ε h0
      filter_upwards [tend_nr (cψ.tend ho) r0, ev] with γ a b
      rw [dist_eq_norm]; exact hr _ (b ▸ a))
  let up : x.Kˣ →* Mˣ := Units.map E.toRingHom.toMonoidHom
  let dn : Mˣ →* x.Kˣ := Units.map E.symm.toRingHom.toMonoidHom
  have du : ∀ u, dn (up u) = u := fun u => Units.ext (E.symm_apply_apply _)
  obtain ⟨n, r, r0, r1, H⟩ := main (μ.comp dn) (fun ε h0 => (m2 ε h0).imp fun r a => ⟨a.1, fun u hu =>
      a.2 _ (by rw [← hE'] at hu; exact hu)⟩) (fun u hu => by
      obtain ⟨γ, w, a, b, d⟩ := exists_inertia_reciprocity_eq_unit hc h (val_one h.2.1 (a := dn u) (by
        rw [Nr, norm_padicComplexEmbedding_sub_one, ← hE'] at hu; exact hu.trans PadicHodge.norm_p_lt))
      rw [MonoidHom.comp_apply, ← Units.ext d, m1 γ w a]
      exact (c.fix ho).mono fun g hg => hg γ ((LarsenPink.mem_localGaloisSubgroup_iff h.1).2 (a ▸ b.2)))
    (fun γ => up (Ψ γ)) ((cψ.tend ho).congr' (ev.mono fun γ a => ((hE _).trans (congrArg e a)).symm)) (fun δ => by
      obtain ⟨N, n1, n2⟩ := ht δ⁻¹
      obtain ⟨i, -, hi⟩ := per_ht ho n2 n1
      refine ⟨i, (hi.mul (((c'.mul' c.inv).gal δ).unr ho fun γ m a => ?_)).congr ((ev_open ho).mono fun γ m => ?_)⟩
      · obtain ⟨w, w1, w2⟩ := ine h m a
        rw [show Ψ γ = weilReciprocityMap x w from Units.ext ((hΨ γ m).trans (p2 γ w w1 w2)), m1 γ w w1,
          mul_inv_cancel₀ (c.ne m), map_one]
      · have : δ (χ (PadicHodge.res j γ)) ≠ 0 := (map_ne_zero _).2 (c.ne m)
        simp only [TensorProductLifting.dg, inv_inv, Matrix.diagonal_apply_eq, map_mul, map_inv₀, MonoidHom.comp_apply, du]
        field_simp)
    (fun τ hτ => by
      obtain ⟨δ, hδ⟩ := ext_hom τ
      exact (per_tau hc h cψ p2 δ fun a => hτ (AlgHom.ext fun b => by
        rw [← hδ, ← hE', a, hE']; rfl)).congr (ev.mono fun γ a => by rw [← a, ← hE, hδ]; rfl))
    ((per_eps hc h cψ p2).congr (ev.mono fun γ a => by rw [← a, ← hE]; rfl))
  let T : (M →ₐ[ℚ_[l]] Ql l) → (x.K →+* Ql l) := fun τ => τ.toRingHom.comp E.toRingHom
  have iT : Function.Injective T := fun a b H => AlgHom.ext fun z => by
    simpa [T] using DFunLike.congr_fun H (E.symm z)
  have n1 : ∀ {a : x.K}, ‖e a - 1‖ < r → ‖e a‖ = 1 := fun {a} ha => by
    simpa using norm_of_sub (x := e a) (y := 1) (by simpa using ha.trans_le r1)
  let U : Subgroup x.Kˣ :=
    { carrier := {u | ‖e u - 1‖ < r}
      one_mem' := by simpa
      mul_mem' := fun {a b} ha hb => by
        change ‖_‖ < r
        rw [Units.val_mul, map_mul, show e a * e b - 1 = (e a - 1) * e b + (e b - 1) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, n1 hb, mul_one]) hb)
      inv_mem' := fun {a} ha => by
        change ‖_‖ < r
        rwa [Units.val_inv_eq_inv_val, map_inv₀, ← one_div, div_sub_one ((map_ne_zero e).2 a.ne_zero), norm_div,
          n1 ha, div_one, norm_sub_rev] }
  refine ⟨Finset.univ.image T, Function.extend T n 0, U, fun τ hτ => ?_,
    isOpen_lt ((h.2.1.comp Units.continuous_val).sub continuous_const).norm continuous_const, fun w hw => ?_⟩
  · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨δ, hδ⟩ := ext_hom τ
    exact ((cont_gal δ).comp h.2.1).congr fun a => by rw [Function.comp, ← hE, hδ]; rfl
  · obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w.2).1
    have := H (up (weilReciprocityMap x w)) (by
      have hw : ‖e (weilReciprocityMap x w) - 1‖ < r := hw
      rw [← hE] at hw; exact hw)
    rw [MonoidHom.comp_apply, du, m1 γ w hγ.symm, hγ] at this
    rw [this, Finset.prod_image iT.injOn]
    exact Finset.prod_congr rfl fun τ _ => by rw [iT.extend_apply]; rfl
end ClassFieldsTheory.LA
end
end
section
namespace ClassFieldsTheory
theorem locAlg (hc : WeilDeligneTheory.CFT) : WeilDeligneTheory.LocAlg := LA.locAlg hc
end ClassFieldsTheory
end
