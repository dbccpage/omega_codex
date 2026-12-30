import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.CanonicalLift
open Filter Topology Function Bornology
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm.VolumeFormIntegrality
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S A α : Type} [NormedCommRing R] [Algebra (Unr p) R] [cR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [cS : Coef p S] [CommRing A] {m c : ℕ}

variable (K) in
abbrev pows (m : ℕ) : Subgroup Kˣ := (powMonoidHom m).range

variable (K) in
theorem pows_mem (hm : m ≠ 0) : (pows K m : Set Kˣ) ∈ 𝓝 1 := by
  filter_upwards [(Units.continuous_val.tendsto (1 : Kˣ)).eventually (Vec.CoefficientExtension₂.eventually_root p K hm)] with u ⟨y, l, e⟩
  obtain ⟨v, rfl⟩ := Vec.CoefficientExtension₂.lift l
  exact ⟨v, Units.ext e⟩

theorem finite_aux {F : Type} [NormedField F] [ProperSpace F] (w : Fˣ) (hw : ‖w.1‖ < 1) (P : Subgroup Fˣ) (h : (P : Set Fˣ) ∈ 𝓝 1)
    (k : w ∈ P) : Finite (Fˣ ⧸ P) := by
  have := QuotientGroup.discreteTopology (P.isOpen_of_mem_nhds h)
  have w1 : 1 < ‖w⁻¹.1‖ := by simpa [one_lt_inv_iff₀]
  replace k := P.inv_mem k
  generalize w⁻¹ = w at w1 k
  have cp := (Units.isEmbedding_val₀ (G₀ := F)).isInducing.isCompact_preimage' ((isCompact_closedBall 0 ‖w.1‖).diff (Metric.isOpen_ball (x := 0) (ε := 1)))
    fun x h => ⟨.mk0 x fun e => h.2 (by simp [e]), rfl⟩
  refine Set.finite_univ_iff.1 ((cp.image (QuotientGroup.continuous_mk (N := P))).finite_of_discrete.subset fun x _ => ?_)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow x.norm_pos w1
  have pos := zpow_pos w.norm_pos n
  rw [zpow_add_one₀ w.norm_pos.ne'] at h2
  exact ⟨x / w ^ n, by simpa [div_le_iff₀' pos, one_le_div pos] using ⟨h2.le, h1⟩, by simp [(QuotientGroup.eq_one_iff w).2 k]⟩

variable (K) in
theorem finite_pows (hm : m ≠ 0) : Finite (Kˣ ⧸ pows K m) :=
  have := FiniteDimensional.proper ℚ_[p] K
  let ⟨w, h, _⟩ := Vec.CoefficientExtension₂.exists_unif p K
  finite_aux (w ^ m) ((norm_pow w.1 m).trans_lt (pow_lt_one₀ (norm_nonneg _) h hm)) _ (pows_mem K hm) ⟨w, rfl⟩

theorem exists_pow_mem [TopologicalSpace A] (χ : K.fixingSubgroup →ₜ* Aˣ) {P : A → Prop} (h : ∀ᶠ x in 𝓝 1, P x) : ∃ n ≠ 0, ∀ g, P ((χ g).1 ^ n) := by
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  obtain ⟨W, h1, h2, h3⟩ := eventually_nhds_iff.1 (((Units.continuous_val.comp χ.continuous).tendsto' 1 1 (by simp)).eventually h)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h2 h3
  exact ⟨U.toSubgroup.index, Subgroup.index_ne_zero_of_finite, fun g => by simpa using h1 _ (hU (U.toSubgroup.pow_index_mem g))⟩

variable (K) in
abbrev UnitsGroupRing := MonoidAlgebra (Unr p) Kˣ

def ev [Algebra (Unr p) A] (η : Kˣ →* A) : UnitsGroupRing K →ₐ[Unr p] A := MonoidAlgebra.lift _ _ _ η
def gr : Kˣ →* UnitsGroupRing K := MonoidAlgebra.of _ _
@[simp] theorem ev_gr [Algebra (Unr p) A] (η : Kˣ →* A) (x) : ev η (gr x) = η x := MonoidAlgebra.lift_of ..

@[elab_as_elim] theorem ind {P : UnitsGroupRing K → Prop} (s) (add : ∀ a b, P a → P b → P (a + b)) (h : ∀ a x, P (algebraMap (Unr p) _ a * gr x)) : P s :=
  MonoidAlgebra.induction_linear s (by simpa using h 0 1) add fun x a => by simpa [gr] using h a x

theorem ev_mul [Algebra (Unr p) A] (η : Kˣ →* A) (a x) : ev η (algebraMap (Unr p) _ a * gr x) = algebraMap _ _ a * η x := by
  rw [map_mul, ev_gr, AlgHom.commutes]

theorem map_ev [Algebra (Unr p) A] {B : Type} [CommRing B] [Algebra (Unr p) B] (f : A →+* B) {η : Kˣ →* A} {ξ : Kˣ →* B}
    (h : ∀ a, f (algebraMap (Unr p) _ a) = algebraMap _ _ a) (k : ∀ x, f (η x) = ξ x) (s) : f (ev η s) = ev ξ s :=
  ind s (fun _ _ a b => by simp only [map_add, a, b]) fun a x => by rw [ev_mul, ev_mul, map_mul, h, k]

def vl [TopologicalSpace A] (δ : Kˣ →ₜ* Aˣ) : Kˣ →* A := (Units.coeHom A).comp δ.toMonoidHom
@[simp] theorem characterValue_apply [TopologicalSpace A] (δ : Kˣ →ₜ* Aˣ) (x) : vl δ x = δ x := rfl

theorem unr_dvd (k : ℕ) : ∀ᶠ z : ℂ_[p] in 𝓝 0, ∀ a, algebraMap (Unr p) _ a = z → (p : Unr p) ^ k ∣ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [((continuous_id.div_const (p : ℂ_[p])).tendsto' 0 0 (by simp)).eventually ih, Metric.ball_mem_nhds 0 one_pos]
    rintro _ h l a rfl
    obtain ⟨b, rfl⟩ := Tilt.p_dvd_unr (u := a) ((norm_algebraMap' ℂ_[p] a.1).ge.trans_lt (mem_ball_zero_iff.1 l))
    exact pow_succ' (p : Unr p) k ▸ mul_dvd_mul_left _ (h b (by simp [NeZero.ne p]))

theorem eventually_mem (hm : m ≠ 0) {l : Filter α} {s : α → UnitsGroupRing K}
    (h : ∀ ξ : Kˣ →* ℂ_[p], (∀ x, ξ x ^ m = 1) → Tendsto (fun a => ev ξ (s a)) l (𝓝 0)) (J : Ideal (UnitsGroupRing K)) {k : ℕ} (h1 : (p : UnitsGroupRing K) ^ k ∈ J)
    (h2 : ∀ x, gr x ^ m - 1 ∈ J) : ∀ᶠ a in l, s a ∈ J := by
  obtain ⟨Q, _, _, π, sur, ker⟩ : ∃ (Q : Type) (_ : CommGroup Q) (_ : Fintype Q) (π : Kˣ →* Q), Surjective π ∧ ∀ x, π x = 1 ↔ ∃ y, y ^ m = x :=
    ⟨Kˣ ⧸ pows K m, inferInstance, @Fintype.ofFinite _ (finite_pows K hm), QuotientGroup.mk' _, Quot.mk_surjective, QuotientGroup.eq_one_iff⟩
  classical
  obtain ⟨co, hco⟩ : ∃ co : UnitsGroupRing K →ₗ[Unr p] Q → Unr p, ∀ a x q, co (algebraMap (Unr p) _ a * gr x) q = if π x = q then a else 0 :=
    ⟨(MonoidAlgebra.basis Kˣ (Unr p)).constr ℕ fun x q => if π x = q then 1 else 0, fun a x q => by
      rw [← Algebra.smul_def, map_smul, show gr x = MonoidAlgebra.basis Kˣ (Unr p) x from rfl, Module.Basis.constr_basis]; simp⟩
  have lim (g : Q → ℂ_[p]) : Tendsto (fun a => ∑ q, co (s a) q • g q) l (𝓝 0) := by
    have := Fintype.ofFinite (Q →* ℂ_[p]ˣ)
    have top := ((linearIndependent_monoidHom Q ℂ_[p]).comp (Units.coeHom _).comp fun _ _ => (MonoidHom.cancel_left Units.val_injective).1
      ).span_eq_top_of_card_eq_finrank (by simpa using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ_[p])
    have hg := top.ge (Submodule.mem_top (x := g))
    induction hg using Submodule.span_induction with
    | zero => simpa using tendsto_const_nhds
    | add _ _ _ _ a b => simpa [Finset.sum_add_distrib] using a.add b
    | smul z _ _ a => simpa [Finset.mul_sum] using a.const_mul z
    | mem _ k =>
      obtain ⟨ξ, rfl⟩ := k
      refine (h (((Units.coeHom _).comp ξ).comp π) fun x => by rw [← map_pow, MonoidHom.comp_apply, (ker _).2 ⟨x, rfl⟩, map_one]).congr fun a => ?_
      refine ind (s a) (fun _ _ a b => by simp only [map_add, a, b, Pi.add_apply, add_smul, Finset.sum_add_distrib]) fun a x => ?_
      simp only [ev_mul, hco, ite_smul]; simp [Algebra.smul_def]
  filter_upwards [eventually_all.2 fun q => (lim (Pi.single q 1)).eventually (unr_dvd k)] with a ha
  choose σ hσ using sur
  refine (J.sub_mem_iff_left (y := ∑ q, co (s a) q • gr (σ q)) (sum_mem fun q _ => ?_)).1 (ind (s a) (fun _ _ a b => ?_) fun a x => ?_)
  · obtain ⟨b, e⟩ := ha q (co (s a) q) (by simp [Pi.single_apply, Algebra.smul_def])
    rw [e, mul_smul, Algebra.smul_def, map_pow, map_natCast]; exact J.mul_mem_right _ h1
  · simpa only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm] using J.add_mem a b
  · obtain ⟨y, e⟩ := (ker (x / σ (π x))).1 (by simp [hσ])
    simp only [hco, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    convert J.mul_mem_left (algebraMap _ _ a * gr (σ (π x))) (h2 y) using 1
    rw [← map_pow, e, mul_sub_one, mul_assoc, ← gr.map_mul, mul_div_cancel, Algebra.smul_def]

def Lev (m : ℕ) (η : Kˣ →* R) : Prop := ∃ r : ℝ, r < 1 ∧ ∀ x, ‖η x ^ m - 1‖ ≤ r

variable {η : Kˣ →* R} {δ : Kˣ →ₜ* Rˣ}

theorem gal_pow (h : IsGal δ) {P : R → Prop} (k : ∀ᶠ x in 𝓝 1, P x) : ∀ᶠ n : ℕ in atTop, ∀ x, P ((δ x).1 ^ n.factorial) := by
  obtain ⟨χ, h⟩ := h
  obtain ⟨m, m0, hm⟩ := exists_pow_mem χ k
  refine eventually_atTop.2 ⟨m, fun n le => recip_surjective.forall.2 fun w => ?_⟩
  obtain ⟨i, e⟩ := Nat.dvd_factorial m0.bot_lt le
  simpa only [e, pow_mul', map_pow, h, Units.val_pow_eq_pow_val] using hm (weilToGalois w ^ i)

theorem gal_lev (h : IsGal δ) : ∀ᶠ n : ℕ in atTop, Lev n.factorial (vl δ) :=
  (gal_pow h (eventually_norm_sub_lt 1 one_half_pos)).mono fun _ h => ⟨_, one_half_lt_one, fun x => (h x).le⟩

theorem Lev.small (h : Lev m η) {ε : ℝ} (hε : 0 < ε) : ∃ i : ℕ, ∀ x, ‖η x ^ (m * p ^ i) - 1‖ < ε := by
  have := cR.ultra
  obtain ⟨r, r1, hp, h⟩ : ∃ r : ℝ, r < 1 ∧ ‖(p : R)‖ ≤ r ∧ ∀ x, ‖η x ^ m - 1‖ ≤ r :=
    let ⟨r, a, b⟩ := h; ⟨_, max_lt a cR.norm_p, le_sup_right, fun x => le_sup_of_le_left (b x)⟩
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hε r1
  refine ⟨i, fun x => hi.trans_le' ?_⟩
  clear hi
  rw [pow_mul]
  induction i with
  | zero => simpa using (h x).trans r1.le
  | succ i ih =>
    have a := Pow.pow_sub_one_le r1.le (h x) (p ^ i)
    rw [pow_succ, pow_mul, pow_succ']
    exact Pow.add_le ((Pow.pow_sub_linear (a.trans r1.le) p).trans ((sq _).trans_le (mul_le_mul a ih (norm_nonneg _) ((norm_nonneg _).trans a))))
      (norm_mul_le_of_le hp ih) (by simp)

theorem Lev.bdd (h : Lev m η) (hm : m ≠ 0) : ∃ M, ∀ s, ‖ev η s‖ ≤ M := by
  have := cR.ultra
  have := finite_pows K hm
  obtain ⟨r, r1, h⟩ := h
  obtain ⟨M, hM⟩ := Finite.exists_le fun q : Kˣ ⧸ pows K m => ‖η q.out‖
  refine ⟨M, fun s => ind s (fun _ _ a b => Pow.add_le a b (map_add ..)) fun a x => ?_⟩
  obtain ⟨y, e : y ^ m = _⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : Kˣ ⧸ pows K m))
  have := Pow.unit_mul_le ((h y).trans r1.le) (hM x)
  rw [← map_pow, e, ← map_mul, inv_mul_cancel_comm] at this
  rw [ev_mul, ← one_mul M]; exact norm_mul_le_of_le (cR.norm_le a) this

theorem Lev.tendsto (h : Lev m η) (hm : m ≠ 0) {l : Filter α} {s : α → UnitsGroupRing K}
    (k : ∀ (i : ℕ) (ξ : Kˣ →* ℂ_[p]), (∀ x, ξ x ^ (m * p ^ i) = 1) → Tendsto (fun a => ev ξ (s a)) l (𝓝 0)) :
    Tendsto (fun a => ev η (s a)) l (𝓝 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => by
  have := cR.ultra
  obtain ⟨M, hM⟩ := h.bdd hm
  obtain ⟨ρ, ρ0, hρ⟩ := exists_pos_mul_lt hε M
  obtain ⟨i, hi⟩ := h.small ρ0
  obtain ⟨j, hj⟩ := (NormedAddGroup.tendsto_nhds_zero.1 (tendsto_pow_atTop_nhds_zero_of_norm_lt_one cR.norm_p) ρ ρ0).exists
  have key (s) (h : ‖ev η s‖ < ρ) (t) : ‖ev η (t * s)‖ ≤ M * ρ := by rw [map_mul]; exact norm_mul_le_of_le (hM t) h.le
  refine (eventually_mem (mul_ne_zero hm (NeZero.ne _)) (k i) (k := j)
    { carrier := {s | ∀ t, ‖ev η (t * s)‖ ≤ M * ρ}
      zero_mem' := key 0 (by simpa)
      add_mem' := fun a b t => Pow.add_le (a t) (b t) (by rw [mul_add, map_add])
      smul_mem' := fun a s h t => by simpa only [smul_eq_mul, mul_assoc] using h (t * a) }
    (key _ (by simpa)) fun x => key _ (by simpa using hi x)).mono fun a h => hρ.trans_le' (by simpa using h 1)

theorem Lev.gal (h : Lev m η) (hm : m ≠ 0) : ∃ δ : Kˣ →ₜ* Rˣ, IsGal δ ∧ vl δ = η := by
  have := cR.ultra
  have := cR.complete
  have cont : Continuous η := continuous_of_tendsto_nhds_one η (Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨i, hi⟩ := h.small hε
    filter_upwards [pows_mem K (mul_ne_zero hm (NeZero.ne (p ^ i)))]
    rintro _ ⟨x, rfl⟩; simpa [dist_eq_norm] using hi x)
  have tb : TotallyBounded (Set.range η) := Metric.totallyBounded_iff.2 fun ε hε => by
    obtain ⟨M, hM⟩ := h.bdd hm
    obtain ⟨ρ, ρ0, hρ⟩ := exists_pos_mul_lt hε M
    obtain ⟨i, hi⟩ := h.small ρ0
    have := finite_pows K (mul_ne_zero hm (NeZero.ne (p ^ i)))
    generalize m * p ^ i = n at hi this
    refine ⟨_, Set.finite_range fun q : Kˣ ⧸ pows K n => η q.out, Set.range_subset_iff.2 fun x => Set.mem_biUnion ⟨x, rfl⟩ ?_⟩
    obtain ⟨y, e : y ^ n = _⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : Kˣ ⧸ pows K n))
    have := (norm_mul_le_of_le (hM (gr (x : Kˣ ⧸ pows K n).out)) (hi y).le).trans_lt hρ
    rwa [ev_gr, ← map_pow, e, mul_sub_one, ← map_mul, mul_inv_cancel_left, ← dist_eq_norm] at this
  let G := (MonoidHom.mrange η).topologicalClosure.units
  have : CompactSpace G := isCompact_iff_compactSpace.1 (Submonoid.units_isCompact (tb.closure.isCompact_of_isClosed isClosed_closure))
  have : TotallyDisconnectedSpace Rˣ := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have c' : Continuous η.toHomUnits := Units.continuous_iff.2 ⟨cont, cont.comp continuous_inv⟩
  obtain ⟨χ, e⟩ := onUnits_surjective (K := K) (G := G)
    ⟨η.toHomUnits.codRestrict G fun x => ⟨subset_closure ⟨x, rfl⟩, subset_closure ⟨x⁻¹, rfl⟩⟩, c'.subtype_mk _⟩
  exact ⟨⟨_, c'⟩, ⟨.comp ⟨G.subtype, continuous_subtype_val⟩ χ, fun w => show (χ (weilToGalois w)).1 = _ by rw [← onUnits_recip, e]; rfl⟩, rfl⟩

end ArtinSoluble.L.Blk.BlockVolumeForm.VolumeFormIntegrality
