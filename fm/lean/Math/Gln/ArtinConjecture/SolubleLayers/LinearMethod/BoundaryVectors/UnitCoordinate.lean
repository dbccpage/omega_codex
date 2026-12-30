import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.SeminormBall
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.OverconvergentVectors
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  {F : Model 𝔈 K} {S : Site K E} {𝒱 : Weight N} {f : GG K N → ℂ_[p]}

namespace UnitCoordinate
open OverconvergentVectorExistence
variable {Ψ Φ : GG K N → ℂ_[p]} {k l : GG K N} {W : Set (GG K N)}

variable (K N) in
abbrev cpt₂ : Set (GG K N) := cpt K N ×ˢ cpt K N

instance : CompactSpace (cpt₂ K N) := isCompact_iff_compactSpace.1 isCompact_sq

variable (F) in
def Step (Ψ : GG K N → ℂ_[p]) : Prop := IsLocallyConstant Ψ ∧ Invt F Ψ

theorem Step.comp (h : Step F Ψ) (g : ℂ_[p] → ℂ_[p]) : Step F (g ∘ Ψ) := ⟨h.1.comp g, fun z k => congrArg g (h.2 z k)⟩

theorem Step.comp₂ (h : Step F Ψ) (h' : Step F Φ) (g : ℂ_[p] → ℂ_[p] → ℂ_[p]) : Step F fun k => g (Ψ k) (Φ k) :=
  ⟨h.1.comp₂ h'.1 g, fun z k => congrArg₂ g (h.2 z k) (h'.2 z k)⟩

theorem Step.indicator (h : Step F Ψ) (cl : IsClopen W) (inv : Invt F (· ∈ W)) : Step F (W.indicator Ψ) :=
  ⟨(LocallyConstant.indicator ⟨Ψ, h.1⟩ cl).2, fun z k => by classical simp only [Set.indicator_apply, inv z k, h.2 z k]⟩

theorem mem_unramifiedIntegers_of_norm_le {c} (h : c ∈ unramifiedQuadraticSubfield p) (le : ‖c‖ ≤ 1) : c ∈ W2 p := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, ⟨x.2, (norm_emb unramifiedQuadraticInclusion x).ge.trans le⟩, rfl⟩

theorem norm_char (χ : Kˣ →ₜ* ℂ_[p]ˣ) {g} (h : g ∈ compactSubgroupGL K N) : ‖(χ g.det : ℂ_[p])‖ = 1 := by
  obtain ⟨_, -, -, c⟩ := exists_subgroup_cpt (K := K) (N := N)
  obtain ⟨B, hB⟩ := c.exists_bound_of_continuousOn (f := fun g => (χ g.det : ℂ_[p])) (Continuous.continuousOn (by fun_prop))
  have le {g} (h : g ∈ compactSubgroupGL K N) : ‖(χ g.det : ℂ_[p])‖ ≤ 1 := not_lt.1 fun lt =>
    (pow_unbounded_of_one_lt B lt).elim fun n hn => hn.not_ge (by simpa using hB (g ^ n) (pow_mem h n))
  exact (le h).antisymm (by simpa [inv_le_one₀] using le (inv_mem h))

variable (𝒱)

theorem exists_char : ∃ δ : Kˣ →ₜ* ℂ_[p]ˣ, ∀ g : GL (Fin N) K, coef (flat 𝒱) (fun _ => 1) g = δ g.det := by
  have : Unique (flat 𝒱).d := inferInstanceAs (Unique Unit)
  have ρ (A : Matrix _ _ ℂ_[p]) : (flat 𝒱).ρ A = 1 := (evalMat A).mapMatrix.map_one
  refine ⟨(sm 1 * algHom fun σ => integerWeights 1 σ + (flat 𝒱).shift)⁻¹, fun g => .trans ?_ (congrArg Units.val (map_inv (sm 1 * algHom _) _))⟩
  simp only [coef, one_mul, LocalModelProperties.loc_eq, ρ, ← Pi.one_def, map_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_unique,
    Nat.cast_one, smul_eq_mul, mul_one, LocalModelProperties.det_at, ← algHom_apply, MonoidHom.map_inv]
  rfl

def one : GG K N → ℂ_[p] := prodFn (flat 𝒱) (cpt₂ K N) 1

theorem one_off (h : k ∉ cpt₂ K N) : one 𝒱 k = 0 := by rw [one, prodFn, Set.indicator_of_notMem h]

theorem one_on (h : k ∈ cpt₂ K N) : one 𝒱 k ∈ unramifiedQuadraticSubfield p ∧ ‖one 𝒱 k‖ = 1 := by
  obtain ⟨δ, e⟩ := exists_char (K := K) 𝒱
  have := isRat_loc (K := K) (flat 𝒱) 1
  rw [map_one] at this
  rw [one, prodFn, Set.indicator_of_mem h]
  exact ⟨this _, by rw [e, norm_char δ ((compactSubgroupGL K N).mul_mem h.1 h.2)]⟩

variable (F) in
def T (x : Pt K) : (GG K N → ℂ_[p]) →ₗ[ℂ_[p]] M p (Two N F) := nt F (flat 𝒱) x ∘ₗ .mulRight _ (one 𝒱)

theorem T_apply (x) : T F 𝒱 x Ψ = nt F (flat 𝒱) x (Ψ * one 𝒱) := rfl

theorem Step.good (h : Step F Ψ) (hp : 7 ≤ p) (int : ∀ k, Ψ k ∈ W2 p) : IsGood F (flat 𝒱) (Ψ * one 𝒱) := by
  classical
  obtain ⟨𝔉, -⟩ := exists_frame F hp 𝒱.isLeast.1.choose.pos one_pos
  have a := adm_sq F 𝔉
  have inv : Invt F (Ψ * one 𝒱) := fun z k => by
    simp only [Pi.mul_apply, h.2 z k, one, prodFn, Set.indicator_apply, cen_cancel, cpt₂, a.3 z k]
  refine ⟨mul_mem_coef₂ h.1 (prodFn_mem a.1.2 isCompact_sq _), fun k n => not_imp_comm.1 (one_off 𝒱) (right_ne_zero_of_mul n),
    fun k => mul_mem (int k) ?_, fun z k k' => by simpa only [map_inv, inv_mul_cancel_left] using inv z (k, cen N F z * k')⟩
  by_cases m : k ∈ cpt₂ K N
  exacts [mem_unramifiedIntegers_of_norm_le (one_on 𝒱 m).1 (one_on 𝒱 m).2.le, one_off 𝒱 m ▸ zero_mem _]

theorem Step.exists_cell (h : Step F Ψ) (hp : 7 ≤ p) (m : k ∈ cpt₂ K N) : ∃ 𝔉 : Frame N F, ∀ᶠ j in atTop,
    ∃ W, IsClopen W ∧ Invt F (· ∈ W) ∧ ∀ x, Pos F 𝒱 x →
      ‖T F 𝒱 x (W.indicator Ψ)‖ = ‖Ψ k‖ * ‖nt F (flat 𝒱) x (prodFn (flat 𝒱) (𝔉.U j) 1)‖ := by
  classical
  obtain ⟨𝔉, ev⟩ := shrink F hp 𝒱.isLeast.1.choose.pos
    ((h.1.comp_continuous (f := fun u : GG K N => (k.1 * u.1, u.2 * k.2)) (by fun_prop)).isOpen_fiber (Ψ k))
    fun z => by simpa only [Set.mem_setOf_eq, comp_apply, (cen_comm F z k.1).eq] using h.2 z k
  refine ⟨𝔉, ?_⟩
  filter_upwards [ev, 𝔉.eventually_subgroup] with j sub ⟨U, e, o, c, cp, ce⟩
  have cl : IsClopen {l : GG K N | (k.1⁻¹ * l.1, l.2 * k.2⁻¹) ∈ 𝔉.U j} := IsClopen.preimage ⟨c.isClosed, o⟩ (by fun_prop)
  refine ⟨_, cl, fun z l => propext ?_, fun x hx => ?_⟩
  · simpa [e, (cen_comm F z l.1).eq, mul_assoc] using U.mul_mem_cancel_right (y := (k.1⁻¹ * l.1, k.2 * l.2⁻¹)) (ce z)
  obtain ⟨δ, hδ⟩ := exists_char (K := K) 𝒱
  obtain ⟨m1 : _ ∈ compactSubgroupGL K N, m2 : _ ∈ compactSubgroupGL K N⟩ := m
  have : {l : GG K N | (k.1⁻¹ * l.1, l.2 * k.2⁻¹) ∈ 𝔉.U j}.indicator Ψ * one 𝒱 =
      (Ψ k * δ (k.1 * k.2).det) • fun l => prodFn (flat 𝒱) (𝔉.U j) 1 ((k.1⁻¹, 1) * l * (1, k.2⁻¹)) := funext fun l => by
    obtain ⟨u, rfl⟩ : ∃ u : GG K N, (k.1 * u.1, u.2 * k.2) = l := ⟨(k.1⁻¹ * l.1, l.2 * k.2⁻¹), by simp⟩
    by_cases hu : u ∈ 𝔉.U j
    · have a : k.1 * u.1 ∈ cpt K N := mul_mem m1 (cp hu).1
      have b : u.2 * k.2 ∈ cpt K N := (compactSubgroupGL K N).mul_mem (cp hu).2 m2
      simp [one, prodFn, hδ, hu, a, b, show Ψ (k.1 * u.1, u.2 * k.2) = _ from sub hu]; ring
    · simp [prodFn, hu]
  rw [T_apply, this, map_smul, nt_translate_eq_smul_pull (pos_flat.2 hx) (prodFn_mem o c _), norm_smul, norm_smul, norm_mul,
    norm_char δ (mul_mem m1 m2), norm_char x.χ (by simpa using mul_mem (inv_mem m1) (inv_mem m2)),
    𝔈.norm_pull (Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨F.isUnit_mulMat _ _, F.isUnit_mulMat _ _⟩), mul_one, one_mul]

variable {𝒱}

theorem exists_step (h : IsGood F 𝒱 f) : ∃ Ψ : GG K N → ℂ_[p], Step F Ψ ∧ (∀ k, Ψ k ∈ W2 p) ∧ ∀ k, ‖f k - (Ψ * one (K := K) 𝒱) k‖ < 1 := by
  classical
  have cont : Continuous f := by
    refine Submodule.span_induction ?_ continuous_const (fun _ _ _ _ => .add) (fun c _ _ a => a.const_smul c) h.mem
    have c {Φ : GL (Fin N) K → _} (h : IsCc Φ) : Continuous (coef 𝒱 Φ) :=
      (h.1.continuous.mul ((𝒱.continuous_loc (1 : Kˣ →ₜ* ℂ_[p]ˣ)).comp continuous_inv)).matrix_trace
    rintro _ ⟨_, _, a, b, rfl⟩
    exact (c a).fst'.mul (c b).snd'
  obtain ⟨δ, hδ⟩ := exists_char (K := K) 𝒱
  have c : Continuous fun k : GG K N => f k / δ (k.1 * k.2).det := cont.div (by fun_prop) fun _ => Units.ne_zero _
  have ex (B : Set ℂ_[p]) : ∃ c ∈ W2 p, ∀ d ∈ W2 p, d ∈ B → c ∈ B :=
    (em (∃ d ∈ W2 p, d ∈ B)).elim (fun ⟨d, a, b⟩ => ⟨d, a, fun _ _ _ => b⟩) fun n => ⟨0, zero_mem _, fun d a b => (n ⟨d, a, b⟩).elim⟩
  choose rep int spec using ex
  refine ⟨fun k => rep (Metric.ball (f k / δ (k.1 * k.2).det) 1), ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun k =>
    ((c.tendsto k).eventually_mem (Metric.ball_mem_nhds _ one_pos)).mono fun _ m => congrArg rep (IsUltrametricDist.ball_eq_of_mem m).symm,
    fun z k => by simp only [cen_cancel, invt h z k]⟩, fun _ => int _, fun k => ?_⟩
  by_cases m : k ∈ cpt₂ K N
  · obtain ⟨r, n⟩ := one_on 𝒱 m
    have := mem_ball_iff_norm'.1 (spec _ _ (mem_unramifiedIntegers_of_norm_le (div_mem (mem_unramifiedQuadraticSubfield_and_norm_le (h.int k)).1 r) (by simpa [n] using (mem_unramifiedQuadraticSubfield_and_norm_le (h.int k)).2))
      (Metric.mem_ball_self one_pos))
    rw [div_sub' (norm_ne_zero_iff.1 (ne_zero_of_eq_one n)), norm_div, n, div_one, mul_comm] at this
    rwa [Pi.mul_apply, ← show one 𝒱 k = δ (k.1 * k.2).det by rw [one, prodFn, Set.indicator_of_mem m, hδ]]
  · simp [one_off 𝒱 m, support_subset_iff'.1 h.supp k m]

variable (F)

theorem vec_smul (z : Q2 p) (a : Mat K N) : F.vec (IntermediateField.inclusion F.le z • a) = z • F.vec a :=
  funext fun i => congrFun (F.repr_inclusion_mul z (a i.2.1 i.2.2)) i.1

def toQ : Z2 p →+* Q2 p := (Z2 p).subtype.codRestrict (Q2 p) fun z => z.2.1

theorem cen_mul (z) (g : GL (Fin N) K) : (cen N F z * g).1 = IntermediateField.inclusion F.le (toQ z.1) • g.1 :=
  (Algebra.smul_def (ofUnramifiedQuadraticIntegers F z) g.1).symm

def form (Γ : Matrix (F.Idx N) (F.Idx N) (Q2 p)) (k : GG K N) : ℚ_[p] :=
  Algebra.trace ℚ_[p] (Q2 p) (∑ i, ∑ j, Γ i j * (F.vec k.1.1 i * F.vec k.2.1 j))

theorem continuous_form (Γ) : Continuous (form (N := N) F Γ) := by
  have c (i) := (continuous_apply i).comp ((F.vecHomeo (N := N)).continuous.comp Units.continuous_val)
  exact (Algebra.trace ℚ_[p] (Q2 p)).continuous_of_finiteDimensional.comp <| continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul ((c i).fst'.mul (c j).snd')

theorem invt_form (Γ) : Invt F (form (N := N) F Γ) := fun z k => by
  simp only [form, cen_mul, vec_smul, Pi.smul_apply, smul_mul_smul_comm, ← map_mul, Units.mul_inv, map_one, one_smul]

theorem exists_form_ne (hN : 0 < N) (inv : Invt F (· ∈ W)) (a : k ∈ cpt₂ K N) (b : l ∈ cpt₂ K N) (hk : k ∈ W) (hl : l ∉ W) :
    ∃ Γ, form F Γ k ≠ form F Γ l := by
  contrapose! hl
  have := NeZero.of_pos hN
  have ne (g : GL (Fin N) K) : F.vec g.1 ≠ 0 := fun e => g.ne_zero (F.vec_bijective.1 (e.trans (funext fun i => by simp [Model.vec])))
  obtain ⟨z, e1, e2⟩ := proportional (k := ℚ_[p]) (c := F.vec l.1.1) (d := F.vec l.2.1) (ne k.1) (ne k.2) hl
  rw [← vec_smul, F.vec_bijective.1.eq_iff] at e1 e2
  have z1 : ‖z.1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 (by
    have : ‖l.1.1.det‖ = 1 := b.1.2
    rwa [e1, Matrix.det_smul, norm_mul, show ‖k.1.1.det‖ = 1 from a.1.2, mul_one, Fintype.card_fin, norm_pow] at this)
  obtain ⟨u, rfl⟩ : ∃ u : (Z2 p)ˣ, toQ u.1 = z := ⟨.mkOfMulEqOne ⟨z.1, z.2, z1.le⟩ ⟨z.1⁻¹, inv_mem z.2, by rw [norm_inv, z1, inv_one]⟩
    (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (ne_zero_of_eq_one z1)))), rfl⟩
  rw [← cen_mul, Units.val_inj] at e1 e2
  have := (inv u k).mpr hk
  rwa [← e1, e2, map_inv, inv_mul_cancel_left] at this

def gauge {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V] (L : ℕ → (GG K N → ℂ_[p]) →ₗ[ℂ_[p]] V) :
    Gauge p (cpt₂ K N) where
  Le f r := ∃ Ψ : GG K N → ℂ_[p], Step F Ψ ∧ (∀ k, ‖f k - Ψ k.1‖ ≤ r) ∧ ∀ᶠ n in atTop, ‖L n Ψ‖ ≤ r
  mono := fun ⟨Ψ, s, a, b⟩ le => ⟨Ψ, s, fun k => (a k).trans le, b.mono fun _ => le.trans'⟩
  add := fun ⟨Ψ, s, a, b⟩ ⟨Ψ', s', a', b'⟩ => ⟨Ψ + Ψ', s.comp₂ s' (· + ·), fun k => LocalModelProperties.norm_le_of_add (a k) (a' k) (add_sub_add_comm ..),
    (b.and b').mono fun n h => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h.2)⟩
  smul := fun c ⟨Ψ, s, a, b⟩ => ⟨c • Ψ, s.comp (c * ·), fun k => by grw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, a k],
    b.mono fun n h => by grw [map_smul, norm_smul, h]⟩
  of_norm r0 h := ⟨0, ⟨.const 0, fun _ _ => rfl⟩, fun k => by simpa using h k, by simp [r0]⟩

variable {F} (E)

include E in
theorem exists_cut {x : ℕ → Pt K} (alg : ∀ n, IsAlg (x n).χ) (w : ∀ n σ, 𝒱.low + integerWeights (x n).χ σ = 1) (st : Step F Ψ)
    (le : ∀ l, ‖Ψ l‖ ≤ 1) (h : ∃ r < 1, ∀ᶠ n in atTop, ‖T F 𝒱 (x n) Ψ‖ ≤ r) (cl : IsClopen W) (inv : Invt F (· ∈ W)) :
    ∃ Φ, Step F Φ ∧ (∀ l ∈ cpt₂ K N, ‖W.indicator Ψ l - Φ l‖ < 1) ∧ ∃ r < 1, ∀ᶠ n in atTop, ‖T F 𝒱 (x n) Φ‖ ≤ r := by
  obtain ⟨z, hz⟩ : ∃ z : L.Roots p ℂ_[p], ∀ t, (z.e (.ofAdd t) : ℂ_[p]) = ex 𝔈 t :=
    ⟨.map ⟨𝔈.e, 𝔈.ker⟩ (algebraMap _ ℂ_[p]), fun _ => rfl⟩
  have lc : IsLocallyConstant z.e := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    rw [← map_mul_left_nhds_one, eventually_map]; simpa using z.eventually_eq_one
  obtain ⟨_, -, o, -⟩ := exists_subgroup_cpt (K := K) (N := N)
  have keeps (Γ) : (UnitCoordinate.gauge F fun n => T F 𝒱 (x n)).Keeps z (form F Γ ·.1) := by
    rintro t f r ⟨Φ, s, a, b⟩
    have s' : Step F fun k => z.e (.ofAdd (form F Γ k * t)) :=
      ⟨((lc.comp_continuous (continuous_ofAdd.comp ((continuous_form F Γ).mul_const t))).comp Units.val :),
        fun u k => by simp only [invt_form F Γ u k]⟩
    refine ⟨_, s'.comp₂ s (· * ·), fun k => ?_, b.mono fun n => le_trans ?_⟩
    · rw [← mul_sub, norm_mul, hz, (FarTwistSite.fin_ex (𝔈 := 𝔈) _).norm_eq_one, one_mul]; exact a k
    have e (k) : form F Γ k * t = form F (t • Γ) k := by
      simp only [form, Matrix.smul_apply, smul_mul_assoc, ← Finset.smul_sum, map_smul]; exact mul_comm _ t
    have := norm_normalisedTensor_weil_mul_le (F := F) (alg n) (w n) (f := Φ * one 𝒱) (mul_mem_coef₂ s.1 (prodFn_mem (o.prod o) isCompact_sq _)) (t • Γ)
    simp only [T_apply, Pi.mul_def, hz, e, mul_assoc] at this ⊢
    exact this
  obtain ⟨r, r1, h⟩ := h
  obtain ⟨s, s1, Φ, a, b, c⟩ := Gauge.small_iff.1 <| Gauge.small_indicator E (f := Ψ ∘ Subtype.val)
    (cl.preimage (continuous_subtype_val (p := (· ∈ cpt₂ K N))))
    (fun a ha b hb => (exists_form_ne F 𝒱.isLeast.1.choose.pos inv a.2 b.2 ha hb).elim fun Γ ne =>
      ⟨(form F Γ ·.1), (continuous_form F Γ).comp continuous_subtype_val, ne, keeps Γ⟩) (fun _ => le _)
    (Gauge.small_iff.2 ⟨r, r1, Ψ, st, fun k => by simpa using (norm_nonneg _).trans h.exists.choose_spec, h⟩)
  exact ⟨Φ, a, fun l hl => (b ⟨l, hl⟩).trans_lt s1, s, s1, c⟩

def Below {X V : Type} [Norm V] (x : ℕ → X) (v : X → V) : Prop := ∃ r < 1, ∀ᶠ n in atTop, ‖v (x n)‖ ≤ r

end UnitCoordinate

attribute [local irreducible] nt UnitCoordinate.T UnitCoordinate.one in
open UnitCoordinate OverconvergentVectorExistence in
theorem IsGood.exists_isUnit (hp : 7 ≤ p) (hS : S.IsUniv) (h : IsGood F 𝒱 f) {k} (hk : ‖f k‖ = 1) {A}
    (hA : Interp F 𝒱 S (fun x => nt F 𝒱 x f) A) : ∃ a, IsUnit (A a) := by
  by_contra! non
  obtain ⟨y, far, alg, val⟩ := hS.exists_seq 𝔈 fun _ => 1 - 𝒱.low
  have w (n σ) : 𝒱.low + integerWeights (y n).1.χ σ = 1 := by simp [(alg n).2]
  have pos (n) : Pos F 𝒱 (y n).1 := fun s => ⟨(alg n).1, fun i => (w n _).ge⟩
  have nrm {v : Pt K → M p (Two N F)} {A} (hA : Interp F 𝒱 S (fun x => v x) A) {r : ℝ}
      (h : ∀ᶠ n in atTop, ∀ a, ‖E.val inc (A a) (y n).2‖ ≤ r) : ∀ᶠ n in atTop, ‖v (y n).1‖ ≤ r := by
    have : Nonempty (Pole p (Two N F)) := ⟨⟨1, fun _ => one_pos⟩⟩
    filter_upwards [h, far.eventually hA.val] with n h e
    simp only [e (pos n)] at h
    exact (BoundedContinuousFunction.norm_le_of_nonempty (f := (v (y n).1).toBCF)).2 h
  let sm := Below (V := M p (Two N F)) fun n => (y n).1
  have add {u v w} (a : sm u) (b : sm v) (e : ∀ x, w x = u x + v x) : sm w := by
    obtain ⟨⟨r, r1, a⟩, s, s1, b⟩ := And.intro a b
    exact ⟨_, max_lt r1 s1, (a.and b).mono fun n h => e _ ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h.1 h.2)⟩
  have oc {v} (hv : IsOverconvergentVector F 𝒱 S v) {c : ℂ_[p]} (hc : ‖c‖ < 1) : sm fun x => c • v x := by
    obtain ⟨B, hB⟩ := hv
    obtain ⟨r, r1, hr⟩ := ((tendsto_id (x := 𝓝 (1 : ℝ))).const_mul ‖c‖ |>.eventually_lt_const (u := 1) (by simpa)).exists_gt
    exact ⟨_, hr, (nrm hB ((val _ B _ hB.null.choose_spec).1 r r1)).mono fun n h => by grw [norm_smul, h, id]⟩
  obtain ⟨Ψ, st, int, near⟩ := exists_step h
  have s1 : sm (T F 𝒱 · Ψ) := add (u := (nt F 𝒱 · f)) (((val _ A _ hA.null.choose_spec).2 non).imp fun r h => ⟨h.1, nrm (v := fun x => nt F 𝒱 x f) hA h.2⟩)
    (v := fun x => -(p : ℂ_[p]) • (p : ℂ_[p])⁻¹ • (nt F 𝒱 x f - nt F (flat 𝒱) x (Ψ * one 𝒱)))
    (oc (h.isOC_inv_p_smul_nt_sub hp hS (st.good 𝒱 hp int) near) (c := -p) (by
      rw [norm_neg, LocalModelProperties.norm_p, ← Padic.norm_p]; exact Padic.norm_p_lt_one)) fun x => by
      rw [neg_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 (by omega)), neg_sub, add_sub_cancel, T_apply]
  have sup {Φ} (st : Step F Φ) (lt : ∀ l ∈ cpt₂ K N, ‖Φ l‖ < 1) : sm (T F 𝒱 · Φ) := by
    classical
    obtain ⟨s, hs⟩ := (st.1.comp_continuous (continuous_subtype_val (p := (· ∈ cpt₂ K N)))).range_finite.exists_finset
    have e : Φ * one 𝒱 = ∑ c ∈ s, c • ((fun x => if x = c then 1 else 0) ∘ Φ * one 𝒱) := funext fun l => by
      by_cases m : l ∈ cpt₂ K N
      · simp [(hs (Φ l)).2 ⟨⟨l, m⟩, rfl⟩]
      · simp [one_off 𝒱 m]
    simp only [T_apply, e]
    refine Finset.sum_induction _ (fun g => sm (nt F (flat 𝒱) · g)) (fun g g' a b => add a b fun x => (nt F (flat 𝒱) x).map_add g g') ⟨0, by simp⟩ fun c hc => ?_
    obtain ⟨B, b1, b2⟩ := ((st.comp fun x => if x = c then 1 else 0).good 𝒱 hp fun l => by dsimp; split_ifs <;> simp).isOverconvergentVector_of_isGood hp hS
    obtain ⟨l, e⟩ := (hs c).1 hc
    simp only [map_smul, pos_flat] at b2 ⊢
    exact oc ⟨B, b1, b2⟩ (e ▸ lt l l.2)
  have mk : k ∈ cpt₂ K N := h.supp (norm_ne_zero_iff.1 (ne_zero_of_eq_one hk))
  have unit : ‖Ψ k‖ = 1 := by
    have := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := f k) (y := -(Ψ * one (K := K) 𝒱) k)
      (lt_max_of_lt_left (by rw [hk, ← sub_eq_add_neg]; exact near k))
    simpa [hk, (one_on 𝒱 mk).2] using this.symm
  obtain ⟨𝔉, ev⟩ := st.exists_cell 𝒱 hp mk
  obtain ⟨j, ⟨W, cl, inv, e⟩, big⟩ := (ev.and (𝔉.one_le_norm hS 𝒱)).exists
  obtain ⟨Φ, st', lt, s2⟩ := exists_cut E (x := fun n => (y n).1) (fun n => (alg n).1) w st (fun l => (mem_unramifiedQuadraticSubfield_and_norm_le (int l)).2) s1 cl inv
  obtain ⟨r, r1, hr⟩ : sm (T F 𝒱 · (W.indicator Ψ)) :=
    add (u := fun x => T F 𝒱 x fun l => W.indicator Ψ l - Φ l) (v := (T F 𝒱 · Φ))
      (sup ((st.indicator cl inv).comp₂ st' (· - ·)) lt) s2 fun x => by
      rw [← map_add, ← Pi.sub_def, sub_add_cancel]
  obtain ⟨n, a, b⟩ := (hr.and (far.eventually big)).exists
  rw [e _ (pos n), unit, one_mul] at a
  exact r1.not_ge ((b (pos n)).trans a)


end ArtinSoluble.L.Vec
