import Gln.GaussianModel.ArthurParameters.BaseChange.Orbits
import Gln.GaussianModel.ArthurParameters.BaseChange.FiniteRankProjection
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.Defs
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Shift

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place arch)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v : Place E}
open Arithmetic
open scoped InnerProductSpace CompactlySupported

theorem Acts.isSmooth {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] [LocallyCompactSpace Γ]
    [SecondCountableTopology Γ] {ν : Measure Γ} [ν.IsHaarMeasure] {π : Γ →* H ≃ₗᵢ[ℂ] H} [IsCont π] {φ f} (h : Acts φ (conv π ν f) 1) (one : ∀ k, ‖φ k‖ = 1) :
    IsSmooth π φ := fun ε pos => by
  obtain ⟨N, h⟩ := Metric.tendsto_atTop.1 h (ε / 3) (by positivity)
  filter_upwards [eventually_conv π ν f (ε := ε / 3) (by positivity), (Finset.range N).eventually_all.2 fun k _ => isSmooth_const π (φ k) ε pos] with g p q k
  refine (k.lt_or_ge N).elim (fun lt => q k (by simpa) 0) fun le => ?_
  have a : dist (conv π ν f (φ k)) (φ k) < ε / 3 := by simpa [dist_eq_norm] using h k le
  have b := dist_triangle4 (π g (φ k)) (π g (conv π ν f (φ k))) (conv π ν f (φ k)) (φ k)
  specialize p (φ k)
  rw [← dist_eq_norm] at p ⊢
  rw [(π g).dist_map, dist_comm (φ k)] at b
  rw [one] at p
  linarith

theorem star_proj {Γ : Type} [Group Γ] (π : Γ →* H ≃ₗᵢ[ℂ] H) (I) : star (proj π I) = proj π I := isSelfAdjoint_starProjection _
theorem star_op {Γ : Type} [Group Γ] (π : Γ →* H ≃ₗᵢ[ℂ] H) (g) : star (op π g) = op π g⁻¹ :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun _ _ => (inner_rep ..).trans (by rw [inv_inv]; rfl)).symm

theorem proj_sup {Γ T Q : Type} [Group Γ] [Group T] [Fintype Q] [Nonempty Q] {π : Γ →* H ≃ₗᵢ[ℂ] H} {I : Subgroup Γ} {Z : Subgroup T} (t : T →* Γ)
    (normal : ∀ u, ∀ k ∈ I, (t u)⁻¹ * k * t u ∈ I) (le : ∀ u ∈ Z, t u ∈ I) {s : Q → T} (perm : ∀ u, ∃ σ : Equiv.Perm Q, ∀ q, (s (σ q))⁻¹ * (u * s q) ∈ Z) {x}
    (fix : x ∈ fixed π I) : proj π (I ⊔ t.range) x = (Fintype.card Q : ℂ)⁻¹ • ∑ q, π (t (s q)) x := by
  have same {g h} (m : g⁻¹ * h ∈ I) : π h x = π g x := (π g).symm_apply_eq.1 (by simpa using fix _ m)
  let _ : MulAction Γ H := { smul g y := π g y, one_smul y := congr($(map_one π) y), mul_smul a b y := congr($(map_mul π a b) y) }
  have : I ⊔ t.range ≤ MulAction.stabilizer _ (∑ q, π (t (s q)) x) := sup_le
    (fun k m => (map_sum (π k) ..).trans (Finset.sum_congr rfl fun q _ => (congr($(map_mul π k _) x)).symm.trans (same (mul_assoc _ k _ ▸ normal (s q) k m)))) fun k ⟨u, e⟩ =>
      let ⟨σ, m⟩ := perm u
      (map_sum (π k) ..).trans (Fintype.sum_equiv σ _ _ fun q => by simpa using @same (t (s (σ q))) (k * t (s q)) (by simpa [e] using le _ (m q)))
  rw [← proj_eq_self (π := π) (I := I ⊔ t.range) (x := ∑ q, _) |>.2 fun _ m => this m]
  simp [fun u => proj_rep (π := π) (I := I ⊔ t.range) (Subgroup.mem_sup_right ⟨u, rfl⟩), ← Nat.cast_smul_eq_nsmul ℂ]

theorem commute_coset {Γ : Type} [Group Γ] {π : Γ →* H ≃ₗᵢ[ℂ] H} {B} (c : ∀ g, Commute (op π g) B) (I g) : Commute (coset π I g) B :=
  have := commute_proj (I := I) fun g _ => c g; (this.mul_left (c g)).mul_left this

instance : LocallyCompactSpace (RealGroup G E) :=
  (Function.LeftInverse.isClosedEmbedding (toReal_ofReal G) (continuous_toReal G) (continuous_ofReal G (E := E))).locallyCompactSpace

instance : SecondCountableTopology (RealGroup G E) :=
  (Function.LeftInverse.isEmbedding (toReal_ofReal G) (continuous_toReal G) (continuous_ofReal G (E := E))).secondCountableTopology

theorem real_place (x) : toReal G E (G.place v x) = 1 := Subtype.ext (arch_matrixAt x.1)

open Classical in
variable {G} in
def IsLevel.toLevel {L} (h : IsLevel G v L) : Level (G.points 𝔸[E]) (RealGroup G E) where
  real := toReal G E
  inc := ofReal G E
  continuous_real := continuous_toReal G
  continuous_inc := continuous_ofReal G
  real_inc := toReal_ofReal G
  commute {g} e r := Subtype.ext (ext_adeles (congrArg Subtype.val (show toReal G E (g * ofReal G E r) = toReal G E (ofReal G E r * g) by simp [e]))
    fun u => congrArg Subtype.val (show G.component u (g * ofReal G E r) = G.component u (ofReal G E r * g) by simp))
  L := L
  isOpen := h.isOpen
  inc_mem := h.real
  isCompact := (G.isClosedEmbedding_points.isCompact_preimage (GaussianFoundations.Ideles.isCompact_cube (K := E) (r := 1)).matrix).of_isClosed_subset
    ((L.isClosed_of_isOpen h.isOpen).inter (isClosed_singleton.preimage (continuous_toReal G))) fun g m a b => by
      have e : arch (g.1 a b) = (1 : Matrix n n _) a b := congr($(show toReal G E g = 1 from m.2).1 a b)
      refine ⟨?_, fun u => GaussianFoundations.Ideles.mem_integers.1 ((G.mem_integral_iff u).1 (h.integral g m.1 u) a b)⟩
      rw [e, Matrix.one_apply]
      split_ifs
      all_goals simp [Prod.norm_def, pi_norm_le_iff_of_nonneg]

variable (v) in
structure Tamed {R : Type} [Group R] [TopologicalSpace R] (S : Level (G.points 𝔸[E]) R) : Prop where
  real (x) : S.real (G.place v x) = 1
  component : ∀ g ∈ S.L, G.component v g ∈ radical G v
  place : ∀ x ∈ radical G v, G.place v x ∈ S.L

namespace Tamed
variable {G} {R : Type} [Group R] [TopologicalSpace R] {S : Level (G.points 𝔸[E]) R} (h : Tamed G v S) (ℓ : Tame v) (π : G.points 𝔸[E] →* H ≃ₗᵢ[ℂ] H)
include h

theorem place_mem {x} (m : x ∈ radical G v) : G.place v x ∈ S.K := ⟨h.place x m, h.real x⟩

def away (_ : Tamed G v S) := S.K ⊓ (G.component v).ker

theorem commute_away (g) : Commute (op (π.comp (G.place v)) g) (proj π h.away) := (commute_proj (I := h.away) fun _ m => (G.commute_place v m.2 g).map (op π)).symm

theorem exists_away {k} (m : k ∈ S.K) : ∃ l ∈ h.away, ∀ x ∈ fixed (π.comp (G.place v)) (iwahori G ℓ), π k x = π l x :=
  have r := inv_mem (h.component k m.1)
  ⟨_, ⟨S.K.mul_mem m (h.place_mem r), by simp⟩, fun _ e => by rw [map_mul]; exact congrArg (π k) (e _ (Subgroup.mem_sup_left r)).symm⟩

theorem commute_level (g) : Commute (proj π S.K) (coset (π.comp (G.place v)) (iwahori G ℓ) g) := by
  have e : proj π S.K * proj (π.comp (G.place v)) (iwahori G ℓ) = proj π h.away * proj (π.comp (G.place v)) (iwahori G ℓ) :=
    ContinuousLinearMap.ext fun x => (proj_proj_of_le (J := h.away) inf_le_left _).symm.trans (proj_eq_self.2 fun k m =>
      let ⟨l, m, e⟩ := h.exists_away ℓ π m
      (e _ fun g k => (DFunLike.congr_fun (h.commute_away π g).eq _).trans (congrArg (proj π h.away) (proj_mem (π.comp (G.place v)) _ x g k))).trans (proj_mem π _ _ l m))
  have f := congrArg star e
  simp only [star_mul, star_proj] at f
  have c := (commute_coset (h.commute_away π) (iwahori G ℓ) g).symm.eq
  rwa [coset, mul_assoc _ _ (proj π h.away), ← f, ← mul_assoc, ← mul_assoc, ← e] at c

variable [IsTopologicalGroup R] [T2Space R] [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R] [SecondCountableTopology R]
  (ρ : Measure R) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant] [IsCont π] {ψ : C_c(R, ℝ)} {χ : ι → ℂˣ}

variable {ℓ π ρ} in
theorem isolated (d : Damps ρ ψ) (tight : ∀ φ, IsSmooth π φ → IsEigen G ℓ (π.comp (G.place v)) χ φ → ¬IsNull φ)
    (thin : ∃ D : Set ℂ, D.Countable ∧ ∀ χ, (∃ φ, IsSmooth π φ ∧ IsEigen G ℓ (π.comp (G.place v)) χ φ) → Thin C D χ) :
    Isolated G ℓ (π.comp (G.place v)) χ (S.smooth ρ π ψ) :=
  have s {φ} (a : Acts φ (S.smooth ρ π ψ) 1) := Acts.isSmooth (S.conv_test_one (G.haar E) ρ π ψ ▸ a)
  ⟨S.isPositive_smooth π d, S.norm_smooth π d,
    fun g => (commute_coset (π := π.comp (G.place v)) (fun g => S.commute_op ρ π ψ (h.real g)) _ g).symm.mul_left (h.commute_level ℓ π g),
    fun φ e a => tight φ (s a e.1) e, thin.imp fun _ t => ⟨t.1, fun χ φ e a => t.2 χ ⟨φ, s a e.1, e⟩⟩⟩

theorem exists_test {x} (ne : x ≠ 0) (e : ∀ μ, Contracts C μ → shift G ℓ (π.comp (G.place v)) μ x = (char μ χ).1 • x) (small : ∀ g ∈ h.away, ‖π g x - x‖ ≤ ‖x‖ / 2) :
    ∃ ψ φ, Damps ρ ψ ∧ IsEigen G ℓ (π.comp (G.place v)) χ φ ∧ Acts φ (S.smooth ρ π ψ) 1 := by
  have fix : x ∈ fixed (π.comp (G.place v)) (iwahori G ℓ) := by
    rw [← Submodule.smul_mem_iff _ (char C.reg χ).ne_zero, ← e _ C.A_reg_pos, shift, _root_.smul_apply, coset_apply]
    exact Submodule.smul_mem _ _ (proj_mem _ _ _)
  let W := eigenvectors G ℓ (π.comp (G.place v)) χ (proj π S.K)
  have : CompleteSpace W := IsClosed.completeSpace_coe (hs := .and (isClosed_eq (by fun_prop) continuous_id) (by
    simp only [Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)))
  have keep {B : H →L[ℂ] H} (c : ∀ g, Commute (coset (π.comp (G.place v)) (iwahori G ℓ) g) B) {μ x} (e : shift G ℓ (π.comp (G.place v)) μ x = (char μ χ).1 • x) :
      shift G ℓ (π.comp (G.place v)) μ (B x) = (char μ χ).1 • B x := (DFunLike.congr_fun ((c _).smul_left _).eq x).trans ((congrArg B e).trans (map_smul ..))
  obtain ⟨ψ, φ, d, one, mem, acts⟩ := exists_damps (π.comp S.inc) ρ W (fun f y m =>
    ⟨(DFunLike.congr_fun (S.smooth_eq ρ π f) y).symm.trans (congrArg (conv _ ρ f) m.1),
      fun μ p => keep (commute_coset (π := π.comp (G.place v)) (fun g => S.commute_op ρ π f (h.real g)) _) (m.2 μ p)⟩) (x := proj π S.K x)
    ⟨proj_proj x, fun μ p => keep (fun g => (h.commute_level ℓ π g).symm) (e μ p)⟩
    (S.proj_ne_zero π ne fun k m => let ⟨l, m, e⟩ := h.exists_away ℓ π m; e x fix ▸ small l m)
  exact ⟨ψ, φ, d, ⟨one, fun μ p => by simp [(mem _).2 μ p]⟩, acts.congr fun k => by simp [Level.smooth, (mem k).1]⟩

end Tamed

theorem mem_trivial {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R]
    [SecondCountableTopology R] (ℓ : Tame v) (S : Level (G.points 𝔸[E]) R) (ρ : Measure R) [ρ.IsHaarMeasure] {π : _ →* H ≃ₗᵢ[ℂ] H} [IsCont π] {χ : ι → ℂˣ}
    (e : ∀ i, (χ i).1 = v.asIdeal.absNorm ^ ℓ.d) {x} (fix : ∀ g, π g x = x) {ψ : C_c(R, ℝ)} (one : ∫ r, ψ r ∂ρ = 1) :
    x ∈ eigenvectors G ℓ (π.comp (G.place v)) χ (S.smooth ρ π ψ) := by
  refine ⟨by simp [Level.smooth, proj_eq_self.2 fun g _ => fix g, conv_apply, fix, integral_smul_const, one], fun μ _ => ?_⟩
  have ne : (v.asIdeal.absNorm : ℂ) ^ ℓ.d ≠ 0 := mod_cast pow_ne_zero _ (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_bot
  simp [shift, coset_apply, (proj_eq_self (π := π.comp (G.place v))).2 fun _ _ => fix _, fix, char, e]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.induction <;> simp [zpow_add₀ ne, *]

variable (v) in
def Tame.whole : Tame v where
  S := (Units.map (Valued.v : Valuation (v.adicCompletion E) _).toMonoidHom).ker
  unit _ e := congr($(MonoidHom.mem_ker.1 e).1)
  ϖ := (disc v).τ
  d := 1
  pos := one_pos
  val := disc_τ v

theorem Tame.mem_whole {s} : s ∈ (whole v).S ↔ Valued.v s.1 = 1 := Units.ext_iff

theorem toral_mem_of_near {z : ι → (v.adicCompletion E)ˣ} (h : ∀ i, Valued.v ((z i).1 - 1) < 1) : toral G z ∈ radical G v := by
  obtain ⟨y, e, f⟩ := KatoIdentity.exists_affTorus G (z := z) fun i => by simpa using Valued.v.map_one_add_of_lt (h i)
  exact Set.mem_of_eq_of_mem (s := G.ProUnipotentIwahori (disc v)) e.symm ((G.affTorus_mem_proUnipotentIwahori _).2 fun i => pow_one (disc v).t ▸ ((disc v).map_mem_iff 1).1
    (KatoIdentity.mem_pow_iff.2 ((WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 (by rw [← WithZero.exp_add]; simpa [f] using h i))))

theorem conj_mem_radical_of_unit {z : ι → (v.adicCompletion E)ˣ} (h : ∀ i, Valued.v (z i).1 = 1) {k} (m : k ∈ radical G v) :
    (toral G z)⁻¹ * k * toral G z ∈ radical G v := G.conj_mem_proUnipotentIwahori _ (inv_mem (KatoIdentity.torus_mem_I G h)) m

set_option maxHeartbeats 800000 in
theorem exists_average (w : Place F) : ∃ (Q : Type) (_ : Fintype Q) (s : Q → ι → (w.adicCompletion F)ˣ) (c : ℂ), (∀ q i, Valued.v (s q i).1 = 1) ∧
    ∀ {E : Type} [Field E] [NumberField E] {v : Place E} (ℓ : Tame v) (N : (w.adicCompletion F)ˣ →* (v.adicCompletion E)ˣ), ℓ.S = (Tame.whole w).S.map N →
      (∀ x, Valued.v (x.1 - 1) < 1 → Valued.v ((N x).1 - 1) < 1) → ∀ {R : Type} [Group R] [TopologicalSpace R] {S : Level _ R}, Tamed G v S →
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : G.points 𝔸[E] →* H ≃ₗᵢ[ℂ] H) (μ), proj π S.K * shift G ℓ (π.comp (G.place v)) μ * proj π S.K =
        ((v.asIdeal.absNorm : ℂ) ^ ℓ.d) ^ (∑ i, μ i) • c • ∑ q, coset π S.K (G.place v (toral G (N ∘ s q * (ℓ.ϖ ^ μ ·)))) := by
  have : CompactSpace (Tame.whole w).S := isCompact_iff_compactSpace.1 (by
    convert isCompact_range (Continuous.units_map (w.adicCompletionIntegers F).subtype.toMonoidHom continuous_subtype_val)
    refine Set.ext fun s => Tame.mem_whole.trans ⟨fun e => ⟨⟨⟨s, e.le⟩, ⟨s⁻¹.1, (Tame.mem_whole.1 (inv_mem (Tame.mem_whole.2 e))).le⟩, Subtype.ext s.mul_inv, Subtype.ext s.inv_mul⟩, rfl⟩, ?_⟩
    rintro ⟨u, rfl⟩
    exact (Valuation.valuationSubring.integers Valued.v).valuation_unit u)
  let Z : Subgroup (ι → (Tame.whole w).S) := .pi .univ fun _ => (GaussianFoundations.Ideles.near (w.adicCompletion F) one_pos).1.subgroupOf _
  have := Z.quotient_finite_of_isOpen (isOpen_set_pi Set.finite_univ fun _ _ => (OpenSubgroup.isOpen _).preimage continuous_subtype_val)
  obtain ⟨Q, _, _, s, perm⟩ : ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (s : Q → ι → (Tame.whole w).S), ∀ u, ∃ σ : Equiv.Perm Q, ∀ q, (s (σ q))⁻¹ * (u * s q) ∈ Z :=
    ⟨_ ⧸ Z, .ofFinite _, inferInstance, (·.out), fun u => ⟨MulAction.toPerm u, fun q => QuotientGroup.eq.1 (by simp [← MulAction.Quotient.mk_smul_out Z u q])⟩⟩
  refine ⟨Q × Q, inferInstance, fun q i => (s q.2 i)⁻¹ * s q.1 i, (Fintype.card Q : ℂ)⁻¹ * (Fintype.card Q : ℂ)⁻¹,
    fun q i => Tame.mem_whole.1 ((s q.2 i)⁻¹ * s q.1 i).2, ?_⟩
  intro E _ _ v ℓ N eq near R _ _ S h H _ _ _ π μ
  let t := (toral G).comp ((N.comp (Tame.whole w).S.subtype).compLeft ι)
  have e : proj (π.comp (G.place v)) (iwahori G ℓ) * proj π S.K = (Fintype.card Q : ℂ)⁻¹ • ∑ q, op π (G.place v (t (s q))) * proj π S.K := by
    ext x
    have fix : proj π S.K x ∈ fixed (π.comp (G.place v)) (radical G v) := fun _ m => proj_mem π _ x _ (h.place_mem m)
    suffices ∀ (π : _ →* H ≃ₗᵢ[ℂ] H), ∀ x ∈ fixed π (radical G v), proj π (iwahori G ℓ) x = (Fintype.card Q : ℂ)⁻¹ • ∑ q, π (t (s q)) x by simpa using this _ _ fix
    intro π x fix
    have mem (u : ι → (Tame.whole w).S) (i) : N (u i) ∈ ℓ.S := eq ▸ ⟨_, (u i).2, rfl⟩
    have ht (u : ι → (Tame.whole w).S) : t u = toral G fun i => N (u i) := rfl
    have : (Subgroup.pi .univ fun _ => ℓ.S).map (toral G) = t.range := by
      refine le_antisymm ?_ fun _ ⟨u, e⟩ => ⟨fun i => N (u i), fun i _ => mem u i, (ht u).symm.trans e⟩
      rintro _ ⟨z, m, rfl⟩
      choose u hu e using fun i => eq.le (m i trivial)
      exact ⟨fun i => ⟨u i, hu i⟩, (ht _).trans (congrArg (toral G) (funext e))⟩
    rw [iwahori, this]
    refine proj_sup (Z := Z) (I := radical G v) (π := π) t (fun u k m => ?_) (fun u m => ?_) perm fix <;> rw [ht]
    · exact conj_mem_radical_of_unit G (fun i => ℓ.unit _ (mem u i)) m
    exact toral_mem_of_near G fun i => near _ (Valued.toNormedField.norm_lt_one_iff.1 (m i trivial).2)
  have f := congrArg star e
  simp only [star_mul, star_proj, star_smul, star_sum, star_op, star_inv₀, star_natCast] at f
  rw [shift, mul_smul_comm, smul_mul_assoc, coset, ← mul_assoc, mul_assoc, e, ← mul_assoc, f]
  simp only [smul_mul_assoc, mul_smul_comm, mul_smul]
  simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  congr! 5 with q _ p _
  rw [show toral G (_ * _) = (t (s p))⁻¹ * toral G (ℓ.ϖ ^ μ ·) * t (s q) by
    simp only [t, MonoidHom.comp_apply, ← map_inv (toral G), ← map_mul (toral G)]; exact congrArg _ (funext (by simp [mul_right_comm]))]
  simp only [coset, map_mul, map_inv (G.place v), mul_assoc]; rfl

end ArthurParameters.Change
