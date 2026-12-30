import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.OrthonormalBases
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionRules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.TrivialZeros
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology IsUltrametricDist
open ArtinSoluble.C.Rec (Pole)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K) (s : Bool)
  {O B C V A G : Type} [CommRing O] [Ring B] [Algebra O B] [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [IsUltrametricDist C]
  [NormedAddCommGroup V] [NormedSpace C V] [NormedSpace ℂ_[p] V] [IsScalarTower ℂ_[p] C V] [CompleteSpace V] [IsUltrametricDist V]
  [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [CompleteSpace A] [IsUltrametricDist A]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (j : O →+* C) (χ : Chars G C)

def fam (w : GL (Fin N) K → C) (φ : GL (Fin N) K → B) (l : B →ₗ[O] O) (x : GL (Fin N) K) : C := w x * j (l (φ x))

structure Good (Φ : (B →ₗ[O] O) → GL (Fin N) K → C) : Prop where
  pure : ∃ w φ, Φ = fam j w φ
  und : ∃ h c, ∀ l, Under (doms N K s h) c (Φ l)

variable (p B A) in
structure Dat (P : Type) where
  ok : Ok p j
  b : PadicOrthonormalBasis p O B
  adicCompletionLimits₂ : Diag.IsPadicallyComplete p B
  sep : ∀ v : B, (∀ n : ℕ, (p : B) ^ n ∣ v) → v = 0
  M : ℝ
  Y : (G → P → B) →ₛₗ[j] A
  ζ : P → B →ₛₗ[j] A
  Y_le : ∀ t, ‖Y t‖ ≤ M
  ζ_le : ∀ α v, ‖ζ α v‖ ≤ M
  rep : ∀ (I : Type) (e : I → C) (ℓ : I → C → O), (∀ i, ‖e i‖ ≤ 1) → (∀ i, Frm j (ℓ i)) → (∀ y, ‖y‖ ≤ 1 → HasSum (fun i => j (ℓ i y) * e i) y) →
    ∀ u : C, ‖u‖ ≤ 1 → ∀ α v, HasSum (fun i => e i • Y fun c β => ℓ i (χ c * u) • Set.indicator {α} (fun _ => v) β) (u • ζ α v)

def co (b : PadicOrthonormalBasis p O B) (Φ : (B →ₗ[O] O) → GL (Fin N) K → C) (k : Pole p (F.Idx N) × b.I) : C := tt F s (Φ (b.l k.2)) k.1

def mvF (ψ : Kˣ →ₜ* G) (g h : GL (Fin N) K) (f : GL (Fin N) K → C) : GL (Fin N) K → C := (χ (ψ (g * h).det⁻¹)).val • fun x => f (g⁻¹ * x * h⁻¹)

def Eqv (ψ : Kˣ →ₜ* G) (J : Subgroup (GL (Fin N) K)) (σ : GL (Fin N) K → B) (Φ : (B →ₗ[O] O) → GL (Fin N) K → C) : Prop :=
  ∀ g ∈ J, ∀ h ∈ J, ∀ l : B →ₗ[O] O, mvF χ ψ g h (Φ (l ∘ₗ .mulLeftRight O (σ h, σ g))) = Φ l

def Hec (ψ : Kˣ →ₜ* G) (J : Subgroup (GL (Fin N) K)) (H : GL (Fin N) K → B) (Φ Φ' : (B →ₗ[O] O) → GL (Fin N) K → C) : Prop :=
  ∃ T : Finset (GL (Fin N) K ⧸ J), (∀ q ∉ T, H q.out⁻¹ = 0) ∧ ∀ l : B →ₗ[O] O, Φ' l = ∑ q ∈ T, mvF χ ψ 1 q.out⁻¹ (Φ (l ∘ₗ .mulLeft O (H q.out⁻¹)))

variable {j χ} (D : Dat p B A j χ (Pole p (F.Idx N)))
def th (Φ : (B →ₗ[O] O) → GL (Fin N) K → C) : A := ∑' k, co F s D.b Φ k • D.ζ k.1 (D.b.z k.2)

variable {s} {Φ Φ' : (B →ₗ[O] O) → GL (Fin N) K → C} {w f : GL (Fin N) K → C} {φ : GL (Fin N) K → B} {h : ℕ} {c : ℝ}

theorem under_vec (u : Under (doms N K s h) c f) (v : V) : Under (doms N K s h) (‖v‖ * c) (f · • v) := BoundedFunctionSets.intro fun S a r r0 k => by
  simp only [← smul_assoc, ← Finset.sum_smul]
  rw [norm_smul, mul_comm, mul_assoc]; exact mul_le_mul_of_nonneg_left (BoundedFunctionSets.elim u S a id r0 k) (norm_nonneg _)

theorem tt_vec (u : Under (doms N K s h) c f) (v : V) (α) : tt F s (f · • v) α = tt F s f α • v :=
  tt_map F u ((ContinuousLinearMap.toSpanSingleton C v).restrictScalars ℂ_[p]) α
theorem under_mul (u : Under (doms N K s h) c f) (a : C) : Under (doms N K s h) (‖a‖ * c) (a • f) := BoundedFunctionSets.of_eq (under_vec u a) fun _ => mul_comm _ a
theorem tt_mul (u : Under (doms N K s h) c f) (a : C) (α) : tt F s (a • f) α = a * tt F s f α := tt_map F u (ContinuousLinearMap.mul ℂ_[p] C a) α
theorem tt_zero : tt F s (0 : GL (Fin N) K → V) = 0 := by simpa using tt_smul (s := s) (h := 0) (f := (0 : GL (Fin N) K → V)) F (BoundedFunctionSets.zero le_rfl) 0

theorem Good.smul (g : Good s j Φ) (a : C) : Good s j (a • Φ) := by
  obtain ⟨⟨w, φ, rfl⟩, h, c, u⟩ := g
  exact ⟨⟨a • w, φ, funext₂ fun _ _ => (mul_assoc ..).symm⟩, h, _, fun l => under_mul (u l) a⟩

theorem Good.move (g : Good s j Φ) (a b) : Good s j fun l x => Φ l (a * x * b) := by
  obtain ⟨⟨w, φ, rfl⟩, h, c, u⟩ := g
  obtain ⟨h', c', k⟩ := exists_under_doms_translate s h a b
  exact ⟨⟨fun x => w (a * x * b), fun x => φ (a * x * b), rfl⟩, h', _, fun l => (u l).comp (a * · * b) (abs_nonneg c') fun g m => (k g m).mono (le_abs_self _)⟩

theorem Good.hasSum (g : Good s j (fam j w φ)) (ok : Ok p j) (b : PadicOrthonormalBasis p O B) (L : B →ₛₗ[j] V) {M : ℝ} (le : ∀ v, ‖L v‖ ≤ M) :
    (∃ h c, Under (doms N K s h) c fun x => w x • L (φ x)) ∧
    ∀ α, HasSum (fun i => co F s b (fam j w φ) (α, i) • L (b.z i)) (tt F s (fun x => w x • L (φ x)) α) := by
  obtain ⟨h, c, u⟩ := g.und
  let f (i) (x) := fam j w φ (b.l i) x • L (b.z i)
  have fin (T : Finset b.I) : Under (doms N K s h) (M * c) (∑ i ∈ T, f i) ∧ ∀ α, tt F s (∑ i ∈ T, f i) α = ∑ i ∈ T, co F s b (fam j w φ) (α, i) • L (b.z i) := by
    induction T using Finset.cons_induction with
    | empty => exact ⟨BoundedFunctionSets.zero (mul_nonneg ((norm_nonneg _).trans (le 0)) (u 0).nonneg), congrFun (tt_zero F)⟩
    | cons i T _ ih =>
      have : Under (doms N K s h) (M * c) (f i) := (under_vec (u _) _).mono (mul_le_mul_of_nonneg_right (le _) (u 0).nonneg)
      simp only [Finset.sum_cons, tt_add F this ih.1]
      exact ⟨this.add ih.1, fun α => congrArg₂ (· + ·) (tt_vec F (u _) _ α) (ih.2 α)⟩
  have lim (x) : Tendsto (fun T => (∑ i ∈ T, f i) x) atTop (𝓝 (w x • L (φ x))) := by
    simp only [Finset.sum_apply, f, fam, mul_smul]; exact (b.hasSum ok L le (φ x)).const_smul (w x)
  exact ⟨⟨h, _, .of_tendsto (.of_forall fun T => (fin T).1) lim⟩, fun α => ((tt_tendsto F (.of_forall fun T => (fin T).1) lim).tendsto_at α).congr fun T => (fin T).2 α⟩

theorem Good.far (g : Good s j Φ) {ε : ℝ} (h0 : 0 < ε) : ∀ᶠ α in cofinite, ∀ l, ‖tt F s (Φ l) α‖ < ε := by
  obtain ⟨h, c, u⟩ := g.und
  obtain ⟨b, t, k⟩ := tt_null N h F s C
  exact ((t.const_mul c).eventually_lt_const (u := ε) (by simpa)).mono fun α lt l => (k _ _ (u l) α).trans_lt lt

theorem Good.small (g : Good s j Φ) (ok : Ok p j) : ∀ᶠ n : ℕ in atTop, ∀ l α, ‖tt F s (((p : C) ^ n • Φ) l) α‖ ≤ 1 := by
  obtain ⟨h, c, u⟩ := g.und
  obtain ⟨b, t, k⟩ := tt_null N h F s C
  obtain ⟨M, hM⟩ := (t.const_mul c).bddAbove_range_of_cofinite
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one ok.pos.le ok.lt).mul_const M).eventually_le_const (u := 1) (by simp)] with n le l α
  rw [Pi.smul_apply, tt_mul F (u l)]
  exact (norm_mul_le_of_le (norm_pow _ _).le ((k _ _ (u l) α).trans (hM ⟨α, rfl⟩))).trans le

theorem Good.null (g : Good s j Φ) (ok : Ok p j) (b : PadicOrthonormalBasis p O B) : Tendsto (co F s b Φ) cofinite (𝓝 0) := Metric.tendsto_nhds.2 fun ε h0 => by
  have X := g.far F h0
  obtain ⟨⟨w, φ, rfl⟩, h, c, u⟩ := g
  have Y := Metric.tendstoUniformly_iff.1 (tt_tendsto F (f := 0) (l := cofinite) (.of_forall fun i => u (b.l i))
    fun x => by simpa [fam] using (b.tendsto ok (φ x)).const_mul (w x)) ε h0
  simp only [tt_zero, Pi.zero_apply, dist_zero_left, dist_zero_right] at Y ⊢
  exact (Set.Finite.prod X Y).subset fun k n => ⟨fun h => n (h _), fun h => n (h _)⟩

theorem Good.th_sum (g : Good s j Φ) : HasSum (fun k => co F s D.b Φ k • D.ζ k.1 (D.b.z k.2)) (th F s D Φ) :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ((g.null F D.ok D.b).zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨_, fun _ => D.ζ_le _ _⟩))).hasSum

theorem Good.th_eq (g : Good s j (fam j w φ)) : ∑' α, tt F s (fun x => w x • D.ζ α (φ x)) α = th F s D (fam j w φ) :=
  ((g.th_sum F D).prod_fiberwise fun α => (g.hasSum F D.ok D.b (D.ζ α) (D.ζ_le α)).2 α).tsum_eq

theorem Good.th_smul (g : Good s j Φ) (a : C) : th F s D (a • Φ) = a • th F s D Φ := by
  obtain ⟨h, c, u⟩ := g.und
  rw [← ((g.th_sum F D).const_smul a).tsum_eq]; simp only [th, co, Pi.smul_apply, tt_mul F (u _), mul_smul]

theorem Good.th_add (g : Good s j Φ) (g' : Good s j Φ') : th F s D (Φ + Φ') = th F s D Φ + th F s D Φ' := by
  obtain ⟨h, c, u⟩ := g.und
  obtain ⟨h', c', u'⟩ := g'.und
  rw [← ((g.th_sum F D).add (g'.th_sum F D)).tsum_eq]; simp only [th, co, Pi.add_apply, tt_add F (u _) (u' _), add_smul]

variable {ℓ : C → O}
variable (s Φ ℓ) in
def el (c : G) (β : Pole p (F.Idx N)) (k : Pole p (F.Idx N) × D.b.I) : B := ℓ (χ c * co F s D.b Φ k) • Set.indicator {k.1} (fun _ => D.b.z k.2) β
variable (s Φ ℓ) in
def vec (c : G) (β : Pole p (F.Idx N)) : B := psum p (el F s D Φ ℓ c β)

variable (p χ) in
include p in
theorem chi_mul (c : G) (y : C) : ‖χ c * y‖ = ‖y‖ := by rw [norm_mul, Chars.norm_eq_one, one_mul]

variable (g : Good s j Φ) (sm : ∀ l α, ‖tt F s (Φ l) α‖ ≤ 1)
include g

theorem Good.eventually_pow_dvd_el (fr : Frm j ℓ) (c β) (n : ℕ) : ∀ᶠ k in cofinite, (p : B) ^ n ∣ el F s D Φ ℓ c β k :=
  (D.ok.ev (g.null F D.ok D.b) n).mono fun _ h => dvd_smul (fr.dvd D.ok ((chi_mul p χ _ _).trans_le h)) _

section
include sm

theorem Good.vec_eq (fr : Frm j ℓ) (l : B →ₗ[O] O) (c β) : l (vec F s D Φ ℓ c β) = ℓ (χ c * tt F s (Φ l) β) := by
  refine (fr.psum D.ok D.adicCompletionLimits₂ (g.eventually_pow_dvd_el F D fr c β) l (u := fun k => χ c * co F s D.b Φ k) (a := fun k => l (Set.indicator {k.1} (fun _ => D.b.z k.2) β))
    (fun k => (chi_mul p χ _ _).trans_le (sm _ _)) (fun k => (l.map_smul _ _).trans (mul_comm _ _)) ?_).2
  obtain ⟨w, φ, rfl⟩ := g.pure
  refine ((Prod.mk_right_injective β).hasSum_iff fun k n => ?_).1 ((((g.hasSum F D.ok D.b (j.toSemilinearMap.comp l) fun _ => D.ok.le _).2 β).mul_left (χ c).val).congr_fun fun i => ?_)
  · rw [Set.indicator_of_notMem (s := {k.1}) fun e => n ⟨k.2, Prod.ext e rfl⟩]; simp
  · simp; ring

theorem Good.sum_vec {I : Type} {e : I → C} {ℓ : I → C → O} (le : ∀ i, ‖e i‖ ≤ 1) (fr : ∀ i, Frm j (ℓ i)) (on : ∀ y, ‖y‖ ≤ 1 → HasSum (fun i => j (ℓ i y) * e i) y) :
    HasSum (fun i => e i • D.Y (vec F s D Φ (ℓ i))) (th F s D Φ) := by
  refine hasSum_near D.ok D.Y D.Y_le le (L := atTop) (f := fun T i => ∑ k ∈ T, fun c β => el F s D Φ (ℓ i) c β k) (fun T => ?_) (g.th_sum F D) fun n => ?_
  · simp only [map_sum, Finset.smul_sum]; exact hasSum_sum fun k _ => D.rep I e ℓ le fr on _ (sm _ _) _ _
  · have fin := eventually_cofinite.1 (D.ok.ev (g.null F D.ok D.b) n)
    filter_upwards [eventually_ge_atTop fin.toFinset] with T sub i c β
    simp only [Finset.sum_apply]
    exact psum_tail D.adicCompletionLimits₂ (g.eventually_pow_dvd_el F D (fr i) c β) fun k h =>
      dvd_smul ((fr i).dvd D.ok ((chi_mul p χ _ _).trans_le (not_not.1 fun n => h (sub (fin.mem_toFinset.2 n))))) _

theorem Good.vec_null (fr : Frm j ℓ) (c) (n : ℕ) : ∀ᶠ α in cofinite, (p : B) ^ n ∣ vec F s D Φ ℓ c α :=
  (g.far F (pow_pos D.ok.pos n)).mono fun α h => D.b.dvd fun l => by rw [g.vec_eq F D sm fr]; exact fr.dvd D.ok ((chi_mul p χ _ _).trans_le (h l).le)
end

variable {jz : Z2 p →+* B} (hz : ∀ z : Z2 p, ∃ a : O, jz z = algebraMap O B a ∧ j a = algebraMap ℂ_[p] C (z : PadicAlgCl p)) (ψ : Kˣ →ₜ* G)
include hz

include sm in
theorem Good.mv_vec (fr : Frm j ℓ) (l : B →ₗ[O] O) (a b c β) :
    ‖χ c * tt F s (mvF χ ψ a b (Φ l)) β‖ ≤ 1 ∧ l (mv F jz ψ (vec F s D Φ ℓ) a b c β) = ℓ (χ c * tt F s (mvF χ ψ a b (Φ l)) β) := by
  choose o e e' using hz
  obtain ⟨h, r, u⟩ := g.und
  obtain ⟨h', r', u'⟩ := (g.move a⁻¹ b⁻¹).und
  rw [mvF, tt_mul F (u' l), ← mul_assoc, ← Units.val_mul, ← map_mul χ, mv]
  generalize c * ψ (a * b).det⁻¹ = c
  refine fr.psum D.ok D.adicCompletionLimits₂ (fun n => (g.vec_null F D sm fr c n).mono fun _ h => Diag.dvd_left h _) l (u := fun α => χ c * tt F s (Φ l) α)
    (a := fun α => o (𝔈.mat (F.mulMat a⁻¹.1 b⁻¹.1) α β)) (fun k => (chi_mul p χ _ _).trans_le (sm _ _))
    (fun α => by rw [e, ← Algebra.smul_def, map_smul, g.vec_eq F D sm fr]; rfl) (((tt_translate F (u l) a⁻¹ b⁻¹ β).mul_left (χ c).val).congr_fun fun α => ?_)
  rw [e', 𝔈.coe_mat (F.isUnit_mulMat _ _), Algebra.smul_def, mul_left_comm]; rfl

theorem Good.link [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (g' : Good s j Φ') {J} {σ H : GL (Fin N) K → B}
    (eqv : Eqv χ ψ J σ Φ) (hec : Hec χ ψ J H Φ Φ') {x y : A}
    (eig : ∀ t, IsVec F jz ψ J σ t → (∀ e : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ c α, (p : B) ^ e ∣ t (c * u) α - t c α) → x * D.Y (conv F jz ψ J H t) = y * D.Y t) :
    x * th F s D Φ' = y * th F s D Φ := by
  suffices ∀ Φ Φ', Good s j Φ → Good s j Φ' → (∀ l α, ‖tt F s (Φ l) α‖ ≤ 1) → (∀ l α, ‖tt F s (Φ' l) α‖ ≤ 1) → Eqv χ ψ J σ Φ → Hec χ ψ J H Φ Φ' →
      x * th F s D Φ' = y * th F s D Φ by
    obtain ⟨n, a, b⟩ := ((g.small F D.ok).and (g'.small F D.ok)).exists
    have cm (a b) (z : C) (f : GL (Fin N) K → C) : mvF χ ψ a b (z • f) = z • mvF χ ψ a b f := funext fun _ => mul_left_comm _ z _
    have := this _ _ (g.smul _) (g'.smul _) a b (fun a ha b hb l => by simp only [Pi.smul_apply, cm, eqv a ha b hb])
      (hec.imp fun T h => ⟨h.1, fun l => by simp only [Pi.smul_apply, cm, h.2, Finset.smul_sum]⟩)
    rw [g.th_smul, g'.th_smul, mul_smul_comm, mul_smul_comm] at this
    exact smul_right_injective A (pow_ne_zero _ (norm_pos_iff.1 D.ok.pos)) this
  clear g g' eqv hec
  rintro Φ Φ' g g' sm sm' eqv ⟨T, out, hec⟩
  obtain ⟨I, e, ℓ, le, fr, on⟩ := exists_frm D.ok
  refine ((g'.sum_vec F D sm' le fr on).mul_left x).unique (((g.sum_vec F D sm le fr on).mul_left y).congr_fun fun i => ?_)
  have ext {a b : B} (h : ∀ l : B →ₗ[O] O, l a = l b) : a = b := sub_eq_zero.1 <| D.sep _ fun n => D.b.dvd fun l => by simp [h]
  have M := g.mv_vec F D sm hz ψ (fr i)
  have E := g.vec_eq F D sm (fr i)
  have : conv F jz ψ J H (vec F s D Φ (ℓ i)) = vec F s D Φ' (ℓ i) := funext₂ fun c β => ext fun l => by
    rw [g'.vec_eq F D sm' (fr i), hec, conv, finsum_eq_sum_of_support_subset (s := T) _ (Function.support_subset_iff'.2 fun q n => by rw [out q n, zero_mul])]
    refine (Finset.sum_hom_rel (r := fun (v : B) (f : GL (Fin N) K → C) => (∃ h r, Under (doms N K s h) r f) ∧ ‖χ c * tt F s f β‖ ≤ 1 ∧ l v = ℓ i (χ c * tt F s f β))
      ⟨⟨0, 0, BoundedFunctionSets.zero le_rfl⟩, by simp [tt_zero, (fr i).zero]⟩ ?_).2.2
    rintro q v f ⟨⟨h, r, u⟩, a, b⟩
    obtain ⟨a', b'⟩ := M (l ∘ₗ .mulLeft O (H q.out⁻¹)) 1 q.out⁻¹ c β
    obtain ⟨h', r', u'⟩ := (g.move 1⁻¹ q.out⁻¹⁻¹).und
    have u' : Under _ _ (mvF χ ψ 1 q.out⁻¹ (Φ (l ∘ₗ .mulLeft O (H q.out⁻¹)))) := under_mul (u' _) _
    have ad := fr i 1 _ _ a' a
    rw [map_one, one_mul, one_mul] at ad
    rw [tt_add F u' u, Pi.add_apply, mul_add, ad, ← b, ← b']
    exact ⟨⟨_, _, ((u'.under_doms_mono le_sup_left).mono le_sup_left).add ((u.under_doms_mono le_sup_right).mono le_sup_right)⟩, BoundedFunctionSets.add_le a' a rfl, l.map_add _ _⟩
  rw [mul_smul_comm, mul_smul_comm, ← this, eig _ ⟨g.vec_null F D sm (fr i), fun a ha b hb c β => ext fun l => ?_⟩ fun n => ?_]
  · rw [E, ← eqv a ha b hb l, ← (M ..).2]; rfl
  · refine (Integ.exists_oscillationLe (p := p) (Chars.continuous_val χ) (pow_pos D.ok.pos n)).imp fun U k u hu c α => D.b.dvd fun l => ?_
    rw [map_sub, E, E]
    exact (fr i).congr D.ok ((chi_mul p χ _ _).trans_le (sm _ _)) (by rw [← sub_mul, mul_comm]; exact mul_le (sm _ _) (k c u hu))
end ArtinAllFields.EF.An.TrivialZeros
