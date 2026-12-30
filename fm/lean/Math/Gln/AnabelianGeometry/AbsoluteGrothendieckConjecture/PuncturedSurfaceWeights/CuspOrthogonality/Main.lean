import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspOrthogonality.HeisenbergAndSemidirect
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

def deepSubgroup (W : Subgroup D) (k : ℕ) : Subgroup D where
  carrier := {w | w ∈ W ∧ ∀ l, IsHom p W l → PadicInt.toZModPow k (l w) = 0}
  one_mem' := ⟨W.one_mem, fun l hl => by rw [isHom_map_one₂ p hl, map_zero]⟩
  mul_mem' := fun {w w'} hw hw' => ⟨W.mul_mem hw.1 hw'.1, fun l hl => by
    rw [hl.2 w hw.1 w' hw'.1, map_add, hw.2 l hl, hw'.2 l hl, add_zero]⟩
  inv_mem' := fun {w} hw => ⟨W.inv_mem hw.1, fun l hl => by
    rw [isHom_map_inv₃ p hl hw.1, map_neg, hw.2 l hl, neg_zero]⟩

theorem deepSubgroup_le (W : Subgroup D) (k : ℕ) : deepSubgroup p W k ≤ W := fun _ hw => hw.1

theorem deepSubgroup_normal (W : Subgroup D) (hW : W.Normal) (k : ℕ) : (deepSubgroup p W k).Normal := by
  refine ⟨fun w hw d => ⟨hW.conj_mem w hw.1 d, fun l hl => ?_⟩⟩
  have hl' : IsHom p W (fun u => l (d * u * d⁻¹)) := by
    refine ⟨?_, fun u hu v hv => ?_⟩
    · have hcont : Continuous (fun u : D => d * u * d⁻¹) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact hl.1.comp hcont.continuousOn (fun u hu => hW.conj_mem u hu d)
    · show l (d * (u * v) * d⁻¹) = l (d * u * d⁻¹) + l (d * v * d⁻¹)
      rw [show d * (u * v) * d⁻¹ = (d * u * d⁻¹) * (d * v * d⁻¹) by group]
      exact hl.2 _ (hW.conj_mem u hu d) _ (hW.conj_mem v hv d)
  exact hw.2 _ hl'

theorem deepSubgroup_open (W : Subgroup D) (hWo : IsOpen (W : Set D)) {g : ℕ} {a b : Fin g → W}
    (hS : SurfSys p W g a b) (k : ℕ) : IsOpen (deepSubgroup p W k : Set D) := by
  classical
  obtain ⟨π, hπ, hπe⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_dual_homs_surfaceGenerators p hS
  have hrpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hV1 : (W : Set D) ∈ nhds (1 : D) := hWo.mem_nhds W.one_mem
  have hev : ∀ᶠ y in nhds (1 : D), y ∈ W ∧ ∀ j, ‖π j y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    refine (Filter.eventually_mem_set.mpr hV1).and (Filter.eventually_all.mpr fun j => ?_)
    have hca : ContinuousAt (π j) 1 := (hπ j).1.continuousAt hV1
    have h0 : π j 1 = 0 := isHom_map_one₂ p (hπ j)
    have hball : Metric.closedBall (π j 1) ((p : ℝ) ^ (-(k : ℤ))) ∈ nhds (π j 1) :=
      Metric.closedBall_mem_nhds _ hrpos
    filter_upwards [hca.preimage_mem_nhds hball] with y hy
    rw [Set.mem_preimage, Metric.mem_closedBall, h0, dist_zero_right] at hy
    exact hy
  filter_upwards [hev] with y hy
  refine ⟨hy.1, fun l hl => ?_⟩
  rw [toZModPow_eq_zero_iff_norm_le, AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.padicHom_eq_sum_dual_homs p hS hπ hπe hl y hy.1]
  refine padicInt_norm_sum_le p _ _ hrpos.le fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hy.2 j)

abbrev CuspCosetSpace (N : Subgroup D) [N.Normal] (z : D) : Type :=
  (D ⧸ N) ⧸ Subgroup.zpowers ((z : D ⧸ N))

def cuspCosetPoint (N : Subgroup D) [N.Normal] (z g : D) : CuspCosetSpace N z :=
  ((g : D ⧸ N) : CuspCosetSpace N z)

open scoped Classical in
def basePointIndicator (N : Subgroup D) [N.Normal] (z : D) (k : ℕ) : CuspCosetSpace N z → ZMod (p ^ k) :=
  fun o => if o = cuspCosetPoint N z 1 then 1 else 0

def IsCosetCocycle (N : Subgroup D) [N.Normal] (z : D) (k : ℕ) (Dd : D → CuspCosetSpace N z → ZMod (p ^ k)) :
    Prop :=
  ∀ u u' o, Dd (u * u') o = Dd u o + Dd u' (((u : D ⧸ N))⁻¹ • o)

theorem smul_cuspCosetPoint (N : Subgroup D) [N.Normal] (z u g : D) :
    ((u : D) : D ⧸ N) • cuspCosetPoint N z g = cuspCosetPoint N z (u * g) := by
  unfold cuspCosetPoint
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← QuotientGroup.mk_mul]

theorem cuspCosetPoint_surj (N : Subgroup D) [N.Normal] (z : D) (o : CuspCosetSpace N z) :
    ∃ g, o = cuspCosetPoint N z g := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective o
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, rfl⟩

def MemCosetOrbit (W N : Subgroup D) [N.Normal] (z g : D) (o : CuspCosetSpace N z) : Prop :=
  ∃ w ∈ W, o = cuspCosetPoint N z (w * g)

theorem memCosetOrbit_smul (W N : Subgroup D) [N.Normal] (z g : D) {w : D} (hw : w ∈ W)
    (o : CuspCosetSpace N z) : MemCosetOrbit W N z g (((w : D) : D ⧸ N) • o) ↔ MemCosetOrbit W N z g o := by
  constructor
  · rintro ⟨w0, hw0, he⟩
    refine ⟨w⁻¹ * w0, W.mul_mem (W.inv_mem hw) hw0, ?_⟩
    have := congrArg (HSMul.hSMul ((w⁻¹ : D) : D ⧸ N)) he
    rw [smul_smul, ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul,
      smul_cuspCosetPoint, ← mul_assoc] at this
    exact this
  · rintro ⟨w0, hw0, rfl⟩
    exact ⟨w * w0, W.mul_mem hw hw0, by rw [smul_cuspCosetPoint, mul_assoc]⟩

theorem memCosetOrbit_move (W N : Subgroup D) [N.Normal] (z : D) (hW : W.Normal) (g g' : D)
    (o : CuspCosetSpace N z) : MemCosetOrbit W N z g' (((g' * g⁻¹ : D) : D ⧸ N) • o) ↔ MemCosetOrbit W N z g o := by
  constructor
  · rintro ⟨w1, hw1, he⟩
    refine ⟨(g' * g⁻¹)⁻¹ * w1 * (g' * g⁻¹), ?_, ?_⟩
    · have := hW.conj_mem w1 hw1 (g' * g⁻¹)⁻¹
      simpa using this
    · have := congrArg (HSMul.hSMul (((g' * g⁻¹)⁻¹ : D) : D ⧸ N)) he
      rw [smul_smul, ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul,
        smul_cuspCosetPoint] at this
      rw [this]; congr 1; group
  · rintro ⟨w0, hw0, rfl⟩
    refine ⟨(g' * g⁻¹) * w0 * (g' * g⁻¹)⁻¹, hW.conj_mem w0 hw0 _, ?_⟩
    rw [smul_cuspCosetPoint]; congr 1; group

theorem sum_ite_smul {Om Q R : Type} [Fintype Om] [Group Q] [MulAction Q Om] [AddCommMonoid R]
    (q : Q) (P P' : Om → Prop) [DecidablePred P] [DecidablePred P'] (hP : ∀ o, P' (q • o) ↔ P o)
    (f : Om → R) :
    ∑ o, (if P' o then f (q⁻¹ • o) else 0) = ∑ o, (if P o then f o else 0) := by
  refine Fintype.sum_equiv (MulAction.toPerm q⁻¹) _ _ (fun o => ?_)
  simp only [MulAction.toPerm_apply]
  have h := hP (q⁻¹ • o)
  rw [smul_inv_smul] at h
  by_cases ho : P' o
  · rw [if_pos ho, if_pos (h.mp ho)]
  · rw [if_neg ho, if_neg (fun h' => ho (h.mpr h'))]

theorem zmod_pow_mul_sign_ne_pow_succ_mul {k e : ℕ} (hek : e < k) (u Y : ZMod (p ^ k)) (hu : u = 1 ∨ u = -1)
    (h : (p : ZMod (p ^ k)) ^ e * u = (p : ZMod (p ^ k)) ^ (e + 1) * Y) : False := by
  have huu : u * u = 1 := by rcases hu with rfl | rfl <;> ring
  have h2 : (p : ZMod (p ^ k)) ^ e * (1 - p * (Y * u)) = 0 := by
    linear_combination u * h - (p : ZMod (p ^ k)) ^ e * huu
  have hnil : IsNilpotent ((p : ZMod (p ^ k)) * (Y * u)) :=
    ⟨k, by rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  have h3 : (p : ZMod (p ^ k)) ^ e = 0 := ((IsNilpotent.isUnit_one_sub hnil).mul_left_eq_zero).mp h2
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at h3
  have := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp h3
  omega

def cosetOrbitSetoid (W N : Subgroup D) [N.Normal] (z : D) : Setoid (CuspCosetSpace N z) where
  r o o' := ∃ w ∈ W, o' = ((w : D) : D ⧸ N) • o
  iseqv := ⟨fun o => ⟨1, W.one_mem, by simp⟩,
    fun {o o'} ⟨w, hw, he⟩ => ⟨w⁻¹, W.inv_mem hw, by rw [he, QuotientGroup.mk_inv, inv_smul_smul]⟩,
    fun {o o' o''} ⟨w, hw, he⟩ ⟨w', hw', he'⟩ =>
      ⟨w' * w, W.mul_mem hw' hw, by rw [he', he, QuotientGroup.mk_mul, mul_smul]⟩⟩

theorem memCosetOrbit_iff (W N : Subgroup D) [N.Normal] (z g : D) (o : CuspCosetSpace N z) :
    MemCosetOrbit W N z g o ↔ (cosetOrbitSetoid W N z).r (cuspCosetPoint N z g) o := by
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (smul_cuspCosetPoint N z w g).symm⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, smul_cuspCosetPoint N z w g⟩

theorem functionSemidirect_conj {k : ℕ} {Q Om : Type} [Group Q] [MulAction Q Om] (φ : Om → ZMod (p ^ k))
    (T X : Q) :
    (⟨φ, T⟩ : FunctionSemidirect p k Q Om) * ⟨0, X⟩ * (⟨φ, T⟩ : FunctionSemidirect p k Q Om)⁻¹ =
      ⟨fun o => φ o - φ ((T * X * T⁻¹)⁻¹ • o), T * X * T⁻¹⟩ := by
  refine FunctionSemidirect.ext ?_ ?_
  · funext o
    simp only [functionSemidirect_mul_f, functionSemidirect_inv_f, functionSemidirect_mul_q, Pi.zero_apply, add_zero, smul_smul]
    rw [show T * (T * X)⁻¹ = (T * X * T⁻¹)⁻¹ by group]
    ring
  · simp

theorem proP_of_finite_isPGroup₂ {G : Type} [Group G] [TopologicalSpace G] [Finite G] (h : IsPGroup p G) :
    ProP p G := by
  intro M _ _
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := G)).mp h
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (hm ▸ M.index_dvd_card)
  exact ⟨j, hj⟩

theorem basePointIndicator_fix (N : Subgroup D) [N.Normal] (z : D) (k : ℕ) (o : CuspCosetSpace N z) :
    basePointIndicator p N z k ((((z : D) : D ⧸ N))⁻¹ • o) = basePointIndicator p N z k o := by
  have hfix : ((z : D) : D ⧸ N) • cuspCosetPoint N z 1 = cuspCosetPoint N z 1 := by
    rw [smul_cuspCosetPoint, mul_one]
    unfold cuspCosetPoint
    rw [QuotientGroup.eq]
    simp [Subgroup.mem_zpowers]
  have key : (((z : D) : D ⧸ N))⁻¹ • o = cuspCosetPoint N z 1 ↔ o = cuspCosetPoint N z 1 := by
    rw [inv_smul_eq_iff, hfix]
  unfold basePointIndicator
  by_cases h : o = cuspCosetPoint N z 1
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

theorem basePointIndicator_sum (N : Subgroup D) [N.Normal] (z : D) (k : ℕ) [Fintype (CuspCosetSpace N z)] :
    ∑ o, basePointIndicator p N z k o = 1 := by
  unfold basePointIndicator
  rw [Finset.sum_eq_single (cuspCosetPoint N z 1) (fun o _ ho => if_neg ho)
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

theorem basePointIndicator_sum_smul (N : Subgroup D) [N.Normal] (z : D) (k : ℕ) [Fintype (CuspCosetSpace N z)]
    (q : D ⧸ N) : ∑ o, basePointIndicator p N z k (q⁻¹ • o) = 1 :=
  (Fintype.sum_equiv (MulAction.toPerm q⁻¹) (fun o => basePointIndicator p N z k (q⁻¹ • o)) _
    (fun o => rfl)).trans (basePointIndicator_sum p N z k)

theorem exists_cosetCocycle_double {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace D] {n G : ℕ} {x : Fin n → F}
    {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n}
    (hD : Dbl p x A B i i' r t c0) (N : Subgroup D) [N.Normal] (hN : IsOpen (N : Set D))
    (k : ℕ) (c : Fin n) :
    ∃ Dd : D → CuspCosetSpace N (i (x c)) → ZMod (p ^ k),
      IsLocallyConstant Dd ∧ IsCosetCocycle p N (i (x c)) k Dd ∧ (∀ y o, Dd (i y) o = 0) ∧
      (∀ y o, Dd (i' y) o = (if c0 = c then basePointIndicator p N (i (x c)) k o else 0) -
        (if c0 = c then basePointIndicator p N (i (x c)) k (((i' y : D) : D ⧸ N)⁻¹ • o) else 0)) ∧
      ∀ b o, Dd (t b) o = (if b = c then basePointIndicator p N (i (x c)) k o else 0) -
        (if c0 = c then basePointIndicator p N (i (x c)) k (((t b : D) : D ⧸ N)⁻¹ • o) else 0) := by
  classical
  obtain ⟨hPD, -, hi, hi', -, -, -, ht0, hrel, huniv, -⟩ := hD
  haveI : DiscreteTopology (D ⧸ N) := QuotientGroup.discreteTopology hN
  haveI : Finite (D ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have hQp : IsPGroup p (D ⧸ N) := by
    obtain ⟨m, hm⟩ := hPD N hN inferInstance
    exact IsPGroup.of_card (n := m) (by rw [← Subgroup.index_eq_card, hm])
  letI : TopologicalSpace (FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) := ⊥
  haveI : DiscreteTopology (FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) := ⟨rfl⟩
  have hPp : ProP p (FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) :=
    proP_of_finite_isPGroup₂ p (functionSemidirect_pgroup p k _ _ hQp)
  let mkq : D →* D ⧸ N := QuotientGroup.mk' N
  let inr := functionSemidirectInr p k (D ⧸ N) (CuspCosetSpace N (i (x c)))
  let ε : Fin n → CuspCosetSpace N (i (x c)) → ZMod (p ^ k) := fun b => if b = c then basePointIndicator p N (i (x c)) k else 0
  let e0 : FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c))) := ⟨ε c0, 1⟩
  let u : F →* FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c))) := inr.comp (mkq.comp i)
  let u' : F →* FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c))) :=
    (MulAut.conj e0).toMonoidHom.comp (inr.comp (mkq.comp i'))
  let τ : Fin n → FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c))) := fun b => ⟨ε b, mkq (t b)⟩ * e0⁻¹
  have hcq : ∀ (φ : D ⧸ N → FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) (j : F → D), Continuous j →
      Continuous (fun y => φ (mkq (j y))) := fun φ j hj =>
    continuous_of_discreteTopology.comp (QuotientGroup.continuous_mk.comp hj)
  have hu : Continuous u := hcq (fun q => inr q) i hi
  have hu' : Continuous u' := hcq (fun q => e0 * inr q * e0⁻¹) i' hi'
  have hτ0 : τ c0 = 1 := by
    show (⟨ε c0, mkq (t c0)⟩ : FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) * e0⁻¹ = 1
    rw [ht0, map_one]
    exact mul_inv_cancel e0
  have hcomp : ∀ b, u (x b) = τ b * u' (x b) * (τ b)⁻¹ := by
    intro b
    have h1 : τ b * u' (x b) * (τ b)⁻¹ = (⟨ε b, mkq (t b)⟩ : FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) *
        ⟨0, mkq (i' (x b))⟩ * (⟨ε b, mkq (t b)⟩ : FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c))))⁻¹ := by
      show (⟨ε b, mkq (t b)⟩ * e0⁻¹) * (e0 * inr (mkq (i' (x b))) * e0⁻¹) * (⟨ε b, mkq (t b)⟩ * e0⁻¹)⁻¹ = _
      rw [show inr (mkq (i' (x b))) = (⟨0, mkq (i' (x b))⟩ : FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) from rfl]
      group
    rw [h1, functionSemidirect_conj]
    have hX : mkq (t b) * mkq (i' (x b)) * (mkq (t b))⁻¹ = mkq (i (x b)) := by
      rw [hrel b, map_mul, map_mul, map_inv]
    rw [hX]
    show (⟨0, mkq (i (x b))⟩ : FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) = _
    congr 1
    funext o
    by_cases hb : b = c
    · subst hb
      simp only [ε, if_pos rfl]
      have := basePointIndicator_fix p N (i (x b)) k o
      simp only [mkq, QuotientGroup.mk'_apply]
      rw [this, sub_self]; rfl
    · simp [ε, hb]
  obtain ⟨h, ⟨hcont, hhi, hhi', hht⟩, -⟩ := huniv _ hPp u u' τ hu hu' hτ0 hcomp
  have hq : ∀ v, (h v).q = mkq v := by
    obtain ⟨h', -, huq⟩ := huniv (D ⧸ N) (proP_of_finite_isPGroup₂ p hQp) (mkq.comp i) (mkq.comp i')
      (fun b => mkq (t b)) (QuotientGroup.continuous_mk.comp hi) (QuotientGroup.continuous_mk.comp hi')
      (by simp [ht0]) (fun b => by simp [mkq, hrel b])
    have e1 := huq ((functionSemidirectRight p k (D ⧸ N) (CuspCosetSpace N (i (x c)))).comp h)
      ⟨(continuous_of_discreteTopology (f := ⇑(functionSemidirectRight p k (D ⧸ N) (CuspCosetSpace N (i (x c)))))).comp hcont, fun y => by simp [functionSemidirectRight, hhi, u, inr, functionSemidirectInr],
        fun y => by simp [functionSemidirectRight, hhi', u', inr, functionSemidirectInr, e0],
        fun b => by simp [functionSemidirectRight, hht, τ, e0]⟩
    have e2 := huq mkq ⟨QuotientGroup.continuous_mk, fun y => rfl, fun y => rfl, fun b => rfl⟩
    intro v
    have := DFunLike.congr_fun (e1.trans e2.symm) v
    simpa [functionSemidirectRight] using this
  refine ⟨fun v => (h v).f, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_continuous h).mpr hcont).comp (fun a => a.f)
  · intro v v' o
    show (h (v * v')).f o = (h v).f o + (h v').f ((((v : D) : D ⧸ N))⁻¹ • o)
    rw [map_mul, functionSemidirect_mul_f, hq v]
    rfl
  · intro y o
    show (h (i y)).f o = 0
    rw [hhi]; rfl
  · intro y o
    show (h (i' y)).f o = _
    rw [hhi']
    show (e0 * (⟨0, mkq (i' y)⟩ : FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) * e0⁻¹).f o = _
    rw [functionSemidirect_conj]
    simp only [one_mul, inv_one, mul_one, ε]
    by_cases h0 : c0 = c
    · simp only [if_pos h0]; rfl
    · simp [if_neg h0]
  · intro b o
    show (h (t b)).f o = _
    rw [hht]
    show ((⟨ε b, mkq (t b)⟩ : FunctionSemidirect p k (D ⧸ N) (CuspCosetSpace N (i (x c)))) * e0⁻¹).f o = _
    simp only [functionSemidirect_mul_f, functionSemidirect_inv_f, e0, inv_one, one_smul, ε]
    by_cases hb : b = c <;> by_cases h0 : c0 = c <;> simp [hb, h0, sub_eq_add_neg] <;> rfl

open scoped Classical in
def cocycleOrbitSum (W N : Subgroup D) [N.Normal] (z : D) (k : ℕ) (Dd : D → CuspCosetSpace N z → ZMod (p ^ k))
    [Fintype (CuspCosetSpace N z)] (g u : D) : ZMod (p ^ k) :=
  ∑ o, if MemCosetOrbit W N z g o then Dd u o else 0

section orbit
variable (W N : Subgroup D) [N.Normal] (z : D) (k : ℕ) (Dd : D → CuspCosetSpace N z → ZMod (p ^ k))
  [Fintype (CuspCosetSpace N z)]

theorem cosetCocycle_one (hc : IsCosetCocycle p N z k Dd) (o : CuspCosetSpace N z) : Dd 1 o = 0 := by
  simpa using hc 1 1 o

theorem cosetCocycle_inv (hc : IsCosetCocycle p N z k Dd) (s : D) (o : CuspCosetSpace N z) :
    Dd s⁻¹ o = -Dd s (((s : D) : D ⧸ N) • o) := by
  have h := hc s s⁻¹ (((s : D) : D ⧸ N) • o)
  rw [mul_inv_cancel, cosetCocycle_one p N z k Dd hc, inv_smul_smul] at h
  linear_combination -h

theorem cosetCocycle_conj (hc : IsCosetCocycle p N z k Dd) (s u : D) (o : CuspCosetSpace N z) :
    Dd (s * u * s⁻¹) o = Dd s o + Dd u (((s : D) : D ⧸ N)⁻¹ • o) -
      Dd s (((s * u * s⁻¹ : D) : D ⧸ N)⁻¹ • o) := by
  rw [hc (s * u) s⁻¹ o, hc s u o, cosetCocycle_inv p N z k Dd hc]
  have : ((s : D) : D ⧸ N) • (((s * u : D) : D ⧸ N))⁻¹ • o =
      (((s * u * s⁻¹ : D) : D ⧸ N))⁻¹ • o := by
    rw [smul_smul]; congr 1; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; group
  rw [this]; ring

theorem isCosetCocycle_sum_mul (hc : IsCosetCocycle p N z k Dd) (u u' : D) :
    ∑ o, Dd (u * u') o = ∑ o, Dd u o + ∑ o, Dd u' o := by
  simp only [hc u u', Finset.sum_add_distrib]
  congr 1
  exact (Fintype.sum_equiv (MulAction.toPerm ((u : D) : D ⧸ N)⁻¹) _ _ (fun o => rfl))

theorem isCosetCocycle_sum_pow (hc : IsCosetCocycle p N z k Dd) (u : D) (m : ℕ) :
    ∑ o, Dd (u ^ m) o = m * ∑ o, Dd u o := by
  induction m with
  | zero => simp [cosetCocycle_one p N z k Dd hc]
  | succ m ih =>
    rw [pow_succ, isCosetCocycle_sum_mul p N z k Dd hc, ih]
    push_cast; ring

theorem cocycleOrbitSum_mul (hW : W.Normal) (hNW : N ≤ W) (hc : IsCosetCocycle p N z k Dd) (g : D) {w w' : D}
    (hw : w ∈ W) (hw' : w' ∈ W) :
    cocycleOrbitSum p W N z k Dd g (w * w') = cocycleOrbitSum p W N z k Dd g w + cocycleOrbitSum p W N z k Dd g w' := by
  classical
  unfold cocycleOrbitSum
  have h2 := sum_ite_smul (((w : D) : D ⧸ N)) (MemCosetOrbit W N z g) (MemCosetOrbit W N z g)
    (fun o => memCosetOrbit_smul W N z g hw o) (Dd w')
  rw [← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [hc w w' o]
  split_ifs <;> simp

theorem cocycleOrbitSum_conj (hW : W.Normal) (hNW : N ≤ W) (hc : IsCosetCocycle p N z k Dd) (g : D) {s u : D}
    (hu : ∀ o, Dd u o = 0) (hsu : s * u * s⁻¹ ∈ W) : cocycleOrbitSum p W N z k Dd g (s * u * s⁻¹) = 0 := by
  classical
  unfold cocycleOrbitSum
  have h2 := sum_ite_smul (((s * u * s⁻¹ : D) : D ⧸ N)) (MemCosetOrbit W N z g) (MemCosetOrbit W N z g)
    (fun o => memCosetOrbit_smul W N z g hsu o) (Dd s)
  simp only [cosetCocycle_conj p N z k Dd hc, hu, add_zero]
  rw [show (∑ o, if MemCosetOrbit W N z g o then Dd s o - Dd s (((s * u * s⁻¹ : D) : D ⧸ N)⁻¹ • o) else 0) =
      (∑ o, if MemCosetOrbit W N z g o then Dd s o else 0) -
        ∑ o, if MemCosetOrbit W N z g o then Dd s (((s * u * s⁻¹ : D) : D ⧸ N)⁻¹ • o) else 0 by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> simp]
  rw [h2, sub_self]

theorem cocycleOrbitSum_move (hW : W.Normal) (hNW : N ≤ W) (hc : IsCosetCocycle p N z k Dd) (g g' : D) {w : D}
    (hw : w ∈ W) :
    cocycleOrbitSum p W N z k Dd g' ((g' * g⁻¹) * w * (g' * g⁻¹)⁻¹) = cocycleOrbitSum p W N z k Dd g w := by
  classical
  unfold cocycleOrbitSum
  have hw' : (g' * g⁻¹) * w * (g' * g⁻¹)⁻¹ ∈ W := hW.conj_mem w hw _
  have h1 := sum_ite_smul ((((g' * g⁻¹) * w * (g' * g⁻¹)⁻¹ : D) : D ⧸ N)) (MemCosetOrbit W N z g')
    (MemCosetOrbit W N z g') (fun o => memCosetOrbit_smul W N z g' hw' o) (Dd (g' * g⁻¹))
  have h2 := sum_ite_smul (((g' * g⁻¹ : D) : D ⧸ N)) (MemCosetOrbit W N z g) (MemCosetOrbit W N z g')
    (fun o => memCosetOrbit_move W N z hW g g' o) (Dd w)
  simp only [cosetCocycle_conj p N z k Dd hc]
  rw [← h2]
  calc (∑ o, if MemCosetOrbit W N z g' o then Dd (g' * g⁻¹) o + Dd w (((g' * g⁻¹ : D) : D ⧸ N)⁻¹ • o) -
          Dd (g' * g⁻¹) ((((g' * g⁻¹) * w * (g' * g⁻¹)⁻¹ : D) : D ⧸ N)⁻¹ • o) else 0)
      = (∑ o, if MemCosetOrbit W N z g' o then Dd (g' * g⁻¹) o else 0) -
          (∑ o, if MemCosetOrbit W N z g' o then
            Dd (g' * g⁻¹) ((((g' * g⁻¹) * w * (g' * g⁻¹)⁻¹ : D) : D ⧸ N)⁻¹ • o) else 0) +
          ∑ o, if MemCosetOrbit W N z g' o then Dd w (((g' * g⁻¹ : D) : D ⧸ N)⁻¹ • o) else 0 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun o _ => ?_
        split_ifs <;> ring
    _ = _ := by rw [h1, sub_self, zero_add]

theorem cocycleOrbitSum_some (hW : W.Normal) (hNW : N ≤ W) (e : ℕ) (hek : e < k) (u : ZMod (p ^ k))
    (hu : u = 1 ∨ u = -1) {w : D} (hs : ∑ o, Dd w o = (p : ZMod (p ^ k)) ^ e * u) :
    ∃ g, ¬ ∃ y, cocycleOrbitSum p W N z k Dd g w = (p : ZMod (p ^ k)) ^ (e + 1) * y := by
  classical
  by_contra hcon
  push Not at hcon
  choose y hy using hcon
  let S := cosetOrbitSetoid W N z
  let ν : CuspCosetSpace N z → Quotient S := Quotient.mk S
  have hsplit := (Finset.sum_fiberwise Finset.univ ν (Dd w)).symm
  have hξ : ∀ ξ : Quotient S, ∑ o ∈ Finset.univ.filter (fun o => ν o = ξ), Dd w o =
      cocycleOrbitSum p W N z k Dd (Classical.choose (cuspCosetPoint_surj N z ξ.out)) w := by
    intro ξ
    unfold cocycleOrbitSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hg := Classical.choose_spec (cuspCosetPoint_surj N z ξ.out)
    have hiff : ν o = ξ ↔ MemCosetOrbit W N z (Classical.choose (cuspCosetPoint_surj N z ξ.out)) o := by
      rw [memCosetOrbit_iff, ← hg]
      constructor
      · intro h
        have h1 : ν o = ν ξ.out := h.trans (Quotient.out_eq ξ).symm
        exact S.symm (Quotient.exact h1)
      · intro h
        exact (Quotient.sound (S.symm h)).trans (Quotient.out_eq ξ)
    by_cases ho : ν o = ξ
    · rw [if_pos ho, if_pos (hiff.mp ho)]
    · rw [if_neg ho, if_neg (fun h => ho (hiff.mpr h))]
  rw [Finset.sum_congr rfl (fun ξ _ => hξ ξ)] at hsplit
  simp only [hy, ← Finset.mul_sum] at hsplit
  rw [hsplit] at hs
  exact zmod_pow_mul_sign_ne_pow_succ_mul p hek u _ hu hs.symm

theorem cocycleOrbitSum_lift (hW : W.Normal) (hNW : N ≤ W) (hc : IsCosetCocycle p N z k Dd)
    (hlc : IsLocallyConstant Dd) {g' : ℕ} {a b : Fin g' → W} (hS : SurfSys p W g' a b) (g : D) :
    ∃ L : D → ℤ_[p], IsHom p W L ∧ ∀ w ∈ W, PadicInt.toZModPow k (L w) = cocycleOrbitSum p W N z k Dd g w := by
  classical
  have hG := gen_of_surf p hS
  let t : W →* Multiplicative (ZMod (p ^ k)) :=
    { toFun := fun w => Multiplicative.ofAdd (cocycleOrbitSum p W N z k Dd g w)
      map_one' := by
        show Multiplicative.ofAdd (cocycleOrbitSum p W N z k Dd g 1) = 1
        unfold cocycleOrbitSum
        simp [cosetCocycle_one p N z k Dd hc]
      map_mul' := fun w w' => by
        show Multiplicative.ofAdd (cocycleOrbitSum p W N z k Dd g (w * w')) =
          Multiplicative.ofAdd (cocycleOrbitSum p W N z k Dd g w) * Multiplicative.ofAdd (cocycleOrbitSum p W N z k Dd g w')
        rw [cocycleOrbitSum_mul p W N z k Dd hW hNW hc g w.2 w'.2, ofAdd_add] }
  have htl : IsLocallyConstant t := by
    have h1 : IsLocallyConstant (fun u : D => cocycleOrbitSum p W N z k Dd g u) := by
      unfold cocycleOrbitSum
      exact hlc.comp (fun (f : CuspCosetSpace N z → ZMod (p ^ k)) => ∑ o, if MemCosetOrbit W N z g o then f o else 0)
    exact (h1.comp_continuous continuous_subtype_val).comp Multiplicative.ofAdd
  obtain ⟨lam, hlam, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
    (fun j => (((Multiplicative.toAdd (t (Sum.elim a b j))).val : ℕ) : ℤ_[p]))
  have heq : t = homReductionModPow p hlam k := zmodHom_ext_of_isAbelianPPowerBasis p hG htl (red_lc p hlam k) (fun j => by
    rw [homReductionModPow_apply, hle, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd])
  refine ⟨lam, hlam, fun w hw => ?_⟩
  have := DFunLike.congr_fun heq ⟨w, hw⟩
  rw [homReductionModPow_apply] at this
  exact (Multiplicative.ofAdd.injective this).symm

theorem sum_form_cocycleOrbitSum_eq_zero (hW : W.Normal) (hNW : N ≤ W) (hc : IsCosetCocycle p N z k Dd)
    (hlc : IsLocallyConstant Dd) {g' : ℕ} {a b : Fin g' → W} (hS : SurfSys p W g' a b) (g : D)
    {l : D → ℤ_[p]} (hl : IsHom p W l)
    (hst : ∀ w ∈ W, cuspCosetPoint N z (w * g) = cuspCosetPoint N z g → PadicInt.toZModPow k (l w) = 0) :
    ∑ j, (PadicInt.toZModPow k (l (a j)) * cocycleOrbitSum p W N z k Dd g (b j) -
      PadicInt.toZModPow k (l (b j)) * cocycleOrbitSum p W N z k Dd g (a j)) = 0 := by
  classical
  have hwd : ∀ a ∈ W, ∀ b ∈ W, cuspCosetPoint N z (a * g) = cuspCosetPoint N z (b * g) →
      PadicInt.toZModPow k (l a) = PadicInt.toZModPow k (l b) := by
    intro a ha b hb he
    have h1 : cuspCosetPoint N z ((b⁻¹ * a) * g) = cuspCosetPoint N z g := by
      have := congrArg (HSMul.hSMul ((b⁻¹ : D) : D ⧸ N)) he
      rw [smul_cuspCosetPoint, smul_cuspCosetPoint, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul] at this
      exact this
    have h2 := hst _ (W.mul_mem (W.inv_mem hb) ha) h1
    rw [hl.2 _ (W.inv_mem hb) _ ha, isHom_map_inv₃ p hl hb, map_add, map_neg] at h2
    linear_combination h2
  let f : CuspCosetSpace N z → ZMod (p ^ k) := fun o =>
    if h : MemCosetOrbit W N z g o then PadicInt.toZModPow k (l (Classical.choose h)) else 0
  have hfpt : ∀ w0 ∈ W, f (cuspCosetPoint N z (w0 * g)) = PadicInt.toZModPow k (l w0) := by
    intro w0 hw0
    have hM : MemCosetOrbit W N z g (cuspCosetPoint N z (w0 * g)) := ⟨w0, hw0, rfl⟩
    simp only [f, dif_pos hM]
    obtain ⟨hc1, hc2⟩ := Classical.choose_spec hM
    exact hwd _ hc1 _ hw0 hc2.symm
  have hf : ∀ w ∈ W, ∀ o, f (((w : D) : D ⧸ N) • o) =
      (if MemCosetOrbit W N z g o then PadicInt.toZModPow k (l w) else 0) + f o := by
    intro w hw o
    by_cases hM : MemCosetOrbit W N z g o
    · obtain ⟨w0, hw0, rfl⟩ := hM
      rw [if_pos ⟨w0, hw0, rfl⟩, smul_cuspCosetPoint, ← mul_assoc, hfpt _ (W.mul_mem hw hw0), hfpt _ hw0,
        hl.2 _ hw _ hw0, map_add]
    · have hM' : ¬ MemCosetOrbit W N z g (((w : D) : D ⧸ N) • o) :=
        fun h => hM ((memCosetOrbit_smul W N z g hw o).mp h)
      simp only [f, dif_neg hM, dif_neg hM', if_neg hM, add_zero]
  let T : D → ZMod (p ^ k) := fun u => ∑ o, Dd u o * f o
  have hT : ∀ w ∈ W, ∀ w' ∈ W, T (w * w') =
      T w + T w' + PadicInt.toZModPow k (l w) * cocycleOrbitSum p W N z k Dd g w' := by
    intro w hw w' hw'
    have hre : ∑ o, Dd w' ((((w : D) : D ⧸ N))⁻¹ • o) * f o =
        ∑ o, Dd w' o * f (((w : D) : D ⧸ N) • o) :=
      (Fintype.sum_equiv (MulAction.toPerm (((w : D) : D ⧸ N))) (fun o => Dd w' o * f (((w : D) : D ⧸ N) • o)) _
        (fun o => by simp only [MulAction.toPerm_apply, inv_smul_smul])).symm
    simp only [T, hc w w', add_mul, Finset.sum_add_distrib, hre, hf w hw, mul_add, cocycleOrbitSum,
      Finset.mul_sum]
    rw [add_assoc, add_comm (∑ o, Dd w' o * f o)]
    congr 2
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> ring
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : W →* HeisenbergZModPow p k, ∀ w : W,
      Θ w = ⟨PadicInt.toZModPow k (l w), cocycleOrbitSum p W N z k Dd g w, T w⟩ :=
    ⟨{ toFun := fun w => ⟨PadicInt.toZModPow k (l w), cocycleOrbitSum p W N z k Dd g w, T w⟩
       map_one' := by
         refine HeisenbergZModPow.ext ?_ ?_ ?_
         · show PadicInt.toZModPow k (l ((1 : W) : D)) = 0
           simp [isHom_map_one₂ p hl]
         · show cocycleOrbitSum p W N z k Dd g ((1 : W) : D) = 0
           simp [cocycleOrbitSum, cosetCocycle_one p N z k Dd hc]
         · show T ((1 : W) : D) = 0
           simp [T, cosetCocycle_one p N z k Dd hc]
       map_mul' := fun w w' => by
         refine HeisenbergZModPow.ext ?_ ?_ ?_
         · show PadicInt.toZModPow k (l ((w * w' : W) : D)) =
             PadicInt.toZModPow k (l w) + PadicInt.toZModPow k (l w')
           rw [Subgroup.coe_mul, hl.2 _ w.2 _ w'.2, map_add]
         · show cocycleOrbitSum p W N z k Dd g ((w * w' : W) : D) =
             cocycleOrbitSum p W N z k Dd g w + cocycleOrbitSum p W N z k Dd g w'
           rw [Subgroup.coe_mul, cocycleOrbitSum_mul p W N z k Dd hW hNW hc g w.2 w'.2]
         · show T ((w * w' : W) : D) = T w + T w' + PadicInt.toZModPow k (l w) * cocycleOrbitSum p W N z k Dd g w'
           rw [Subgroup.coe_mul, hT _ w.2 _ w'.2] }, fun w => rfl⟩
  have hrel := congrArg Θ hS.2.1
  rw [map_one, map_list_prod, List.map_ofFn] at hrel
  simp only [Function.comp_def, map_mul, map_inv] at hrel
  simp only [heisenbergZModPow_comm, hΘ] at hrel
  rw [heisenbergZModPow_prod] at hrel
  have := congrArg HeisenbergZModPow.c hrel
  simpa using this

end orbit

theorem isHom_map_zpow₂ {W : Subgroup D} {l : D → ℤ_[p]} (hl : IsHom p W l) {y : D} (hy : y ∈ W)
    (m : ℤ) : l (y ^ m) = m * l y := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, isHom_map_pow₂ p hl hy]; push_cast; ring
  | negSucc n =>
    rw [zpow_negSucc, isHom_map_inv₃ p hl (W.pow_mem hy _), isHom_map_pow₂ p hl hy]
    push_cast; ring

theorem toZModPow_eq_zero_of_cuspCosetPoint_eq (W N : Subgroup D) [N.Normal] (hWn : W.Normal) (hWo : IsOpen (W : Set D)) (k : ℕ) (hN : N ≤ deepSubgroup p W k)
    (z s y : D) (hy : Cyc y = Cyc (s * z * s⁻¹) ⊓ W) {l : D → ℤ_[p]} (hl : IsHom p W l)
    (hly : l y = 0) :
    ∀ w ∈ W, cuspCosetPoint N z (w * s) = cuspCosetPoint N z s → PadicInt.toZModPow k (l w) = 0 := by
  intro w hw he
  have hyW : y ∈ W := by
    have h1 : y ∈ Cyc y := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
    rw [hy] at h1; exact h1.2
  have hcl : IsClosed ((W : Set D) ∩ l ⁻¹' {0}) :=
    hl.1.preimage_isClosed_of_isClosed (W.isClosed_of_isOpen hWo) isClosed_singleton
  have hvan : ∀ u ∈ Cyc y, l u = 0 := by
    intro u hu
    have hsub : (Subgroup.zpowers y : Set D) ⊆ (W : Set D) ∩ l ⁻¹' {0} := by
      intro v hv
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      refine ⟨W.zpow_mem hyW m, ?_⟩
      simp [isHom_map_zpow₂ p hl hyW, hly]
    have hu' : u ∈ closure (Subgroup.zpowers y : Set D) := by
      rw [← Subgroup.topologicalClosure_coe]; exact hu
    exact (closure_minimal hsub hcl hu').2
  simp only [cuspCosetPoint] at he
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp he)
  have h1 : ((z ^ m : D) : D ⧸ N) = (((w * s)⁻¹ * s : D) : D ⧸ N) := by
    rw [QuotientGroup.mk_zpow, hm, QuotientGroup.mk_mul N (w * s)⁻¹ s, QuotientGroup.mk_inv]
  have hnn : (z ^ m)⁻¹ * ((w * s)⁻¹ * s) ∈ N := QuotientGroup.eq.mp h1
  set nn := (z ^ m)⁻¹ * ((w * s)⁻¹ * s) with hnn_def
  have hsn : s * nn * s⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem _ hnn s
  have hsnW : s * nn * s⁻¹ ∈ W := (hN hsn).1
  have hv : (s * z * s⁻¹) ^ (-m) = (s * nn * s⁻¹) * w := by
    rw [conj_zpow, hnn_def]; group
  have hvW : (s * z * s⁻¹) ^ (-m) ∈ W := by rw [hv]; exact W.mul_mem hsnW hw
  have hvC : (s * z * s⁻¹) ^ (-m) ∈ Cyc y := by
    rw [hy]
    exact ⟨Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _), hvW⟩
  have hw' : w = (s * nn * s⁻¹)⁻¹ * (s * z * s⁻¹) ^ (-m) := by rw [hv]; group
  rw [hw', hl.2 _ (W.inv_mem hsnW) _ hvW, isHom_map_inv₃ p hl hsnW, hvan _ hvC, add_zero, map_neg,
    (hN hsn).2 l hl, neg_zero]

theorem cusp_om_antisymm {g : ℕ} {W : Subgroup D} (a b : Fin g → W) (l l' : D → ℤ_[p]) :
    om p a b l l' = - om p a b l' l := by
  unfold om
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cusp_om_linear_left {g : ℕ} {W : Subgroup D} (a b : Fin g → W) (l m L : D → ℤ_[p]) (α β : ℤ_[p]) :
    om p a b (fun u => α * l u - β * m u) L = α * om p a b l L - β * om p a b m L := by
  unfold om
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem exists_eq_conj_image_of_mem_cyc {F : Type} [Group F] [TopologicalSpace F] [CompactSpace F] [T2Space D]
    (i : F →* D) (hi : Continuous i) (s : D) (y0 : F) :
    ∀ u ∈ Cyc (s * i y0 * s⁻¹), ∃ f, u = s * i f * s⁻¹ := by
  intro u hu
  have hK : IsClosed (Set.range fun f : F => s * i f * s⁻¹) :=
    (isCompact_range ((continuous_const.mul hi).mul continuous_const)).isClosed
  have hsub : (Subgroup.zpowers (s * i y0 * s⁻¹) : Set D) ⊆ Set.range fun f : F => s * i f * s⁻¹ := by
    intro v hv
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    exact ⟨y0 ^ m, by simp only [map_zpow, conj_zpow]⟩
  have hu' : u ∈ closure (Subgroup.zpowers (s * i y0 * s⁻¹) : Set D) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hu
  obtain ⟨f, hf⟩ := closure_minimal hsub hK hu'
  exact ⟨f, hf.symm⟩

theorem norm_le_zpow_of_toZModPow_mul_eq_zero {a b : ℤ_[p]} {e k : ℕ} (hab : PadicInt.toZModPow k (a * b) = 0)
    (hb : ¬ ∃ y, PadicInt.toZModPow k b = (p : ZMod (p ^ k)) ^ (e + 1) * y) :
    ‖a‖ ≤ (p : ℝ) ^ ((e : ℤ) + 1 - k) := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [toZModPow_eq_zero_iff_norm_le, norm_mul] at hab
  have hb' : (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) < ‖b‖ := by
    by_contra hcon
    push Not at hcon
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton'] at hcon
    obtain ⟨β, hβ⟩ := hcon
    exact hb ⟨PadicInt.toZModPow k β, by rw [← hβ, map_mul, map_pow, map_natCast]; ring⟩
  have hbpos : 0 < ‖b‖ := lt_of_le_of_lt (zpow_pos hpos _).le hb'
  have h1 : ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) / ‖b‖ := (le_div_iff₀ hbpos).mpr hab
  calc ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) / ‖b‖ := h1
    _ ≤ (p : ℝ) ^ (-(k : ℤ)) / (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) :=
        div_le_div_of_nonneg_left (zpow_pos hpos _).le (zpow_pos hpos _) hb'.le
    _ = (p : ℝ) ^ ((e : ℤ) + 1 - k) := by
        rw [← zpow_sub₀ hpos.ne']; congr 1; push_cast; ring

theorem padicInt_eq_zero_of_forall_norm_le_zpow {a : ℤ_[p]} (e : ℕ) (h : ∀ k : ℕ, e < k → ‖a‖ ≤ (p : ℝ) ^ ((e : ℤ) + 1 - k)) :
    a = 0 := by
  by_contra ha
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hpos
  have h1 := h (m + e + 1) (by omega)
  have h2 : ((e : ℤ) + 1 - ((m + e + 1 : ℕ) : ℤ)) = -(m : ℤ) := by push_cast; ring
  rw [h2] at h1
  linarith

theorem orthAll_image_cusp_right [CompactSpace D] [T2Space D] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] {n G : ℕ} {x : Fin n → F}
    {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n}
    (hD : Dbl p x A B i i' r t c0) (hn : 2 ≤ n) (c : Fin n) (y0 : F) :
    OrthAll p (i y0) (i (x c)) := by
  classical
  intro W hWn hWo g' a' b' hS yy yx hyy hyx l hl hdual
  haveI := hWn
  have hyyW : yy ∈ W := by
    obtain ⟨s, hs⟩ := hyy
    have h1 : yy ∈ Cyc yy := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers yy)
    rw [hs] at h1; exact h1.2
  obtain ⟨e, he⟩ := hD.1 W hWo hWn
  refine padicInt_eq_zero_of_forall_norm_le_zpow p e (fun k hek => ?_)
  haveI hNn : (deepSubgroup p W k).Normal := deepSubgroup_normal p W hWn k
  have hNo : IsOpen (deepSubgroup p W k : Set D) := deepSubgroup_open p W hWo hS k
  have hNW : deepSubgroup p W k ≤ W := deepSubgroup_le p W k
  haveI : Finite (D ⧸ deepSubgroup p W k) := Subgroup.quotient_finite_of_isOpen _ hNo
  haveI : Fintype (CuspCosetSpace (deepSubgroup p W k) (i (x c))) := Fintype.ofFinite _
  obtain ⟨Dd, hlc, hc, hi, -, ht⟩ := exists_cosetCocycle_double p hD (deepSubgroup p W k) hNo k c
  have hsum : ∀ b', ∑ o, Dd (t b') o = (if b' = c then 1 else 0) - (if c0 = c then 1 else 0) := by
    intro b'
    simp only [ht b', Finset.sum_sub_distrib]
    congr 1
    · split_ifs
      · exact basePointIndicator_sum p _ _ k
      · simp
    · split_ifs
      · exact basePointIndicator_sum_smul p _ _ k _
      · simp
  obtain ⟨b, u, hu, hb⟩ : ∃ b u, (u = 1 ∨ u = -1) ∧ ∑ o, Dd (t b) o = u := by
    by_cases h0 : c0 = c
    · obtain ⟨b, hbc⟩ : ∃ b : Fin n, b ≠ c := by
        by_cases h : (c : ℕ) = 0
        · exact ⟨⟨1, by omega⟩, fun h' => by rw [Fin.ext_iff] at h'; simp at h'; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h' => h (by rw [← h'])⟩
      exact ⟨b, -1, Or.inr rfl, by rw [hsum, if_neg hbc, if_pos h0]; ring⟩
    · exact ⟨c, 1, Or.inl rfl, by rw [hsum, if_pos rfl, if_neg h0]; ring⟩
  have hw1 : t b ^ W.index ∈ W := Subgroup.pow_index_mem W (t b)
  have hs1 : ∑ o, Dd (t b ^ W.index) o = (p : ZMod (p ^ k)) ^ e * u := by
    rw [isCosetCocycle_sum_pow p _ _ k Dd hc, hb, he]; push_cast; ring
  obtain ⟨g, hg⟩ := cocycleOrbitSum_some p W _ _ k Dd hWn hNW e hek u hu hs1
  obtain ⟨s, hs⟩ := hyx
  have hw1' : (s * g⁻¹) * t b ^ W.index * (s * g⁻¹)⁻¹ ∈ W := hWn.conj_mem _ hw1 _
  have hmove := cocycleOrbitSum_move p W _ _ k Dd hWn hNW hc g s hw1
  obtain ⟨L, hL, hLla⟩ := cocycleOrbitSum_lift p W _ _ k Dd hWn hNW hc hlc hS s
  obtain ⟨lw, hlw, hlwd⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_surfaceForm_eq_eval p hS hw1'
  obtain ⟨l', hl'def⟩ : ∃ l' : D → ℤ_[p], l' = fun v => lw yx * l v - l yx * lw v := ⟨_, rfl⟩
  have hl' : IsHom p W l' := by
    subst hl'def
    exact ⟨(continuousOn_const.mul hl.1).sub (continuousOn_const.mul hlw.1),
      fun v hv v' hv' => by simp only [hl.2 v hv v' hv', hlw.2 v hv v' hv']; ring⟩
  have hl'x : l' yx = 0 := by subst hl'def; ring
  have hst := toZModPow_eq_zero_of_cuspCosetPoint_eq p W _ hWn hWo k le_rfl (i (x c)) s yx hs hl' hl'x
  have hrel := sum_form_cocycleOrbitSum_eq_zero p W _ _ k Dd hWn hNW hc hlc hS s hl' hst
  have hLa : ∀ j, PadicInt.toZModPow k (L (a' j)) = cocycleOrbitSum p W _ _ k Dd s (a' j) :=
    fun j => hLla _ (a' j).2
  have hLb : ∀ j, PadicInt.toZModPow k (L (b' j)) = cocycleOrbitSum p W _ _ k Dd s (b' j) :=
    fun j => hLla _ (b' j).2
  have hom0 : PadicInt.toZModPow k (om p a' b' l' L) = 0 := by
    unfold om
    rw [map_sum]
    simp only [map_sub, map_mul, hLa, hLb]
    exact hrel
  rw [hl'def, cusp_om_linear_left, hdual L hL, hlwd L hL] at hom0
  have hLyy : PadicInt.toZModPow k (L yy) = 0 := by
    rw [hLla yy hyyW]
    obtain ⟨s', hs'⟩ := hyy
    have hyc : yy ∈ Cyc (s' * i y0 * s'⁻¹) := by
      have h1 : yy ∈ Cyc yy := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers yy)
      rw [hs'] at h1; exact h1.1
    obtain ⟨f, hf⟩ := exists_eq_conj_image_of_mem_cyc i hD.2.2.1 s' y0 yy hyc
    rw [hf] at hyyW ⊢
    exact cocycleOrbitSum_conj p W _ _ k Dd hWn hNW hc s (hi f) hyyW
  have hab : PadicInt.toZModPow k (l yx * L ((s * g⁻¹) * t b ^ W.index * (s * g⁻¹)⁻¹)) = 0 := by
    rw [map_sub, map_mul, hLyy, mul_zero, zero_sub, neg_eq_zero] at hom0
    exact hom0
  have hb' : ¬ ∃ y, PadicInt.toZModPow k (L ((s * g⁻¹) * t b ^ W.index * (s * g⁻¹)⁻¹)) =
      (p : ZMod (p ^ k)) ^ (e + 1) * y := by
    rw [hLla _ hw1', hmove]; exact hg
  exact norm_le_zpow_of_toZModPow_mul_eq_zero p hab hb'

theorem orthAll_image_cusp_left [CompactSpace D] [T2Space D] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] {n G : ℕ} {x : Fin n → F}
    {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n}
    (hD : Dbl p x A B i i' r t c0) (hn : 2 ≤ n) (c : Fin n) (y0 : F) :
    OrthAll p (i (x c)) (i y0) := by
  intro W hWn hWo g' a' b' hS yx yy hyx hyy l hl hdual
  have hyyW : yy ∈ W := by
    obtain ⟨s, hs⟩ := hyy
    have h1 : yy ∈ Cyc yy := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers yy)
    rw [hs] at h1; exact h1.2
  obtain ⟨ly, hly, hlyd⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_surfaceForm_eq_eval p hS hyyW
  have h1 := orthAll_image_cusp_right p hD hn c y0 W hWn hWo g' a' b' hS yy yx hyy hyx ly hly hlyd
  rw [← hlyd l hl, cusp_om_antisymm, hdual ly hly, h1, neg_zero]

end

theorem cusp_lifts_orthogonal : CuspLiftsOrthogonal p := by
  intro F _ _ _ _ _ _ g n α β x hF hM D _ _ _ _ _ _ G A B i i' r t c0 hD hn c y
  exact ⟨orthAll_image_cusp_right p hD hn c y, orthAll_image_cusp_left p hD hn c y⟩

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC
