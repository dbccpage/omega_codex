import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.RationalInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.CosetTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

variable [IsTotallyReal k]

theorem whittaker_mul_maximalCompact {T : Finset (Pl k)} {shT : G k n → ℂ} (hKT : ∀ κ g, (∀ v ∉ T, gv v κ ∈ KO v n) → shT (g * κ) = shT g)
    (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) {κ : G k n} (h0 : glInfiniteComponent κ = 1) (h1 : ∀ v ∉ T, gv v κ ∈ KO v n) (X : G k n) :
    ArchimedeanConverse.WhittakerProduct₂ w shT (X * κ) = ArchimedeanConverse.WhittakerProduct₂ w shT X :=
  wd_congr hKT w (by rw [map_mul, h0, mul_one]) fun v hv => by rw [map_mul, inv_mul_cancel_left]; exact h1 v hv

theorem fxA {T : Finset (Pl k)} {shT : G k (m + 1) → ℂ} (hKT : ∀ κ g, (∀ v ∉ T, gv v κ ∈ KO v (m + 1)) → shT (g * κ) = shT g)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (a : G k m → ℂ) : IsRightFixedAtFinitePlaces T (uw a (ArchimedeanConverse.WhittakerProduct₂ w shT)) := fun κ g h0 h1 => by
  simp only [uw_eq_tsum, ← mul_assoc, whittaker_mul_maximalCompact hKT w h0 h1]

theorem fxB {T : Finset (Pl k)} {shT : G k (m + 1) → ℂ} (hKT : ∀ κ g, (∀ v ∉ T, gv v κ ∈ KO v (m + 1)) → shT (g * κ) = shT g)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (a : G k m → ℂ) : IsRightFixedAtFinitePlaces T (ub a (ArchimedeanConverse.WhittakerProduct₂ w shT)) := fun κ g h0 h1 => by
  simp only [ub_eq_tsum, ← mul_assoc, whittaker_mul_maximalCompact hKT w h0 h1]

theorem exists_gr_dia_eq_dia (hb : St_base) (τ : k →+* ℂ) (z : (Ad k)ˣ) : ∃ z' : ℝˣ, gr τ (blockScalarDiagonal n z : G k n) = blockScalarDiagonal n z' := by
  let f : Ad k →+* ℝ := (Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp ((RingHom.fst _ _).comp pinf)
  refine ⟨Units.map f.toMonoidHom z, ?_⟩
  show GeneralLinearGroup.map f _ = _
  rw [(hb.mat (Ad k) n).dg.2.2.1 n z, ((hb.mat (Ad k) n).map ℝ f).2.2.1, (hb.mat ℝ n).dg.2.2.1 n]
  congr 1
  funext j
  split_ifs
  · rfl
  · exact map_one _

theorem w_cen (hb : St_base) {shT : G k n → ℂ} {w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ}
    (hc : ∀ τ, ∀ z : ℝˣ, ∃ c : ℂ, ∀ g, w τ (blockScalarDiagonal n z * g) = c * w τ g) (hz : ∀ z : (Ad k)ˣ, ∃ e : ℂ, ∀ g, shT (blockScalarDiagonal n z * g) = e * shT g)
    (z : (Ad k)ˣ) : ∃ c : ℂ, ∀ g, ArchimedeanConverse.WhittakerProduct₂ w shT (blockScalarDiagonal n z * g) = c * ArchimedeanConverse.WhittakerProduct₂ w shT g := by
  choose z' hz' using fun τ => exists_gr_dia_eq_dia (n := n) hb τ z
  choose c hc' using fun τ => hc τ (z' τ)
  obtain ⟨e, he⟩ := hz z
  refine ⟨(∏ τ, c τ) * e, fun g => ?_⟩
  unfold ArchimedeanConverse.WhittakerProduct₂
  simp only [map_mul, hz', hc']
  rw [Finset.prod_mul_distrib, he]
  ring

theorem exists_uw_scalar_mul {W : G k (m + 1) → ℂ} (a : G k m → ℂ) (z : (Ad k)ˣ) (h : ∃ c : ℂ, ∀ g, W (blockScalarDiagonal (m + 1) z * g) = c * W g) :
    ∃ c : ℂ, ∀ g, uw a W (blockScalarDiagonal (m + 1) z * g) = c * uw a W g := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun g => ?_⟩
  simp only [uw_eq_tsum]
  rw [← tsum_mul_left]
  refine tsum_congr fun γ => ?_
  rw [← mul_assoc, ← GeneralLinearForms.GodementJacquet.CosetSumTermBound.scalarUnit_mul_comm₂, mul_assoc, hc, mul_assoc]

theorem whittaker_mul_archEmbed (C : AdelicGLComponentProperties k n) {T : Finset (Pl k)} {a : Sys k} {shT : G k n → ℂ} (hT : IsSphericalWhittakerOff 1 T a shT) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ)
    (x : GL (Fin n) (EE k)) (X : G k n) : ArchimedeanConverse.WhittakerProduct₂ w shT (X * jE x) = ArchimedeanConverse.WhittakerProduct₂ (fun τ g => w τ (g * gr τ (jE x))) shT X := by
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [hT.dep (X * jE x) X fun v _ => by rw [map_mul, (C.jE x).2 v, mul_one]]
  simp only [map_mul]

theorem mem_box (hb : AdeleComponentProperties k) {X o : G k n} (h0 : glInfiniteComponent X = glInfiniteComponent o) (h1 : ∀ v, gv v X = gv v o ∨ gv v X = 1) {R : ℝ}
    (ho : ∀ a b, o.val a b ∈ box (k := k) R) (a b : Fin n) : X.val a b ∈ box (k := k) R := by
  refine ⟨?_, fun v => ?_⟩
  · have : pinf (X.val a b) = pinf (o.val a b) := congrArg (fun u : GL (Fin n) (EE k) => u.val a b) h0
    rw [this]; exact (ho a b).1
  · rcases h1 v with h | h
    · have : pv v (X.val a b) = pv v (o.val a b) := congrArg (fun u : GL (Fin n) (v.adicCompletion k) => u.val a b) h
      rw [this]; exact (ho a b).2 v
    · have : pv v (X.val a b) = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b :=
        congrArg (fun u : GL (Fin n) (v.adicCompletion k) => u.val a b) h
      rw [this, Matrix.one_apply]; split_ifs <;> simp

theorem mem_Om_two_of_tt (hb : AdeleComponentProperties k) {u u' : Pl k} {o o' : G k (m + 1)} (ho : o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1)))) (h : IsGluedAtTwoPlaces u u' o 1 o') :
    o' ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))) := by
  have h1 : ∀ v, gv v o' = gv v o ∨ gv v o' = 1 := by
    intro v
    by_cases a : v = u
    · subst a; right; rw [h.at1, map_one, map_one]
    by_cases b : v = u'
    · subst b; right; rw [h.at2, map_one, map_one]
    exact Or.inl (h.off v a b)
  intro a b
  refine ⟨mem_box hb h.inf h1 (fun a b => (ho a b).1) a b, ?_⟩
  exact mem_box hb (X := o'⁻¹) (o := o⁻¹) (by rw [map_inv, map_inv, h.inf])
    (fun v => by rcases h1 v with e | e <;> simp [map_inv, e]) (fun a b => (ho a b).2) a b

theorem tt_mul {u u' : Pl k} {g o t o' : G k (m + 1)} {z : G k m} (h : IsGluedAtTwoPlaces u u' g z t) (h' : IsGluedAtTwoPlaces u u' o 1 o') : IsGluedAtTwoPlaces u u' (g * o) z (t * o') :=
  ⟨by rw [map_mul, map_mul, h.inf, h'.inf], fun v a b => by rw [map_mul, map_mul, h.off v a b, h'.off v a b],
    by rw [map_mul, h.at1, h'.at1, map_one, map_one, mul_one], by rw [map_mul, h.at2, h'.at2, map_one, map_one, mul_one]⟩

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
