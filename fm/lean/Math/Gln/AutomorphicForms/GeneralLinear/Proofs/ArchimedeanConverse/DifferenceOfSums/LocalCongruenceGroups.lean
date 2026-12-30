import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.DiagonalSigns
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.OpenStabilisers
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.SlabPairing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.WeakLift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsFifthPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem cuspidal_sum_rightTranslate [AdeleTopologyProperties k] (A : St_avg) (m₀ : G k m →₀ ℂ) (φ : G k m → ℂ) (hc : Continuous φ) (hφ : IsCuspidalFunction₂ φ) :
    IsCuspidalFunction₂ fun h => m₀.sum fun y c => c * φ (h * y) := by
  refine ⟨fun γ g hγ => ?_, fun i hi hi' g => ?_⟩
  · simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hφ.1 γ _ hγ]
  · simp only [Finsupp.sum]
    have hj : ∀ j : G k m, Continuous fun y : Blk m i → Ad k => φ (uni y * g * j) := fun j =>
      hc.comp ((GeneralLinearForms.Proofs₂.PureFormTranslates.cont_uni.mul continuous_const).mul continuous_const)
    unfold avg
    rw [integral_finsetSum _ fun j _ => ((A k _).int _ (hj j)).const_mul (m₀ j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul]
    have := hφ.2 i hi hi' (g * j)
    unfold avg at this
    simp only [mul_assoc] at this ⊢
    rw [this, mul_zero]

theorem exists_localCongruenceSubgroup (hf1 : St_f1) (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) (v : Pl k) :
    ∃ J : Subgroup (GL (Fin n) (v.adicCompletion k)), ∀ x, x ∈ J ↔ x ∈ KO v n ∧ ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv v M.val‖ := by
  have h0 : 0 < ‖pv v M.val‖ := by
    rw [norm_pos_iff]
    intro h
    have : pv v M.val * pv v M.inv = 1 := by rw [← map_mul, M.val_inv, map_one]
    rw [h, zero_mul] at this
    exact zero_ne_one this
  rcases lt_or_eq_of_le (hM v) with h | h
  · obtain ⟨J, hJ, -, hK, -⟩ := (hf1 k v n).2.2 _ h0 h
    exact ⟨J, fun x => ⟨fun hx => ⟨hK hx, (hJ x).1 hx⟩, fun hx => (hJ x).2 hx.2⟩⟩
  · refine ⟨KO v n, fun x => ⟨fun hx => ⟨hx, fun a b => ?_⟩, fun hx => hx.1⟩⟩
    rw [h, Matrix.sub_apply, sub_eq_add_neg]
    refine (((hb.nrm v _).2.2 _).2).trans (max_le (((C.ko v x).1 hx a b).1) ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp

theorem exX (hf1 : St_f1) (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) :
    ∃ X : Subgroup (G k n), ∀ y, y ∈ X ↔ Near Set.univ 0 M y := by
  choose J hJ using exists_localCongruenceSubgroup (n := n) hf1 hb C M hM
  refine ⟨(glInfiniteComponent (k := k) (n := n)).ker ⊓ ⨅ v, (J v).comap (gv v), fun y => ?_⟩
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_iInf]
  simp only [Subgroup.mem_comap, hJ]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by rw [h0]; simp, fun v hv => absurd (Set.mem_univ v) hv, h1⟩
  · rintro ⟨h0, -, h1⟩
    refine ⟨Units.ext ?_, h1⟩
    have := norm_le_zero_iff.1 h0
    exact sub_eq_zero.1 this

theorem trivialChar_of_mem_iff_near {X : Subgroup (G k n)} {M : (Ad k)ˣ} (hX : ∀ y, y ∈ X ↔ Near Set.univ 0 M y) : Chr X (fun _ => 1) M := by
  refine ⟨fun x hx => ?_, fun y hy => ⟨(hX y).2 hy, rfl⟩, fun _ _ _ _ => (one_mul 1).symm, fun _ _ => norm_one⟩
  obtain ⟨h0, -, h1⟩ := (hX x).1 hx
  exact ⟨Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h0)), fun v => (h1 v).1⟩

theorem eq_localEmbed_of_near_singleton (C : AdelicGLComponentProperties k n) {v : Pl k} {M : (Ad k)ˣ} {y : G k n} (hy : Near {v} 0 M y) : y = finitePlaceEmbedding v (gv v y) := by
  obtain ⟨h0, h1, -⟩ := hy
  refine C.ext _ _ ?_ fun w => ?_
  · rw [(C.jF v _).1]; exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h0))
  · by_cases e : w = v
    · subst e; rw [(C.jF w _).2.1]
    · rw [(C.jF v _).2.2 w e]; exact h1 w e

theorem lev_sum (C : AdelicGLComponentProperties k m) {u u' : Pl k} (m₀ : G k m →₀ ℂ) (hm₀ : ∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y) {D D' : G k m → ℂ} {M : (Ad k)ˣ}
    (hD : Lev Set.univ M D) (e : ∀ h, D' h = m₀.sum fun y c => c * D (h * y)) (cD' : Continuous D')
    (h1 : ∀ x ∈ KO u m, ∀ g, D' (g * finitePlaceEmbedding u x) = D' g) (h2 : ∀ x ∈ KO u' m, ∀ g, D' (g * finitePlaceEmbedding u' x) = D' g) : Lev Set.univ M D' := by
  refine C.lev _ _ _ cD' fun v _ y g hy => ?_
  by_cases a : v = u
  · subst a; rw [eq_localEmbed_of_near_singleton C hy]; exact h1 _ (hy.2.2 v).1 g
  by_cases b : v = u'
  · subst b; rw [eq_localEmbed_of_near_singleton C hy]; exact h2 _ (hy.2.2 v).1 g
  rw [e, e]
  refine Finsupp.sum_congr fun z hz => ?_
  have hc : y * z = z * y := by
    obtain ⟨z0, z1⟩ := hm₀ z hz
    have y0 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
    refine C.ext _ _ (by rw [map_mul, map_mul, z0, y0]) fun w => ?_
    rw [map_mul, map_mul]
    by_cases e : w = v
    · subst e; rw [z1 w (by simp [a, b]), mul_one, one_mul]
    · rw [hy.2.1 w e, mul_one, one_mul]
  rw [mul_assoc, hc, ← mul_assoc, hD y _ ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩]

theorem sat_zero (v : Pl k) (β : Multiset ℂ) (h : β.card = n) : Sat v (fun _ : G k n => (0 : ℂ)) β :=
  ⟨h, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp [hecke]⟩

end GeneralLinearForms.Proofs₂.DifferenceOfSumsFifthPart
