import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.StrongApproximation

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Least.SphericalCharacterParity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Main.Top
open LaplaceEigenvalues (sy ep)
open Proofs₂.MaassHeckeStableSpace (co)
variable {n m N : ℕ} {χ : DirichletCharacter ℂ N} {M : (Ad ℚ)ˣ} {τ : ℚ →+* ℂ}

def syLinearMap : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] GL (Fin n) ℝ → ℂ where
  toFun := sy
  map_add' a b := funext fun x => by simp only [sy, ClassicalMaassForms.pl, Pi.add_apply]; split_ifs <;> ring
  map_smul' a b := funext fun x => by simp only [sy, ClassicalMaassForms.pl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
def clL (e : CompletionRealEquiv τ) : (G ℚ n → ℂ) →ₗ[ℂ] GL (Fin n) ℝ → ℂ := syLinearMap.comp (LinearMap.funLeft ℂ ℂ (infinitePlaceEmbedding _ e))
theorem classicalFunctionLinearMap_apply (e : CompletionRealEquiv τ) (Φ : G ℚ n → ℂ) : clL e Φ = cl e Φ := rfl
theorem signExtension_mul_left (ψ : GL (Fin n) ℝ → ℂ) {a : GL (Fin n) ℝ} (h : 0 < a.val.det) (g) : sy ψ (a * g) = syLinearMap (fun x => ψ (a * x)) g := by
  simp only [syLinearMap, sy, ClassicalMaassForms.pl, mul_assoc, Units.val_mul a, det_mul, mul_pos_iff_of_pos_left h, LinearMap.coe_mk, AddHom.coe_mk]

theorem left (e : CompletionRealEquiv τ) {Φ : G ℚ (m + 1) → ℂ} (h : IsLevelFunctionWithCharacter χ M Φ) {c : ℤ} (hc : IsCoprime c (N : ℤ)) (γ) (hγ : ∀ w, IsIntegralWithLastRowModN w N (gv w (rat γ)) c) (x) :
    Φ (infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * x)) = χ (c : ℤ) * Φ (infinitePlaceEmbedding _ e x) := by
  simpa only [inv_one, mul_one] using s_ClassicalHecke_St_up0 m N χ τ e M Φ γ c 1 x h hc (map_one _) fun w => .inr ⟨map_one _, hγ w⟩

variable [AdeleTopologyProperties ℚ] (e : CompletionRealEquiv τ) {l : Multiset ℂ}
theorem maps (hm : 0 < m) (hN : N ≠ 0) (hM : ∀ v, pv v M.val = N) {Φ : G ℚ (m + 1) → ℂ} (A : IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ) (P : HasNebentypusLevel χ Φ) : cl e Φ ∈ Space m χ l := by
  have hC : LaplaceEigenvalues.CjN M (1 : G ℚ (m + 1)) N := fun κ a b => by
    rw [inv_one, one_mul, mul_one]
    exact ⟨by simp [a], fun w hw => absurd trivial hw, fun v => hM v ▸ b v⟩
  have a := s_LaplaceEigenvalues_St_bk1 _ τ e Φ M 1 N A.cu.1 A.zi A.lev A.rot (map_one _) hC
  have b := s_LaplaceEigenvalues_St_bk2 _ τ e Φ M 1 N hN A.cont A.cu A.lev (map_one _) hC
  simp only [mul_one] at a b
  refine or_iff_not_imp_left.2 fun z => ⟨hm, ⟨m.succ_pos, hN, s_LaplaceEigenvalues_St_syC _ N _ m.succ_pos ⟨a.1, A.bdd.imp fun _ h _ => h _, a.2.1, a.2.2.1, b, by_contra fun k => z (funext fun x => ?_)⟩,
    s_LaplaceEigenvalues_St_syI _ _ l (a.2.2.2 l A.inf)⟩, fun γ h g => ?_⟩
  · push Not at k
    simp only [cl, sy, ClassicalMaassForms.pl]
    split_ifs with s t t
    exacts [by rw [k _ s, k _ t]; simp, by rw [k _ s]; simp, by rw [k _ t]; simp, by simp]
  · have c : IsCoprime (γ.val (Fin.last m) (Fin.last m)) (N : ℤ) := by
      have := congrFun₂ (show γ.val * (γ⁻¹).val = 1 from congrArg Subtype.val (mul_inv_cancel γ)) (Fin.last m) (Fin.last m)
      rw [mul_apply, Fin.sum_univ_castSucc, one_apply_eq] at this
      obtain ⟨t, ht⟩ := Finset.dvd_sum fun b (_ : b ∈ Finset.univ) => (h b).mul_right ((γ⁻¹).val b.castSucc (Fin.last m))
      exact ⟨(γ⁻¹).val (Fin.last m) (Fin.last m), t, by linear_combination this - ht⟩
    have := left e ⟨hN, hM, A.cu.1, A.lev, P⟩ c (SpecialLinearGroup.mapGL ℚ γ) fun w => (s_ClassicalHecke_St_row m N w _ 0).2 γ fun b => by
      rw [Matrix.sub_apply, Matrix.smul_apply]
      induction b using Fin.lastCases with
      | last => simp
      | cast b => simpa [one_apply_ne (Fin.castSucc_lt_last b).ne'] using h b
    rw [show GeneralLinearGroup.map (algebraMap ℚ ℝ) (SpecialLinearGroup.mapGL ℚ γ) = integralToRealGL γ by ext; simp] at this
    rw [cl, signExtension_mul_left _ (one_pos.trans_eq (SpecialLinearGroup.map (algebraMap ℤ ℝ) γ).2.symm), funext this]
    exact congrFun (syLinearMap.map_smul _ fun x => Φ (infinitePlaceEmbedding _ e x)) g

theorem space (χ : DirichletCharacter ℂ N) (M) (hl : l.card = m + 1) : ∃ E : Submodule ℂ (G ℚ (m + 1) → ℂ), FiniteDimensional ℂ E ∧ ∀ Φ, Φ ∈ E ↔ IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ ∧ HasNebentypusLevel χ Φ := by
  obtain ⟨P0, h0, -⟩ := s_ClassicalMaassForms_St_infL _ (G ℚ (m + 1)) (infinitePlaceEmbedding _ e) l hl
  obtain ⟨P1, h1, -⟩ := classical_hecke_aux_one m N χ
  obtain ⟨V, -, hV⟩ := Proofs₂.ConvolutionSpectralDecomposition.linear_levelSubspace_condition (k := ℚ) (m := m + 1) s_converseTheoremPreliminaries_St_base.avg M
  obtain ⟨U, hU, u⟩ := s_LaplaceEigenvalues_St_nearL ℚ (m + 1) M ‖laplaceEigenvalue (m + 1) l‖ m.succ_pos
  have bd := fun φ : AdelicBoundedContinuous ℚ (m + 1) => Exists.intro (p := fun B => ∀ g, ‖φ g‖ ≤ B) _ φ.norm_coe_le_norm
  have := s_ClassicalMaassForms_St_fd0 ℚ _ (V ⊓ (P0 ⊓ Proofs₂.RotationFixedEigenforms.RotationFixedSubmodule (infinitePlaceEmbedding _ e) ⊓ P1).comap co) m.succ_pos U hU fun φ ⟨a, ⟨b, c⟩, _⟩ =>
    have a := (hV φ).1 a
    ⟨a.1, a.2.1, u φ (fun _ => _) ⟨φ.continuous, bd φ, a.1.1, a.2.1⟩ a.2.2 ((s_ClassicalMaassForms_St_q2 _ τ e φ).2 c) fun τ' e' =>
      ⟨(s_LaplaceEigenvalues_St_lap1 ..).2 fun g => s_LaplaceEigenvalues_St_omI _ _ _ ((s_ClassicalMaassForms_St_inf1 ..).1
        (((s_ClassicalMaassForms_St_q2 _ τ e φ).1 l ((h0 _).1 b) τ').1 e') g), le_rfl⟩⟩
  refine ⟨(V ⊓ (P0 ⊓ Proofs₂.RotationFixedEigenforms.RotationFixedSubmodule (infinitePlaceEmbedding _ e) ⊓ P1).comap co).map co, inferInstance, fun Φ => ⟨?_, fun ⟨A, P⟩ => ?_⟩⟩
  · rintro ⟨φ, ⟨a, ⟨b, c⟩, d⟩, rfl⟩
    have a := (hV φ).1 a
    exact ⟨⟨φ.continuous, bd φ, a.1, a.2.1, a.2.2, c, (h0 _).1 b⟩, (h1 _).1 d⟩
  · obtain ⟨B, hB⟩ := A.bdd
    exact ⟨.ofNormedAddCommGroup Φ A.cont B hB, ⟨(hV _).2 ⟨A.cu, A.zi, A.lev⟩, ⟨(h0 _).2 A.inf, A.rot⟩, (h1 _).2 P⟩, rfl⟩

theorem bij (hm : 0 < m) (hN : N ≠ 0) (hM : ∀ v, pv v M.val = N) (hl : l.card = m + 1) :
    Set.BijOn (cl e) {Φ | IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ ∧ HasNebentypusLevel χ Φ} (Space m χ l) ∧ FiniteDimensional ℂ (Submodule.span ℂ (Space m χ l)) := by
  obtain ⟨E, f, hE⟩ := space e χ M hl
  have s : Set.SurjOn (cl e) {Φ | IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ ∧ HasNebentypusLevel χ Φ} (Space m χ l) := by
    rintro φ (rfl | h)
    · exact ⟨0, (hE 0).1 E.zero_mem, (clL e).map_zero⟩
    obtain ⟨M', Φ, -, k, A, P, j⟩ := s_ClassicalHecke_St_ad1 m N χ l φ τ e h
    refine ⟨Φ, ⟨{ A with lev := fun y g ⟨a, b, c⟩ => A.lev y g ⟨a, b, fun v => by rw [k, ← hM]; exact c v⟩ }, P⟩, funext fun x => ?_⟩
    rcases (GeneralLinearGroup.det x).ne_zero.lt_or_gt with t | t
    · exact (signExtension_of_det_neg m.succ_pos _ t).trans ((j _ (by rw [det_mul_reflection m.succ_pos]; exact neg_pos.2 t)).trans
        (h.2.1.2.2.1.hn x ep 1 (by rw [one_smul]; exact (congrArg _ (diagonal_transpose _)).trans ep.val_inv)))
    · exact (signExtension_of_det_pos m.succ_pos _ t).trans (j _ t)
  refine ⟨⟨fun Φ h => maps e hm hN hM h.1 h.2, fun a ha b hb h => sub_eq_zero.1 ?_, s⟩, Submodule.finiteDimensional_of_le (S₂ := E.map (clL e)) (Submodule.span_le.2 fun φ h => ?_)⟩
  · obtain ⟨A, P⟩ := (hE _).1 (sub_mem ((hE a).2 ha) ((hE b).2 hb))
    exact (s_sa m hm N χ M τ e _ ⟨hN, hM, A.cu.1, A.lev, P⟩).2 A.cont (((clL e).map_sub a b).trans (sub_eq_zero.2 h))
  · exact (s h).imp fun Φ x => ⟨(hE Φ).2 x.1, x.2⟩

end GeneralLinearForms.Least.SphericalCharacterParity
