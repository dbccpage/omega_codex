import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.Superdiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffVectorConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem act_mapDomain_localComponent {u : Pl k} (μG : G k n →₀ ℂ) (w : GL (Fin n) (u.adicCompletion k) → ℂ) (g : G k n) :
    act (μG.mapDomain (gv u)) w (gv u g) = act μG (fun x => w (gv u x)) g := by
  unfold act
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  simp only [map_mul]

theorem near_j (hc : St_cmp) {u : Pl k} (M : (Ad k)ˣ) {κ : GL (Fin n) (u.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)) : Near ({u} : Finset (Pl k)) 0 M (finitePlaceEmbedding u κ) := by
  have J := (hc k n).jF u κ
  refine ⟨by rw [J.1]; simp, fun v hv => J.2.2 v (by simpa using hv), fun v => ?_⟩
  rcases eq_or_ne v u with rfl | hv
  · rw [J.2.1]; exact hκ
  · rw [J.2.2 v hv]; exact ⟨one_mem _, fun a b => by simp⟩

theorem on_j (hc : St_cmp) {u : Pl k} (x : GL (Fin n) (u.adicCompletion k)) : IsTrivialOffPlaces {u} (finitePlaceEmbedding u x) :=
  ⟨((hc k n).jF u x).1, fun v hv => ((hc k n).jF u x).2.2 v (by simpa using hv)⟩

theorem mirabolic_localEmbedding_of_mirabolic (hb : St_bas) (hc : St_cmp) {u : Pl k} {p : ℕ} {x : GL (Fin n) (u.adicCompletion k)} (hx : IsUnipotentFromRow p x) : IsUnipotentFromRow p (finitePlaceEmbedding u x) := by
  have J := (hc k n).jF u x
  refine mirabolic_of_components₂ hb (by rw [J.1]; exact mirabolic_one _ _) fun w => ?_
  rcases eq_or_ne w u with rfl | hw
  · rw [J.2.1]; exact hx
  · rw [J.2.2 w hw]; exact mirabolic_one _ _

theorem exists_cutoff_act (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hcut : WhittakerRays.St_cut) (u : Pl k) (m : ℕ) (c : k) (t₀ : u.adicCompletion k) (c0 : c ≠ 0) (m0 : 0 < m) (t00 : t₀ ≠ 0) (t01 : ‖t₀‖ ≤ 1)
    (hψ : ∀ x : u.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev u x) = 1) :
    ∃ (μ : GL (Fin (m + 1)) (u.adicCompletion k) →₀ ℂ) (t : u.adicCompletion k) (A : Set (GL (Fin m) (u.adicCompletion k))), t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ (∀ κ ∈ PrincipalCongruenceSubgroup₉ u m t, κ ∈ A) ∧
      (∀ w, IsCongruenceRightInvariant u t₀ w → IsCongruenceRightInvariant u t (act μ w)) ∧ ∀ w, IsLocalWhittakerType u c w → IsCongruenceRightInvariant u t₀ w → (∀ h ∉ A, act μ w (up m.le_succ h) = 0) ∧
        ∀ h ∈ A, ∃ b η, Uni b ∧ η ∈ PrincipalCongruenceSubgroup₉ u m t₀ ∧ h = b * η ∧ act μ w (up m.le_succ h) = psi (algebraMap k _ c * ev u (sup 0 b)) * w 1 := by
  obtain ⟨M₀, i1, i2, i3⟩ := exists_idele_supported_at hc hm u (Units.mk0 t₀ t00)
  rw [Units.val_mk0] at i2
  have hMd : IsModulus₂ (({u} : Finset (Pl k)) : Set (Pl k)) M₀ := by
    refine ⟨i1, fun v => ?_, fun v hv => by rw [i3 v (by simpa using hv)]; simp⟩
    rcases eq_or_ne v u with rfl | hv
    · rw [i2]; exact t01
    · rw [i3 v hv]; simp
  obtain ⟨μG, M, U, hM, -, hU, hcov, hΛ⟩ := hcut k (m + 1) c {u} M₀ 0 m c0 (Nat.zero_le _) (Nat.lt_succ_self _) (Finset.singleton_nonempty u) hMd
  have levΛ : ∀ w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ, IsCongruenceRightInvariant u t₀ w → Lev (({u} : Finset (Pl k)) : Set (Pl k)) M₀ (fun x => w (gv u x)) := by
    intro w hw y g hy
    show w (gv u (g * y)) = w (gv u g)
    rw [map_mul]
    exact hw _ (hy.2.2 u).1 (by rw [← i2]; exact (hy.2.2 u).2) _
  have tyΛ : ∀ w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ, IsLocalWhittakerType u c w → IsPartialWhittakerType c {u} 0 (fun x => w (gv u x)) := by
    intro w hw y g hz hon
    show w (gv u (y * g)) = psi (algebraMap k _ c * sup 0 y) * w (gv u g)
    have hy : Uni (gv u y) := ((((hm (Ad k) (m + 1)).map _ (pv u)).2.2.2 y).2.2.2 0 hz).1
    rw [map_mul, hw _ _ hy, sup_on hb hm hon]
  have J := (hc k (m + 1)).jF u
  refine ⟨μG.mapDomain (gv u), pv u M.val, {h | ∃ b, ∃ η ∈ U, IsUnipotentFromRow 0 b ∧ finitePlaceEmbedding u (up m.le_succ h) = b * η}, (M.isUnit.map (pv u)).ne_zero, hM.2.1 u, fun κ hκ => ?_, fun w hw κ hκ1 hκ2 g => ?_, fun w hw hs => ⟨fun h hA => ?_, fun h hA => ?_⟩⟩
  · obtain ⟨b, η', h1, h2, -, h3⟩ := hcov _ (near_j hc M (up_kl hb hm (hM.2.1 u) hκ)) (mirabolic_localEmbedding_of_mirabolic hb hc (mirabolic_upperLeftEmbedding hm κ))
    exact ⟨b, η', h1, h2, h3⟩
  · have h1 := (hΛ _ (levΛ w hw)).1 (finitePlaceEmbedding u κ) (finitePlaceEmbedding u g) (near_j hc M ⟨hκ1, hκ2⟩)
    rw [← act_mapDomain_localComponent, ← act_mapDomain_localComponent, map_mul, (J g).2.1, (J κ).2.1] at h1
    exact h1
  · have H := (((hΛ _ (levΛ w hs)).2 (finitePlaceEmbedding u (up m.le_succ h)) 1 (on_j hc _) (mirabolic_localEmbedding_of_mirabolic hb hc (mirabolic_upperLeftEmbedding hm h)) (fun _ _ => map_one _)).2 (tyΛ w hw)).2
      (fun b η hη hq e => hA ⟨b, η, hη, hq, e⟩)
    rw [mul_one, ← act_mapDomain_localComponent, (J _).2.1] at H
    exact H
  · obtain ⟨b, η, hη, hq, e⟩ := hA
    have H := (((hΛ _ (levΛ w hs)).2 (finitePlaceEmbedding u (up m.le_succ h)) 1 (on_j hc _) (mirabolic_localEmbedding_of_mirabolic hb hc (mirabolic_upperLeftEmbedding hm h)) (fun _ _ => map_one _)).2 (tyΛ w hw)).1 b η hη hq e
    rw [mul_one, mul_one, ← act_mapDomain_localComponent, (J _).2.1] at H
    have hUb : Uni (gv u b) := ((hm _ (m + 1)).z0 _).1.2 ((((hm (Ad k) (m + 1)).map _ (pv u)).2.2.2 b).2.2.1 0 hq)
    have hK : gv u η ∈ PrincipalCongruenceSubgroup₉ u (m + 1) t₀ := ⟨((hU η hη).2.2 u).1, by rw [← i2]; exact ((hU η hη).2.2 u).2⟩
    have e' : up m.le_succ h = gv u b * gv u η := by rw [← map_mul, ← e, (J _).2.1]
    obtain ⟨b', η', h1, h2, h3, x, hx, h4⟩ := dec hb hm m0 t01 hUb hK e'
    refine ⟨b', η', h1, h2, h3, ?_⟩
    rw [H]
    have := hw (gv u b) 1 hUb
    rw [mul_one] at this
    rw [this, h4, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.ev_add, mul_add, (hp k).1, hψ x hx, mul_one]

end GeneralLinearForms.Proofs₂.CutoffVectorConstruction
