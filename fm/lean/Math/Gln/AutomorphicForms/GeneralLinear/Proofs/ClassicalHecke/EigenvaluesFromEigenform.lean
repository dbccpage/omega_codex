import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvaluesFromEigenform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem uniq (hq3 : ClassicalHecke.St_q3) (p : ℕ) (hp : p.Prime) (v w : Pl ℚ) (hv : q v = p) (hw : q w = p) : w = v := by
  by_contra hne
  have h1 := (hq3 v p hp hv).2.1 w hne
  have h2 := ((hq3 w p hp hw).2.2.1 (p : ℤ)).2.1 (by rw [Int.cast_natCast]; exact h1)
  exact h2 dvd_rfl

theorem positiveDetExtension_const_mul {n : ℕ} (c : ℂ) (f : GL (Fin n) ℝ → ℂ) : ClassicalHecke.pl (fun x => c * f x) = c • ClassicalHecke.pl f := by
  funext x
  simp only [ClassicalHecke.pl, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem main : AdelicAnalysis.St_bas → ClassicalHecke.RatFinitePlacesPrimes → ClassicalHecke.St_q3 → ClassicalHecke.HeckeOperatorLinear → ClassicalHecke.St_pick → ClassicalHecke.St_mu → ClassicalHecke.HeckeActionOnEigenformCombination := by
  intro _ hq3a hq3 htmL hpick hmu n N χ τ e M s Φ φ hs hsp hΦ hx
  have hT0 : ∀ m, Tm χ m (0 : GL (Fin (n + 1)) ℝ → ℂ) = 0 := by
    intro m
    have h := (htmL n N χ m).1 1 0 0
    simp only [smul_zero, add_zero, one_smul] at h
    have h2 := (htmL n N χ m).1 1 0 (0 : GL (Fin (n + 1)) ℝ → ℂ)
    simp only [smul_zero, zero_add, one_smul] at h2
    exact left_eq_add.1 h2
  let T : {m : ℕ // m ≠ 0 ∧ m.Coprime N} → (GL (Fin (n + 1)) ℝ → ℂ) →ₗ[ℂ] (GL (Fin (n + 1)) ℝ → ℂ) := fun i =>
    { toFun := Tm χ i.1
      map_add' := fun f g => by have h := (htmL n N χ i.1).1 1 f g; simpa only [one_smul] using h
      map_smul' := fun c f => by
        have h := (htmL n N χ i.1).1 c f 0
        simpa only [add_zero, hT0, RingHom.id_apply] using h }
  let L : AdelicBoundedContinuous ℚ (n + 1) →ₗ[ℂ] (GL (Fin (n + 1)) ℝ → ℂ) :=
    { toFun := fun ψ => ClassicalHecke.pl fun x => ψ (infinitePlaceEmbedding _ e x)
      map_add' := fun f g => by
        funext x; simp only [ClassicalHecke.pl, Pi.add_apply, BoundedContinuousFunction.coe_add]; split_ifs <;> simp
      map_smul' := fun c f => by
        funext x; simp only [ClassicalHecke.pl, Pi.smul_apply, BoundedContinuousFunction.coe_smul, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }
  let a : s → Pl ℚ → Multiset ℂ := fun ψ u => if hu : ‖pv u M.val‖ = 1 then ((hs ψ.1 ψ.2).2 u hu).choose else 0
  have ha : ∀ (ψ : s) u, ‖pv u M.val‖ = 1 → Sat u (⇑ψ.1 : G ℚ (n + 1) → ℂ) (a ψ u) ∧ (0 : ℂ) ∉ a ψ u := by
    intro ψ u hu
    simp only [a, dif_pos hu]
    exact ((hs ψ.1 ψ.2).2 u hu).choose_spec
  let b : s → ℕ → Multiset ℂ := fun ψ p => if h : ∃ v : Pl ℚ, q v = p then (a ψ h.choose).map (·⁻¹) else 0
  have hb : ∀ (ψ : s) (p : ℕ) v, p.Prime → q v = p → b ψ p = (a ψ v).map (·⁻¹) := by
    intro ψ p v hp hv
    have h : ∃ v : Pl ℚ, q v = p := ⟨v, hv⟩
    simp only [b, dif_pos h]
    rw [uniq hq3 p hp v h.choose hv h.choose_spec]
  have hu1 : ∀ (ψ : s) (p : ℕ) v, p.Prime → q v = p → ¬ p ∣ N → ‖pv v M.val‖ = 1 := by
    intro ψ p v hp hv hpN
    rw [(hs ψ.1 ψ.2).1.2.1 v]
    have h := ((hq3 v p hp hv).2.2.1 (N : ℤ)).2.2 (fun h => hpN (Int.natCast_dvd_natCast.1 h))
    rwa [Int.cast_natCast] at h
  have heig : ∀ (ψ : s) i, T i (L ψ.1) = muT χ (b ψ) i.1 • L ψ.1 := by
    intro ψ i
    show Tm χ i.1 (ClassicalHecke.pl fun x => ψ.1 (infinitePlaceEmbedding _ e x)) = muT χ (b ψ) i.1 • ClassicalHecke.pl fun x => ψ.1 (infinitePlaceEmbedding _ e x)
    rw [(htmL n N χ i.1).2 i.2.1, hmu n N χ τ e M ψ.1 (b ψ) (hs ψ.1 ψ.2).1 (fun p hp hpN => by
      obtain ⟨v, hv⟩ := hq3a.1 p hp
      exact ⟨v, a ψ v, hv, (ha ψ v (hu1 ψ p v hp hv hpN)).1, (ha ψ v (hu1 ψ p v hp hv hpN)).2, hb ψ p v hp hv⟩) i.1 i.2.1 i.2.2, positiveDetExtension_const_mul]
  have hLΦ : L Φ = ClassicalHecke.pl φ := by
    funext x
    show ClassicalHecke.pl (fun x => Φ (infinitePlaceEmbedding _ e x)) x = ClassicalHecke.pl φ x
    simp only [ClassicalHecke.pl]
    split_ifs with h
    · exact hΦ x h
    · rfl
  have hmem : ClassicalHecke.pl φ ∈ Submodule.span ℂ (Set.range fun ψ : s => L ψ.1) := by
    rw [← hLΦ]
    have h := Submodule.mem_map_of_mem (f := L) hsp
    rw [Submodule.map_span, Set.image_eq_range] at h
    exact h
  have hne : ClassicalHecke.pl φ ≠ 0 := by
    obtain ⟨x, hx1, hx2⟩ := hx
    intro h0
    have := congrFun h0 x
    simp only [ClassicalHecke.pl, if_pos hx1, Pi.zero_apply] at this
    exact hx2 this
  obtain ⟨ψ, -, hψ⟩ := hpick _ s _ T (fun ψ : s => L ψ.1) (fun ψ i => muT χ (b ψ) i.1) heig _ hmem hne
  refine ⟨ψ.1, ψ.2, a ψ, b ψ, fun u hu => (ha ψ u hu).1, fun p v hp hv _ => hb ψ p v hp hv, fun m c hE => ?_⟩
  refine hψ ⟨m, hE.1, hE.2.1⟩ c ?_
  show Tm χ m (ClassicalHecke.pl φ) = c • ClassicalHecke.pl φ
  rw [(htmL n N χ m).2 hE.1, ← positiveDetExtension_const_mul]
  congr 1
  funext g
  exact hE.2.2 g

end GeneralLinearForms.Proofs₂.EigenvaluesFromEigenform
