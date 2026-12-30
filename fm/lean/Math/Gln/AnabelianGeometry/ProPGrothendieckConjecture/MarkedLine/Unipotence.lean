import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurjectiveCase

noncomputable section
namespace ProPGrothendieck.MarkedLine
open CurvesBelowTowersStatements
theorem cyclotomic_eq_one_of_mem_geometricGalois (p : ℕ) [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω} {s : Ω ≃ₐ[F] Ω} (h : s ∈ Ge F) : ck p s = 1 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  rw [ck, CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) 1 s.toRingEquiv fun y => ((mem_Ge_iff_fixes_algebraic F s).1 h _ (mem_algebraicClosure_iff.1 y.2)).symm, map_one, Units.val_one]
theorem up_of : G1 → AutomorphismWeightFiltration → NoWeightAboveOne → GeometricActionInnerCriterion := by
  intro g1 mg wt p _ Q _ _ _ _ _ _ n x mk pp p2 K Ω _ _ _ _ _ _ F D O cv hO
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have := cv.2.2.2.1
  have := Ge_normal₃ F
  obtain ⟨L, I, φ, h0, hi, hj⟩ := mg p Q n x mk pp
  obtain ⟨-, -, -, st, -, hk⟩ := g1 p Q n x mk pp
  have C : ∀ (A : MarkedOuterAction p x F Ω) (δ : A.E → MulAut Q), (∀ q, Continuous fun e => δ e q) → (∀ e, A.π e = 1 → DifferByInner id (δ e)) → (∀ e, A.π e ∈ Ge F → δ e ∈ L 0) →
      (∀ a b, δ (a * b) = A.ρ a * δ b * (A.ρ a)⁻¹ * δ a) → (∀ j, (∀ e, A.π e ∈ Ge F → δ e ∈ L j) → ∀ s, ∃ d ∈ L j, ∀ u, δ (s * u * s⁻¹) = A.ρ s * (A.ρ u * d * (A.ρ u)⁻¹ * δ u * d⁻¹) * (A.ρ s)⁻¹) →
      ∀ j e, A.π e ∈ Ge F → δ e ∈ L j := by
    intro A δ dc di d0 dm de j
    induction j with
    | zero => exact d0
    | succ j ih =>
      obtain ⟨a1, a2, a3⟩ := hj j
      refine fun e he => (a1 _).2 ⟨ih e he, fun w => ?_⟩
      obtain ⟨a3, a4⟩ := a3 w
      have cj : ∀ u, A.π u ∈ Ge F → ∀ d ∈ L j, φ j w (A.ρ u * d * (A.ρ u)⁻¹) = φ j w d := fun u hu d hd => by
        rw [(a2 d hd _ _ (A.st u)).2, cyclotomic_eq_one_of_mem_geometricGalois p hu, one_pow, one_mul]
      have ad : ∀ a b, A.π a ∈ Ge F → A.π b ∈ Ge F → φ j w (δ (a * b)) = φ j w (δ a) + φ j w (δ b) := fun a b ha hb => by
        rw [dm, a3 _ (a2 _ (ih b hb) _ _ (A.st a)).1 _ (ih a ha), cj a ha _ (ih b hb), add_comm]
      have z : ∀ e, A.π e = 1 → φ j w (δ e) = 0 := fun e h => ((a1 _).1 ((hi _).2 (di e h) _)).2 w
      choose σ hσ using A.πs
      have r : ∀ e, A.π e ∈ Ge F → φ j w (δ (σ (A.π e))) = φ j w (δ e) := fun e h => by
        have := ad (σ (A.π e) * e⁻¹) e (by simp [hσ]) h
        rwa [z (_ * e⁻¹) (by simp [hσ]), zero_add, inv_mul_cancel_right] at this
      let l : Ge F →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun u => .ofAdd (φ j w (δ (σ u)))) fun a b => by
        rw [← ofAdd_add, ← ad _ _ (by simp [hσ]) (by simp [hσ]), ← r (_ * _) (by simpa [hσ] using mul_mem a.2 b.2)]; simp [hσ]
      have : CompactSpace ((Ge F).comap A.π) := isCompact_iff_compactSpace.1 ((isClosed_Ge F).preimage A.πc).isCompact
      have qc : Continuous fun e : (Ge F).comap A.π => (⟨A.π e, e.2⟩ : Ge F) := (A.πc.comp continuous_subtype_val).subtype_mk _
      have := wt p p2 K Ω F D O cv hO j l ((qc.isClosedMap.isQuotientMap qc fun u => ⟨⟨σ u, by simp [hσ]⟩, Subtype.ext (hσ _)⟩).continuous_iff.2
        (continuous_ofAdd.comp ((a4 _ (fun e : (Ge F).comap A.π => δ e) (fun e => ih e e.2) fun q => (dc q).comp continuous_subtype_val).congr fun e => (r e e.2).symm))) fun s u v h => by
          obtain ⟨d, hd, H⟩ := de j ih (σ s)
          have hu : A.π (σ u) ∈ Ge F := by simp [hσ]
          have b := (a2 d hd _ _ (A.st (σ u))).1
          have c := mul_mem b (ih _ hu)
          have i := a3 _ (mul_mem c (inv_mem hd)) _ hd
          rw [inv_mul_cancel_right, a3 _ b _ (ih _ hu), cj _ hu _ hd, add_comm, add_left_inj] at i
          have e : A.π (σ s * σ u * (σ s)⁻¹) = v := by simp [hσ, h]
          change φ j w (δ (σ v)) = _ * φ j w (δ (σ u))
          rw [← e, r _ (e ▸ v.2), H, (a2 _ (mul_mem c (inv_mem hd)) _ _ (A.st _)).2, ← i, hσ]
      rw [← r e he]
      exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this ⟨_, he⟩)
  refine fun A => ⟨fun n3 e he => (hi _).1 fun j => C A A.ρ (fun q => A.ρc.comp (.prodMk_left q)) A.inn (fun e he => (h0 _).2 ⟨cyclotomic_eq_one_of_mem_geometricGalois p he ▸ A.st e, fun i i' j k o =>
    ka_eq_zero_of_degenerate g1 mk pp o (A.st e) ?_⟩) (by simp) (fun j _ s => ⟨1, one_mem _, by simp⟩) j e he, fun B H hH h1 h2 => ?_⟩
  · have := o.1; have := o.2.1; have := o.2.2.1; have := o.2.2.2
    rw [← or_assoc]; left; omega
  let P := (A.π.comp (.fst _ B.E)).eqLocus (B.π.comp (.snd _ _))
  have c1 : Continuous fun e : P => e.1.1 := by fun_prop
  have c2 : Continuous fun e : P => e.1.2 := by fun_prop
  have : CompactSpace P := isCompact_iff_compactSpace.1 (isClosed_eq (A.πc.comp continuous_fst) (B.πc.comp continuous_snd)).isCompact
  let E : MarkedOuterAction p x F Ω := ⟨P, (A.π.comp (.fst _ _)).comp P.subtype, (A.ρ.comp (.fst _ _)).comp P.subtype, A.πc.comp c1, fun s =>
    let ⟨a, ha⟩ := A.πs s; let ⟨b, hb⟩ := B.πs s; ⟨⟨(a, b), ha.trans hb.symm⟩, ha⟩, A.ρc.comp (c1.prodMap continuous_id), fun e => A.st _, fun e => A.inn _⟩
  let δ : P → MulAut Q := fun e => A.ρ e.1.1 * (B.ρ e.1.2)⁻¹
  have io : ∀ e : P, DifferByInner (A.ρ e.1.1) (B.ρ e.1.2) ↔ DifferByInner id (δ e) := fun e => ⟨fun h => h.symm.imp fun q h y => by simpa [δ] using h ((B.ρ e.1.2)⁻¹ y),
    fun h => DifferByInner.symm (h.imp fun q h y => by simpa [δ] using h (B.ρ e.1.2 y))⟩
  have dm : ∀ a b, δ (a * b) = E.ρ a * δ b * (E.ρ a)⁻¹ * δ a := fun a b => by
    change A.ρ (a.1.1 * b.1.1) * (B.ρ (a.1.2 * b.1.2))⁻¹ = A.ρ a.1.1 * _ * (A.ρ a.1.1)⁻¹ * _
    simp only [δ, map_mul]; group
  have al : ∀ j, (∀ e, E.π e ∈ Ge F → δ e ∈ L j) → ∀ s, δ s ∈ L j := fun j h s => by
    obtain ⟨t, ht, m⟩ := hH (E.π s)
    obtain ⟨t, rfl⟩ := E.πs t
    rw [← inv_mul_cancel_right s t, dm]
    exact mul_mem ((hj j).2.1 _ ((hi _).2 ((io t).1 (h1 _ _ t.2 ht)) j) _ _ (E.st _)).1 (h _ (by simpa using m))
  refine fun e f h => (io ⟨(e, f), h⟩).2 ((hi _).1 fun j => al j (C E δ (fun q => ?_) (fun e h => (io e).1 (h1 _ _ e.2 (h ▸ one_mem H :))) (fun e h => ?_) dm (fun j h s => ?_) j) _)
  · simpa [δ, Function.comp_def] using A.ρc.comp (c1.prodMk (B.ρc.comp (c2.inv.prodMk (continuous_const (y := q)))))
  · have a : PreservesMarks p x (A.ρ e.1.1) 1 := cyclotomic_eq_one_of_mem_geometricGalois p h ▸ A.st e.1.1
    have b : PreservesMarks p x (B.ρ e.1.2) 1 := cyclotomic_eq_one_of_mem_geometricGalois p (show B.π e.1.2 ∈ _ from e.2 ▸ h) ▸ B.st e.1.2
    obtain ⟨-, a', e1, c⟩ := st _ _ _ _ b b
    obtain rfl : a' = 1 := by simpa using e1
    have s : PreservesMarks p x (δ e) 1 := by simpa using (st _ _ _ _ a c).1
    refine (h0 _).2 ⟨s, fun i i' j k o => ?_⟩
    have := (hk i i' j k o).2.1 _ _ _ _ s b
    rw [inv_mul_cancel_right, one_mul] at this
    exact right_eq_add.1 ((h2 _ _ e.2 h i i' j k o).symm.trans this)
  · refine ⟨E.ρ s⁻¹ * (δ s)⁻¹ * (E.ρ s⁻¹)⁻¹, ((hj j).2.1 _ (inv_mem (al j h s)) _ _ (E.st _)).1, fun u => ?_⟩
    change A.ρ (s.1.1 * u.1.1 * s.1.1⁻¹) * (B.ρ (s.1.2 * u.1.2 * s.1.2⁻¹))⁻¹ = A.ρ s.1.1 * (A.ρ u.1.1 * (A.ρ s.1.1⁻¹ * _ * (A.ρ s.1.1⁻¹)⁻¹) * (A.ρ u.1.1)⁻¹ * _ * (A.ρ s.1.1⁻¹ * _ * (A.ρ s.1.1⁻¹)⁻¹)⁻¹) * (A.ρ s.1.1)⁻¹
    simp only [δ, map_mul, map_inv]; group
end ProPGrothendieck.MarkedLine
