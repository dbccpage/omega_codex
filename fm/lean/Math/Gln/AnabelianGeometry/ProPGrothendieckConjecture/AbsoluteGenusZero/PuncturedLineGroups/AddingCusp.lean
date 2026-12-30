import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PuncturedLineGroups.MarkingFromCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B F E : Type} [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  {χ : B →* ℤ_[p]ˣ} {M : Mx χ 0 n F E} {C : FunctionFieldGaloisData} {i : C.G →* E} {d : B →* E} {η : Place C.k C.M} {O : ValuationSubring C.Ω}
  (k1 : ∀ γ, M.π (i γ) = 1 ↔ ∃ δ : C.H, δ.restrictScalars C.L = γ) (sec : ∀ x, M.π (d x) = x) (hO : O.comap (algebraMap C.M C.Ω) = η.1) (dg : ∀ x, ∃ γ, i γ = d x ∧ ∀ z, z ∈ O ↔ γ z ∈ O)
include k1 sec hO dg
omit [Pf B] [Pf F] [Pf E] in
theorem curveData_t (γ : C.G) : carriesPlace₅ γ η η := fun z z' e => by
  obtain ⟨γ0, h1, h2⟩ := dg (M.π (i γ))
  obtain ⟨δ, hδ⟩ := (k1 (γ0⁻¹ * γ)).1 (by simp [h1, sec])
  rw [← hO]
  show _ ∈ O ↔ _ ∈ O
  rw [← e, ← mul_inv_cancel_left γ0 γ, ← hδ, h2]
  exact Iff.of_eq (congrArg (γ0 · ∈ O) (δ.commutes z).symm)
theorem exists_extension_add_rational_cusp {S S' b ε π} (dj : IsProPCurveGroupWithData M C i S b ε π) (hη : η ∉ S) (hS : ∀ V, V ∈ S' ↔ V ∈ S ∨ V = η) (st : ∀ γ V V', carriesPlace₅ γ V V' → V ∈ S' → V' ∈ S') :
    ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (A : AddedCusp M d P E') (i' : C.G →* E') (b' : _) (π' : C.H →* P),
      Function.Surjective i' ∧ IsProPCurveGroupWithData A.N C i' S' b' ε π' ∧ ∀ γ, A.N.π (i' γ) = M.π (i γ) := by
  obtain ⟨ic, hg, hχ, hε, hπ, hb, hi⟩ := dj
  replace hi : ∀ δ, i (geometricGaloisInclusion₃ C δ) = M.j (π δ) := hi
  have tη := curveData_t k1 sec hO dg
  let b' : Fin (n + 1) → Place C.k C.M := Fin.snoc (α := fun _ => _) b η
  have e1 : ∀ a, b' (Fin.castSucc a) = b a := fun a => Fin.snoc_castSucc ..
  have e2 : b' (Fin.last n) = η := Fin.snoc_last ..
  have bi : Function.Injective b' := Fin.snoc_injective_of_injective hb.1 fun h => hη ((hb.2.1 _).2 h)
  have mS : ∀ V, V ∈ S' ↔ ∃ a, b' a = V := fun V => by simp only [hS, hb.2.1, Fin.exists_fin_succ', e1, e2, eq_comm]
  obtain ⟨-, ⟨P, _, _, _, _, _, _, π', hπ'⟩, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S'
  have : Pf P := {}
  replace gx := (gx P π' hπ').2 ε hε
  obtain ⟨φ0, f1, f2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π' π hπ'.1 hπ'.2.1 hπ.1 fun δ hδ => (hπ.2.2 _).2 fun N hN hNo hi hU =>
    (hπ'.2.2 _).1 hδ N hN hNo hi fun V O δ hV => hU V O δ fun h => hV ((hS V).2 (.inl h))
  let φ : P →ₜ* F := ⟨φ0, f1⟩
  replace f2 : ∀ δ, φ (π' δ) = π δ := f2
  have φs : Function.Surjective φ := hπ.2.1.forall.2 fun δ => ⟨_, f2 δ⟩
  have : ∀ a, ∃ ν, AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (b' a) ν ∧ (a = Fin.last n → NuO p ε η O ν) ∧ ∀ c, a = Fin.castSucc c → IsConj (π ν) (M.S.c c (ofAdd 1)) := fun a => by
    induction a using Fin.lastCases with
    | last =>
      obtain ⟨ν, hν⟩ := gx η O hO
      exact ⟨ν, ⟨O, e2 ▸ hν⟩, fun _ => hν, fun c e => absurd e.symm (Fin.castSucc_ne_last c)⟩
    | cast a =>
      obtain ⟨ν, h1, h2⟩ := hb.2.2 a
      exact ⟨ν, e1 a ▸ h1, fun e => absurd e (Fin.castSucc_ne_last a), fun c e => Fin.castSucc_injective _ e ▸ h2⟩
  choose ν n1 n2 n3 using this
  obtain ⟨g', T, t1, t2, t3⟩ := exists_system_cusps_isConj_and_eq (x := fun a => π' (ν a)) hε hπ' ⟨bi, mS, fun a => ⟨_, n1 a, .refl _⟩⟩ (Fin.last n)
  have hν := n2 _ rfl
  obtain ⟨rfl, t5⟩ := hopf_genus_eq_and_ker_eq_closure_last_cusp T M.S φ φs (by rwa [hg] at t1) (by rw [t3, f2]; exact (inertia_image_eq_one_of_notMem hπ hO hη).le ⟨_, hν.1, rfl⟩)
  have cu : IsCuspGeneratorFamily p ε S' π' b' fun a => T.c a (ofAdd 1) := ⟨bi, mS, fun a => ⟨_, n1 a, t2 a⟩⟩
  have hχ' : ∀ γ, χ (M.π (d (M.π (i γ)))) = cy p C.L C.Ω γ := fun γ => by rw [sec, hχ]
  obtain ⟨E', _, _, _, N, i', rfl, is, m1, m2, di⟩ := exists_markedExtension_puncturedCurve (.inl rfl) (χ.comp (M.π.toMonoidHom.comp d)) (M.π.toMonoidHom.comp i) (M.π.continuous.comp ic)
    (fun x => (dg x).imp fun _ h => (congrArg M.π h.1).trans (sec x)) k1 hχ' hg S' b' _ π' T hε hπ' cu st
  replace m1 : ∀ γ, N.π (i' γ) = M.π (i γ) := m1
  replace m2 : ∀ δ, i' (geometricGaloisInclusion₃ C δ) = N.j (π' δ) := m2
  obtain ⟨f, g1, g2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift i' i di.1 is ic fun γ h => by
    obtain ⟨δ, rfl⟩ := (k1 γ).1 (by rw [← m1, h, map_one])
    have := N.inj (((m2 δ).symm.trans h).trans (map_one _).symm)
    refine (hi δ).trans ?_
    rw [← f2, this, map_one, map_one]
  refine ⟨P, E', _, _, ‹_›, _, _, ‹_›, ⟨N, ⟨f, g1⟩, φ, hπ'.2.1.forall.2 fun δ => ?_, is.forall.2 fun γ => ?_, φs, t5,
    fun a => (n3 _ a rfl).symm.trans (f2 _ ▸ φ.toMonoidHom.map_isConj (t2 _)), fun _ _ _ _ => by simp [ProPSurfaceGroup.om], fun x => ?_⟩, i', b', π', is, ⟨di.1, di.2.1, di.2.2.1, hε, hπ', cu, m2⟩, m1⟩
  · change f _ = _
    rw [← m2, g2, hi, f2]
  · change M.π (f _) = _
    rw [g2, m1, sec]
  · obtain ⟨γ, h1, h3⟩ := dg x
    obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
    refine ⟨i' γ, by rw [m1, h1, sec], (g2 γ).trans h1, ?_⟩
    rw [t3, ← m2, ← map_inv, ← map_mul, ← map_mul, ← hc, m2, ← h1, hχ]
    exact congrArg _ (puncturedCurve_key N.S.pro hπ'.1 hε hν (inertia_conj_of_carriesPlace O h3 hν.1 (tη γ) (hc _)) (actsOnUniformiserRoots_cyclotomic_of_conj hε hν (tη γ) (hc _)) _ t3)
end ProPGrothendieck.AbsoluteGenusZero
