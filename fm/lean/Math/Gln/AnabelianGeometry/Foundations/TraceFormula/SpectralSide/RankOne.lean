import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.GaloisRestriction
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {X : Ce ka K}
open DegreeCharacterDensity AutomorphismDegreeMod ResiduePowerAction

theorem valuation_map_eq_one_of_comap₄ {F L : Type} [Field F] [Field L] (f : F →+* L) (s : ValuationSubring L) (x : F) (h : (s.comap f).valuation x = 1) : s.valuation (f x) = 1 :=
  le_antisymm ((s.valuation_le_one_iff _).2 (((s.comap f).valuation_le_one_iff _).1 h.le)) (not_lt.1 fun e => ((comap_valuation_lt_one_iff_map f s x).2 e).ne h)

omit [Fact C.p.Prime] in
theorem card_constantField_eq_char_pow (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) : Nat.card X.kb = C.p ^ (C.f * X.n) := by
  have := hX.1
  have := h.2.2.1
  rw [pow_mul, ← h.2.1, ← hX.2.2.2.1, Module.natCard_eq_pow_finrank (K := ka)]

theorem extensionChart_ok (hE : E0) (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) : IsAdmissibleCurveCoordinates (ExtensionChart₂ C X) X.kb {V | V.comap (algebraMap K X.L) ∈ S} := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := hX.1
  have : CharP X.kb C.p := charP_of_injective_algebraMap (algebraMap ka X.kb).injective _
  obtain ⟨-, hn, -, -, -, hu, hx⟩ := hE ka K X ℚ 1 hX le_rfl
  have hg : ∀ x : P ka K, {V | liesOverPlace₄ X x V}.Finite := fun x => Set.finite_of_ncard_ne_zero (by rw [(hx x).1]; exact (Nat.gcd_pos_of_pos_left _ hn).ne')
  obtain ⟨e⟩ := nonempty_algClosure_algEquiv hX
  refine ⟨h.1, card_constantField_eq_char_pow h hX, hX.1, hX.2.2.1, ?_, fun V hV => ⟨(h.2.2.2.2.2.1 _ hV).1, fun a ha => ?_⟩, fun s s' z a b => ?_⟩
  · obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) h.2.2.2.2.1
    refine (((T.finite_toSet.biUnion fun x _ => hg x).image fun V => V.1).insert ⊤).subset fun V hV => ?_
    by_cases t : V = ⊤
    · exact Or.inl t
    obtain ⟨x, o, -⟩ := (hu ⟨V, FunctionFieldLFunctionRoots.algebraMap_finiteField_mem_valuationSubring₃ h.1 _, t⟩).1
    exact Or.inr ⟨_, Set.mem_biUnion ((hT x).2 (by rw [← o]; exact hV)) o, rfl⟩
  · set A := Algebra.adjoin X.kb (Set.range (ExtensionChart₂ C X).t)
    let Q : X.L → Prop := fun a => ∃ b ∈ A, ∃ c ∈ A, V.valuation c = 1 ∧ a * c = b
    have qa : ∀ x y, Q x → Q y → Q (x + y) := by
      rintro x y ⟨_, p1, c, p2, p3, rfl⟩ ⟨_, q1, d, q2, q3, rfl⟩
      exact ⟨_, add_mem (mul_mem p1 q2) (mul_mem q1 p2), _, mul_mem p2 q2, by simp [p3, q3], by ring⟩
    have qm : ∀ x y, Q x → Q y → Q (x * y) := by
      rintro x y ⟨_, p1, c, p2, p3, rfl⟩ ⟨_, q1, d, q2, q3, rfl⟩
      exact ⟨_, mul_mem p1 q1, _, mul_mem p2 q2, by simp [p3, q3], by ring⟩
    have qc : ∀ c : X.kb, Q (algebraMap _ _ c) := fun c => ⟨_, A.algebraMap_mem c, 1, one_mem _, by simp, mul_one _⟩
    have m : ∀ b ∈ Algebra.adjoin ka (Set.range C.t), algebraMap K X.L b ∈ A := fun b hb => by
      induction hb using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Algebra.subset_adjoin ⟨i, rfl⟩
      | algebraMap c => rw [← hX.2.2.2.2.1]; exact A.algebraMap_mem _
      | add x y _ _ a b => rw [map_add]; exact add_mem a b
      | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
    have qk : ∀ y ∈ V.comap (algebraMap K X.L), Q (algebraMap K _ y) := fun y hy => by
      obtain ⟨b, p1, c, p2, p3, p4⟩ := (h.2.2.2.2.2.1 _ hV).2 y hy
      exact ⟨_, m b p1, _, m c p2, valuation_map_eq_one_of_comap₄ _ _ _ p3, by rw [← map_mul, p4]⟩
    change Q a
    by_cases t : V = ⊤
    · have ha' : a ∈ Algebra.adjoin K (Set.range (algebraMap X.kb X.L)) := hX.2.2.2.2.2.2 ▸ Algebra.mem_top
      clear ha
      induction ha' using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨c, rfl⟩ := hx; exact qc c
      | algebraMap c => exact qk c (by rw [t]; trivial)
      | add x y _ _ a b => exact qa _ _ a b
      | mul x y _ _ a b => exact qm _ _ a b
    obtain ⟨x, o, -⟩ := (hu ⟨V, FunctionFieldLFunctionRoots.algebraMap_finiteField_mem_valuationSubring₃ h.1 _, t⟩).1
    have qs : ∀ y, (∀ W, liesOverPlace₄ X x W → y ∈ W.1) → Q y := fun y hy => by
      rw [(hx x).2.2] at hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨c, hc, rfl⟩ := hy; exact qk c (by rw [← o] at hc; exact hc)
      | zero => simpa using qc 0
      | add x y _ _ a b => exact qa _ _ a b
      | smul c y _ a => rw [Algebra.smul_def]; exact qm _ _ (qc c) a
    obtain ⟨u, u1, u2⟩ := exists_unit_mul_mem_places hX.2.2.1 (hg x).toFinset ⟨V, FunctionFieldLFunctionRoots.algebraMap_finiteField_mem_valuationSubring₃ h.1 _, t⟩ a ha
    obtain ⟨_, p1, c, p2, p3, rfl⟩ := qs u fun W hW => (u2 W (by simpa using hW)).1
    obtain ⟨_, q1, d, q2, q3, rfl⟩ := qs (u * a) fun W hW => (u2 W (by simpa using hW)).2
    exact ⟨_, mul_mem q1 p2, _, mul_mem p1 q2, by rw [map_mul, map_mul, p3, q3, show V.valuation u = 1 from u1]; simp, by ring⟩
  · obtain ⟨s, rfl⟩ := comapValuationSubring_surjective e s
    obtain ⟨s', rfl⟩ := comapValuationSubring_surjective e s'
    obtain ⟨γ, hγ, rfl⟩ := h.2.2.2.2.2.2 s s' _ ((ov_extensionChart_comap_iff e s z).1 a) ((ov_extensionChart_comap_iff e s' z).1 b)
    obtain ⟨g, rfl⟩ := exists_galoisRestrictHom_eq e hX γ fun c => hγ.2 _ ⟨_, Nat.mul_pos hf hn, by
      have := Fintype.ofFinite X.kb
      rw [← map_pow, ← map_pow, ← map_pow, ← card_constantField_eq_char_pow h hX, Nat.card_eq_fintype_card, FiniteField.pow_card]⟩
    refine ⟨g, ⟨trivial, fun x ⟨n, p, q⟩ => e.injective ?_⟩, ?_⟩
    · rw [← galoisRestrictHom_apply]; exact hγ.2 _ ⟨n, p, (embedding_pow_eq_self_iff e x _).2 q⟩
    · ext x
      have := galoisRestrictHom_apply e g⁻¹ x
      rw [map_inv] at this
      change e (g⁻¹ x) ∈ s ↔ (GaloisRestrictHom e g)⁻¹ (e x) ∈ s
      rw [this]

omit [Fact C.p.Prime] in
theorem galoisRestrictHom_mem (e : Cl X.L ≃ₐ[K] Cl K) (g : ConstantExtensionFixingSubgroup (ExtensionChart₂ C X) 1) : GaloisRestrictHom e g.1 ∈ ConstantExtensionFixingSubgroup C X.n := mem_gc.2 fun x hx => by
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [galoisRestrictHom_apply, mem_gc.1 g.2 x (by simpa [embedding_pow_eq_self_iff] using hx)]

theorem gl_one_mul_comm {F : Type} [Field F] (a b : GL (Fin 1) F) : a * b = b * a := by
  ext i j; simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]

theorem roots_charpoly_gl_one {F : Type} [Field F] (a : GL (Fin 1) F) : a.val.charpoly.roots = {(GeneralLinearGroup.det a : F)} := by
  simp [Matrix.charpoly, Matrix.det_unique]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
