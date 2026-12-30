import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicGroupComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem infiniteComponent_val_apply (g : G k n) (a b) : (glInfiniteComponent g).val a b = pinf (g.val a b) := rfl
theorem ginf_inv_apply_eq_pinf (g : G k n) (a b) : (glInfiniteComponent g).inv a b = pinf (g.inv a b) := rfl
theorem localComponent_val_apply₂ (v : Pl k) (g : G k n) (a b) : (gv v g).val a b = pv v (g.val a b) := rfl
theorem localComponent_inv_apply (v : Pl k) (g : G k n) (a b) : (gv v g).inv a b = pv v (g.inv a b) := rfl

theorem cont_map {A C : Type} [CommRing A] [CommRing C] [TopologicalSpace A] [TopologicalSpace C] (f : A →+* C)
    (hf : Continuous f) : Continuous (GeneralLinearGroup.map (n := Fin n) f) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_map hf, Units.continuous_coe_inv.matrix_map hf⟩

theorem cont_emb {A C : Type} [CommRing A] [CommRing C] [TopologicalSpace A] [TopologicalSpace C] [IsTopologicalRing A]
    [IsTopologicalRing C] (f : A →ₙ+* C) (hf : Continuous f) : Continuous (emb (n := n) f) :=
  Units.continuous_iff.2 ⟨continuous_const.add ((Units.continuous_val.sub continuous_const).matrix_map hf),
    continuous_const.add ((Units.continuous_coe_inv.sub continuous_const).matrix_map hf)⟩

theorem adelic_matrix_ext (B : AdeleComponentProperties k) {X Y : Matrix (Fin n) (Fin n) (Ad k)} (h0 : X.map pinf = Y.map pinf)
    (h : ∀ v, X.map (pv v) = Y.map (pv v)) : X = Y := by
  ext a b; exact B.ext _ _ (congrFun (congrFun h0 a) b) fun v => congrFun (congrFun (h v) a) b

theorem adelicGL_ext_components (B : AdeleComponentProperties k) {g h : G k n} (h0 : glInfiniteComponent g = glInfiniteComponent h) (hv : ∀ v, gv v g = gv v h) : g = h :=
  Units.ext (adelic_matrix_ext B (congrArg Units.val h0) fun v => congrArg Units.val (hv v))

theorem mem_integralGL_iff_norm_entries_le_one₂ (B : AdeleComponentProperties k) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) :
    y ∈ KO v n ↔ ∀ a b, ‖y.val a b‖ ≤ 1 ∧ ‖y.inv a b‖ ≤ 1 := by
  constructor
  · rintro ⟨z, rfl⟩ a b
    exact ⟨((B.nrm v _).1).2 (z.val a b).2, ((B.nrm v _).1).2 (z.inv a b).2⟩
  · intro h
    let sub := (v.adicCompletionIntegers k).subtype
    let X : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := of fun a b => ⟨y.val a b, ((B.nrm v _).1).1 (h a b).1⟩
    let W : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := of fun a b => ⟨y.inv a b, ((B.nrm v _).1).1 (h a b).2⟩
    have hX : X.map sub = y.val := by ext a b; rfl
    have hW : W.map sub = y.inv := by ext a b; rfl
    have inj : Function.Injective (fun M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) => M.map sub) :=
      Matrix.map_injective Subtype.val_injective
    have e1 : X * W = 1 := inj (by
      simp only; rw [Matrix.map_mul, hX, hW, y.val_inv, Matrix.map_one sub (map_zero sub) (map_one sub)])
    have e2 : W * X = 1 := inj (by
      simp only; rw [Matrix.map_mul, hX, hW, y.inv_val, Matrix.map_one sub (map_zero sub) (map_one sub)])
    exact ⟨⟨X, W, e1, e2⟩, Units.ext hX⟩

theorem one_le (a b : Fin n) {R : Type} [NormedRing R] [NormOneClass R] : ‖(1 : Matrix (Fin n) (Fin n) R) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

end GeneralLinearForms.Proofs₂.AdelicGroupComponents
