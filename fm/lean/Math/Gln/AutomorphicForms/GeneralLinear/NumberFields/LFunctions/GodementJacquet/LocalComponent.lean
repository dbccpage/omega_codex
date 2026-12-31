import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.LocalModel

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
namespace Comp
open Model
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

def reg (v : Pl K) (n : ℕ) : Representation ℂ (GLv v n) (G K n → ℂ) where
  toFun h := LinearMap.funLeft ℂ ℂ (· * finitePlaceEmbedding v h)
  map_one' := LinearMap.ext fun φ => funext fun g => show φ (g * finitePlaceEmbedding v 1) = φ g by rw [map_one, mul_one]
  map_mul' a b := LinearMap.ext fun φ => funext fun g => show φ (g * finitePlaceEmbedding v (a * b)) = φ (g * finitePlaceEmbedding v a * finitePlaceEmbedding v b) by rw [map_mul, mul_assoc]

theorem comm {n : ℕ} {g : G K n} (hg : gv v g = 1) (h : GLv v n) : g * finitePlaceEmbedding v h = finitePlaceEmbedding v h * g := by
  obtain ⟨a, b, c⟩ := (adelicAnalysis_aux_three_holds K n).jF v h
  refine (adelicAnalysis_aux_three_holds K n).ext _ _ (by rw [map_mul, map_mul, a, mul_one, one_mul]) fun w => ?_
  rw [map_mul, map_mul]
  by_cases e : w = v
  · subst e; rw [hg, mul_one, one_mul]
  · rw [c w e, mul_one, one_mul]

variable [AdeleTopologyProperties K] {f : Form K}
theorem ex (v : Pl K) {φ} (hφ : InCuspidalClass f φ) : ∃ V : Submodule ℂ (G K f.n → ℂ), V ≤ spn {v} φ ∧ ∃ π : Representation ℂ (GLv v f.n) V, IsComponent f π V.subtype := by
  obtain ⟨_, -, M, md, l⟩ := id hφ
  obtain ⟨ψ, ⟨hψ, -⟩, ψ0, sm⟩ := s_LocalZetaFunction_simpleVectorExists K v f φ M hφ (lev_one l)
  have cψ := s_LocalZetaFunction_classClosedUnderSpan K f φ ψ _ hφ hψ ψ0
  let W : Subrepresentation (reg v f.n) := ⟨spn {v} ψ, fun h x hx => Proofs₂.LocalZetaSesquilinearForm.translate_mem_translateSpan _ _ _ _ (on_jFin h) hx⟩
  refine ⟨spn {v} ψ, Proofs₂.LevelMeanOnSpan.translateSpan_le_of_mem _ _ _ hψ, W.toRepresentation, ?_, fun _ _ _ => rfl,
    fun x hx => s_LocalZetaFunction_classClosedUnderSpan K f ψ _ _ cψ x.2 fun e => hx (Subtype.ext e)⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · have : (⟨ψ, self_mem ψ⟩ : W.toSubmodule) ∈ (⊤ : Subrepresentation W.toRepresentation).toSubmodule := Submodule.mem_top
    rw [← e] at this
    exact ψ0 (congrArg Subtype.val this)
  · refine or_iff_not_imp_left.2 fun hU => Subrepresentation.ext (top_unique fun y _ => ?_)
    obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff U.toSubmodule).1 fun e => hU (Subrepresentation.ext e)
    have le : spn {v} x.1 ≤ U.toSubmodule.map (Submodule.subtype _) := Submodule.span_le.2 (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, U.apply_mem_toSubmodule (gv v z) hx, funext fun g => show x.1 (g * finitePlaceEmbedding v (gv v z)) = _ by rw [← eq_jFin hz]⟩)
    obtain ⟨y', hy', e⟩ := le (Proofs₂.LevelMeanOnSpan.translateSpan_le_of_mem _ _ _
      (s_LocalZetaFunction_St_irr K v f ψ M cψ (md.2.1 v) sm x.1 x.2 fun e => x0 (Subtype.ext e)) y.2)
    exact Subtype.ext e ▸ hy'

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {π : Representation ℂ (GLv v f.n) V} {π' : Representation ℂ (GLv v f.n) V'}
  {i : V →ₗ[ℂ] G K f.n → ℂ} {i' : V' →ₗ[ℂ] G K f.n → ℂ}
theorem pairing (c : IsComponent f π i) (c' : IsComponent f π' i') : ∃ l : V' → Module.Dual ℂ V, (∀ y y' x, l (y + y') x = l y x + l y' x) ∧
    (∀ (a : ℂ) y x, l (a • y) x = conj a * l y x) ∧ (∀ h y x, l (π' h y) (π h x) = l y x) ∧ ∃ y x, l y x ≠ 0 := by
  obtain ⟨x₀, hx⟩ := exists_ne c.irr
  obtain ⟨y₀, hy⟩ := exists_ne c'.irr
  obtain ⟨z, hz⟩ := s_ClassAdmissibility_St_no K f _ _ (c.cl x₀ hx) (c'.cl y₀ hy)
  obtain ⟨g, h₀, hg, rfl⟩ : ∃ g h, gv v g = 1 ∧ z = g * finitePlaceEmbedding v h :=
    ⟨z * (finitePlaceEmbedding v (gv v z))⁻¹, gv v z, by rw [map_mul, map_inv, ((adelicAnalysis_aux_three_holds K f.n).jF v _).2.1, mul_inv_cancel], by rw [inv_mul_cancel_right]⟩
  have int x y : Integrable (fun u => i x (u * g) * conj (i' y u)) (mu0 K f.n) := by
    by_cases ex : x = 0
    · simp [ex]
    by_cases ey : y = 0
    · simp [ey]
    exact (s_ClassAdmissibility_St_ipT K f _ _ (c.cl x ex) (c'.cl y ey)).1 g
  refine ⟨fun y => ⟨⟨fun x => ip (fun u => i x (u * g)) (i' y), fun x x' => ?_⟩, fun a x => ?_⟩, fun y y' x => ?_, fun a y x => ?_, fun h y x => ?_, y₀, π h₀ x₀, ?_⟩
  · simp only [ip, map_add, Pi.add_apply, add_mul]
    exact integral_add (int x y) (int x' y)
  · simp only [ip, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply]
  · simp only [ip, LinearMap.coe_mk, AddHom.coe_mk, map_add, Pi.add_apply, mul_add]
    exact integral_add (int x y) (int x y')
  · simp only [ip, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (conj a), integral_const_mul]
  · show ip (fun u => i (π h x) (u * g)) (i' (π' h y)) = ip (fun u => i x (u * g)) (i' y)
    by_cases ex : x = 0
    · simp [ip, ex]
    by_cases ey : y = 0
    · simp [ip, ey]
    have := (s_ClassAdmissibility_St_ipT K f _ _ (s_ClassAdmissibility_St_clX K f _ g (c.cl x ex)) (s_ClassAdmissibility_St_clX K f _ (finitePlaceEmbedding v h) (c'.cl y ey))).2.1 (finitePlaceEmbedding v h)
    simp only [inv_mul_cancel_right] at this
    rw [funext (c'.comm h y)]
    simp only [c.comm, mul_assoc, comm hg] at this ⊢
    exact this
  · show ip (fun u => i (π h₀ x₀) (u * g)) (i' y₀) ≠ 0
    simpa only [c.comm, mul_assoc] using hz

theorem uniq (c : IsComponent f π i) (c' : IsComponent f π' i') (A : MatrixCoefficientRules f π i) (ad : IsAdmissible π') : Nonempty (π.Equiv π') := by
  obtain ⟨l, add, smul, inv, y₀, x₀, ne⟩ := pairing c c'
  obtain ⟨b, hb, bi⟩ := A.form
  have can h x : π h (π h⁻¹ x) = x := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have sm y : SmoothVector π.dual (l y) := smooth (mem_of_superset ((ad.1 y).mem_nhds (show π' 1 y = y by simp)) fun h (hh : π' h y = y) =>
    LinearMap.ext fun x => show l y (π h⁻¹ x) = l y x by rw [← inv h, hh, can])
  choose T hT using fun y => (A.riesz _).1 (sm y)
  simp only [← hb] at hT
  have ext y y' (h : ∀ x, b.inner y x = b.inner y' x) : y = y' := sub_eq_zero.1 (b.definite _ (by
    have := b.add_left (y - y') y' (y - y')
    rw [sub_add_cancel] at this
    linear_combination h (y - y') - this))
  let L : V' →ₗ[ℂ] V := ⟨⟨T, fun y y' => ext _ _ fun x => by rw [b.add_left, ← hT, ← hT, ← hT, add]⟩, fun a y => ext _ _ fun x => by
    rw [RingHom.id_apply, b.smul_left, ← hT, ← hT, smul]⟩
  let E : π'.IntertwiningMap π := ⟨L, fun h => LinearMap.ext fun y => ext (T (π' h y)) (π h (T y)) fun x => by
    rw [← can h x, bi, ← hT, ← hT, inv]⟩
  have := c.irr
  have := c'.irr
  refine ⟨(E.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero E).resolve_right fun e => ne ?_)).symm⟩
  have z : T y₀ = 0 := by
    have : E y₀ = 0 := by rw [e]; rfl
    exact this
  have := b.smul_left (0 : V) x₀ 0
  rw [hT, z]
  simpa using this

end Comp

theorem s_components (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h5 : St_model K) (h6 : St_coeffs K) : St_components K where
  ne := s_LocalZetaFunction_eigenformClassNonempty K
  ex _ v _ := Comp.ex v
  adm f v V _ _ π i c := ⟨(h5 f v V π i c).2.adm, (h6 f v V π i c).form.imp fun _ h => h.2⟩
  uniq f v V V' _ _ _ _ π π' i i' c c' := Comp.uniq c c' (h6 f v V π i c) (h5 f v V' π' i' c').2.adm

end GeneralLinearForms.GodementJacquetLocalFactors
