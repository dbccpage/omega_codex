import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.SplitPartDescentLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.PolarDivisorSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.NormalPartExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.MatrixForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.PointPullback
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module Submodule
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
section
variable {V : Type} [Group V] [TopologicalSpace V] {ψ χ : Pt p V} {R R' : Pt p V → Prop}
def e1N (ψ : Pt p V) (R : Pt p V → Prop) : Prop := ∃ φ ∈ BoundedCharacterFunctions p V, φ ψ ≠ 0 ∧ ∀ χ : Pt p V, Continuous χ → φ χ ≠ 0 → R χ
theorem e1_and (h : e1N ψ R) (h' : e1N ψ R') : e1N ψ fun χ => R χ ∧ R' χ :=
  let ⟨_, a, b, c⟩ := h; let ⟨_, a', b', c'⟩ := h'; ⟨_, mul_mem_boundedFunctions a a', mul_ne_zero b b', fun χ d n => ⟨c χ d (left_ne_zero_of_mul n), c' χ d (right_ne_zero_of_mul n)⟩⟩
theorem point_duality_condition_of_mem_of_continuous (h : e1N ψ R) {S} (m : ψ ∈ S) (c : Continuous ψ) : HoldsOffThinSubset S R := let ⟨φ, a, b, d⟩ := h; ⟨φ, a, ⟨ψ, m, c, b⟩, fun χ _ => d χ⟩
theorem point_duality_condition_mono (h : e1N ψ R) (k : ∀ χ : Pt p V, Continuous χ → R χ → R' χ) : e1N ψ R' := let ⟨φ, a, b, d⟩ := h; ⟨φ, a, b, fun χ c n => k χ c (d χ c n)⟩
theorem point_duality_condition_of_value_ne_zero {Ψ : ContinuousCharacterPoint p V} {d : Br p V} (n : vl Ψ d ≠ 0) (k : ∀ Φ : ContinuousCharacterPoint p V, vl Φ d ≠ 0 → R Φ.1) : e1N Ψ.1 R := let ⟨φ, a, b⟩ := exists_boundedFunction_eq_value d; ⟨φ, a, b Ψ ▸ n, fun χ c o => k ⟨χ, c⟩ (b ⟨χ, c⟩ ▸ o)⟩
theorem point_duality_condition_inverseCharacter [IsTopologicalGroup V] (B : boundedStableUnderTwistedPullback p V) (h : e1N (inverseCharacterHom ψ) R) : e1N ψ fun χ => R (inverseCharacterHom χ) :=
  let ⟨φ, a, b, d⟩ := h; ⟨_, B Inv.inv inverseCharacterHom 1 one_mem_finiteOrderCharacters_point continuous_inv (fun _ _ => (mul_one _).symm) φ a, b, fun _ c => d _ (c.comp continuous_inv)⟩
theorem perp_le_perp_of_mul_eq_one (h : χ * ψ = 1) {A B : Submodule ℂ_[p] (V → ℂ_[p])} (l : A ≤ B) : pq ψ B ≤ pq ψ A := fun _ m => (mem_pq_iff h).2 ⟨((mem_pq_iff h).1 m).1, fun v o => ((mem_pq_iff h).1 m).2 v (l o)⟩
theorem exists_generic_point_of_divisor_or_univ [IsTopologicalGroup V] (v : HasFreeFiniteRankHomology p V) {S : Set (Pt p V)} (s : IsPrimeDivisorOfDisc S ∨ S = Set.univ) : ∃ ψ, IsGenericPointOf S ψ :=
  s.elim (fun s => let ⟨_, Φ, _, _, m, _, l⟩ := exists_generic_point_of_divisor v s; ⟨_, m, Φ.2, l⟩) fun e => let ⟨Γ, _, _, l⟩ := exists_point_ker_vl_eq_bot v; e ▸ ⟨_, trivial, Γ.2, l⟩
theorem exists_apply_pow_ne_one_of_det_ne_zero [IsTopologicalGroup V] (v : HasFreeFiniteRankHomology p V) {S : Set (Pt p V)} (s : IsPrimeDivisorOfDisc S ∨ S = Set.univ) (g : IsGenericPointOf S ψ) {y : Fin 3 → V} {l : Fin 3 → V →* Multiplicative ℤ_[p]} (c : ∀ i, Continuous (l i))
    (d : (Matrix.of fun i j => (l i (y j)).toAdd).det ≠ 0) {n : ℕ} (n0 : n ≠ 0) : ∃ i, ψ (y i ^ n) ≠ 1 := by
  by_contra! o
  have z i : (fun y => zC p (l i y).toAdd) ∈ ContinuousTwistedCocycles (1 : Pt p V) := mem_cocycles_iff.2 ⟨SurfaceActionWeightCriterion.continuous_zC.comp (c i), by simp⟩
  obtain ⟨d1, d2⟩ := genericPointDerivations_holds p V v S ψ _ (z 0) _ (z 1) g
  obtain ⟨a, b, e, D, h1, h2⟩ : ∃ a b : ℂ_[p], (a ≠ 0 ∨ b ≠ 0) ∧ ∃ D, IsDerivationAlong₅ ψ (a • (fun y => zC p (l 0 y).toAdd) + b • fun y => zC p (l 1 y).toAdd) D := s.elim d2 fun e => ⟨1, 0, .inl one_ne_zero, by simpa using d1 e⟩
  refine d (C.zC_injective (((zC p).map_det _).trans ((Matrix.exists_vecMul_eq_zero_iff.1 ⟨![a, b, 0], fun k => e.elim (· (congrFun k 0)) (· (congrFun k 1)), funext fun j => mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) ?_⟩).trans (map_zero _).symm)))
  have := h2 (fun _ => .single (y j ^ n) 1) 1 (n * (a * zC p (l 0 (y j)).toAdd + b * zC p (l 1 (y j)).toAdd)) (by simp [-map_pow, o])
    (tendsto_const_nhds.congr fun _ => Eq.symm (by rw [Finsupp.sum_single_index (by simp), o]; simp; ring))
  rw [show D 1 = 0 by simpa using h1 1 1] at this
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this.symm
end
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {F U O : Subgroup Y.Q} {ψ χ : Pt p U} {c : U → ℂ_[p]}
theorem e1_kf : c ∈ Kf F U ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∃ s, ∀ y : U, y.1 ∈ F → c y = s * (ψ y - 1) := ⟨fun m => by
  induction m using span_induction with
  | mem _ h => exact h
  | zero => exact ⟨zero_mem _, 0, by simp⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, a.2.choose + b.2.choose, fun y m => by rw [Pi.add_apply, a.2.choose_spec y m, b.2.choose_spec y m, add_mul]⟩
  | smul t _ _ a => exact ⟨smul_mem _ t a.1, t * a.2.choose, fun y m => by rw [Pi.smul_apply, a.2.choose_spec y m, smul_eq_mul, mul_assoc]⟩, fun m => subset_span m⟩
theorem mem_vertexKilledCocycles_iff : c ∈ VertexKilledCocycles G U ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∀ F, IsVertexSubgroup G F → c ∈ Kf F U ψ := by simp only [VertexKilledCocycles, mem_inf, mem_iInf]
theorem coboundaries_le_restrictionKernel (k : Continuous ψ) : TwistedCoboundaries ψ ≤ Kf F U ψ := (span_singleton_le_iff_mem _ _).2 (e1_kf.2 ⟨bc_le_zc k (sub_one_mem_bc ψ), 1, fun _ _ => (one_mul _).symm⟩)
theorem e1_by (k : Continuous ψ) : TwistedCoboundaries ψ ≤ VertexKilledCocycles G U ψ := fun _ m => mem_vertexKilledCocycles_iff.2 ⟨bc_le_zc k m, fun _ _ => coboundaries_le_restrictionKernel k m⟩
theorem mem_restrictionKernel_map_conj {q} (m : q ∈ U) (h : c ∈ Kf F U ψ) : c ∈ Kf (F.map (MulAut.conj q).toMonoidHom) U ψ := by
  obtain ⟨a, s, b⟩ := e1_kf.1 h
  refine e1_kf.2 ⟨a, ψ ⟨q, m⟩ * s - c ⟨q, m⟩, fun y ⟨z, i, e⟩ => ?_⟩
  obtain ⟨z, rfl, rfl⟩ : ∃ w : U, w.1 = z ∧ ⟨q, m⟩ * w * ⟨q, m⟩⁻¹ = y := ⟨⟨q, m⟩⁻¹ * y * ⟨q, m⟩, by simp [← e, mul_assoc], by simp [mul_assoc]⟩
  rw [twisted_cocycle_conj (mem_cocycles_iff.1 a).2, b z i, map_mul, map_mul, mul_right_comm (ψ _), ← map_mul, mul_inv_cancel, map_one]
  ring
variable (G) in
def isNontrivialOnVertices (ψ : Pt p U) : Prop := ψ ≠ 1 ∧ ∀ F, IsVertexSubgroup G F → ¬ F.subgroupOf U ≤ ψ.ker
theorem e1_gi (h : isNontrivialOnVertices G ψ) : isNontrivialOnVertices G (inverseCharacterHom ψ) := ⟨fun e => h.1 (by simpa [e] using inverseChar_mul_self ψ), fun F v l => h.2 F v fun y m => by simpa [inverseCharacterHom] using l (inv_mem m)⟩
theorem e1_go (v4 : ∃ T : Finset (Subgroup Y.Q), ∀ F, IsVertexSubgroup G F → ∃ q, F.map (MulAut.conj q).toMonoidHom ∈ T) (o : IsOpen (U : Set Y.Q)) (k : Continuous ψ) (h : isNontrivialOnVertices G ψ) : e1N ψ (isNontrivialOnVertices G) := by
  obtain ⟨T, t⟩ := v4
  have := U.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (Y.Q ⧸ U)
  obtain ⟨y₀, n₀⟩ := DFunLike.ne_iff.1 h.1
  choose y h1 h2 using fun κ : T × Y.Q ⧸ U => show ∃ y : U, ψ y ≠ 1 ∧ ((∃ z : U, ψ z ≠ 1 ∧ κ.2.out * z * κ.2.out⁻¹ ∈ κ.1.1) → κ.2.out * y * κ.2.out⁻¹ ∈ κ.1.1) from
    (em _).elim (fun ⟨z, a, b⟩ => ⟨z, a, fun _ => b⟩) fun n => ⟨y₀, n₀, (absurd · n)⟩
  refine point_duality_condition_of_value_ne_zero (Ψ := ⟨ψ, k⟩) (d := (uc p U y₀ - 1) * ∏ κ, (uc p U (y κ) - 1)) (by simpa [Finset.prod_ne_zero_iff, vl_uc_apply, sub_eq_zero] using And.intro n₀ fun a b c => h1 (⟨a, b⟩, c)) fun Φ n => ?_
  simp only [map_mul, map_prod, map_sub, map_one, vl_uc_apply, mul_ne_zero_iff, Finset.prod_ne_zero_iff, sub_ne_zero] at n
  refine ⟨fun e => n.1 (e ▸ rfl), fun F v l => ?_⟩
  obtain ⟨q, m⟩ := t F v
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U q
  obtain ⟨z, a, b⟩ := SetLike.not_le_iff_exists.1 (h.2 F v)
  have w (θ : Pt p U) (u y : U) : θ (u⁻¹ * y * u) = θ y := by rw [map_mul, mul_comm, ← map_mul, mul_inv_cancel_left]
  obtain ⟨x, i, j⟩ := h2 (⟨_, m⟩, q) ⟨u⁻¹ * z * u, (w ψ u z).trans_ne b, z, a, by simp [e, mul_assoc]⟩
  refine n.2 (⟨_, m⟩, q) (Finset.mem_univ _) ((w Φ.1 u⁻¹ _).symm.trans (l ((congrArg (· ∈ F) ((MulAut.conj q).injective ?_ : _ = x)).mpr i)))
  rw [show MulAut.conj q x = _ from j, e]
  simp [mul_assoc]
variable (G U) in
abbrev vertexElementPairs : Type := {j : Subgroup Y.Q × U × U // IsVertexSubgroup G j.1 ∧ j.2.1.1 ∈ j.1 ∧ j.2.2.1 ∈ j.1}
variable (G) in
def e1T {A : Type} [CommRing A] (θ : U → A) : (U → A) →ₗ[A] vertexElementPairs G U → A := .pi fun j => jw θ j.1.2.1 j.1.2.2
theorem point_duality_operator_value_comp (Ψ : ContinuousCharacterPoint p U) (s) : e1T G Ψ.1 (vl Ψ ∘ s) = vl Ψ ∘ e1T G (uc p U) s := funext fun _ => by simp only [e1T, LinearMap.pi_apply, Function.comp_apply, jw_apply, map_sub, map_mul, map_one, vl_uc_apply]
theorem vertexKilledCocycles_le_cocycles_inf_ker : VertexKilledCocycles G U ψ ≤ ContinuousTwistedCocycles ψ ⊓ LinearMap.ker (e1T G ψ) := fun c m => ⟨m.1, funext fun j => by
  obtain ⟨s, b⟩ := (e1_kf.1 ((mem_vertexKilledCocycles_iff.1 m).2 _ j.2.1)).2
  exact (jw_apply ..).trans (by rw [b _ j.2.2.1, b _ j.2.2.2]; show _ = (0 : ℂ_[p]); ring)⟩
theorem cocycles_inf_ker_eq_vertexKilledCocycles (h : isNontrivialOnVertices G ψ) : ContinuousTwistedCocycles ψ ⊓ LinearMap.ker (e1T G ψ) = VertexKilledCocycles G U ψ := (vertexKilledCocycles_le_cocycles_inf_ker.antisymm' fun c m => mem_vertexKilledCocycles_iff.2 ⟨m.1, fun F v => by
  obtain ⟨z, a, b⟩ := SetLike.not_le_iff_exists.1 (h.2 F v)
  refine e1_kf.2 ⟨m.1, c z / (ψ z - 1), fun y i => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 b)]
  have : (ψ z - 1) * c y - (ψ y - 1) * c z = 0 := congrFun m.2 ⟨(F, y, z), v, i, a⟩
  linear_combination this⟩)
variable (G ψ) in
abbrev e1R (A : Submodule ℂ_[p] (U → ℂ_[p])) : ℕ := finrank ℂ_[p] (A.map (VertexKilledCocycles G U ψ).mkQ)
variable (G) in
abbrev e1C (ψ : Pt p U) : Submodule ℂ_[p] (U → ℂ_[p]) := pq ψ (VertexKilledCocycles G U (inverseCharacterHom ψ))
theorem e1_rk : rk G ψ = e1R G ψ (e1C G ψ) := by rw [rk, iInf_mul_eq_one_eq_invCharacter fun χ => pq ψ (VertexKilledCocycles G U χ)]; rfl
theorem e1_r (A : Submodule ℂ_[p] (U → ℂ_[p])) [Module.Finite ℂ_[p] A] : e1R G ψ A + finrank ℂ_[p] ↥(A ⊓ VertexKilledCocycles G U ψ) = finrank ℂ_[p] A := by have := finrank_map_add_finrank_inf_ker₂ A (VertexKilledCocycles G U ψ).mkQ; rwa [ker_mkQ] at this
theorem e1_sc [IsNoetherianRing (Br p U)] (W : Submodule (Br p U) (U → Br p U)) [Module.Finite (Br p U) W] {A : Fa p U} (a : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ≠ 1 → A Ψ.1 = vs (vl Ψ) W ∧ A Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1) (k : Continuous ψ) (h : isNontrivialOnVertices G ψ) :
    e1N ψ fun χ => isNontrivialOnVertices G χ → e1R G ψ (A ψ) ≤ e1R G χ (A χ) := by
  have e (Ψ : ContinuousCharacterPoint p U) (h : isNontrivialOnVertices G Ψ.1) : e1R G Ψ.1 (A Ψ.1) = finrank ℂ_[p] (vs (vl Ψ) (W.map (e1T G (uc p U)))) := by
    obtain ⟨a, b⟩ := a Ψ h.1
    have : Module.Finite ℂ_[p] (A Ψ.1) := by rw [a]; exact finite_valueSpan _ W
    have i := finrank_map_add_finrank_inf_ker₂ (A Ψ.1) (e1T G Ψ.1)
    rw [show A Ψ.1 ⊓ LinearMap.ker (e1T G Ψ.1) = A Ψ.1 ⊓ VertexKilledCocycles G U Ψ.1 by rw [← cocycles_inf_ker_eq_vertexKilledCocycles h, ← inf_assoc, inf_eq_left.2 b], ← e1_r (G := G) (ψ := Ψ.1) (A Ψ.1),
      show (A Ψ.1).map (e1T G Ψ.1) = vs (vl Ψ) (W.map (e1T G (uc p U))) by rw [a, vs, vs, map_span, map_coe, Set.image_image, Set.image_image, Set.image_congr fun s _ => point_duality_operator_value_comp Ψ s]] at i
    exact (Nat.add_right_cancel i).symm
  obtain ⟨d, d0, b⟩ := exists_finrank_vs_le_vs (C := ℂ_[p]) (vl ⟨ψ, k⟩) (W.map (e1T G (uc p U)))
  exact point_duality_condition_of_value_ne_zero (Ψ := ⟨ψ, k⟩) d0 fun Φ n g => (e ⟨ψ, k⟩ h).trans_le ((b _ n).trans_eq (e Φ g).symm)
theorem finrank_perp_add_finrank_and_perp_perp (o : IsOpen (U : Set Y.Q)) {d} (L : layerDualityProperties p U d) (e : χ * ψ = 1) (k : Continuous χ) (n : χ ≠ 1) {W} (b : TwistedCoboundaries χ ≤ W) (z : W ≤ ContinuousTwistedCocycles χ) : finrank ℂ_[p] (pq ψ W) + finrank ℂ_[p] W = d + 2 ∧ pq χ (pq ψ W) = W := by
  obtain ⟨h, x, ω, u⟩ := u_as' universalStatement_holds Y U o
  have fv := (u_as' kf_holds Y U U o o).1
  have fd (ψ : Pt p U) : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := let ⟨_, _, _, _, x, _, _, _, d⟩ := fv; i1_fd x d ψ
  obtain ⟨κ, -, kp⟩ := u_as' primitivesFromValuesAndPairing_holds Y U h x ω U u fv (uc p U) (inverseCharacterHom (uc p U)) ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩ ⟨Inv.inv, 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩
  have A {χ ψ : Pt p U} (e : χ * ψ = 1) (k : Continuous χ) (n : χ ≠ 1) {W} (b : TwistedCoboundaries χ ≤ W) (z : W ≤ ContinuousTwistedCocycles χ) : ψ ≠ 1 ∧ Continuous ψ ∧ finrank ℂ_[p] (pq ψ W) + finrank ℂ_[p] W = d + 2 := by
    have e' := (mul_comm _ _).trans e
    have c := continuous_of_mul_eq_one e' k
    have n' : ψ ≠ 1 := fun o => n (by simpa [o] using e)
    obtain ⟨k1, k2⟩ := kp ⟨χ, k⟩ χ ψ rfl (eq_inverseChar_of_mul_eq_one e')
    have pr : ∀ v ∈ ContinuousTwistedCocycles χ, ∀ c ∈ ContinuousTwistedCocycles ψ, (∃ b, IsCupProductPrimitive₂ χ ψ v c b) ↔ matrixBilinForm (fun i j => vl ⟨χ, k⟩ (κ i j)) x v c = 0 := fun v m c n => by
      have := k1 v m c n
      simp only [e, show ∀ w, SurfaceGroupOuterActions.mu ((1 : Pt p U) ∘ x - 1) w = 0 from fun w => by simp [SurfaceGroupOuterActions.mu]] at this
      exact ⟨fun ⟨b, q⟩ => ((this _).1 ⟨b, q, rfl⟩).symm, fun q => ((this 0).2 q.symm).imp fun _ => And.left⟩
    have := finiteDimensional_of_le z
    refine ⟨n', c, (finrank_orthogonal_add_finrank (matrixBilinForm (fun i j => vl ⟨χ, k⟩ (κ i j)) x) b (fun c m => ((mem_pq_iff e).1 m).1) (fun v m => ?_) fun c m => ?_).trans (by rw [L.dz _ c n', finrank_coboundaries_eq_one₂ n])⟩
    · rw [← ((kp ⟨ψ, c⟩ ψ χ rfl (eq_inverseChar_of_mul_eq_one e)).2 e').1, mem_pq_iff e', and_iff_right (z m)]
      exact forall₂_congr fun c l => .trans ⟨fun ⟨_, q⟩ => ⟨_, pr_swap₂ l (z m) q⟩, fun ⟨_, q⟩ => ⟨_, pr_swap₂ (z m) l q⟩⟩ (pr v (z m) c l)
    · rw [mem_pq_iff e, and_iff_right m]
      exact forall₂_congr fun v l => pr v (z l) c m
  obtain ⟨n', c, a⟩ := A e k n b z
  have e' := (mul_comm _ _).trans e
  have a' := (A e' c n' (bc_le_pq e c z) fun c m => ((mem_pq_iff e).1 m).1).2.2
  have := finiteDimensional_of_le (S₁ := pq χ (pq ψ W)) fun c m => ((mem_pq_iff e').1 m).1
  exact ⟨a, (eq_of_le_of_finrank_le (le_orthogonal_symm e z le_rfl) (by omega)).symm⟩
variable (h : IsOpenAbelianQuotient O U)
theorem e1_dn (z : c ∈ ContinuousTwistedCocycles ψ) (g : isNontrivialOnVertices G (ψ.comp (jj h))) (m : restrictionToLayer h c ∈ VertexKilledCocycles G O (ψ.comp (jj h))) : c ∈ VertexKilledCocycles G U ψ := mem_vertexKilledCocycles_iff.2 ⟨z, fun F v => by
  obtain ⟨-, s, b⟩ := e1_kf.1 ((mem_vertexKilledCocycles_iff.1 m).2 F v)
  obtain ⟨y, a, n⟩ := SetLike.not_le_iff_exists.1 (g.2 F v)
  refine e1_kf.2 ⟨z, s, fun u i => mul_right_cancel₀ (sub_ne_zero.2 n) ?_⟩
  have e := cocycle_apply_conj₂ z u (jj h y)
  rw [← incl_conj_eq, show c (jj h _) = _ from b _ (mul_mem (mul_mem (inv_mem i) a) i), show c (jj h _) = _ from b y a, character_comp_conj_eq] at e
  simp only [MonoidHom.comp_apply] at e ⊢
  linear_combination -e⟩
theorem e1_st (cp : IsCompactOverInner G) {θ : Pt p U} (u : U) {v} (m : v ∈ VertexKilledCocycles G O (θ.comp (jj h))) : v ∘ jk h u ∈ VertexKilledCocycles G O (θ.comp (jj h)) := by
  have := yt_le_comap_funLeft (k := MulAut.conj u.1⁻¹) (G.le_normalizer (cp.1 ⟨_, rfl⟩)) (κ := jk h u) (continuous_induced_rng.2 (by change Continuous fun o : O => u.1⁻¹ * o.1 * u.1; fun_prop)) (fun y => by simp [jk]) m
  rwa [show (θ.comp (jj h)).comp (jk h u) = _ from MonoidHom.ext (character_comp_conj_eq h θ u)] at this
theorem e1_dec [Fintype (charactersTrivialOnSubgroup p h.2.1)] {W : Submodule ℂ_[p] (O → ℂ_[p])} (b : TwistedCoboundaries (ψ.comp (jj h)) ≤ W) (s : ∀ u, ∀ v ∈ W, v ∘ jk h u ∈ W) {c : charactersTrivialOnSubgroup p h.2.1 → U → ℂ_[p]} (z : ∀ ζ, c ζ ∈ ContinuousTwistedCocycles (ψ * ζ.1)) (m : ∑ ζ, restrictionToLayer h (c ζ) ∈ W) (ζ) : restrictionToLayer h (c ζ) ∈ W := by
  by_contra o
  obtain ⟨l, l0, l1⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  replace l1 : ∀ u ∈ W, l u = 0 := fun u k => l1.le (mem_map_of_mem k)
  have n (θ : Pt p U) (u : U) : θ u ≠ 0 := ((Group.isUnit u).map θ).ne_zero
  refine l0 (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom U ℂ_[p]).comp (fun ξ : charactersTrivialOnSubgroup p h.2.1 => ψ * ξ.1) fun a b e => Subtype.ext (MonoidHom.ext fun u => mul_left_cancel₀ (n ψ u) (DFunLike.congr_fun e u)))
    (fun ξ => l (restrictionToLayer h (c ξ))) (funext fun u => ?_) ζ)
  refine .trans ?_ (l1 _ (s u⁻¹ _ m))
  rw [Finset.sum_apply, ← funLeft_eq_comp (A := ℂ_[p]), map_sum, map_sum]
  refine Finset.sum_congr rfl fun ξ _ => mul_left_cancel₀ (n (ψ * ξ.1) u⁻¹) ?_
  have := l1 _ (b (smul_mem _ (c ξ u⁻¹) (sub_one_mem_bc _)))
  rw [show (c ξ u⁻¹ • fun y => ψ.comp (jj h) y - 1) = (ψ * ξ.1) u⁻¹ • LinearMap.funLeft ℂ_[p] ℂ_[p] (jk h u⁻¹) (restrictionToLayer h (c ξ)) - restrictionToLayer h (c ξ) from funext fun y =>
    eq_sub_of_add_eq' (((cocycle_apply_conj₂ (z ξ) u⁻¹ (jj h y)).trans (congrArg (fun t => _ + _ * (t - 1)) (DFunLike.congr_fun (mul_trivialOn_comp_inclusion h ψ ξ) y))).symm), map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this, Pi.smul_apply, smul_eq_mul, mul_left_comm, Function.comp_apply, ← map_mul, inv_mul_cancel, map_one, mul_one]
end ProPGrothendieck.SO.U
