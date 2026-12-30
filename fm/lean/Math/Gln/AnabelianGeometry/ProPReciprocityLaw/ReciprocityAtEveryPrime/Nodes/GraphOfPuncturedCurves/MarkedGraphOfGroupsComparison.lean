import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedCurvesAndGraphsOfGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
open AbsoluteGrothendieck AnabelianReciprocityLaw

variable {p g k n : ℕ} [Fact p.Prime] {P F : Type} [Group P] [TopologicalSpace P] [Group F] [TopologicalSpace F]
  (φ : P ≃ₜ* F)

def comapEquiv (D : Subgroup F) : D.comap (φ : P →* F) ≃ₜ* D where
  toFun x := ⟨φ x, x.2⟩
  invFun x := ⟨φ.symm x, by simp⟩
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := Subtype.ext (map_mul φ x.1 y.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem coe_comapEquiv (D : Subgroup F) (x) : (comapEquiv φ D x : F) = φ x := rfl

@[simp] theorem coe_comapEquiv_symm (D : Subgroup F) (x) : ((comapEquiv φ D).symm x : P) = φ.symm x := rfl

def flagEquiv (G : MarkedGraphOfGroups.CuspidalGraphOfGroups F k 0) (v) : {b // G.vx (.inl b) = v} ≃ {b // G.vx b = v} :=
  (Equiv.sumEmpty _ (Fin 0)).symm.subtypeEquiv fun _ => .rfl

theorem isPuncturedGroup {J : Type} {z : J → P} {a b : Fin g → F} {c : Fin n → F} (h : CuspedSurfaceGroupWeights.MarkSys p a b c)
    (hP : ∀ N : OpenNormalSubgroup P, IsPGroup p (P ⧸ N.toSubgroup)) (e : Fin n ≃ J) (u : ℤ_[p]ˣ)
    (cusps : ∀ i, ∃ w, MarkedGraphOfGroups.IsPadicPower₄ p (z (e i)) u w ∧ IsConj w (φ.symm (c i))) : IsPuncturedGroup p z := by
  obtain ⟨pos, hyperbolic, relation, universal⟩ := h
  refine ⟨hP, g, n, φ.symm ∘ a, φ.symm ∘ b, φ.symm ∘ c, e, pos, hyperbolic, ?_, ⟨u, fun i => ?_⟩,
    fun Q _ _ a' b' c' hQ word => ?_⟩
  · simpa only [surfaceWord, CuspedSurfaceGroupWeights.rel, map_mul, map_inv, map_one, map_list_prod, List.map_ofFn, Function.comp_def]
      using congrArg φ.symm relation
  · obtain ⟨_, ⟨power, continuous, one, rfl⟩, conj⟩ := cusps i
    exact ⟨power, continuous, one, conj⟩
  obtain ⟨f, ⟨hf, values⟩, unique⟩ := universal Q hQ a' b' c' word
  refine ⟨f.comp φ, ⟨hf.comp_continuous φ.continuous, by simpa [funext_iff] using values⟩, fun t ⟨ht, values⟩ => ?_⟩
  rw [← unique (t.comp φ.symm) ⟨ht.comp_continuous φ.symm.continuous, by simpa [funext_iff] using values⟩]
  ext
  simp

variable [IsTopologicalGroup P] [IsTopologicalGroup F] [CompactSpace P] [TotallyDisconnectedSpace P]
  (hP : ∀ N : OpenNormalSubgroup P, IsPGroup p (P ⧸ N.toSubgroup))

omit [Fact p.Prime] in
include hP in
theorem isPGroup_quotient_of_subgroup (D : Subgroup P) (N : OpenNormalSubgroup D) : IsPGroup p (D ⧸ N.toSubgroup) := by
  obtain ⟨S, isOpen, hS⟩ := isOpen_induced_iff.1 N.isOpen
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen (hS.ge N.one_mem)
  refine QuotientGroup.mk_surjective.forall.2 fun x => (hP M x.1).imp fun n h => ?_
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h ⊢
  exact hS.le (hM h)

def ofMarkedRigidGraph {G : MarkedGraphOfGroups.CuspidalGraphOfGroups F k 0} {x : Fin 0 → F} (pos : 0 < k) (good : G.Good p x g) (rigid : G.Rig) :
    GraphOfGroups p P where
  Vertex := Fin (G.r + 1)
  Edge := Fin k
  nonemptyEdge := ⟨⟨0, pos⟩⟩
  root := 0
  isPGroup := hP
  group v := (G.D v).comap (φ : P →* F)
  isClosed v := (good.1.1 v).1.preimage φ.continuous
  vertex b := G.vx (.inl b)
  gen b := φ.symm (G.y (.inl b))
  gen_mem b := by simpa using G.hy _
  letter e := φ.symm (G.t e)
  relation e := by simpa using congrArg φ.symm (good.1.2.1 e)
  isPuncturedGroup v := by
    obtain ⟨⟨vertices, -⟩, -, -, -, -, ⟨u, marked⟩, -⟩ := good
    refine isPuncturedGroup (comapEquiv φ _) (vertices v).2.1 (isPGroup_quotient_of_subgroup hP _)
      ((G.ev v).trans (flagEquiv G v).symm) (u v) fun i => ?_
    obtain ⟨d, hd, power, continuous, one, eq⟩ := marked v i
    have mem (a) : power a ∈ G.D v := Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 ((congrArg G.D (G.ev v i).2).le (G.hy _))) (vertices v).1
      (MarkedGraphOfGroups.power_mem_aux (u := a.toAdd) ⟨power, continuous, one, rfl⟩)
    refine ⟨_, ⟨.comp (comapEquiv φ (G.D v)).symm (power.codRestrict _ mem),
      (comapEquiv φ _).symm.continuous.comp (continuous.subtype_mk _), Subtype.ext (congrArg φ.symm ?_), rfl⟩,
      (comapEquiv φ (G.D v)).symm.toMonoidHom.map_isConj (isConj_iff.2 ⟨⟨d, hd⟩, Subtype.ext ?_⟩)⟩
    · exact one.trans (congrArg (G.y ·.1) ((flagEquiv G v).apply_symm_apply _).symm)
    · change d * power _ * d⁻¹ = _
      rw [eq]
      group
  presents Q _ _ hQ f s hf compatible := by
    obtain ⟨⟨ψ, q⟩, ⟨hψ, root, vertices, edges⟩, unique⟩ := good.2.2.2.2.1 Q hQ
      (fun v => (f v).comp (comapEquiv φ (G.D v)).symm) s
      (fun v => (hf v).comp_continuous (comapEquiv φ _).symm.continuous) compatible
    refine ⟨(ψ.comp φ, q), ⟨hψ.comp_continuous φ.continuous, root,
      fun v x => by simpa using vertices v (comapEquiv φ _ x),
      fun e => (congrArg ψ (φ.apply_symm_apply _)).trans (edges e)⟩, fun ⟨ψ', q'⟩ ⟨hψ', root, vertices, edges⟩ => ?_⟩
    cases unique (ψ'.comp φ.symm, q') ⟨hψ'.comp_continuous φ.symm.continuous, root,
      fun v d => vertices v ((comapEquiv φ _).symm d), edges⟩
    ext <;> simp
  connected f hf vertices edges v w γ δ := by
    simpa using good.2.2.1 (f · <| φ.symm ·) (fun v => (hf v).comp_continuous φ.symm.continuous)
      (fun v γ d hd => map_mul φ.symm .. ▸ vertices v _ _ (by simpa)) (fun e γ => map_mul φ.symm .. ▸ edges e _)
      v w (φ γ) (φ δ)
  rigid v w γ h := rigid.1 v w (φ γ) (φ.surjective.forall.2 fun x hx => by simpa using h x hx)
  letter_notMem e h := by simpa [MarkedGraphOfGroups.CuspidalGraphOfGroups.vt] using rigid.2.2.1 e h

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
