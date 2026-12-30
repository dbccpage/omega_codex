import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part39

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
open AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.SO.FiniteOrbits₃ ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)

variable {F : Type} [Group F]

abbrev piece (O D : Subgroup F) (g : F) : Subgroup F := O ⊓ D.map (MulAut.conj g).toMonoidHom

theorem mem_piece {O D : Subgroup F} {g y : F} : y ∈ piece O D g ↔ y ∈ O ∧ g⁻¹ * y * g ∈ D :=
  and_congr_right' xz_mem

theorem smul_coset_eq_iff {O : Subgroup F} {a z : F} : z • (↑a⁻¹ : F ⧸ O) = ↑a⁻¹ ↔ a * z * a⁻¹ ∈ O := by
  simpa using xz_st O a z

variable [TopologicalSpace F]

section cocycles
variable {X B : Type} [MulAction F X] [AddCommGroup B] [TopologicalSpace B]

structure IsCocycleOn₂ (D : Subgroup F) (u : F → X → B) : Prop where
  continuousOn : ContinuousOn u D
  mul : ∀ g ∈ D, ∀ h ∈ D, ∀ x, u (g * h) x = u g x + u h (g⁻¹ • x)

variable {D : Subgroup F} {u : F → X → B} (hu : IsCocycleOn₂ D u) {g z : F}
include hu

theorem IsCocycleOn₂.one (x : X) : u 1 x = 0 := by simpa using hu.mul 1 D.one_mem 1 D.one_mem x

theorem IsCocycleOn₂.inv (hg : g ∈ D) (x : X) : u g⁻¹ x = -u g (g • x) :=
  eq_neg_of_add_eq_zero_left (by simpa [hu.one] using (hu.mul _ (inv_mem hg) _ hg x).symm)

theorem IsCocycleOn₂.conj (hg : g ∈ D) (hz : z ∈ D) {x : X} (fixed : z • x = x) :
    u (g * z * g⁻¹) (g • x) = u z x := by
  rw [hu.mul _ (mul_mem hg hz) _ (inv_mem hg), hu.mul _ hg _ hz, hu.inv hg]
  simp [mul_smul, inv_smul_eq_iff.2 fixed.symm]

end cocycles

variable [IsTopologicalGroup F] {C : Type} [CommGroup C] [TopologicalSpace C] {O : Subgroup F}

theorem exists_induced (hO : IsOpen (O : Set F)) {D : Subgroup F} {g : F} (φ : piece O D g →* C) (hφ : Continuous φ) :
    ∃ u : F → F ⧸ O → Additive C, IsCocycleOn₂ D u ∧ (∀ y : piece O D g, u (g⁻¹ * y * g) ↑g⁻¹ = .ofMul (φ y)) ∧
      ∀ z x, (∀ d ∈ D, d • (↑g⁻¹ : F ⧸ O) ≠ x) → u z x = 0 := by
  classical
  have := QuotientGroup.discreteTopology hO
  let S := D ⊓ MulAction.stabilizer F (↑g⁻¹ : F ⧸ O)
  let j : S →* piece O D g := ((MulAut.conj g).toMonoidHom.comp S.subtype).codRestrict _ fun z =>
    ⟨smul_coset_eq_iff.1 z.2.2, z, z.2.1, rfl⟩
  let q : F → C := Function.extend (Subtype.val : S → F) (φ.comp j) 1
  have hq (z : S) : q z = φ.comp j z := Subtype.val_injective.extend_apply _ _ _
  have hj : Continuous j := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  obtain ⟨u, continuous, mul, value, support⟩ := xz_in D (↑g⁻¹ : F ⧸ O) q
    (continuousOn_iff_continuous_domRestrict.2 ((hφ.comp hj).congr fun z => (hq z).symm)) fun a ha b hb => by
      rw [hq ⟨a, ha⟩, hq ⟨b, hb⟩, ← map_mul]
      exact hq (⟨a, ha⟩ * ⟨b, hb⟩)
  refine ⟨u, ⟨continuous, mul⟩, fun y => ?_, support⟩
  have eq : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
  have mem : g⁻¹ * y * g ∈ S := ⟨(mem_piece.1 y.2).2, smul_coset_eq_iff.2 (by rw [eq]; exact y.2.1)⟩
  exact (value _ mem).trans ((hq ⟨_, mem⟩).trans (congrArg φ (Subtype.ext eq)))

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {p k genus : ℕ} [Fact p.Prime] {G : CuspidalGraphOfGroups F k 0}
  {legs : Fin 0 → F} (hF : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) (good : G.Good p legs genus) (hO : IsOpen (O : Set F))
include hF good hO

theorem exists_glued [ProPGrothendieck.MeasureValuedCocycles.Pf C] (hC : AbsoluteGrothendieck.SecondMomentDistributions.ProP p C) (u : Fin (G.r + 1) → F → F ⧸ O → Additive C)
    (hu : ∀ w, IsCocycleOn₂ (G.D w) (u w))
    (agree : ∀ e, ∀ z ∈ Subgroup.zpowers (G.c e), ∀ x, z • x = x →
      u (G.vt e) z x = u (G.vo e) ((G.t e)⁻¹ * z * G.t e) ((G.t e)⁻¹ • x)) :
    ∃ ψ : O →* C, Continuous ψ ∧ ∀ w (g : F) (y : O), g⁻¹ * y * g ∈ G.D w →
      ψ y = (u w (g⁻¹ * y * g) ↑g⁻¹).toMul := by
  have := QuotientGroup.discreteTopology hO
  obtain ⟨H, κ, continuous, mul, -, restrict, -⟩ := exists_glue_vertex_cochains ovT hF good.1 (Pt.lim_main p _ _ _ G good.2.2.2.2.1) hC
    (fun _ => continuous_const) (fun w z x => (u w z x).toMul) 1 (fun w => (hu w).continuousOn)
    (fun w => isCochainWithBoundary_ovT_iff_ovZ.2 (hu w).mul) (fun e z hz x fixed => by simp [ovE, ovT, agree e z hz x fixed]) 0
  rw [isCochainWithBoundary_ovT_iff_ovZ] at mul
  have hH : IsCocycleOn₂ ⊤ fun z x => Additive.ofMul (H z x) := ⟨continuous.continuousOn, mul⟩
  have base (y : O) : y.1 • (↑(1 : F) : F ⧸ O) = ↑(1 : F) := QuotientGroup.eq.2 (by simp)
  refine ⟨.mk' (fun y => H y ↑(1 : F)) fun a b => (mul a trivial b trivial _).trans ?_,
    ((continuous_apply _).comp continuous).comp continuous_subtype_val, fun w g y hy => ?_⟩
  · rw [inv_smul_eq_iff.2 (base a).symm]
  have conj : H (g⁻¹ * y * g) ↑g⁻¹ = H y ↑(1 : F) := by
    simpa using hH.conj (g := g⁻¹) trivial trivial (base y)
  have := restrict w _ hy ↑g⁻¹
  rw [smul_coset_eq_iff.2 (by simp [mul_assoc]), mul_comm, conj] at this
  exact mul_left_cancel this

theorem exists_extension_by_one [IsTopologicalGroup C] [TotallyDisconnectedSpace C] {v : Fin (G.r + 1)} {g : F}
    (φ : piece O (G.D v) g →* C) (hφ : Continuous φ) (edges : ∀ e a y, a * y.1 * a⁻¹ ∈ Cyc (G.c e) → φ y = 1) :
    ∃ ψ : O →* C, Continuous ψ ∧ (∀ y, ψ (Subgroup.inclusion inf_le_left y) = φ y) ∧
      ∀ w a, (w = v → ∀ d ∈ G.D v, a * d * g⁻¹ ∉ O) → ∀ y : O, a⁻¹ * y * a ∈ G.D w → ψ y = 1 := by
  classical
  have : ProPGrothendieck.MeasureValuedCocycles.Pf F := {}
  have : CompactSpace (piece O (G.D v) g) := isCompact_iff_compactSpace.1
    (((good.1.1 v).1.isCompact.image (IsTopologicalGroup.continuous_conj g)).inter_left (O.isClosed_of_isOpen hO))
  have continuous : Continuous φ.rangeRestrict := hφ.subtype_mk _
  have := φ.rangeRestrict_surjective.compactSpace continuous
  have : ProPGrothendieck.MeasureValuedCocycles.Pf φ.range := {}
  have hC : AbsoluteGrothendieck.SecondMomentDistributions.ProP p φ.range := fun N hN normal => N.index_comap_of_surjective φ.rangeRestrict_surjective ▸
    ProPGrothendieck.SO.V.pro_sub hF _ (N.comap φ.rangeRestrict) (hN.preimage continuous) (normal.comap _)
  obtain ⟨u, hu, value, support⟩ := exists_induced hO φ.rangeRestrict continuous
  have vanish (w) (z) (hz : z ∈ G.D w) (x) (fixed : z • x = x) (e a) (edge : a * z * a⁻¹ ∈ Cyc (G.c e)) :
      (if w = v then u else 0) z x = 0 := by
    split_ifs with eq
    swap
    · rfl
    subst eq
    by_cases orbit : ∃ d ∈ G.D w, d • (↑g⁻¹ : F ⧸ O) = x
    swap
    · exact support z x fun d hd eq => orbit ⟨d, hd, eq⟩
    obtain ⟨d, hd, rfl⟩ := orbit
    let y : piece O (G.D w) g := ⟨g * (d⁻¹ * z * d) * g⁻¹,
      smul_coset_eq_iff.1 (by rw [mul_smul, mul_smul, fixed, inv_smul_smul]),
      _, mul_mem (mul_mem (inv_mem hd) hz) hd, rfl⟩
    rw [← hu.conj (inv_mem hd) hz fixed, inv_smul_smul, show d⁻¹ * z * d⁻¹⁻¹ = g⁻¹ * y * g by simp [y, mul_assoc], value]
    exact Subtype.ext (edges e (a * d * g⁻¹) y (by simpa [y, mul_assoc] using edge))
  obtain ⟨ψ, hψ, restrict⟩ := exists_glued hF good hO hC (fun w => if w = v then u else 0)
    (fun w => by
      split_ifs with eq
      exacts [eq ▸ hu, ⟨continuousOn_const, by simp⟩])
    fun e z hz x fixed => by
      have edge : z ∈ Cyc (G.c e) := Subgroup.le_topologicalClosure _ hz
      obtain ⟨h₁, h₂⟩ := (edge_generator_eq_and_zpowers_mem good.1 e).2 z hz
      rw [vanish _ z h₁ x fixed e 1 (by simpa using edge),
        vanish _ _ h₂ _ (by rw [mul_smul, mul_smul, smul_inv_smul, fixed]) e (G.t e) (by simpa [mul_assoc] using edge)]
  refine ⟨φ.range.subtype.comp ψ, continuous_subtype_val.comp hψ, fun y => ?_, fun w a other y hy => ?_⟩
  · rw [MonoidHom.comp_apply, restrict v g _ (mem_piece.1 y.2).2, if_pos rfl, Subgroup.coe_inclusion, value]
    rfl
  · rw [MonoidHom.comp_apply, restrict w a y hy]
    split_ifs with eq
    · rw [support _ _ fun d hd h => other eq d hd (by simpa [mul_assoc] using QuotientGroup.eq.1 h.symm)]
      rfl
    · rfl

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
