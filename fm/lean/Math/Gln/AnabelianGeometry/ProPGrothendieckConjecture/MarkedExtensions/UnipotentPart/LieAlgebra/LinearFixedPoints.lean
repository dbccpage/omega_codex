import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {O : Type} [Group O] [TopologicalSpace O] (κ : E →* MulAut O)
theorem addMonoidHom_padicInt_map_smul {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (f : M →+ ℤ_[p]) (c : ℤ_[p]) (v : M) : f (c • v) = c * f v := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n c)
  have e : c = ((c.appr n : ℕ) : ℤ_[p]) + ((p ^ n : ℕ) : ℤ_[p]) * b := by push_cast; linear_combination hb
  refine Ideal.mem_span_singleton.2 ⟨f (b • v) - b * f v, ?_⟩
  generalize c.appr n = a at e
  subst e
  rw [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, map_nsmul]
  simp only [nsmul_eq_mul]; push_cast; ring
omit [TopologicalSpace E] in
theorem exists_continuousMonoidHom_eq_foldr (hc : ∀ y, Continuous (κ y)) (u : List E) (l : O →ₜ* Multiplicative ℤ_[p]) :
    ∃ l' : O →ₜ* Multiplicative ℤ_[p], ∀ x, l (u.foldr (fun y z => κ y z * z⁻¹) x) = l' x := by
  induction u generalizing l with
  | nil => exact ⟨l, fun _ => rfl⟩
  | cons y u ih =>
    obtain ⟨l', h⟩ := ih (l.comp ⟨(κ y).toMonoidHom, hc y⟩ * l⁻¹)
    refine ⟨l', fun x => ?_⟩
    rw [← h, List.foldr_cons, map_mul, map_inv]; rfl
omit [TopologicalSpace E] [TopologicalSpace O] in
theorem foldr_action_eq_action_foldr_conj (e : E) (u : List E) (x : O) :
    u.foldr (fun y z => κ y z * z⁻¹) (κ e x) = κ e ((u.map fun y => e⁻¹ * y * e).foldr (fun y z => κ y z * z⁻¹) x) := by
  induction u with
  | nil => rfl
  | cons y u ih => simp [ih]
theorem unipotent_action_of_normal [IsTopologicalGroup E] (W : FrobeniusGroupData₂ p E) (hG : W.G.Normal) (hc : ∀ y, Continuous (κ y)) (e : E) (x : O) (h : IsInUnipotentPart W κ x) : IsInUnipotentPart W κ (κ e x) := by
  obtain ⟨U, k, h⟩ := h
  refine ⟨U.comap (MulAut.conj e⁻¹).toMonoidHom (by change Continuous fun y => e⁻¹ * y * e⁻¹⁻¹; fun_prop), k, fun u hu a l => ?_⟩
  rw [foldr_action_eq_action_foldr_conj]
  refine h _ (by simpa using hu) (fun y hy => ?_) (l.comp ⟨(κ e).toMonoidHom, hc e⟩)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact ⟨by simpa using (a z hz).1, hG.conj_mem' _ (a z hz).2 e⟩
theorem exists_forall_apply_foldr_eq_one [Pf O] (W : FrobeniusGroupData₂ p E) {g : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g 0 O) (hc : ∀ y, Continuous (κ y)) : ∃ (U : OpenSubgroup E) (k : ℕ), ∀ x, IsInUnipotentPart W κ x →
    ∀ u : List E, u.length = k → (∀ y ∈ u, y ∈ U ∧ y ∈ W.G) → ∀ l : O →ₜ* Multiplicative ℤ_[p], l (u.foldr (fun y z => κ y z * z⁻¹) x) = 1 := by
  let H : Submodule ℚ_[p] (O → ℚ_[p]) := ⟨⟨⟨{f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}, fun a b => ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2, b.2]; ring⟩⟩,
    continuous_const, by simp⟩, fun c f a => ⟨a.1.const_smul c, fun x y => by simp [a.2, mul_add]⟩⟩
  have : FiniteDimensional ℚ_[p] H := by
    refine Module.Finite.of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] (Sum.elim S.a S.b) ∘ₗ H.subtype) ((injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext ?_)
    let φ : O →* Multiplicative ℚ_[p] := MonoidHom.mk' (fun x => ofAdd (f.1 x)) fun x y => congrArg ofAdd (f.2.2 x y)
    refine Continuous.ext_on S.dense f.2.1 continuous_const fun x hx => (Subgroup.closure_le φ.ker).2 ?_ hx
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, _⟩)
    exacts [congrFun hf (.inl i), congrFun hf (.inr i), i.elim0]
  let A : OpenSubgroup E × ℕ → Submodule ℚ_[p] (O → ℚ_[p]) := fun z => .span _ {f | ∃ u : List E, u.length = z.2 ∧ (∀ y ∈ u, y ∈ z.1 ∧ y ∈ W.G) ∧
    ∃ l : O →ₜ* Multiplicative ℤ_[p], f = fun x => ((l (u.foldr (fun y z => κ y z * z⁻¹) x)).toAdd : ℚ_[p])}
  have fd : ∀ z, FiniteDimensional ℚ_[p] (A z) := fun z => Submodule.finiteDimensional_of_le (S₂ := H) (Submodule.span_le.2 (by
    rintro _ ⟨u, -, -, l, rfl⟩
    obtain ⟨l', h⟩ := exists_continuousMonoidHom_eq_foldr κ hc u l
    simp only [h]
    exact ⟨by fun_prop, fun x y => by simp⟩))
  have mo : ∀ U U' k k', U' ≤ U → A (U', k' + k) ≤ A (U, k) := fun U U' k k' hU => Submodule.span_mono (by
    rintro _ ⟨u, a, b, l, rfl⟩
    obtain ⟨l', h⟩ := exists_continuousMonoidHom_eq_foldr κ hc (u.take k') l
    refine ⟨u.drop k', by simp [a], fun y hy => (b y (List.mem_of_mem_drop hy)).imp_left fun c => hU c, l', funext fun x => ?_⟩
    rw [← h, ← List.foldr_append, List.take_append_drop])
  let z := Function.argmin fun z => Module.finrank ℚ_[p] (A z)
  refine ⟨z.1, z.2, fun x ⟨U, k, h⟩ u a b l => ?_⟩
  have e : A (z.1 ⊓ U, k + z.2) = A z := Submodule.eq_of_le_of_finrank_le (mo _ _ _ _ inf_le_left) (Function.argmin_le (fun z => Module.finrank ℚ_[p] (A z)) _)
  have e2 : A (U, k) ≤ LinearMap.ker (LinearMap.proj x) := Submodule.span_le.2 (by
    rintro _ ⟨u, a, b, l, rfl⟩
    simp [h u a b l])
  have := e2 (mo _ _ _ z.2 inf_le_right ((add_comm k z.2 ▸ e).ge (Submodule.subset_span ⟨u, a, b, l, rfl⟩)))
  simpa using this
end
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
theorem exists_continuous_matrix_action_on_coord (hG : W.G.Normal) (hc : Continuous fun z : E × L.O => L.κ z.1 z.2) : ∃ τ : E →* Matrix (Fin L.d) (Fin L.d) ℤ_[p], Continuous τ ∧
    ∀ e x, (τ e).mulVec (L.l x).toAdd = (L.l (L.κ e x)).toAdd := by
  have h1 : ∀ y, Continuous (L.κ y) := fun y => hc.comp (Continuous.prodMk_right y)
  let s := Function.surjInv L.onto
  have hs : ∀ v, L.l (s v) = v := Function.surjInv_eq L.onto
  have k : ∀ e x y, L.l x = L.l y → L.l (L.κ e x) = L.l (L.κ e y) := fun e x y h => by
    rw [← div_eq_one, ← map_div] at h ⊢
    rw [← map_div]
    exact (L.ker _).2 (unipotent_action_of_normal _ W hG h1 e _ ((L.ker _).1 h))
  let τ : E → Matrix (Fin L.d) (Fin L.d) ℤ_[p] := fun e => .of fun i k => (L.l (L.κ e (s (ofAdd (Pi.single k 1))))).toAdd i
  have ht : ∀ e x, (τ e).mulVec (L.l x).toAdd = (L.l (L.κ e x)).toAdd := fun e x => funext fun i => by
    let f : (Fin L.d → ℤ_[p]) →+ ℤ_[p] := .mk' (fun v => (L.l (L.κ e (s (ofAdd v)))).toAdd i) fun v w => by
      rw [k e _ (s (ofAdd v) * s (ofAdd w)) (by rw [map_mul, hs, hs, hs]; rfl), map_mul, map_mul]; rfl
    rw [k e x (s (ofAdd (L.l x).toAdd)) (hs _).symm]
    change ∑ j, τ e i j * (L.l x).toAdd j = f (L.l x).toAdd
    conv_rhs => rw [pi_eq_sum_univ' (L.l x).toAdd, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [addMonoidHom_padicInt_map_smul, mul_comm]; rfl
  have ex : ∀ A B : Matrix (Fin L.d) (Fin L.d) ℤ_[p], (∀ x, A.mulVec (L.l x).toAdd = B.mulVec (L.l x).toAdd) → A = B := fun A B h =>
    Matrix.ext_iff_mulVec.2 fun v => by simpa [hs] using h (s (ofAdd v))
  refine ⟨⟨⟨τ, ex _ _ fun x => by simp [ht]⟩, fun a b => ex _ _ fun x => by simp [← Matrix.mulVec_mulVec, ht]⟩, ?_, ht⟩
  refine continuous_matrix fun i k => (continuous_apply i).comp (continuous_toAdd.comp (L.l.continuous.comp (hc.comp (Continuous.prodMk_left _))))
theorem exists_openNormalSubgroup_mem_of_mem_nhds_one (G : Subgroup E) (U : OpenSubgroup E) {s : Set ↥(G ⊓ U)} (h : s ∈ nhds 1) :
    ∃ N : OpenNormalSubgroup E, ∀ y ∈ N, y ∈ G → ∃ h : y ∈ G ⊓ U, ⟨y, h⟩ ∈ s := by
  obtain ⟨t, a, b⟩ := (mem_nhds_induced _ _ _).1 h
  obtain ⟨t', c, d, e⟩ := mem_nhds_iff.1 a
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (d.inter U.isOpen) ⟨e, U.one_mem⟩
  exact ⟨N, fun y m n => ⟨⟨n, (hN m).2⟩, b (c (hN m).1)⟩⟩
omit [Pf E] in
theorem coord_eq_one_of_fixed_by_openSubgroup (hc : ∀ y, Continuous (L.κ y)) (N : OpenSubgroup E) (x : L.O) (h : ∀ y ∈ N, y ∈ W.G → L.l (L.κ y x) = L.l x) : L.l x = 1 := by
  obtain ⟨U, k, H⟩ := exists_forall_apply_foldr_eq_one L.κ W L.S hc
  refine (L.ker x).2 ⟨U ⊓ N, k + 1, fun u a b l => ?_⟩
  obtain rfl | ⟨u, y, rfl⟩ := u.eq_nil_or_concat'
  · simp at a
  rw [List.foldr_append]
  have := b y (by simp)
  refine H _ ((L.ker _).1 ?_) u (by simpa using a) (fun z m => (b z (by simp [m])).imp_left fun c => c.1) l
  simp [h y this.1.2 this.2]
end
theorem layerOrbitStatement_of_geometricDeterminantsFinite (df : GeometricDeterminantsFinite) (o2 : O2) (fe : UniversalCharacterExists) : LayerOrbitStatement := by
  intro p _ E _ _ _ W hp hW L U m k
  have hc := (fe p E W hp hW L).1
  obtain ⟨τ, c, ht⟩ := exists_continuous_matrix_action_on_coord L hW.1 hc
  have : CompactSpace ↥(W.G ⊓ U) := isCompact_iff_compactSpace.1 (hW.2.2.1.inter U.isClosed).isCompact
  have : Pf ↥(W.G ⊓ U) := {}
  let a : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  have ca : Continuous a := (continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val
  let ρ : E →* Module.End (PadicAlgCl p) (Fin L.d → PadicAlgCl p) := (Matrix.toLinAlgEquiv' (R := PadicAlgCl p)).toMonoidHom.comp (a.mapMatrix.toMonoidHom.comp τ)
  have hρ : ∀ x v, ρ x v = ((τ x).map a).mulVec v := fun _ _ => rfl
  refine (o2 p ↥(W.G ⊓ U) L.d (τ.comp (Subgroup.subtype _)) (fun x => ρ x) hp (c.comp continuous_subtype_val) (fun _ => rfl) (fun v hv => ?_) (fun U' A h x hx => ?_) m k).mono
    fun n H x S hx hS => H _ (S.subgroupOf _) hx fun u => by rw [Subgroup.mem_subgroupOf, hS, map_div, toAdd_div, ← ht]; rfl
  · obtain ⟨N, hN⟩ := exists_openNormalSubgroup_mem_of_mem_nhds_one _ _ hv
    refine funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun φ => ?_
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun i => φ (v i)
    choose w hw using hb
    obtain ⟨x, hx⟩ := L.onto (ofAdd w)
    have := coord_eq_one_of_fixed_by_openSubgroup L (fun y => hc.comp (Continuous.prodMk_right y)) N.toOpenSubgroup x fun y m n => by
      obtain ⟨_, e⟩ := hN y m n
      refine toAdd.injective ((ht y x).symm.trans (funext fun j => IsFractionRing.injective ℤ_[p] ℚ_[p] ?_))
      have e := congrArg (fun v => b.1 • φ (v j)) e
      simp only [hρ, Matrix.mulVec, dotProduct, map_sum, Finset.smul_sum, hx, toAdd_ofAdd, map_mul, hw] at e ⊢
      refine .trans (Finset.sum_congr rfl fun i _ => ?_) e
      rw [Matrix.map_apply, show a (τ y j i) * v i = (τ y j i : ℚ_[p]) • v i from (Algebra.smul_def _ _).symm, map_smul, mul_smul_comm]; rfl
    have e := hw i
    rw [show w = 0 from hx.symm.trans this, Pi.zero_apply, map_zero, eq_comm, smul_eq_zero] at e
    exact e.resolve_left (nonZeroDivisors.coe_ne_zero b)
  · obtain ⟨N, hN⟩ := exists_openNormalSubgroup_mem_of_mem_nhds_one _ _ U'.mem_nhds_one
    let T := U'.toSubgroup.map (Subgroup.subtype _) ⊔ N.toSubgroup
    have st : ∀ y : T, y.1 ∈ W.G → ∀ v ∈ A, ρ y v ∈ A := fun y hy => by
      obtain ⟨_, ⟨r, hr, rfl⟩, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 y.2
      obtain ⟨h', hn'⟩ := hN n hn ((W.G.mul_mem_cancel_left r.2.1).1 (e ▸ hy :))
      have := h _ (U'.mul_mem hr hn')
      exact e ▸ this
    have sh : W.IsSheafRepresentation (ρ.comp T.subtype) := by
      refine ⟨Subgroup.isOpen_mono le_sup_right N.isOpen, inferInstance, fun v => ⟨fun φ => φ.continuous_on_pi.comp ?_, ?_⟩⟩
      · exact (((c.comp continuous_subtype_val).matrix_map ca).matrix_mulVec continuous_const).sub continuous_const
      · refine (continuous_subtype_val.tendsto' 1 1 rfl).eventually L.fib.2 |>.mono fun y hy hz => ?_
        obtain ⟨q, hq⟩ := hy hz
        have : τ y = 1 := Matrix.ext_iff_mulVec.2 fun v => by
          obtain ⟨x, hx⟩ := L.onto (ofAdd v)
          have e : L.κ y x = q * x * q⁻¹ := L.inj (by simp [L.act, hq])
          have := ht y x
          simpa [hx, e] using this
        change ρ y v - v = 0
        simp [hρ, this]
    exact df p E W hp hW T _ (ρ.comp T.subtype) ⊤ A sh (fun y _ => st y) ⟨x, Subgroup.mem_sup_left ⟨x, hx, rfl⟩⟩ trivial x.2.1
end ProPGrothendieck.MarkedExtensions₂.B
