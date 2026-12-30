import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.OrthogonalFilling
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.PointDuality

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Module Submodule
open MulAut (conj)
open scoped Classical
section
theorem finrank_sup_iSup_le_of_orthogonal_parts {C E ι : Type} [Field C] [AddCommGroup E] [Module C E] {B B' Z Z' : Submodule C E} [FiniteDimensional C Z] [FiniteDimensional C Z'] (M P M' : ι → Submodule C E) (b : finrank C B' = finrank C B) (z : B ≤ Z) (z' : B' ≤ Z')
    {S : Set ι} (f : S.Finite) (h : ∀ i ∈ S, M i ⊓ P i = B ∧ M i ≤ Z ∧ (B' ≤ M' i ∧ M' i ≤ Z') ∧ finrank C (M' i) ≤ finrank C (M i) ∧ ∀ j ∈ S, j = i ∨ M j ≤ P i) :
    finrank C ↥(B' ⊔ ⨆ i ∈ S, M' i) ≤ finrank C ↥(B ⊔ ⨆ i ∈ S, M i) ∧ ∀ x ∈ B ⊔ ⨆ i ∈ S, M i, (∀ i ∈ S, x ∈ P i) → x ∈ B := by
  induction S, f using Set.Finite.induction_on with
  | empty => rw [iSup_emptyset, iSup_emptyset, sup_bot_eq, sup_bot_eq]; exact ⟨b.le, fun _ m _ => m⟩
  | @insert a s n _ ih =>
    obtain ⟨i1, i2⟩ := ih fun i m => let t := h i (.inr m); ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, fun j o => t.2.2.2.2 j (.inr o)⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := h a (.inl rfl)
    have lp : B ⊔ ⨆ i ∈ s, M i ≤ P a := sup_le (a1.ge.trans inf_le_right) (iSup₂_le fun j m => (a5 j (.inr m)).resolve_left fun e => n (e ▸ m))
    have := finiteDimensional_of_le a2
    have := finiteDimensional_of_le a3.2
    have := finiteDimensional_of_le (sup_le z (iSup₂_le fun j (m : j ∈ s) => (h j (.inr m)).2.1))
    have := finiteDimensional_of_le (sup_le z' (iSup₂_le fun j (m : j ∈ s) => (h j (.inr m)).2.2.1.2))
    rw [iSup_insert, iSup_insert, sup_left_comm B, sup_left_comm B']
    have k := le_inf a3.1 (le_sup_left (b := ⨆ i ∈ s, M' i))
    have l := ((inf_le_inf_left _ lp).trans a1.le).antisymm (le_inf (a1.ge.trans inf_le_left) le_sup_left)
    generalize B ⊔ ⨆ i ∈ s, M i = X at *
    generalize B' ⊔ ⨆ i ∈ s, M' i = X' at *
    have e := finrank_sup_add_finrank_inf_eq (M a) X
    have e' := finrank_sup_add_finrank_inf_eq (M' a) X'
    have := finrank_mono k
    rw [l] at e
    refine ⟨by omega, fun x m q => ?_⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.1 m
    exact i2 _ (add_mem (l.ge (a1.le ⟨hu, (add_mem_cancel_right (lp hw)).1 (q a (.inl rfl))⟩)).2 hw) fun i o => q i (.inr o)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {F F' U O : Subgroup Y.Q} {ψ χ : Pt p U}
theorem generic_cocycles_le_sup_perp_iff_inf_eq_coboundaries {d} (L : layerDualityProperties p U d) {M : Fa p U} (s : sat M = M) : HoldsOffThinSet fun ψ => ψ ≠ 1 ∧ (ContinuousTwistedCocycles ψ ≤ M ψ ⊔ pp M ψ ↔ M ψ ⊓ pp M ψ = TwistedCoboundaries ψ) := by
  have := L.dom
  obtain ⟨-, s', -, r, rd, a, b, -⟩ := L.st M s
  obtain ⟨y, t⟩ := L.nt 1 one_ne_zero
  refine holdsOffThinSubset_mono (Th_and_of_isDomain t (Th_and_of_isDomain a b)) fun ψ _ c k => ?_
  have n : ψ ≠ 1 := fun z => k.1 (z ▸ rfl)
  have z := L.dz ψ c n
  have := finite_of_finrank_eq_succ z
  have := finite_of_finrank_eq_succ k.2.1
  have := finite_of_finrank_eq_succ k.2.2
  have l := sup_le (coboundaries_le_and_le_cocycles_of_sat_eq s c).2 (coboundaries_le_and_le_cocycles_of_sat_eq s' c).2
  have e := finrank_sup_add_finrank_inf_eq (M ψ) (pp M ψ)
  have := finrank_coboundaries_eq_one₂ n
  rw [k.2.1, k.2.2] at e
  exact ⟨n, fun w => (eq_of_le_of_finrank_le (le_inf (coboundaries_le_and_le_cocycles_of_sat_eq s c).1 (coboundaries_le_and_le_cocycles_of_sat_eq s' c).1) (by rw [l.antisymm w] at e; omega)).symm, fun w => (eq_of_le_of_finrank_le l (by rw [w] at e; omega)).ge⟩
theorem vertexPerpFamily_map_conj {q : Y.Q} (m : q ∈ U) : VertexPerpFamily (F.map (conj q).toMonoidHom) U = (VertexPerpFamily F U : Fa p U) := congrArg (fun K => pp (sat K)) (funext fun ψ => le_antisymm (fun c o => by
  have := mem_restrictionKernel_map_conj (inv_mem m) o
  rwa [map_conj_map_conj_eq_map_conj_mul, inv_mul_cancel, v4_m1] at this) fun _ => mem_restrictionKernel_map_conj m)
theorem perp_vertexKilledPerp_le_perp_vertexPerpFamily (v : IsVertexSubgroup G F) : pp (VertexKilledPerp G U) ≤ pp (VertexPerpFamily F U) := annihilatorFamily_anti (annihilatorFamily_anti (i1_sat fun _ _ _ m => (mem_vertexKilledCocycles_iff_forall_vertex.1 m).2 F v))
theorem vertexPerpFamily_saturation_and_generic_eq_perp (k0 : K0) (o : IsOpen (U : Set Y.Q)) : sat (VertexPerpFamily F U) = VertexPerpFamily F U ∧ pp (VertexPerpFamily F U) = sat (Kf F U) ∧ sat (pp (VertexPerpFamily F U)) = pp (VertexPerpFamily F U) ∧ HoldsOffThinSet fun ψ => VertexPerpFamily F U ψ = pq ψ (Kf F U (inverseCharacterHom ψ)) := by
  obtain ⟨d, L⟩ := v4f_l Y o
  have := L.dom
  have k := (k0 p Y F U o).1
  obtain ⟨a, b, c, -⟩ := L.st _ (saturation_eq_of_generic_eq k)
  exact ⟨b, a, (L.st _ b).2.1, holdsOffThinSubset_mono (Th_and_of_isDomain c (th_inverseChar L.bf k)) fun ψ _ _ t => (t.1 _ (inverseChar_mul_self ψ)).trans (congrArg _ t.2)⟩
theorem perp_vertexPerpFamily_le_restrictionKernel (k0 : K0) (o : IsOpen (U : Set Y.Q)) (c : Continuous ψ) (e : χ * ψ = 1) (n : ¬ F.subgroupOf U ≤ ψ.ker) : pq χ (VertexPerpFamily F U ψ) ≤ Kf F U χ := by
  obtain ⟨d, L⟩ := v4f_l Y o
  have c' := continuous_of_mul_eq_one e c
  exact (perp_antitone ((k0 p Y F U o).2 ψ χ c e n).2).trans_eq (finrank_perp_add_finrank_and_perp_perp o L e c' (fun z => n fun y _ => by simpa [z] using DFunLike.congr_fun e y) (coboundaries_le_restrictionKernel_of_continuous c') fun _ m => (mem_restrictionKernel_iff.1 m).1).2
theorem cocycles_le_of_vertexPerpFamily_le (k0 : K0) (cG : IsCompactOverInner G) (fc : HasFinitelyManyVertexClasses G) (o : IsOpen (U : Set Y.Q)) (xz : HoldsOffThinSet fun ψ => VertexKilledPerp G U ψ ⊓ pp (VertexKilledPerp G U) ψ = TwistedCoboundaries ψ) (bg : ∀ F, IsVertexSubgroup G F → IsLargeOn₂ F U) :
    HoldsOffThinSet fun ψ : Pt p U => ∀ X ≤ ContinuousTwistedCocycles ψ, pp (VertexKilledPerp G U) ψ ≤ X → (∀ F, IsVertexSubgroup G F → VertexPerpFamily F U ψ ≤ X) → ContinuousTwistedCocycles ψ ≤ X := by
  obtain ⟨d, L⟩ := v4f_l Y o
  have := L.dom
  have v := (u_as' kf_holds Y U U o o).1
  have ys := generic_saturation_vertexKilledCocycles_eq k0 cG fc o
  obtain ⟨-, s, s', -⟩ := L.st _ (saturation_eq_of_generic_eq ys)
  rw [← VertexKilledPerp] at s s'
  have du := generic_cocycles_le_sup_perp_iff_inf_eq_coboundaries L s
  obtain ⟨Γ, g⟩ := exists_generic_point_of_divisor_or_univ v (.inr rfl)
  have nt : HoldsOffThinSet (isNontrivialOnVertices (U := U) G) := point_duality_condition_of_mem_of_continuous (e1_go fc o g.2.1 ⟨(g.2.2 _ du).1, fun F w l => let ⟨y, l', c, t⟩ := bg F w
    (exists_apply_pow_ne_one_of_det_ne_zero v (.inr rfl) g (fun i => (c i).2) t one_ne_zero).elim fun i n => n (by rw [pow_one]; exact l (c i).1)⟩) trivial g.2.1
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain nt (Th_and_of_isDomain du xz)) (Th_and_of_isDomain s' (th_inverseChar L.bf ys))) fun ψ _ c ⟨⟨a, b, z⟩, e, f⟩ X x1 x2 x3 => (b.2.2 z).trans (sup_le ?_ x2)
  have i := inverseChar_mul_self ψ
  have i' := (mul_comm _ _).trans i
  rw [e _ i, f]
  exact (perp_antitone fun w m => mem_vertexKilledCocycles_iff_forall_vertex.2 ⟨((mem_pq_iff i').1 m).1, fun F v => perp_vertexPerpFamily_le_restrictionKernel k0 o c i (a.2 F v) (perp_antitone (x3 F v) m)⟩).trans_eq (finrank_perp_add_finrank_and_perp_perp o L i' c a.1 ((show TwistedCoboundaries ψ ≤ pp (VertexKilledPerp G U) ψ from le_sup_left).trans x2) x1).2
variable (h : IsOpenAbelianQuotient O U)
theorem exists_mem_apply_ne_one_of_isLargeOn (g : IsGenericPointOf Set.univ ψ) (b : IsLargeOn₂ F U) : ∃ a : O, a.1 ∈ F ∧ ψ (jj h a) ≠ 1 := by
  have o := Subgroup.isOpen_mono h.2.1 h.1
  have := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  obtain ⟨y, l, c, d⟩ := b
  obtain ⟨i, n⟩ := exists_apply_pow_ne_one_of_det_ne_zero (u_as' kf_holds Y U U o o).1 (.inr rfl) g (fun i => (c i).2) d (relIndex_ne_zero_of_isOpen₃ (U := U) h.1)
  exact ⟨⟨_, (O.subgroupOf U).pow_index_mem (y i)⟩, pow_mem (c i).1 _, n⟩
theorem exists_cocycle_eq_sum_twists_add_coboundary [Fintype (charactersTrivialOnSubgroup p h.2.1)] (k : Continuous ψ) {c} (m : c ∈ ContinuousTwistedCocycles (ψ.comp (jj h))) :
    ∃ (b : charactersTrivialOnSubgroup p h.2.1 → U → ℂ_[p]) (a : ℂ_[p]), (∀ ζ, b ζ ∈ ContinuousTwistedCocycles (ψ * ζ.1)) ∧ ∀ u : O, c u = ∑ ζ, b ζ (jj h u) + a * (ψ (jj h u) - 1) := by
  have := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  have i : ((O.subgroupOf U).index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (relIndex_ne_zero_of_isOpen₃ h.1)
  have m' : (fun y : O.subgroupOf U => c ⟨y, y.2⟩) ∈ ContinuousTwistedCocycles (ψ.comp (O.subgroupOf U).subtype) :=
    mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun a b => (mem_Zc_iff_continuous_cocycle.1 m).2 ⟨a, a.2⟩ ⟨b, b.2⟩⟩
  obtain ⟨b, m, a, e⟩ := sh_holds U ℂ_[p] (O.subgroupOf U) (charactersTrivialOnSubgroup p h.2.1) ψ (·.1) (.mk0 _ i) (h.1.preimage continuous_subtype_val) k rfl (relIndex_ne_zero_of_isOpen₃ h.1) (fun ζ y m => trivialCharacter_apply_eq_one_of_mem h ζ m) (sum_trivialOn_characters_orthogonality h) _ m'
  exact ⟨b, a, m, fun u => e ⟨jj h u, u.2⟩⟩
theorem component_mem_restrictionKernel_of_conjugates [Fintype (charactersTrivialOnSubgroup p h.2.1)] {a : O} (a1 : a.1 ∈ F) (a2 : ψ (jj h a) ≠ 1) {b : charactersTrivialOnSubgroup p h.2.1 → U → ℂ_[p]} (m : ∀ ξ, b ξ ∈ ContinuousTwistedCocycles (ψ * ξ.1)) {d : O → ℂ_[p]} {r} (e : ∀ t, d t = ∑ ζ, b ζ (jj h t) + r * (ψ (jj h t) - 1))
    (k : ∀ g : U, d ∈ Kf (F.map (conj g.1).toMonoidHom) O (ψ.comp (jj h))) (ξ) : b ξ ∈ Kf F U (ψ * ξ.1) := by
  have N := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  have v : ∀ (ζ : charactersTrivialOnSubgroup p h.2.1) y, (ψ * ζ.1) (jj h y) = ψ (jj h y) := fun ζ => DFunLike.congr_fun (mul_trivialOn_comp_inclusion h ψ ζ)
  refine mem_restrictionKernel_iff.2 ⟨m ξ, b ξ (jj h a) / (ψ (jj h a) - 1), fun u u1 => ?_⟩
  have z : b ξ (u * jj h a * u⁻¹) - b ξ (jj h a) = 0 := by
    refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom U ℂ_[p]).comp (fun ζ : charactersTrivialOnSubgroup p h.2.1 => ψ * ζ.1) fun s t e => Subtype.ext ?_) (fun ζ => b ζ (u * jj h a * u⁻¹) - b ζ (jj h a)) (funext fun g => ?_) ξ
    · simpa only [← mul_assoc, inverseChar_mul_self, one_mul] using congrArg (inverseCharacterHom ψ * ·) e
    obtain ⟨-, s, l⟩ := mem_restrictionKernel_iff.1 (k g)
    have q : ∀ y : O, y.1 ∈ F → ψ (jj h y) = ψ (jj h a) → ∑ ζ, (ψ * ζ.1) g * b ζ (jj h y) = (s - r + ∑ ζ, b ζ g) * (ψ (jj h a) - 1) := fun y y1 y2 => by
      have := (e ⟨_, N.conj_mem (jj h y) y.2 g⟩).symm.trans (l _ ⟨y, y1, rfl⟩)
      change ∑ ζ, b ζ (g * jj h y * g⁻¹) + r * (ψ (g * jj h y * g⁻¹) - 1) = s * (ψ (g * jj h y * g⁻¹) - 1) at this
      simp only [cocycle_apply_conj (m _), character_apply_conj, v, y2, Finset.sum_sub_distrib, ← Finset.sum_mul] at this
      linear_combination this
    have : ∑ ζ, (ψ * ζ.1) g * b ζ (u * jj h a * u⁻¹) = _ := (q ⟨_, N.conj_mem (jj h a) a.2 u⟩ (mul_mem (mul_mem u1 a1) (inv_mem u1)) (character_apply_conj ψ u _)).trans (q a a1 rfl).symm
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [Finset.sum_apply]
    exact (Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_sub ..)).trans this
  rw [cocycle_apply_conj (m ξ), v] at z
  rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 a2)]
  linear_combination -z
theorem perp_restrictionKernel_le_comap (k0 : K0) (c : Continuous ψ) {a : O} (a1 : a.1 ∈ F) (a2 : ψ (jj h a) ≠ 1) (ζ : charactersTrivialOnSubgroup p h.2.1) {X} (x1 : TwistedCoboundaries (ψ.comp (jj h)) ≤ X ∧ X ≤ ContinuousTwistedCocycles (ψ.comp (jj h)))
    (x3 : ∀ g : U, VertexPerpFamily (F.map (conj g.1).toMonoidHom) O (ψ.comp (jj h)) ≤ X) : pq (ψ * ζ.1) (Kf F U (inverseCharacterHom (ψ * ζ.1))) ≤ X.comap (restrictionToLayer h) := by
  have := finite_characters_trivial_on_subgroup (p := p) h
  have := Fintype.ofFinite (charactersTrivialOnSubgroup p h.2.1)
  have N := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  obtain ⟨d, L⟩ := v4f_l Y (Subgroup.isOpen_mono h.2.1 h.1)
  obtain ⟨d', L'⟩ := v4f_l Y h.1
  have o : Continuous (jj h) := continuous_inclusion h.2.1
  have c' := continuous_of_mul_eq_one (inverseChar_mul_self ψ) c
  have i : ψ.comp (jj h) * (inverseCharacterHom ψ).comp (jj h) = 1 := by rw [← MonoidHom.mul_comp, mul_comm, inverseChar_mul_self]; rfl
  have cz : Continuous (ψ * ζ.1) := c.mul (trivialOn_mem_finiteOrderCharacters h ζ).continuous
  have n := fun w => (mem_pq_iff (c := w) (W := Kf F U (inverseCharacterHom (ψ * ζ.1))) (inverseChar_mul_self (ψ * ζ.1))).1
  generalize pq (ψ * ζ.1) (Kf F U (inverseCharacterHom (ψ * ζ.1))) = Z at *
  have l' : Z.map (restrictionToLayer h) ≤ ContinuousTwistedCocycles (ψ.comp (jj h)) := by rintro _ ⟨w, m, rfl⟩; exact mul_trivialOn_comp_inclusion h ψ ζ ▸ comp_mem_zc_comp o (n w m).1
  refine map_le_iff_le_comap.1 ((le_orthogonal_symm i l' fun v m => ?_).trans_eq (finrank_perp_add_finrank_and_perp_perp h.1 L' i (c.comp o) (fun z => a2 (DFunLike.congr_fun z a)) x1.1 x1.2).2)
  obtain ⟨b, r, bz, e⟩ := exists_cocycle_eq_sum_twists_add_coboundary h c' ((mem_pq_iff i).1 m).1
  have q := component_mem_restrictionKernel_of_conjugates h a1 (fun z => a2 (by simpa [z] using DFunLike.congr_fun (inverseChar_mul_self ψ) (jj h a))) bz e fun g =>
    perp_vertexPerpFamily_le_restrictionKernel (F := F.map (conj g.1).toMonoidHom) k0 h.1 (ψ := ψ.comp (jj h)) (c.comp o) ((mul_comm _ _).trans i) (fun l => a2 ((character_apply_conj ψ g _).symm.trans (@l ⟨_, N.conj_mem (jj h a) a.2 g⟩ ⟨a, a1, rfl⟩))) (perp_antitone (x3 g) m)
  rw [show v = ∑ ξ, b ξ ∘ jj h + r • fun u => (inverseCharacterHom ψ).comp (jj h) u - 1 from funext fun u => by simpa using e u]
  refine add_mem (sum_mem fun ξ _ => ?_) (bc_le_pq i (c'.comp o) l' (smul_mem _ r (sub_one_mem_bc _)))
  have cx : Continuous (inverseCharacterHom ψ * ξ.1) := c'.mul (trivialOn_mem_finiteOrderCharacters h ξ).continuous
  refine (mem_pq_iff i).2 ⟨mul_trivialOn_comp_inclusion h _ ξ ▸ comp_mem_zc_comp o (bz ξ), ?_⟩
  rintro _ ⟨w, m, rfl⟩
  obtain ⟨f, t⟩ : ∃ f, IsCupProductPrimitive₂ (inverseCharacterHom ψ * ξ.1) (ψ * ζ.1) (b ξ) w f := (em _).elim (fun e => by have t := q ξ; rw [eq_inverseChar_of_mul_eq_one e] at t ⊢; exact (n w m).2 _ t) fun e => L.h2 _ _ cx cz e _ (bz ξ) w (n w m).1
  have t := pr_comp₂ o (pr_swap₂ (bz ξ) (n w m).1 t)
  rw [mul_trivialOn_comp_inclusion h ψ ζ, mul_trivialOn_comp_inclusion h _ ξ] at t
  exact ⟨_, t⟩
abbrev restrictContinuousCharacter (Ψ : ContinuousCharacterPoint p U) : ContinuousCharacterPoint p O := ⟨Ψ.1.comp (jj h), Ψ.2.comp (continuous_inclusion h.2.1)⟩
theorem le_comap_restrict_of_rank_specialization {ρ : Br p O → Br p U} (hρ : ∀ f Ψ, vl Ψ (ρ f) = vl (restrictContinuousCharacter h Ψ) f) {Γ Φ : ContinuousCharacterPoint p U} (g1 : ∀ d, d ≠ 0 → vl Γ d ≠ 0) [∀ ψ : Pt p O, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] {N : Fa p U} {N' : Fa p O} {W T}
    (w : ∀ Ψ : ContinuousCharacterPoint p U, N Ψ.1 = span _ ((vl Ψ ∘ ·) '' W) ∧ N Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1) (y : ∀ Ψ : ContinuousCharacterPoint p O, N' Ψ.1 = span _ ((vl Ψ ∘ ·) '' T) ∧ N' Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1) (r : N Γ.1 ≤ (N' (restrictContinuousCharacter h Γ).1).comap (restrictionToLayer h))
    (q : finrank ℂ_[p] (N' (restrictContinuousCharacter h Γ).1) ≤ finrank ℂ_[p] (N' (restrictContinuousCharacter h Φ).1)) : N Φ.1 ≤ (N' (restrictContinuousCharacter h Φ).1).comap (restrictionToLayer h) := by
  have a : ∀ Ψ, ∀ s ∈ T, vl Ψ ∘ ρ ∘ s ∈ N' (restrictContinuousCharacter h Ψ).1 := fun Ψ s m => (funext fun y => hρ (s y) Ψ : vl Ψ ∘ ρ ∘ s = vl (restrictContinuousCharacter h Ψ) ∘ s) ▸ (y _).1.ge (subset_span ⟨s, m, rfl⟩)
  have : Module.Finite ℂ_[p] (span ℂ_[p] ((vl Φ ∘ ·) '' ((ρ ∘ ·) '' T ∪ (· ∘ jj h) '' W))) := finiteDimensional_of_le (S₂ := ContinuousTwistedCocycles (restrictContinuousCharacter h Φ).1) (span_le.2 (by
    rintro _ ⟨_, ⟨s, m, rfl⟩ | ⟨s, m, rfl⟩, rfl⟩
    · exact (y _).2 (a Φ s m)
    exact comp_mem_zc_comp (k := jj h) (continuous_inclusion h.2.1) ((w Φ).2 ((w Φ).1.ge (subset_span ⟨s, m, rfl⟩)))))
  obtain ⟨d, d0, z⟩ := exists_finrank_span_le_near_point (vl Φ) ((ρ ∘ ·) '' T ∪ (· ∘ jj h) '' W)
  rw [eq_of_le_of_finrank_le ((y (restrictContinuousCharacter h Φ)).1.trans_le (span_mono ?_)) ((z _ (g1 d (Br_ne_zero_iff_exists_value_ne_zero.2 ⟨Φ, d0⟩)) _ (finiteDimensional_of_le (y (restrictContinuousCharacter h Γ)).2) ?_).trans q)]
  · refine (w Φ).1.trans_le (span_le.2 ?_)
    rintro _ ⟨s, m, rfl⟩
    exact subset_span ⟨_, .inr ⟨s, m, rfl⟩, rfl⟩
  · rintro _ ⟨s, m, rfl⟩
    exact ⟨_, .inl ⟨s, m, rfl⟩, funext fun y => hρ (s y) Φ⟩
  rintro _ (⟨s, m, rfl⟩ | ⟨s, m, rfl⟩)
  exacts [a Γ s m, r ((w Γ).1.ge (subset_span ⟨s, m, rfl⟩))]
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {F F' U O U₀ : Subgroup Y.Q} (k0 : K0) (cG : IsCompactOverInner G) (fc : HasFinitelyManyVertexClasses G)
  (ot : ∀ {F F' U : Subgroup Y.Q}, IsVertexSubgroup G F → IsVertexSubgroup G F' → IsOpen (U : Set Y.Q) → (∀ q ∈ U, F' ≠ F.map (conj q).toMonoidHom) → VertexPerpFamily F U ≤ pp (VertexPerpFamily F' U)) (lo : Lo G U₀) (xz : GenericallyNondegeneratePerp G U₀) (le : U ≤ U₀) (v : IsVertexSubgroup G F)
include cG v in
theorem isVertexSubgroup_map_conj (q) : IsVertexSubgroup G (F.map (conj q).toMonoidHom) := vertex_map_mulAut (Subgroup.le_normalizer (cG.1 ⟨_, rfl⟩)) v
include ot v
theorem vertexPerpFamily_eq_or_le_perp (v' : IsVertexSubgroup G F') (o : IsOpen (U : Set Y.Q)) : VertexPerpFamily F' U = VertexPerpFamily F U ∨ VertexPerpFamily F' U ≤ pp (VertexPerpFamily F U) := or_iff_not_imp_left.2 fun n => ot v' v o fun _ m e => n (e ▸ (vertexPerpFamily_map_conj m).symm)
include k0 cG fc lo xz le
theorem generic_vertexPerpFamily_inf_perp_eq_coboundaries (o : IsOpen (U : Set Y.Q)) : HoldsOffThinSet fun ψ => VertexPerpFamily F U ψ ⊓ pp (VertexPerpFamily F U) ψ = TwistedCoboundaries ψ ∧ VertexPerpFamily F U ψ ≠ TwistedCoboundaries ψ := by
  obtain ⟨d, L⟩ := v4f_l Y o
  have := L.dom
  obtain ⟨s, -, s', -⟩ := vertexPerpFamily_saturation_and_generic_eq_perp (F := F) k0 o
  obtain ⟨-, -, -, r, -, a, -⟩ := L.st _ s
  have du := Th_and_of_isDomain (generic_cocycles_le_sup_perp_iff_inf_eq_coboundaries L s) a
  have D := holdsOffThinSubset_mono (cocycles_le_of_vertexPerpFamily_le k0 cG fc o (xz U le o) fun F v => (lo.2.2 U le o F v).1) (R' := fun ψ => ContinuousTwistedCocycles ψ ≤ VertexPerpFamily F U ψ ⊔ pp (VertexPerpFamily F U) ψ) fun ψ _ c t => t _ (sup_le (coboundaries_le_and_le_cocycles_of_sat_eq s c).2 (coboundaries_le_and_le_cocycles_of_sat_eq s' c).2) (le_sup_of_le_right (perp_vertexKilledPerp_le_perp_vertexPerpFamily v ψ)) fun F' v' =>
    (vertexPerpFamily_eq_or_le_perp ot v v' o).elim (fun e => (congrFun e _).trans_le le_sup_left) fun e => le_sup_of_le_right (e ψ)
  have nl := (lo.2.2 U le o F v).2.1
  generalize VertexPerpFamily F U = M at *
  refine holdsOffThinSubset_mono (Th_and_of_isDomain du D) fun ψ _ c t => ⟨t.1.1.2.1 t.2, fun e => nl ?_⟩
  obtain ⟨Γ, g⟩ := exists_generic_point_of_divisor_or_univ (u_as' kf_holds Y U U o o).1 (.inr rfl)
  obtain ⟨⟨n, -⟩, k⟩ := g.2.2 _ du
  have := finite_of_finrank_eq_succ k
  have w : finrank ℂ_[p] (M Γ) = finrank ℂ_[p] (TwistedCoboundaries Γ) := by rw [k, ← t.1.2, e, finrank_coboundaries_eq_one₂ n, finrank_coboundaries_eq_one₂ t.1.1.1]
  exact ((u_as' (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) Y U (uc p U) M o (fun _ _ => rfl) fun _ c => (coboundaries_le_and_le_cocycles_of_sat_eq s c).1).2.2.2 _ s s').1 Γ g ((eq_of_le_of_finrank_le (coboundaries_le_and_le_cocycles_of_sat_eq s g.2.1).1 w.le).ge.trans (coboundaries_le_and_le_cocycles_of_sat_eq s' g.2.1).1)
theorem vertexPerpFamily_le_comap_at_generic_point (h : IsOpenAbelianQuotient O U) (pz : HoldsOffThinSet fun ψ => up h.2.1 (pp (VertexKilledPerp G U)) ψ ≤ pp (VertexKilledPerp G O) (ψ.comp (jj h))) {Γ : Pt p U} (g : IsGenericPointOf Set.univ Γ) : pp (VertexPerpFamily F U) Γ ≤ (pp (VertexPerpFamily F O) (Γ.comp (jj h))).comap (restrictionToLayer h) ∧
    ContinuousTwistedCocycles (Γ.comp (jj h)) ≤ VertexPerpFamily F O (Γ.comp (jj h)) ⊔ pp (VertexPerpFamily F O) (Γ.comp (jj h)) ∧ VertexPerpFamily F U Γ ≤ (TwistedCoboundaries (Γ.comp (jj h)) ⊔ ⨆ g : U, VertexPerpFamily (F.map (conj g.1).toMonoidHom) O (Γ.comp (jj h))).comap (restrictionToLayer h) := by
  have o := Subgroup.isOpen_mono h.2.1 h.1
  obtain ⟨d, L⟩ := v4f_l Y o
  have gz : ∀ (ζ : charactersTrivialOnSubgroup p h.2.1) {R}, HoldsOffThinSet R → R (Γ * ζ.1) := fun ζ R t => g.2.2 _ (th_mul_of_mem_ch L.bf (trivialOn_mem_finiteOrderCharacters h ζ) t)
  have c : Continuous (Γ.comp (jj h)) := g.2.1.comp (continuous_inclusion h.2.1)
  have bg := fun F v => (lo.2.2 U le o F v).1
  have R := fun (ζ : charactersTrivialOnSubgroup p h.2.1) F' (v' : IsVertexSubgroup G F') X x1 x3 => (gz ζ (vertexPerpFamily_saturation_and_generic_eq_perp (F := F') k0 o).2.2.2).le.trans ((exists_mem_apply_ne_one_of_isLargeOn h g (bg F' v')).elim fun _ a => perp_restrictionKernel_le_comap h k0 g.2.1 a.1 a.2 ζ (X := X) x1 x3)
  have z : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, pp (VertexKilledPerp G U) (Γ * ζ.1) ≤ (pp (VertexPerpFamily F O) (Γ.comp (jj h))).comap (restrictionToLayer h) := fun ζ c m => perp_vertexKilledPerp_le_perp_vertexPerpFamily v _ (g.2.2 _ pz (comp_inclusion_mem_up h ζ m))
  have D := cocycles_le_of_vertexPerpFamily_le k0 cG fc o (xz U le o) bg
  have R1 := R ⟨1, rfl⟩
  have z1 := z ⟨1, rfl⟩
  simp only [mul_one] at R1 z1
  have m := fun F => coboundaries_le_and_le_cocycles_of_sat_eq (vertexPerpFamily_saturation_and_generic_eq_perp (F := F) k0 h.1).1 c
  have m' := coboundaries_le_and_le_cocycles_of_sat_eq (vertexPerpFamily_saturation_and_generic_eq_perp (F := F) k0 h.1).2.2.1 c
  have n := fun F {ψ : Pt p U} (c : Continuous ψ) => (coboundaries_le_and_le_cocycles_of_sat_eq (ψ := ψ) (vertexPerpFamily_saturation_and_generic_eq_perp (F := F) k0 o).1 c).2
  have n' := fun {ψ : Pt p U} (c : Continuous ψ) => (coboundaries_le_and_le_cocycles_of_sat_eq (ψ := ψ) (vertexPerpFamily_saturation_and_generic_eq_perp (F := F) k0 o).2.2.1 c).2
  refine ⟨fun w k => ?_, (coboundaries_sup_up_cocycles_eq h g.2.1).ge.trans (sup_le (le_sup_of_le_left (m F).1) (iSup₂_le fun ζ e => map_le_iff_le_comap.2 ?_)), R1 F v _ ⟨le_sup_left, sup_le (bc_le_zc c) (iSup_le fun _ => (m _).2)⟩ fun g => le_sup_of_le_right (le_iSup_of_le g le_rfl)⟩
  · obtain ⟨a, a1, x, x1, rfl⟩ := mem_sup.1 (g.2.2 _ D (VertexPerpFamily F U Γ ⊔ pp (VertexPerpFamily F U) Γ ⊓ (pp (VertexPerpFamily F O) (Γ.comp (jj h))).comap (restrictionToLayer h)) (sup_le (n F g.2.1) (inf_le_of_left_le (n' g.2.1))) (le_sup_of_le_right (le_inf (perp_vertexKilledPerp_le_perp_vertexPerpFamily v _) z1))
      (fun F' v' => by
        by_cases! e : ∃ q ∈ U, F = F'.map (conj q).toMonoidHom
        · obtain ⟨q, m, e⟩ := e
          exact le_sup_of_le_left (by rw [e, vertexPerpFamily_map_conj m])
        exact le_sup_of_le_right (le_inf (ot v' v o e Γ) (R1 F' v' _ m' fun g => ot (isVertexSubgroup_map_conj cG v' _) v h.1 (fun q m => by rw [map_conj_map_conj_eq_map_conj_mul]; exact e _ (mul_mem (h.2.1 m) g.2)) _))) (n' g.2.1 k))
    exact add_mem (z1 (mem_sup_left ((g.2.2 _ (generic_vertexPerpFamily_inf_perp_eq_coboundaries k0 cG fc ot lo xz le v o)).1.le ⟨a1, (add_mem_cancel_right x1.1).1 k⟩))) x1.2
  have cz : Continuous (Γ * ζ) := g.2.1.mul (trivialOn_mem_finiteOrderCharacters h ⟨ζ, e⟩).continuous
  exact (gz ⟨ζ, e⟩ D _ inf_le_left (le_inf ((perp_vertexKilledPerp_le_perp_vertexPerpFamily v _).trans (n' cz)) ((z ⟨ζ, e⟩).trans (comap_mono le_sup_right))) fun F' v' => le_inf (n F' cz) (R ⟨ζ, e⟩ F' v' _ ⟨le_sup_of_le_left (m F).1, sup_le (m F).2 m'.2⟩ fun g =>
    (vertexPerpFamily_eq_or_le_perp ot v (isVertexSubgroup_map_conj cG v' g.1) h.1).elim (fun e => (congrFun e _).trans_le le_sup_left) fun e => le_sup_of_le_right (e _))).trans inf_le_right
omit v
theorem e4_j4 (op : IsOpen (U : Set Y.Q)) (pz : ∀ O (h : IsOpenAbelianQuotient O U), HoldsOffThinSet fun ψ => up h.2.1 (pp (VertexKilledPerp G U)) ψ ≤ pp (VertexKilledPerp G O) (ψ.comp (jj h))) : J4 U (VertexPerpPointSets G) := by
  intro O h
  have lay := fun U l o F v => (u_as' (sup_eq_iff_not_mem_polar_divisors (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)) Y U (VertexPerpFamily F U) o (vertexPerpFamily_saturation_and_generic_eq_perp k0 o).1 (vertexPerpFamily_saturation_and_generic_eq_perp k0 o).2.2.1 (holdsOffThinSubset_mono (generic_vertexPerpFamily_inf_perp_eq_coboundaries k0 cG fc ot lo xz l v o) fun _ _ _ => And.left)).2
  have v := (u_as' kf_holds Y U U op op).1
  have v' := (u_as' kf_holds Y O O h.1 h.1).1
  have ne := u_as' not_mem_finiteOrderCharacters_of_ker_principal Y U op
  have o : IsOpen (O.subgroupOf U : Set U) := h.1.preimage continuous_subtype_val
  have := v.1
  have := v'.1
  have : (jj h).range.FiniteIndex := ⟨by rw [Subgroup.inclusion_range]; exact relIndex_ne_zero_of_isOpen₃ h.1⟩
  have j1 : ∀ (Φ : ContinuousCharacterPoint p U) f, RingHom.ker (vl Φ) = Ideal.span {f} → (restrictContinuousCharacter h Φ).1 ≠ 1 := fun Φ f e k => ne Φ f e (mem_ch_of_isOpen_le_ker o fun y m => (DFunLike.congr_fun k ⟨y, m⟩ :))
  choose ρ hρ using fun f : Br p O => show ∃ f' : Br p U, ∀ Ψ, vl Ψ f' = vl (restrictContinuousCharacter h Ψ) f from let ⟨φ, m, k⟩ := exists_boundedFunction_eq_value f
    ⟨bq ((boundedRingNoetherianFactorial_holds p U v).2.2.2.2.2 O _ (·.comp (jj h)) 1 (.const 1) (continuous_inclusion h.2.1) (fun _ _ => (mul_one _).symm) φ m), fun Ψ => k (restrictContinuousCharacter h Ψ)⟩
  obtain ⟨Γ, g0, g1, g2⟩ := exists_point_ker_vl_eq_bot v
  have up := fun F w => vertexPerpFamily_le_comap_at_generic_point (F := F) k0 cG fc ot lo xz le w h (pz O h) ⟨trivial, Γ.2, g2⟩
  refine ⟨fun S ⟨F, w, s⟩ => ?_, fun S ⟨F, w, s⟩ => ?_⟩
  · obtain ⟨_, _, t⟩ := lay O (h.2.1.trans le) h.1 F w
    obtain ⟨f, -, -, rfl, -⟩ := exists_generic_point_of_divisor v' s.1
    exact Th_iff_exists_ne_zero_function.2 ⟨ρ f, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨Γ, fun z => ((t (restrictContinuousCharacter h Γ)).2 (j1 Γ _ g0)).1.1 (up F w).2.1 _ s ⟨_, (hρ f Γ).symm.trans z, rfl⟩⟩, fun Ψ z m => z ((hρ f Ψ).trans (Subtype.val_injective.mem_set_image (a := restrictContinuousCharacter h Ψ) |>.1 m :))⟩
  obtain ⟨f, Φ, e, -, -, k, l⟩ := exists_generic_point_of_divisor v s.1
  by_contra! nn
  obtain ⟨W, W', u⟩ := lay U le op F w
  choose T T' t using fun g : U => lay O (h.2.1.trans le) h.1 _ (isVertexSubgroup_map_conj cG w g.1)
  have t1 := fun g => ((t g (restrictContinuousCharacter h Φ)).2 (j1 Φ _ e)).2 (((t g (restrictContinuousCharacter h Φ)).2 (j1 Φ _ e)).1.2 fun S' s' m => by
    obtain ⟨ψ, m1, m2⟩ := nn S' ⟨_, isVertexSubgroup_map_conj cG w g.1, s'⟩
    obtain ⟨f', -, -, rfl, -⟩ := exists_generic_point_of_divisor v' s'.1
    have c : Continuous ψ := s.1.1.elim fun _ a => (a.2.le m1).1
    exact k (ρ f') ⟨ψ, c⟩ m1 (fun z => m2 ⟨restrictContinuousCharacter h ⟨ψ, c⟩, (hρ _ _).symm.trans z, rfl⟩) ((hρ _ _).trans (Subtype.val_injective.mem_set_image.1 m :)))
  have : ∀ ψ : Pt p O, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := let ⟨_, _, _, _, x, _, _, _, d⟩ := v'; i1_fd x d
  have sz := fun F (Ψ : ContinuousCharacterPoint p O) => coboundaries_le_and_le_cocycles_of_sat_eq (vertexPerpFamily_saturation_and_generic_eq_perp (F := F) k0 h.1).1 Ψ.2
  obtain ⟨A, fa, -, b⟩ := exists_finite_vertex_conjugacy_representatives cG fc h.1
  obtain ⟨i1, i2⟩ := finrank_sup_iSup_le_of_orthogonal_parts (fun i : Fa p O => i (restrictContinuousCharacter h Φ).1) (fun i => pp i (restrictContinuousCharacter h Φ).1) (fun i => i (restrictContinuousCharacter h Γ).1) ((finrank_coboundaries_eq_one₂ (j1 Γ _ g0)).trans (finrank_coboundaries_eq_one₂ (j1 Φ _ e)).symm) (bc_le_zc (restrictContinuousCharacter h Φ).2) (bc_le_zc (restrictContinuousCharacter h Γ).2)
    (S := Set.range fun g : U => VertexPerpFamily (F.map (conj g.1).toMonoidHom) O) ((fa.image (VertexPerpFamily · O)).subset (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨E, a, q, r⟩ := b _ (isVertexSubgroup_map_conj cG w g.1)
      exact ⟨E, a, by simp only [r, vertexPerpFamily_map_conj q.2]⟩)) (by
      rintro _ ⟨g, rfl⟩
      refine ⟨(t1 g).1, (sz _ _).2, sz _ _, ((t1 g).2 _).1, ?_⟩
      rintro _ ⟨g', rfl⟩
      exact (vertexPerpFamily_eq_or_le_perp ot (isVertexSubgroup_map_conj cG w g.1) (isVertexSubgroup_map_conj cG w g'.1) h.1).imp_right fun a => a _)
  rw [iSup_range] at i2
  rw [iSup_range, iSup_range] at i1
  have bu : TwistedCoboundaries Φ.1 ≤ VertexPerpFamily F U Φ.1 ⊓ pp (VertexPerpFamily F U) Φ.1 := le_inf le_sup_left le_sup_left
  refine l _ s.2 (le_antisymm (fun c m => ?_) bu)
  obtain ⟨r, q⟩ := mem_span_singleton.1 (i2 _ (le_comap_restrict_of_rank_specialization h hρ g1 (N' := fun ψ => TwistedCoboundaries ψ ⊔ ⨆ g : U, VertexPerpFamily (F.map (conj g.1).toMonoidHom) O ψ) (T := ⋃ g, T g) (fun Ψ => ⟨(u Ψ).1.1, le_sup_left.trans (u Ψ).1.2.2.1⟩)
    (fun Ψ => ⟨by rw [Set.image_iUnion, span_iUnion]; exact (sup_of_le_right (le_iSup_of_le 1 (sz _ Ψ).1)).trans (iSup_congr fun g => (t g Ψ).1.1), sup_le (bc_le_zc Ψ.2) (iSup_le fun _ => (sz _ Ψ).2)⟩) (up F w).2.2 i1 m.1) (by
    rintro _ ⟨g, rfl⟩
    exact le_comap_restrict_of_rank_specialization h hρ g1 (fun Ψ => ⟨(u Ψ).1.2.1, le_sup_right.trans (u Ψ).1.2.2.1⟩) (fun Ψ => ⟨(t g Ψ).1.2.1, le_sup_right.trans (t g Ψ).1.2.2.1⟩) (vertexPerpFamily_map_conj (F := F) g.2 ▸ (up _ (isVertexSubgroup_map_conj cG w g.1)).1) ((t1 g).2 _).2 m.2))
  have y : (r • fun y => Φ.1 y - 1) ∈ TwistedCoboundaries Φ.1 := smul_mem _ _ (subset_span rfl)
  simpa using add_mem (mem_coboundaries_of_comp_eq_zero_of_finiteIndex (jj h) _ ((u Φ).1.2.2.1 (mem_sup_left (sub_mem m.1 (bu y).1))) (sub_eq_zero.2 q.symm)) y
omit ot k0 cG fc lo xz le
theorem e4_of (H : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms) (k0 : K0) (_ : V1) (_ : V2) (v3 : V3) (v4 : V4) : E4 := by
  intro p _ Y G cG inf fo nr U₀ lo xz U le o
  have fc := (v4 p Y G cG inf fo nr).1
  have ot : ∀ {F F' U : Subgroup Y.Q}, IsVertexSubgroup G F → IsVertexSubgroup G F' → IsOpen (U : Set Y.Q) → (∀ q ∈ U, F' ≠ F.map (conj q).toMonoidHom) → VertexPerpFamily F U ≤ pp (VertexPerpFamily F' U) := fun a b c d =>
    ((v3 p Y G cG inf fo nr _ _ _ a b c).2 d).2.trans (vertexPerpFamily_saturation_and_generic_eq_perp k0 c).2.1.ge
  obtain ⟨m, P⟩ := lo.2.1
  have pe := H.2.2.2.2.1
  unfold VirtuallySolubleAction.RisingFamiliesPersist VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at pe
  replace pe := v4_in pe Y
  obtain ⟨n, P⟩ := ((pe U₀ le_rfl lo.1 (VertexKilledPerp G)).2 m P).1
  refine ⟨e4_j4 k0 cG fc ot lo xz le o (P.1.2 U le o).2, fun F v => ?_⟩
  obtain ⟨F', v', a⟩ := (lo.2.2 U le o F v).2.2
  obtain ⟨d, L⟩ := v4f_l Y o
  have := L.dom
  exact holdsOffThinSubset_mono (Th_and_of_isDomain (generic_vertexPerpFamily_inf_perp_eq_coboundaries k0 cG fc ot lo xz le v o) (generic_vertexPerpFamily_inf_perp_eq_coboundaries k0 cG fc ot lo xz le v' o)) fun ψ _ c t => ⟨t.1.1, t.1.2, fun e => t.2.2
    ((inf_of_le_left ((coboundaries_le_and_le_cocycles_of_sat_eq (vertexPerpFamily_saturation_and_generic_eq_perp k0 o).1 c).2.trans (e.ge.trans (ot v v' o a ψ)))).symm.trans t.2.1)⟩
end ProPGrothendieck.SO.U
