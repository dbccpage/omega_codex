import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.FixedCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.LiftingTheorem

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)

theorem map_crossRatio_of_fixed {F K : Type} [Field K] [FunLike F K K] [RingHomClass F K K] (s : F) {v : Fin 3 → K} (h : ∀ i, s (v i) = v i) : s (cr v) = cr v := by
  simp only [cr, map_div₀, map_sub, h]

theorem map_crossRatio_comp_perm {F K : Type} [Field K] [FunLike F K K] [RingHomClass F K K] (s : F) {t : K} (h : s t = t) (σ : Equiv.Perm (Fin 3)) :
    s (cr (![0, 1, t] ∘ σ)) = cr (![0, 1, t] ∘ σ) := by
  have k : ∀ i, s (![0, 1, t] i) = ![0, 1, t] i := fun i => by fin_cases i <;> simp [h]
  exact map_crossRatio_of_fixed s fun i => k _

theorem crossRatio_comp_one {K : Type} [Field K] (t : K) : cr (![0, 1, t] ∘ (1 : Equiv.Perm (Fin 3))) = t := by simp [cr]

theorem exists_cubicJLineGaloisGroup_eq {k : Type} [Field k] (u : Au k) : ∃ b : CubicJLineGaloisGroup k, ∀ z, b z = u z :=
  exists_algEquiv_adjoin_eq_ringEquiv u.toRingEquiv (algEquiv_adjoin_fixes_gen_and_constants u).2 (show u (jj k) = jj k by simp [jj, (algEquiv_adjoin_fixes_gen_and_constants u).1])

theorem exists_lineGaloisGroup_eq_of_fixed {k : Type} [Field k] (b : CubicJLineGaloisGroup k) (h : b (tt k) = tt k) : ∃ u : Au k, ∀ z, u z = b z :=
  exists_algEquiv_adjoin_eq_ringEquiv b.toRingEquiv (algEquiv_adjoin_fixes_gen_and_constants b).2 h

theorem exists_conj_section_mul_inv_mem (sz : PrimeToPCocycles) {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Group E] [TopologicalSpace E] [Pf E] (Γ : Subgroup E) [hΓ : Γ.Normal] (U : OpenNormalSubgroup E)
    (pp : ∀ t ∈ Γ, ∃ n, t ^ p ^ n ∈ U.toSubgroup) (s s' : G →* E) (H : Subgroup G) (n : H.Normal) (i : ¬ p ∣ H.index) (a : ∀ g, s' g * (s g)⁻¹ ∈ Γ)
    (b : ∀ g ∈ H, s' g * (s g)⁻¹ ∈ U.toSubgroup) : ∃ γ ∈ Γ, ∀ g, γ⁻¹ * s' g * γ * (s g)⁻¹ ∈ U.toSubgroup := by
  have := U.isNormal'
  have := quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  let π := QuotientGroup.mk' U.toSubgroup
  have := hΓ.map π (QuotientGroup.mk'_surjective _)
  obtain ⟨⟨_, γ, m, rfl⟩, h⟩ := sz p G (Γ.map π) (MulAut.conjNormal.comp (π.comp s)) H (fun g => ⟨_, _, a g, rfl⟩) (by
      rintro ⟨_, t, m, rfl⟩
      obtain ⟨n, e⟩ := pp t m
      exact ⟨n, Subtype.ext ((QuotientGroup.eq_one_iff (t ^ p ^ n)).2 e)⟩) n i
    (fun x y => Subtype.ext (by simp [mul_assoc])) fun g m => Subtype.ext ((QuotientGroup.eq_one_iff _).2 (b g m))
  refine ⟨γ, m, fun g => (QuotientGroup.eq_one_iff _).1 ?_⟩
  have e : π (s' g * (s g)⁻¹) = π γ * (π (s g) * π γ * (π (s g))⁻¹)⁻¹ := congrArg Subtype.val (h g)
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul] at e
  change π _ = 1
  simp only [map_mul, map_inv, e]
  group

variable {p : ℕ} [hp : Fact p.Prime]

theorem eventually_perm_eq_of_comp_eq {a : Fin 3 → Qb p} (h : a.Injective) : ∀ᶠ a' in 𝓝 a, ∀ (g : G0 p) (σ σ' : Equiv.Perm (Fin 3)), g ∘ a = a ∘ σ → g ∘ a' = a' ∘ σ' → σ = σ' := by
  have : ∀ᶠ a' in 𝓝 a, ∀ i j l m, l ≠ m → ‖a i - a' i‖ + ‖a' j - a j‖ < ‖a l - a m‖ := by
    simp only [eventually_all]
    intro i j l m n
    exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [sub_eq_zero] using h.ne n)
  refine this.mono fun a' k g σ σ' u v => Equiv.ext fun i => by_contra fun n => (k i (σ' i) _ _ n).not_ge ?_
  rw [← norm_G0_apply_eq g (a i - a' i), map_sub, show g (a i) = _ from congrFun u i, show g (a' i) = _ from congrFun v i]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem exists_hom_perm_comp_eq {G : Subgroup (G0 p)} {a : Fin 3 → Qb p} (h : Tr G a) : ∃ φ : G →* Equiv.Perm (Fin 3), ∀ g : G, g.1 ∘ a = a ∘ φ g := by
  choose φ e using fun g : G => h.2 g g.2
  exact ⟨.mk' φ fun x y => Equiv.ext fun i => h.1 ((congrFun (e (x * y)) i).symm.trans ((congrArg x.1 (congrFun (e y) i)).trans (congrFun (e x) _))), e⟩

theorem permutesCubicRoots_conj {k : Type} [Field k] {ι : Qb p →+* RatFuncAlgebraicClosure₃ k} {a : Fin 3 → Qb p} (n : CubicJLineGaloisGroup k) (h : n (tt k) = tt k) (i : ∀ z, n (ι z) = ι z) {b : CubicJLineGaloisGroup k} {g : G0 p} (t : PermutesCubicRoots ι a b g) :
    PermutesCubicRoots ι a (n * b * n⁻¹) g := by
  obtain ⟨u, σ, v, w⟩ := t
  have k : ∀ x, n x = x → n⁻¹ x = x := fun x o => n.symm_apply_eq.2 o.symm
  refine ⟨fun z => ?_, σ, v, ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, k _ (i z), u, i]
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, k _ h, w, map_crossRatio_comp_perm n h]

theorem exists_place_section_eq_conj {k E : Type} [Field k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {ι : Qb p →+* RatFuncAlgebraicClosure₃ k} {a : Fin 3 → Qb p} {j : CubicJLineGaloisGroup k →* E} {G : Subgroup (G0 p)}
    {V : ValuationSubring (RatFuncAlgebraicClosure₃ k)} {s : G →* E} {x : Qb p} (n : CubicJLineGaloisGroup k) (h : n (tt k) = tt k) (i : ∀ z, n (ι z) = ι z) (v : PlaceLiesOver₇ ι k (tt k) x V) (w : IsCubicValuationSection ι a j V s) :
    ∃ (V' : _) (s' : G →* E), PlaceLiesOver₇ ι k (tt k) x V' ∧ IsCubicValuationSection ι a j V' s' ∧ ∀ g, s' g = (j n)⁻¹ * s g * j n := by
  have k' : ∀ x, n x = x → n⁻¹ x = x := fun x o => n.symm_apply_eq.2 o.symm
  have e : ∀ x, n (n⁻¹ x) = x := n.apply_symm_apply
  obtain ⟨W, b⟩ : ∃ W : ValuationSubring (RatFuncAlgebraicClosure₃ k), ∀ z, z ∈ W ↔ n z ∈ V := ⟨V.comap (n : RatFuncAlgebraicClosure₃ k →+* RatFuncAlgebraicClosure₃ k), fun z => Iff.rfl⟩
  refine ⟨W, (MulAut.conj (j n)⁻¹).toMonoidHom.comp s, ⟨⟨fun z => v.1.1 (top_unique fun y _ => e y ▸ (b _).1 (z.ge trivial)), fun z y =>
    (b z).2 (v.1.2 _ (y.algHom (n.toAlgHom.restrictScalars k)))⟩, ?_⟩, ⟨?_, fun g => ⟨?_, fun c d t => ?_⟩⟩, fun g => by simp⟩
  · have := v.2
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    rwa [b, map_inv₀, map_sub, h, i]
  · exact (continuous_const.mul w.1).mul continuous_const
  · obtain ⟨c, d, t⟩ := (w.2 g).1
    refine ⟨_, fun z => ?_, permutesCubicRoots_conj n⁻¹ (k' _ h) (fun z => k' _ (i z)) t⟩
    rw [b, b, inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, d]
  · have := (w.2 g).2 _ (fun z => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← b, d, b, e]) (permutesCubicRoots_conj n h i t)
    simp [← this, mul_assoc]

theorem y3_of : M1 → GaloisGroupStatement → BU → NearbyPointSections → PrimeToPCocycles → Y2 → Y3 := by
  intro m1 gq _ nr sz y2 p hp k _ _ _ S e ι q p2 hS ov E _ _ _ j m p3 h01 jm a V s U tr at' st
  obtain ⟨nΓ, -, sec⟩ := y2 p k S e ι q p2 hS ov E j m p3 h01 jm
  replace nr := nr p k S e ι q p2 hS ov
  obtain ⟨qc, -, -, i3, i4, i5⟩ := ov
  obtain ⟨-, -, mc, -, jm, -⟩ := jm
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 hS
  obtain ⟨pf, h2⟩ := m1 p k (pb S) x y p2 ⟨e.toRingHom⟩ (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero xy
    (isRoot_prod _ _ _ |>.2 ⟨x, hx, root_X_sub_C.2 rfl⟩) (isRoot_prod _ _ _ |>.2 ⟨y, hy, root_X_sub_C.2 rfl⟩)
  have : T2Space (GeometricProPGroup p (pb S)) := pf.toT2Space
  have g0 : IsCenterFreeProPSubgroup p q.ker := i4 ▸ gq p k _ _ _ _ p2 ⟨e.toRingHom⟩ h2
  obtain ⟨N, pp⟩ := exists_pow_pow_mem_of_Op_eq_bot (isClosed_eq qc continuous_const) g0.1.1 (U.isOpen'.preimage mc) (one_mem (U.toSubgroup.comap m))
  obtain ⟨φ, hφ⟩ := exists_hom_perm_comp_eq tr
  have uq : ∀ (g : EmbeddedFieldGaloisGroup e.toRingHom) (σ : Equiv.Perm (Fin 3)), g.1 ∘ a = a ∘ σ → σ = φ g := fun g σ h =>
    Equiv.ext fun i => tr.1 (congrFun (h.symm.trans (hφ g)) i)
  have qq : ∀ (u : Au k) (g : G0 p), (∀ z, u (ι z) = ι (g z)) → q (mq p _ u) = g := fun u g h => AlgEquiv.ext fun z => ι.injective ((i3 u z).trans (h z))
  have := U.isNormal'
  let G' := EmbeddedFieldGaloisGroup e.toRingHom ⊓ ⨅ i, MulAction.stabilizer (G0 p) (a i)
  have mG : ∀ g : EmbeddedFieldGaloisGroup e.toRingHom, g.1 ∈ G' ↔ φ g = 1 := fun g => ⟨fun h => (uq g 1 (funext (Subgroup.mem_iInf.1 h.2))).symm,
    fun h => ⟨g.2, Subgroup.mem_iInf.2 fun i => (congrFun (hφ g) i).trans (by rw [h]; rfl)⟩⟩
  have oG : IsOpen (G' : Set (G0 p)) := by
    have : FiniteDimensional ℚ_[p] e.fieldRange := (AlgEquiv.ofInjectiveField e).toLinearEquiv.finiteDimensional
    refine IsOpen.inter e.fieldRange.fixingSubgroup_isOpen ?_
    change IsOpen ((⨅ i, MulAction.stabilizer (G0 p) (a i) : Subgroup (G0 p)) : Set (G0 p))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  let Q : Au k →* EmbeddedFieldGaloisGroup e.toRingHom := (q.comp (mq p _)).codRestrict _ fun u => i5.le ⟨_, rfl⟩
  let H := ((QuotientGroup.mk' U.toSubgroup).comp (m.comp (mq p _))).eqLocus ((QuotientGroup.mk' U.toSubgroup).comp (s.comp Q))
  have mH : ∀ u, u ∈ H ↔ m (mq p _ u) * (s (Q u))⁻¹ ∈ U.toSubgroup := fun u => QuotientGroup.eq_iff_div_mem.trans (by rw [div_eq_mul_inv]; rfl)
  have oH : IsOpen (H : Set (Au k)) := by
    rw [show (H : Set (Au k)) = (fun u => m (mq p _ u) * (s (Q u))⁻¹) ⁻¹' U.toSubgroup from Set.ext mH]
    exact U.isOpen'.preimage ((mc.comp h2.2.1).mul (st.1.comp ((qc.comp h2.2.1).subtype_mk _)).inv)
  have ev := nr G' inf_le_left oG (cr a) V H (fun g h => map_crossRatio_of_fixed g (Subgroup.mem_iInf.1 h.2)) at' oH fun u d h => by
    obtain ⟨b, c⟩ := exists_cubicJLineGaloisGroup_eq u
    rw [mH, ← jm u b c, (st.2 (Q u)).2 b (fun z => c z ▸ d z) ⟨fun z => (c _).trans (i3 u z).symm, 1, funext (Subgroup.mem_iInf.1 h.2), by rw [crossRatio_comp_one, c, (algEquiv_adjoin_fixes_gen_and_constants u).1]⟩, mul_inv_cancel]
    exact one_mem _
  have cc : ContinuousAt (cr : (Fin 3 → Qb p) → Qb p) a := ContinuousAt.div (f := fun a : Fin 3 → Qb p => a 2 - a 0) (g := fun a => a 1 - a 0) (by fun_prop) (by fun_prop)
    (sub_ne_zero.2 (tr.1.ne (by decide)))
  filter_upwards [cc.eventually ev, eventually_perm_eq_of_comp_eq tr.1] with a' e1 e2 tr'
  obtain ⟨V', v', hV⟩ := e1 fun g h => by
    obtain ⟨σ, u⟩ := tr'.2 g h.1
    obtain rfl := e2 g 1 σ (funext (Subgroup.mem_iInf.1 h.2)) u
    exact map_crossRatio_of_fixed g (congrFun u)
  obtain ⟨s', st'⟩ := sec a' V' tr' v'
  have lift : ∀ g : EmbeddedFieldGaloisGroup e.toRingHom, ∃ b : CubicJLineGaloisGroup k, PreservesValuationSubring₃ b V' ∧ j b = s' g ∧ (∀ z, b (ι z) = ι (g.1 z)) ∧ b (tt k) = cr (![0, 1, tt k] ∘ φ g) := fun g => by
    obtain ⟨b, c, d⟩ := (st'.2 g).1
    refine ⟨b, c, (st'.2 g).2 b c d, d.1, ?_⟩
    obtain ⟨σ, u, v⟩ := d.2
    rwa [e2 g _ σ (hφ g) u]
  have c1 : ∀ g, s' g * (s g)⁻¹ ∈ q.ker.map m := fun g => by
    obtain ⟨b', -, c', d', f'⟩ := lift g
    obtain ⟨b, c, d⟩ := (st.2 g).1
    have w := (st.2 g).2 b c d
    obtain ⟨d, σ, u, v⟩ := d
    rw [uq g σ u] at v
    obtain ⟨u, hu⟩ := exists_lineGaloisGroup_eq_of_fixed (b⁻¹ * b') (b.symm_apply_eq.2 (f'.trans v.symm))
    refine nΓ.mem_comm ⟨mq p _ u, qq u 1 fun z => (hu _).trans (b.symm_apply_eq.2 ((d' z).trans (d z).symm)), ?_⟩
    rw [← jm u _ fun z => (hu z).symm, map_mul, map_inv, w, c']
  obtain ⟨_, ⟨γ, hγ, rfl⟩, h⟩ := exists_conj_section_mul_inv_mem sz (p := p) (q.ker.map m) U (by rintro _ ⟨t, o, rfl⟩; exact ⟨N, map_pow m t _ ▸ pp t o⟩) s s' φ.ker inferInstance (fun d => by
      have : p ∣ 2 * 3 := d.trans (by rw [index_ker]; simpa [Nat.card_perm, Fintype.card_perm, Nat.factorial] using card_subgroup_dvd_card φ.range)
      rcases (Nat.Prime.dvd_mul hp.out).1 this with o | o
      · exact p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 o)
      · exact p3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 o)) c1 fun g o => by
    obtain ⟨b, c, d, f, t⟩ := lift g
    rw [show φ g = 1 from o, crossRatio_comp_one] at t
    obtain ⟨u, hu⟩ := exists_lineGaloisGroup_eq_of_fixed b t
    have w := qq u g fun z => (hu _).trans (f z)
    have := (mH u).1 (hV u (fun z => (hu z).symm ▸ c z) (w.symm ▸ (mG g).2 o))
    rwa [← jm u b fun z => (hu z).symm, d, show Q u = g from Subtype.ext w] at this
  obtain ⟨u, rfl⟩ := h2.2.2.1 γ
  obtain ⟨n, hn⟩ := exists_cubicJLineGaloisGroup_eq u
  obtain ⟨W, r, w1, w2, w3⟩ := exists_place_section_eq_conj n ((hn _).trans (algEquiv_adjoin_fixes_gen_and_constants u).1) (fun z => by rw [hn, ← i3, show q (mq p _ u) = 1 from hγ]; rfl) v' st'
  refine ⟨W, r, w1, w2, fun g => ?_⟩
  rw [w3, jm u n hn]
  refine ⟨?_, h g⟩
  have o : m (mq p _ u) ∈ q.ker.map m := ⟨_, hγ, rfl⟩
  simpa [mul_assoc] using mul_mem (inv_mem o) (mul_mem (c1 g) (nΓ.conj_mem _ o (s g)))

end ProPGrothendieck.ForallProSigmaSurfaceQuotients
