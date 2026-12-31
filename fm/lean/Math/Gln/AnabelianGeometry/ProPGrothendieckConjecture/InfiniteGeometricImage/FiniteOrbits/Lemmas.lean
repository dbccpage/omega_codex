import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology MulAut Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {α : E →* MulAut Q}
theorem k_ev {H : Subgroup E} (c : IsClosed (H : Set E)) : (∀ᶠ e in 𝓝 1, e ∈ H) ↔ H.index ≠ 0 :=
  ⟨fun h => have := H.quotient_finite_of_isOpen (H.isOpen_of_mem_nhds h); H.index_ne_zero_of_finite, fun h => have : H.FiniteIndex := ⟨h⟩; (H.isOpen_of_isClosed_of_finiteIndex c).mem_nhds H.one_mem⟩
variable (c : Continuous fun z : E × Q => α z.1 z.2)
include c
theorem k_H (x) : ∃ H : Subgroup E, (HasFiniteCyclicOrbit α x ↔ H.index ≠ 0) ∧ ∀ e, e ∈ H ↔ ∃ q, α e x ∈ Cyc (q * x * q⁻¹) := by
  obtain ⟨H, a, b⟩ := mk_H c x (O := ⊤) isClosed_univ fun _ _ _ => trivial
  replace b : ∀ e, e ∈ H ↔ ∃ q, α e x ∈ Cyc (q * x * q⁻¹) := by simpa [mem_cyc_conj_iff₅] using b
  exact ⟨H, (eventually_congr (.of_forall b)).symm.trans (k_ev a), b⟩
theorem k_C (D : Subgroup Q) : ∃ H : Subgroup E, (IsLocallyInnerOn α D ↔ H.index ≠ 0) ∧ ∀ e, e ∈ H ↔ ∃ f, ∀ d ∈ D, α e d = f * d * f⁻¹ := by
  let H : Subgroup E := ⟨⟨⟨{e | ∃ f, ∀ d ∈ D, α e d = f * d * f⁻¹}, fun {x _} ⟨f, i⟩ ⟨g, j⟩ => ⟨α x g * f, fun d o => by simp [i d o, j d o, mul_assoc]⟩⟩, 1, by simp⟩,
    fun {x} ⟨f, i⟩ => ⟨α x⁻¹ f⁻¹, fun d o => (α x).injective (by simp [i d o, mul_assoc])⟩⟩
  refine ⟨H, k_ev (H := H) ?_, fun _ => .rfl⟩
  convert isClosedMap_fst_of_compactSpace _ (isClosed_biInter (s := D) (f := fun d => {z : E × Q | α z.1 d = z.2 * d * z.2⁻¹}) fun d _ => isClosed_eq (c.comp (continuous_fst.prodMk continuous_const)) (by fun_prop)) using 1
  exact Set.ext fun e => by simp [H]
theorem finiteOrbit_apply_of_mem_normalizer {s} (n : s ∈ Subgroup.normalizer (α.range : Set (MulAut Q))) (cs : Continuous s) {x} (h : HasFiniteCyclicOrbit α x) : HasFiniteCyclicOrbit α (s x) := by
  obtain ⟨H, a, b⟩ := k_H c x
  obtain ⟨H', a', b'⟩ := k_H c (s x)
  choose σ hσ using fun e => (n (s⁻¹ * α e * s)).2 ⟨e, by group⟩
  have := Subgroup.fintypeOfIndexNeZero (a.1 h)
  have := Finite.of_injective (fun z : E ⧸ H' => (σ z.out : E ⧸ H)) fun y z o => by
    obtain ⟨q, w⟩ := (b _).1 (QuotientGroup.eq.1 o)
    exact y.out_eq'.symm.trans ((QuotientGroup.eq.2 ((b' _).2 ⟨s q, by simpa [hσ] using map_mem_cyc_map s.toMonoidHom cs w⟩)).trans z.out_eq')
  exact a'.2 H'.index_ne_zero_of_finite
theorem finiteOrbit_conj_iff (i : conj.range ≤ α.range) (f : Q) {x} : HasFiniteCyclicOrbit α (f * x * f⁻¹) ↔ HasFiniteCyclicOrbit α x :=
  have k := fun f x => finiteOrbit_apply_of_mem_normalizer c (Subgroup.le_normalizer (i ⟨f, rfl⟩)) (continuous_mulAut_conj₃ f) (x := x)
  ⟨fun h => by simpa [mul_assoc] using k f⁻¹ _ h, k f x⟩
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem cyc_eq_of_maxCyc_of_mem₃ {c c' d : Y.Q} (m : MaxCyc c) (m' : MaxCyc c') (n : d ≠ 1) (h : d ∈ Cyc c) (h' : d ∈ Cyc c') : Cyc c' = Cyc c := by
  have e : d * c' = c' * d := closure_minimal (t := {z | z * c' = c' * z}) (by rintro _ ⟨k, rfl⟩; exact (Commute.zpow_self c' k).eq) (isClosed_eq (by fun_prop) (by fun_prop)) h'
  have := cyc_le_cyc_of_mem ((malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.1 c c' d m n h (by rwa [← e, mul_inv_cancel_right]))
  exact le_antisymm this (m'.2 _ this)
theorem maxCyc_map_mulAut {s : MulAut Y.Q} (cs : Continuous s) {c} (m : MaxCyc c) : MaxCyc (s c) := maxCyc_map_of_continuous_inverse s.toMonoidHom s⁻¹.toMonoidHom cs (continuous_inv_mulAut_of_t2 cs) (by simp) (by simp) m
theorem map_mem_cyc_self_of_mem_cyc (φ : Y.Q →* Y.Q) (cφ : Continuous φ) {c x} (h : φ c ∈ Cyc c) (m : x ∈ Cyc c) : φ x ∈ Cyc x := by
  obtain ⟨ε, cε, rfl, r, -⟩ := (malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.1 c
  obtain ⟨a, rfl⟩ := r.ge m
  obtain ⟨b, hb⟩ := r.ge h
  have k : ∀ (n : ℕ) (z : ℤ_[p]), ε (ofAdd (n * z)) = ε (ofAdd z) ^ n := fun n z => by rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  have cm : ∀ z : ℤ_[p], Continuous fun t : ℤ_[p] => ε (ofAdd (t * z)) := fun z => cε.comp (continuous_mul_const z)
  have e := PadicInt.denseRange_natCast.induction_on (p := fun t => φ (ε (ofAdd (t * 1))) = ε (ofAdd (t * b.toAdd))) a.toAdd (isClosed_eq (cφ.comp (cm 1)) (cm _)) fun n => by rw [k, k, map_pow, ← hb]; rfl
  rw [mul_one, mul_comm] at e
  exact Set.mem_of_eq_of_mem e (PadicInt.denseRange_natCast.induction_on (p := fun t => ε (ofAdd (t * a.toAdd)) ∈ Cyc (ε a)) b.toAdd ((Subgroup.isClosed_topologicalClosure _).preimage (cm _)) fun n => k n _ ▸ pow_mem (self_mem_cyc₆ _) n)
theorem orthogonal_map_mulAut {s : MulAut Y.Q} (cs : Continuous s) {a b} (o : Og a b) : Og (s a) (s b) := fun O cr g i => by
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨q, w⟩ := exists_hasMultiplier_of_continuous h cs
  simpa [pairing_zero_iff h cr.1] using ((h O cr.1).2.2.1 _ q w (Ke_of_Cr cr w.1) _ _).trans (mul_eq_zero_of_right _ ((pairing_zero_iff h cr.1).1 (o O cr (s⁻¹ g) i)))
theorem k_or {a b : Y.Q} (f) (o : Og a (f * b * f⁻¹)) : Og a b := fun O cr g i => by
  have := o O cr (g * f⁻¹) i
  rw [conj_pow] at this
  simpa [mul_assoc] using this
theorem orthogonal_conj_left {a b : Y.Q} (f) (o : Og a b) : Og (f * a * f⁻¹) b := k_or f (orthogonal_map_mulAut (s := conj f) (continuous_mulAut_conj₃ f) o)
variable {E : Type} [Group E] [TopologicalSpace E] {α : E →* MulAut Y.Q} (c : Continuous fun z : E × Y.Q => α z.1 z.2)
include c
theorem eventually_conjCyc_of_finiteOrbit {a z} (m : MaxCyc z) (n : a ≠ 1) (h : a ∈ Cyc z) (f : HasFiniteCyclicOrbit α a) : ∀ᶠ e in 𝓝 1, ConjCyc z (α e z) := f.mono fun e ⟨q, w⟩ =>
  have ce := c.comp (Continuous.prodMk_right e)
  ⟨q, cyc_eq_of_maxCyc_of_mem₃ (maxCyc_conj_of_maxCyc q m) (maxCyc_map_mulAut ce m) ((α e).map_ne_one_iff.2 n) (cyc_le_cyc_of_mem (conj_mem_cyc_conj_of_mem₂ q h) w) (map_mem_cyc_map (α e).toMonoidHom ce h)⟩
theorem k_dn {a z} (h : a ∈ Cyc z) (f : HasFiniteCyclicOrbit α z) : HasFiniteCyclicOrbit α a := f.mono fun e ⟨q, w⟩ => ⟨q, mem_cyc_conj_iff₅.2 (by
  simpa using map_mem_cyc_self_of_mem_cyc (conj q⁻¹ * α e).toMonoidHom ((continuous_mulAut_conj₃ q⁻¹).comp (c.comp (Continuous.prodMk_right e))) (by simpa using mem_cyc_conj_iff₅.1 w) h)⟩
omit c in
theorem finiteOrbitGraph_of (s1 : S1) (cc : CentralClassStatement) (gf : GraphOfOrthogonalFamily) (el : OrthogonalToEdgesFixesVertex) (ov : PairingAtVertex) (va : ActionOnVertex) (cm : FiniteOrbits₃.CentralClassOffMarks) : FiniteOrbitGraph := by
  rintro p _ Y E _ _ _ α c i nc ⟨x₀, n₀, f₀⟩
  replace s1 := s1 p Y E α c i
  let S := {a | a ≠ 1 ∧ HasFiniteCyclicOrbit α a ∧ ∀ y, HasFiniteCyclicOrbit α y → Og a y}
  obtain ⟨k, G, k0, gd, rg, g1, g2, g3⟩ := gf p Y S (s1.elim (fun h => cc p Y E α c i h nc _ n₀ f₀) fun h => ⟨_, n₀, f₀, fun y => h _ y f₀⟩) (fun h => h.1 rfl) fun a u b v => u.2.2 b v.2.1
  have fe : ∀ j, HasFiniteCyclicOrbit α (G.c j) := fun j => let ⟨m, a, u, f, w⟩ := g2 j; (eventually_conjCyc_of_finiteOrbit c m (by simpa using u.1) w ((finiteOrbit_conj_iff c i f).2 u.2.1)).mono fun e ⟨q, o⟩ => ⟨q, o.le (self_mem_cyc₆ _)⟩
  replace el : ∀ x, HasFiniteCyclicOrbit α x → ∃ v f, f * x * f⁻¹ ∈ G.D v := fun x h => el p Y k G k0 gd rg x fun j => let ⟨_, a, u, f, w⟩ := g2 j; ⟨_, w, by simpa using u.1, orthogonal_conj_left f (u.2.2 x h)⟩
  refine ⟨k, G, k0, gd, rg, fun s n cs j => ?_, fun x => ⟨fun h => by_contra fun N => ?_, ?_⟩⟩
  · obtain ⟨m, a, u, f, w⟩ := g2 j
    obtain ⟨j', f', w'⟩ := g1 (s a) ⟨s.map_ne_one_iff.2 u.1, finiteOrbit_apply_of_mem_normalizer c n cs u.2.1, fun y o => by simpa using orthogonal_map_mulAut cs (u.2.2 _ (finiteOrbit_apply_of_mem_normalizer c (inv_mem n) (continuous_inv_mulAut_of_t2 cs) o))⟩
    exact ⟨j', s f * f'⁻¹, cyc_eq_of_maxCyc_of_mem₃ (maxCyc_conj_of_maxCyc _ (g2 j').1) (maxCyc_map_mulAut cs m) (d := s (f * a * f⁻¹)) (by simpa using u.1) (by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ (s f * f'⁻¹) w') (map_mem_cyc_map s.toMonoidHom cs w)⟩
  · have x1 : x ≠ 1 := fun o => N ⟨1, .inl ⟨⟨0, k0⟩, by simp [o]⟩⟩
    obtain h1 | h1 := s1
    · obtain ⟨v, f, w⟩ := el x h
      obtain ⟨M, ι, vt, H⟩ := va p Y k G k0 gd rg E α c i ((h1.and (g3 E α c i fe)).mono fun e o => o.2 _ o.1) v
      refine H fun E' _ _ _ κ c' i' bY cn fo => ?_
      obtain ⟨y, hy⟩ := vt.2.2.1.ge w
      obtain ⟨a, a1, a2, a3⟩ := cm p M E' κ c' i' bY (fun o => N ⟨f, .inr ⟨v, cn o, w⟩⟩) y (fun o => let ⟨j, g, t⟩ := (vt.2.2.2 y).1 o; N ⟨g * f, .inl ⟨j, by simpa [hy, mul_assoc] using t⟩⟩)
        ((fo y).2 (hy ▸ (finiteOrbit_conj_iff c i f).2 h))
      refine a1 ((vt.2.2.2 a).2 (by_contra fun t => t (g1 _ ⟨fun o => t ⟨⟨0, k0⟩, 1, by simp [o]⟩, (fo a).1 a2, fun z o => ?_⟩)))
      obtain ⟨v', g, t⟩ := el z o
      refine k_or g ?_
      obtain rfl | d := eq_or_ne v' v
      · obtain ⟨b, hb⟩ := vt.2.2.1.ge t
        exact hb ▸ (ov p Y k G k0 gd rg v').2 M ι vt a b (a3 b ((fo b).2 (hb ▸ (finiteOrbit_conj_iff c i g).2 o)))
      exact (ov p Y k G k0 gd rg v).1 v' d _ (vt.2.2.1.le ⟨a, rfl⟩) _ t
    obtain ⟨j, f, w⟩ := g1 x ⟨x1, h, fun y => h1 x y h⟩
    exact N ⟨f, .inl ⟨j, w⟩⟩
  rintro ⟨f, ⟨j, w⟩ | ⟨v, u, w⟩⟩
  exacts [(finiteOrbit_conj_iff c i f).1 (k_dn c w (fe j)), (finiteOrbit_conj_iff c i f).1 (u.mono fun e ⟨q, o⟩ => ⟨q, o _ w ▸ self_mem_cyc₆ _⟩)]
end ProPGrothendieck.SO.FiniteOrbits₃
