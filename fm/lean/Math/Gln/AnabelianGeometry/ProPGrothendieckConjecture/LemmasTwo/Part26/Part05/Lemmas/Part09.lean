import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.CurveTowers Multiplicative
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime]
theorem padicInt_hom_eq_one_of_map_ofAdd_one {M : Type} [Monoid M] [TopologicalSpace M] [T2Space M] (E : Multiplicative ℤ_[p] →* M) (c : Continuous E) (e : E (ofAdd 1) = 1) (z : Multiplicative ℤ_[p]) : E z = 1 :=
  congrFun (PadicInt.denseRange_natCast.equalizer (g := fun t => E (ofAdd t)) (h := fun _ => 1) (c.comp continuous_ofAdd) continuous_const
    (funext fun n => by rw [Function.comp_apply, Function.comp_apply, ← nsmul_one, ofAdd_nsmul, map_pow, e, one_pow])) z.toAdd
theorem character_ofAdd_eq_pow_appr (E : Multiplicative ℤ_[p] →* ℂ_[p]) (c : Continuous E) {θ : ℂ_[p]} {m : ℕ} (e : E (ofAdd 1) = θ) (t : θ ^ p ^ m = 1) (z : ℤ_[p]) : E (ofAdd z) = θ ^ z.appr m := by
  obtain ⟨w, r⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m z)
  have := padicInt_hom_eq_one_of_map_ofAdd_one ((powMonoidHom (p ^ m)).comp E) (c.pow _) (by simp [e, t]) (ofAdd w)
  have q : z = z.appr m • (1 : ℤ_[p]) + p ^ m • w := by
    rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast; linear_combination r
  refine (congrArg (fun t => E (ofAdd t)) q).trans ?_
  simp only [ofAdd_add, ofAdd_nsmul, map_mul, map_pow, e]
  rw [show E (ofAdd w) ^ p ^ m = 1 from this, mul_one]
theorem infinite_padicInt_inv_natCast : {c : ℤ_[p] | ∃ n : ℕ, c * n = 1}.Infinite := by
  have : ∀ j : ℕ, ∃ c : ℤ_[p], c * (1 + p * j : ℕ) = 1 := fun j => (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))).exists_left_inv
  choose c h using this
  refine Set.infinite_of_injective_forall_mem (f := c) (fun j j' e => ?_) fun j => ⟨_, h j⟩
  have := left_inv_eq_right_inv ((mul_comm _ _).trans (h j)) (e ▸ h j')
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.add_left_cancel (Nat.cast_injective this))
theorem mvPowerSeries_eq_zero_of_vanish_on_curves {I : Type} [Fintype I] (F : MvPowerSeries (Option I) ℤ_[p]) (k : ℕ) (h : ∀ (n : I → ℕ) (s : MvPowerSeries (Option I) ℤ_[p] →+* MvPowerSeries Unit ℤ_[p]), Continuous s → s (X none) = X () →
    (∀ i, s (X (some i)) = (1 + X ()) ^ (p ^ k * n i) - 1) → s F = 0) : F = 0 := by
  refine dn_low F (fun o => o.elim {c | ∃ n : ℕ, c * n = 1} fun _ => Set.range fun j : ℕ => ((p ^ k * j : ℕ) : ℤ_[p])) ?_ fun u m => ?_
  · rintro (_ | i)
    exacts [infinite_padicInt_inv_natCast, Set.infinite_range_of_injective fun j j' e => Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos k) (Nat.cast_injective e)]
  obtain ⟨N, hN⟩ := m none trivial
  choose n hn using fun i => m (some i) trivial
  let d : Option I → ℕ := fun o => o.elim 1 fun i => p ^ k * (n i * N)
  obtain ⟨s, cs, hs⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun o => (1 + X ()) ^ d o - 1) fun i => by simp
  obtain ⟨σ, cσ, hσ⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun _ : Unit => X () * C (u none)) fun i => by simp
  refine ⟨σ.comp s, fun o => C (u none) * ∑ j ∈ Finset.range (d o), (1 + X () * C (u none)) ^ j, cσ.comp cs, ?_, fun o => ⟨?_, ?_⟩⟩
  · rw [RingHom.comp_apply, h (fun i => n i * N) s cs (by simp [hs, d]) fun i => hs _, map_zero]
  · rw [RingHom.comp_apply, hs, map_sub, map_pow, map_add, map_one, hσ, ← mul_geom_sum, add_sub_cancel_left, mul_assoc]
  · have : u none * d o = u o := by
      rcases o with _ | i
      · simp [d]
      · rw [← hn i]; simp only [d, Option.elim]; push_cast; linear_combination (p : ℤ_[p]) ^ k * n i * hN
    simpa using this
end
theorem dense_generators_and_exists_additive_character : ForallSurfaceLayer fun p _ _ _ _ _ O _ x _ => (∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D) ∧
    ∀ w : _ → ℤ_[p], ∃ l : O →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i, l (x i) = ofAdd (w i) := by
  rintro p _ Q _ _ _ _ _ _ g a b G _ hQ _ _ _ O h x χ _ ⟨o, sf, -, -⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have hO : AbsoluteGrothendieck.SecondMomentDistributions.ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  refine ⟨fun D c m => SurfaceGroupOuterActions.M.mk_dense hO sf D c (by rintro (i | i) <;> exact m _), fun w => ?_⟩
  obtain ⟨l, cl, l1, l2⟩ := FinitelyGeneratedFields.et_ex sf (fun i => w (.inl i)) fun i => w (.inr i)
  refine ⟨l, cl, ?_⟩
  rintro (i | i)
  exacts [l1 i, l2 i]
theorem character_from_quotient_mem_zariskiClosure {p : ℕ} [Fact p.Prime] {V W I J : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [Fintype I] (χ : V →* MvPowerSeries J ℤ_[p])
    (f4 : ∀ ψ : V →* MvPowerSeries (Option I) ℤ_[p], Continuous ψ → (∀ y, constantCoeff (ψ y) = 1) → ∃ ev : MvPowerSeries J ℤ_[p] →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ)
    (x : I → W) (χ' : W →* MvPowerSeries I ℤ_[p]) (c' : Continuous χ') (hx : ∀ i, χ' (x i) = 1 + X i) (dn : ∀ D : Subgroup W, IsClosed (D : Set W) → (∀ i, x i ∈ D) → ∀ y, y ∈ D)
    (ex : ∀ w : I → ℤ_[p], ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i, l (x i) = ofAdd (w i)) (f : V →* W) (cf : Continuous f) (R : (V →* ℂ_[p]) → Prop) (B : CharacterConditionAlongHom p f R)
    (v : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) (cv : Continuous v) : ∃ ev : MvPowerSeries J ℤ_[p] →+* ℂ_[p], Continuous ev ∧ ev.toMonoidHom.comp χ = (v.toMonoidHom.comp χ').comp f ∧
      ∀ F, (∀ ev' : MvPowerSeries J ℤ_[p] →+* ℂ_[p], Continuous ev' → R (ev'.toMonoidHom.comp χ) → ev' F = 0) → ev F = 0 := by
  obtain ⟨e, k, ce, B⟩ := B
  obtain ⟨E, cE, hE⟩ := exists_padic_power_one_add_X (p := p) (none : Option I)
  obtain ⟨j, cj, hj⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : I => X (some i)) fun i => by simp
  obtain ⟨r, cr, hr⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun o : Option I => o.elim 0 X) (by rintro (_ | i) <;> simp)
  have cc := WithPiTopology.continuous_constantCoeff (σ := Option I) (R := ℤ_[p])
  obtain ⟨s₀, c₀, h₀⟩ := f4 (E.comp e * (j.toMonoidHom.comp χ').comp f) ((cE.comp ce).mul (cj.comp (c'.comp cf))) fun y => by
    have a := padicInt_hom_eq_one_of_map_ofAdd_one ((constantCoeff (σ := Option I) (R := ℤ_[p])).toMonoidHom.comp E) (cc.comp cE) (by simp [hE]) (e y)
    have b := dn ((((constantCoeff (σ := Option I) (R := ℤ_[p])).comp j).toMonoidHom.comp χ').eqLocus 1) (isClosed_eq ((cc.comp cj).comp c') continuous_const)
      (fun i => show constantCoeff (j (χ' (x i))) = 1 by simp [hx, hj]) (f y)
    exact (map_mul _ _ _).trans ((congrArg₂ (· * ·) a b).trans (mul_one 1))
  have h₁ : ∀ y, s₀ (χ y) = E (e y) * j (χ' (f y)) := DFunLike.congr_fun h₀
  refine ⟨v.comp (r.comp s₀), cv.comp (cr.comp c₀), MonoidHom.ext fun y => ?_, fun F hF => ?_⟩
  · have a : r (E (e y)) = 1 := padicInt_hom_eq_one_of_map_ofAdd_one (r.toMonoidHom.comp E) (cr.comp cE) (by simp [hE, hr]) (e y)
    have b : r (j (χ' (f y))) = χ' (f y) := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := r.comp j) (e' := .id _) (cr.comp cj) continuous_id fun i => by simp [hj, hr]) _
    show v (r (s₀ (χ y))) = v (χ' (f y))
    rw [h₁, map_mul, a, b, one_mul]
  suffices s₀ F = 0 by simp [this]
  refine mvPowerSeries_eq_zero_of_vanish_on_curves _ k fun n s cs s1 s2 => ?_
  obtain ⟨l, cl, hl⟩ := ex fun i => n i
  refine dn_one _ ((B l cl).mono ?_)
  rintro m ⟨θ, ψ, t, q, a⟩
  refine ⟨θ, t, fun ev c z => hF (ev.comp (s.comp s₀)) (c.comp (cs.comp c₀)) ?_⟩
  let T := (ev.comp s).toMonoidHom.comp E
  have cT : Continuous T := (c.comp cs).comp cE
  have T1 : T (ofAdd 1) = θ := by simp [T, hE, s1, z]
  convert a using 1
  refine MonoidHom.ext fun y => ?_
  have b : ev (s (j (χ' (f y)))) = T (l (f y)) ^ p ^ k := dn (((ev.comp (s.comp j)).toMonoidHom.comp χ').eqLocus ((powMonoidHom (p ^ k)).comp (T.comp l)))
    (isClosed_eq ((c.comp (cs.comp cj)).comp c') ((cT.comp cl).pow _)) (fun i => show ev (s (j (χ' (x i)))) = T (l (x i)) ^ p ^ k by
      rw [hl, ← nsmul_one, ofAdd_nsmul, map_pow, T1, ← pow_mul']
      simp [hx, hj, s2, z]) (f y)
  show ev (s (s₀ (χ y))) = _
  rw [q, ← character_ofAdd_eq_pow_appr T cT T1 t.pow_eq_one, h₁, map_mul, map_mul, b, ofAdd_add, map_mul, ← Nat.cast_pow, ← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  rfl
theorem cocycle_eq_of_closure_of_characters : ForallSurfaceLayer fun p _ _ _ _ _ O h _ χ => ∀ (R : (O →* ℂ_[p]) → Prop) (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]), Continuous ev → (∀ F, (∀ ev' : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev' → R (ev'.toMonoidHom.comp χ) → ev' F = 0) → ev F = 0) →
    ∀ z z' : O, (∀ l : O →* Multiplicative ℂ_[p], l z = l z') → (∀ ψ : O →* ℂ_[p], Continuous ψ → R ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, c z = c z') → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c z = c z' := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ cr u R ev k dn z z' hl hR c m
  classical
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨α, hα, -⟩ := f1 z
  obtain ⟨α', hα', -⟩ := f1 z'
  let ν : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h := Sum.elim (fun i => -X (.inr i)) fun i => X (.inl i)
  have hν : ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) w, SurfaceGroupOuterActions.mu (ev ∘ X) w = ∑ j, ev (ν j) * w j := fun ev w => (mu_eq_sum_elim_mul _ _).trans (Finset.sum_congr rfl fun j _ => by cases j <;> simp [ν])
  have df : ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c z - c z' = ∑ i, ev (α i - α' i) * c (x i) := fun ev k c m => by
    rw [hα _ ev k c m, hα' _ ev k c m]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  have ko : ∀ i j, ev ((α i - α' i) * ν j - (α j - α' j) * ν i) = 0 := fun i j => dn _ fun ev k r => by
    have s : ∀ f : _ → ℂ_[p], ∑ s, f s * (Pi.single i (ev (ν j)) - Pi.single j (ev (ν i)) : _ → ℂ_[p]) s = f i * ev (ν j) - f j * ev (ν i) := fun f => by
      simp [mul_sub, Pi.single_apply, -Fintype.sum_sum_type]
    obtain ⟨d, md, ed⟩ := (f2 _ ev k _).1 ((hν ev _).trans ((s _).trans (by ring)))
    have := df ev k d md
    rw [hR _ (k.comp u.2.2.1) r d md, sub_self] at this
    rw [map_sub, map_mul, map_mul, ← s fun i => ev (α i - α' i), ← ed]
    exact this.symm
  by_cases n : ∀ j, ev (ν j) = 0
  · obtain ⟨l, -, el⟩ := exists_continuous_hom_of_trivial_cocycle (fun y => by
      obtain ⟨β, -, hβ⟩ := f1 y
      have X0 : ∀ j, ev (X j) = 0 := by
        rintro (j | j)
        exacts [n (.inr j), by simpa [ν] using n (.inl j)]
      have := congrArg ev hβ
      simp only [map_sum, map_mul, X0, mul_zero, Finset.sum_const_zero, map_sub, map_one] at this
      exact (sub_eq_zero.1 this.symm)) m
    rw [← el, hl, el]
  · obtain ⟨j, hj⟩ := not_forall.1 n
    have z0 := (hν ev _).symm.trans ((f2 _ ev k _).2 ⟨c, m, rfl⟩)
    refine sub_eq_zero.1 ((mul_eq_zero_iff_left hj).1 ?_)
    rw [df ev k c m, ← mul_zero (ev (α j - α' j)), ← z0, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ko i j
    rw [map_sub, map_mul, map_mul] at this
    simp only [Function.comp]
    linear_combination c (x i) * this
theorem conj_range_mem_of_as {T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Prop} (h : IR.ForallSurfaceGroupAutomorphisms T) {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : T p Y.Q MulAut.conj.range := by
  refine h p Y.Q Y.g Y.a Y.b _ Y.odd (fun N o _ => Y.pro ⟨N, o⟩) Y.sf le_rfl ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
theorem smoothVectorsAlongTorus_of_previous (sv : SmoothVectorsLemma) : SmoothVectorsAlongTorus := by
  intro p _ Y A D _ _ _ _ _ _ _ ρ ρ' i cρ cρ' ci e _ Z f cf bl
  obtain ⟨h, x, χ, uv⟩ := conj_range_mem_of_as universalStatement_holds Y ⊤ isOpen_univ
  obtain ⟨h', x', χ', uv'⟩ := conj_range_mem_of_as universalStatement_holds Z ⊤ isOpen_univ
  have cr : ∀ Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup (⊤ : Subgroup Y.Q) := fun _ => ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  have fa := conj_range_mem_of_as cocycle_ext_generators_and_eigenvalue_near_one Y ⊤ h x χ (cr Y) uv
  have fb := conj_range_mem_of_as cocycle_eq_of_closure_of_characters Y ⊤ h x χ (cr Y) uv
  obtain ⟨dn, ex⟩ := conj_range_mem_of_as dense_generators_and_exists_additive_character Z ⊤ h' x' χ' (cr Z) uv'
  let ε' : Z.Q →* (⊤ : Subgroup Z.Q) := (MonoidHom.id _).codRestrict ⊤ fun _ => trivial
  have cε' : Continuous ε' := continuous_id.subtype_mk _
  have c1 : ∀ a, Continuous (ρ a) := fun a => cρ.comp (Continuous.prodMk_right a)
  have c2 : ∀ a, Continuous (ρ' a) := fun a => cρ'.comp (Continuous.prodMk_right a)
  let ε : Y.Q →* (⊤ : Subgroup Y.Q) := (MonoidHom.id _).codRestrict ⊤ fun _ => trivial
  have cε : Continuous ε := continuous_id.subtype_mk _
  let N : Subgroup D :=
    { carrier := {d | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (ρ (i d) y) = l y}
      one_mem' := fun _ _ _ => by simp
      mul_mem' := fun u v l c y => by rw [map_mul, map_mul, MulAut.mul_apply, u l c, v l c]
      inv_mem' := fun u l c y => by rw [← u l c]; simp }
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_of_closure_subset fun d hd l c y => closure_minimal (s := N) (t := {d | l (ρ (i d) y) = l y}) (fun _ n => n l c y)
    (isClosed_eq (c.comp (cρ.comp (ci.prodMk continuous_const))) continuous_const) hd))
  let φ : N →* MulAut Y.Q := (ρ.comp i).comp N.subtype
  have gd : ∀ ψ : Y.Q →* ℂ_[p], Continuous ψ → (∀ n y, ψ (φ n y) = ψ y) → cocycleEigenvaluesNearOne φ (Fintype.card (Fin h ⊕ Fin h)) ψ := fun ψ cψ s => by
    have f := fun c (m : c ∈ ContinuousTwistedCocycles ψ) => fa (ψ.comp (Subgroup.subtype ⊤)) (cψ.comp continuous_subtype_val) _ (comp_mem_Zc_of_mulHomClass (Subgroup.subtype ⊤) continuous_subtype_val (fun _ => rfl) m)
    have j : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun j => (x j : Y.Q)) ∘ₗ (ContinuousTwistedCocycles ψ).subtype) :=
      (injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (funext fun y => congrFun ((f c c.2).1 z) (ε y))
    exact ⟨.of_injective _ j, (LinearMap.finrank_le_finrank_of_injective j).trans_eq (Module.finrank_fintype_fun_eq_card _), s, fun n c m c0 t k =>
      (f c m).2 (fun j => ε (φ n (x j))) t (fun l cl j => n.2 (l.comp ε) (cl.comp cε) _) (fun j => congrFun k _) fun z => c0 (funext fun y => congrFun z (ε y))⟩
  obtain ⟨m, m0, hm⟩ := sv p (Fintype.card (Fin h ⊕ Fin h) * Fintype.card (Fin h ⊕ Fin h))
  refine ⟨m, m0, fun P hP u hu a κ k hκ ck hk ψ cψ c mc y my => ?_⟩
  obtain ⟨v, hv, rfl⟩ : u ∈ Subgroup.map φ ⁅Subgroup.closure (Set.range fun u : N => u ^ m), Subgroup.closure (Set.range fun u : N => u ^ m)⁆ := by
    have : P ≤ (Subgroup.closure (Set.range fun u : N => u ^ m)).map φ := by
      rw [hP, MonoidHom.map_closure]
      refine Subgroup.closure_mono ?_
      rintro _ ⟨_, ⟨⟨d, rfl⟩, k⟩, rfl⟩
      exact ⟨_, ⟨⟨d, k⟩, rfl⟩, map_pow φ _ _⟩
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono this this hu
  let t : (⊤ : Subgroup Y.Q) →* Y.Q := (ρ a).toMonoidHom.comp (Subgroup.subtype ⊤)
  have ct : Continuous t := (c1 a).comp continuous_subtype_val
  let s : Y.Q →* (⊤ : Subgroup Y.Q) := ε.comp (ρ a⁻¹).toMonoidHom
  let s' : Y.Q →* (⊤ : Subgroup Y.Q) := ε.comp (ρ' a⁻¹).toMonoidHom
  have cs : Continuous s := cε.comp (c1 _)
  have cs' : Continuous s' := cε.comp (c2 _)
  have ts : ∀ y, t (s y) = y := fun y => show ρ a (ρ a⁻¹ y) = y by simp
  have st : ∀ y, s (t y) = y := fun y => Subtype.ext (show ρ a⁻¹ (ρ a y) = y by simp)
  rw [← ts (κ _), ← ts (φ v (κ y))]
  obtain ⟨v', cv, hv'⟩ := conj_range_mem_of_as exists_continuous_ringHom_comp_eq_character Z ⊤ h' x' χ' (cr Z) uv' ((ψ.comp k).comp (Subgroup.subtype ⊤)) ((cψ.comp ck).comp continuous_subtype_val)
  obtain ⟨ev, cev, e1, e2⟩ := character_from_quotient_mem_zariskiClosure χ (fun ψ c k => ((conj_range_mem_of_as foxVectorStatement_holds Y ⊤ h x χ (cr Y) uv).2.2.2 _ ψ c k).exists) x' χ' uv'.2.2.1 uv'.2.2.2 dn ex (ε'.comp (f.comp (Subgroup.subtype ⊤)))
    (cε'.comp (cf.comp continuous_subtype_val)) (fun θ => ActionPairRelation ⊤ θ ρ ρ' ∧ ∀ y z, (∀ l : _ →* Multiplicative ℤ_[p], Continuous l → l y = l z) → θ y = θ z) (by
      obtain ⟨l₀, k, c0, b⟩ := bl
      exact ⟨l₀, k, c0, fun l cl => (b (l.comp ε') (cl.comp cε')).mono fun _ ⟨θ, ψ, b1, b2, b3⟩ => ⟨θ, ψ, b1, b2, b3, fun y z q => by
        rw [b2, b2, q l₀ c0, show l.comp ε' (f.comp (Subgroup.subtype ⊤) y) = l.comp ε' (f.comp (Subgroup.subtype ⊤) z) from
          q ((l.comp ε').comp (f.comp (Subgroup.subtype ⊤))) ((cl.comp cε').comp (cf.comp continuous_subtype_val))]⟩⟩) v' cv
  refine fb (fun θ => ActionPairRelation ⊤ θ ρ ρ' ∧ ∀ y z, (∀ l : _ →* Multiplicative ℤ_[p], Continuous l → l y = l z) → θ y = θ z) ev cev e2 _ _ (fun l => ?_) (fun θ cθ ⟨ak, hl⟩ d md => ?_) _ (comp_mem_Zc_of_mulHomClass t ct (fun y => by rw [e1, hv']; exact congrArg ψ (hk y)) mc)
  · exact (Abelianization.commutator_subset_ker (l.comp s) (mulAut_mem_commutator _ (mulAut_mem_commutator _ my))).trans (Abelianization.commutator_subset_ker (l.comp s) (mulAut_mem_commutator _ (mulAut_mem_commutator _ my))).symm
  have cκ : Continuous κ := by
    rw [hκ, ← map_inv]
    exact (c1 a).comp (c2 _)
  obtain ⟨W, _, _, _, τ, w, w1, w2, w3⟩ := exists_action_eigenvalue_near_one_fixed_iff_key φ (fun _ => c1 _) (gd (θ.comp s) (cθ.comp cs) fun n y => hl _ _ fun l cl => n.2 (l.comp s) (cl.comp cs) y)
    (gd (θ.comp s') (cθ.comp cs') fun n y => hl _ _ fun l cl => n.2 (l.comp s') (cl.comp cs') y) κ cκ fun y => congrArg θ (Subtype.ext (show ρ a⁻¹ (κ y) = ρ' a⁻¹ y by simp [hκ]))
  let U : Subgroup N :=
    { carrier := {u | τ u w = w}
      one_mem' := by simp
      mul_mem' := fun {u v} (a : τ u w = w) (b : τ v w = w) => show τ (u * v) w = w by rw [map_mul, Module.End.mul_apply, b, a]
      inv_mem' := fun {u} (a : τ u w = w) => show τ u⁻¹ w = w by rw [← congrArg (τ u⁻¹) a, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have o : (U : Set N) ∈ 𝓝 1 := by
    have k : Tendsto (fun n : N => a⁻¹ * i n * a) (𝓝 1) (𝓝 1) := (show Continuous fun n : N => a⁻¹ * i n * a by fun_prop).tendsto' _ _ (by simp)
    filter_upwards [k.eventually ak] with n q
    refine (w3 n).2 fun c mc y my => ?_
    have en : ρ' (i n) = φ n := (DFunLike.congr_fun e n.1).symm
    rw [← ts (κ _), ← ts (φ n (κ y))]
    refine (q _ (comp_mem_Zc_of_mulHomClass t ct (fun y => congrArg θ (st y)) mc) (s' y) _ _ ?_ ?_ ?_).symm
    · show ρ a⁻¹ (ρ (i n) (κ y)) = ρ _ (ρ' a⁻¹ y)
      simp [hκ]
    · show ρ a⁻¹ (κ (φ n y)) = ρ' _ (ρ' a⁻¹ y)
      simp [hκ, en]
    · exact congrArg Units.val (Abelianization.commutator_subset_ker (θ.comp s).toHomUnits (mulAut_mem_commutator _ (mulAut_mem_commutator _ my)))
  have := U.quotient_finite_of_isOpen (U.isOpen_of_mem_nhds o)
  exact (w3 v).1 (hm N W τ U w w1 U.finiteIndex_of_finite_quotient.1 (fun _ => id) w2 _ rfl v hv) _ (comp_mem_Zc_of_mulHomClass s cs (fun _ => rfl) md) y my
end ProPGrothendieck.MotivicMarkedExtensions.T1
