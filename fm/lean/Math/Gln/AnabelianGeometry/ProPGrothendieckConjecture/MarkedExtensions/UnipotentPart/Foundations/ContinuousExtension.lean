import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.SplitExtension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
theorem continuous_uncurry_kappa : Continuous fun z : E × L.O => L.κ z.1 z.2 := (L.j.continuous.isClosedEmbedding L.inj).isInducing.continuous_iff.2 
  (((continuous_fst.mul (L.j.continuous.comp continuous_snd)).mul continuous_fst.inv).congr fun _ => (L.act _ _).symm)
theorem ker_stable_under_action (n : W.G.Normal) (e x) (h : L.l x = 1) : L.l (L.κ e x) = 1 := by
  obtain ⟨U, k, h⟩ := (L.ker x).1 h
  refine (L.ker _).2 ⟨U.comap (MulAut.conj e⁻¹).toMonoidHom (continuous_mulAut_conj₂ _), k, fun u a b l => ?_⟩
  rw [← h (u.map (MulAut.conj e⁻¹)) (by simpa using a) (List.forall_mem_map.2 fun y m => ⟨(b y m).1, n.conj_mem _ (b y m).2 _⟩) (l.comp ⟨L.κ e, (continuous_uncurry_kappa L).comp (Continuous.prodMk_right e)⟩)]
  refine congrArg l (show _ = L.κ e _ from ?_)
  clear a b
  induction u with
  | nil => rfl
  | cons y u ih => simp [ih]
omit [Pf E] in
theorem mem_closed_subgroup_of_ker_of_basis_lifts (H : Subgroup L.O) (c : IsClosed (H : Set L.O)) (h : ∀ x, L.l x = 1 → x ∈ H) (h' : ∀ i, ∃ x ∈ H, L.l x = ofAdd (Pi.single i 1)) (x) : x ∈ H := by
  obtain ⟨y, a, b⟩ : L.l x ∈ H.map L.l.toMonoidHom := by
    rw [← ofAdd_toAdd (L.l x), ← Finset.univ_sum_single (L.l x).toAdd, ofAdd_sum]
    refine prod_mem fun i _ => PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => ofAdd (Pi.single i t : Fin L.d → ℤ_[p]) ∈ H.map L.l.toMonoidHom) _
      ((c.isCompact.image L.l.continuous).isClosed.preimage (continuous_single i)) fun n => ?_
    simpa [← ofAdd_nsmul, ← Pi.single_smul'] using (H.map L.l.toMonoidHom).pow_mem (h' i) n
  simpa using mul_mem a (h (y⁻¹ * x) (by rw [map_mul, map_inv, ← b]; exact inv_mul_cancel _))
omit [Pf E] in
theorem continuous_hom_ext_ker_basis_lifts {R : Type} [Monoid R] [TopologicalSpace R] [T2Space R] {a b : L.O →* R} (c : Continuous a) (c' : Continuous b) (h : ∀ x, L.l x = 1 → a x = b x)
    (h' : ∀ i, ∃ x, a x = b x ∧ L.l x = ofAdd (Pi.single i 1)) : a = b := MonoidHom.ext (mem_closed_subgroup_of_ker_of_basis_lifts L (a.eqLocus b) (isClosed_eq c c') h h')
theorem universalCharacterExists_holds : UniversalCharacterExists := by
  refine fun p _ E _ _ _ W _ ax L => ⟨continuous_uncurry_kappa L, fun o h => ?_⟩
  classical
  let R := MvPowerSeries (Fin L.d) o
  have := ev_co h (σ := Fin L.d)
  have em := (Units.continuous_val (M := R)).isClosedEmbedding Units.val_injective
  have : Pf Rˣ := { toTotallyDisconnectedSpace := have : TotallyDisconnectedSpace R := Pi.totallyDisconnectedSpace; em.isEmbedding.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _) }
  let U := (constantCoeff.toMonoidHom.comp (Units.coeHom R)).ker
  have := profinite_of_isClosed_subgroup U (isClosed_singleton.preimage ((WithPiTopology.continuous_constantCoeff o).comp Units.continuous_val))
  choose c hc using fun i => ((surfaceGroupBasicProperties_holds.2.2.1 p).2.2 U (Pp_of_pow_prime_pow_mem_nhds fun x O m => (((em.isInducing.comp Topology.IsInducing.subtypeVal).tendsto_nhds_iff.2
    (tendsto_pow_prime_pow_one_mvPowerSeries h x.1.1 (by rw [show constantCoeff x.1.1 = 1 from x.2]; simp))).eventually m).exists) ⟨(isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + X i : R)).unit, by simp [U]⟩).exists
  let t : Multiplicative (Fin L.d → ℤ_[p]) →* U := MonoidHom.mk' (fun v => ∏ i, c i (ofAdd (v.toAdd i))) fun a b => by simp [Finset.prod_mul_distrib]
  let θ := ((Units.coeHom R).comp U.subtype).comp (t.comp L.l.toMonoidHom)
  have tc : Continuous θ := (Units.continuous_val.comp continuous_subtype_val).comp
    (show Continuous fun x => ∏ i, c i (ofAdd ((L.l x).toAdd i)) from continuous_finsetProd _ fun i _ => (c i).continuous.comp ((continuous_apply i).comp L.l.continuous))
  have t0 : ∀ x, constantCoeff (θ x - 1) = 0 := fun x => by rw [map_sub, show constantCoeff (θ x) = 1 from (t _).2]; simp
  have t1 : ∀ x, L.l x = 1 → θ x = 1 := fun x e => (congrArg (fun v => (t v).1.1) e).trans (by simp)
  have t2 : ∀ x i, L.l x = ofAdd (Pi.single i 1) → θ x = 1 + X i := fun x i e => (congrArg (fun v => (t v).1.1) e).trans
    (by rw [show t _ = c i (ofAdd 1) from (Fintype.prod_eq_single i fun k n => by simp [n]).trans (by simp), hc]; rfl)
  clear_value θ
  choose x hx using fun i => L.onto (ofAdd (Pi.single i 1))
  choose γ g1 g2 g3 using fun e => ev_ex le_rfl (fun i => θ (L.κ e (x i)) - 1) h fun i => by simp [t0]
  replace g2 : ∀ e x, γ e (C x) = C x := g2
  have kc : ∀ e, Continuous (L.κ e) := fun e => (continuous_uncurry_kappa L).comp (Continuous.prodMk_right e)
  have eq : ∀ e y, γ e (θ y) = θ (L.κ e y) := fun e => DFunLike.congr_fun (continuous_hom_ext_ker_basis_lifts L (a := (γ e).toMonoidHom.comp θ) (b := θ.comp (L.κ e).toMonoidHom) ((g1 e).comp tc) (tc.comp (kc e))
    (fun y u => by simp [t1 y u, t1 _ (ker_stable_under_action L ax.1 e y u)]) fun i => ⟨x i, by simp [t2 _ i (hx i), g3], hx i⟩)
  have gm : ∀ e e' f, γ (e * e') f = γ e (γ e' f) := fun e e' => DFunLike.congr_fun (ev_ext (b := (γ e).comp (γ e')) (g1 _) ((g1 e).comp (g1 e')) (by simp [g2]) (by simp [g3, eq]))
  have g0 : ∀ f, γ 1 f = f := DFunLike.congr_fun (ev_ext (b := .id _) (g1 _) continuous_id (g2 1) (by simp [g3, t2 _ _ (hx _)]))
  refine ⟨⟨θ, MonoidHom.mk' (fun e => AlgEquiv.ofRingEquiv (f := .ofBijective (γ e) (Function.bijective_iff_has_inverse.2 ⟨γ e⁻¹, fun f => by rw [← gm, inv_mul_cancel, g0],
    fun f => by rw [← gm, mul_inv_cancel, g0]⟩)) (g2 e)) fun e e' => AlgEquiv.ext (gm e e'), h, ⟨tc, continuous_pi fun d => ?_⟩, fun y => ⟨t1 y, t2 y⟩, eq⟩⟩
  have cc := WithPiTopology.continuous_coeff o (σ := Fin L.d)
  have mo : ∀ e m a, coeff d (γ e (monomial m a)) = a * coeff d (∏ i, (θ (L.κ e (x i)) - 1) ^ m i) := fun e m a => by
    rw [← MvPolynomial.coe_monomial, MvPolynomial.monomial_eq, Finsupp.prod_pow, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul, map_prod]; simp [g2, g3]
  refine (continuous_finsetSum (Finsupp.finite_of_degree_le d.degree).toFinset fun m _ => ((cc m).comp continuous_snd).mul ((cc d).comp (continuous_finsetProd .univ fun i _ =>
    ((tc.comp ((continuous_uncurry_kappa L).comp (continuous_fst.prodMk (continuous_const (y := x i))))).sub (continuous_const (y := 1))).pow (m i)))).congr fun z => ?_
  refine (hasSum_sum_of_ne_finset_zero fun m n => ?_).unique (by
    convert ((WithPiTopology.hasSum_of_monomials_self z.2).map _ (g1 z.1)).map (coeff d) (cc d) using 1
    exacts [funext fun m => (mo _ _ _).symm, rfl])
  refine mul_eq_zero_of_right _ (coeff_of_lt_order (lt_of_lt_of_le ?_ ((Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero (m i) (t0 _)).trans (le_order_prod _ _))))
  rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum]; simpa using n
end ProPGrothendieck.MarkedExtensions₂.B
