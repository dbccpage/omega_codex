import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.InducedUnramified
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.BaseChangeEulerRoots
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
namespace ArtinSoluble.L.Multivectors.Germ
open Fam Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {a : 𝔾 p}
  (hL : ∀ g ∈ L.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup)

theorem centralScalar_conj (χ : Ch L) : Scal.al B (Ch.conj χ a hL) = Scal.al B χ := by
  let f (w : B.PrimesAboveP L) := B.pr L (w.emb * a⁻¹)
  have bij : f.Bijective := Finite.surjective_iff_bijective.1 fun v => ⟨_, (PlacesOfLimitFields.placeProj_placeProj hL v.emb).trans (by simp)⟩
  choose s h using fun w : B.PrimesAboveP L => exists_link L a w
  choose j hj using fun w => PlacesOfLimitFields.exists_emb hL (h w)
  have rk := (Finset.sum_eq_sum_iff_of_le fun w _ => (j w).toLinearMap.finrank_le_finrank_of_injective (j w).injective).1
    (bij.sum_comp fun v => Module.finrank ℚ_[p] v.K)
  refine Fintype.prod_bijective f bij _ _ fun w => (PlacesOfLimitFields.comp_eq hL (h w) (hj w) χ _ (fun _ => rfl) _).trans (congrArg _ (Units.ext ?_))
  have key {K K' : Type} [Field K] [Field K'] [Algebra K K'] (s : Function.Surjective (algebraMap K K')) : Algebra.norm K (p : K') = p := by
    rw [← map_natCast (algebraMap K K'), Algebra.norm_algebraMap, ← (LinearEquiv.ofBijective (Algebra.linearMap K K') ⟨RingHom.injective _, s⟩).finrank_eq]; simp
  exact @key _ _ _ _ (j w).toAlgebra ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rk w (by simp)) (f := (j w).toLinearMap)).1 (j w).injective)

theorem top_inv (s : Multiset ℂ) : (Z.ofRoots (s.map (·⁻¹))).leadingCoeff = (Z.ofRoots s).leadingCoeff⁻¹ := by
  simp only [Z.ofRoots, Polynomial.leadingCoeff_multiset_prod, Multiset.map_map, ← Multiset.prod_map_inv, Function.comp]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  obtain rfl | n := eq_or_ne z 0
  · simp
  rw [(Par.lin n).2, (Par.lin (inv_ne_zero n)).2, inv_neg]

theorem frequently_near {I : Type} [Finite I] (π : Z.Form) {ω : I → GQ → ℂ_[p]} (c : ∀ i, ContinuousOn (ω i) π.G) {s} (m : s ∈ π.G) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ᶠ v in Z.almostAll, ∃ φ, Z.IsFrob π.G v φ ∧ ∀ i, dist (ω i φ) (ω i s) < ε := fun h => by
  let _ := Fintype.ofFinite I
  let U := Metric.ball (ω · s) ε
  have := Z.PadicHeckeCharacter.eq_of_frob (K := π.K) (((IsUltrametricDist.isClopen_ball (ω · s) ε).continuous_indicator (continuous_const (y := (1 : ℂ_[p])))).comp_continuousOn
    (continuousOn_pi.2 c)) (continuousOn_const (c := 0)) (h.mono fun v n φ f => Set.indicator_of_notMem (s := U) (fun k => n ⟨φ, f, (dist_pi_lt_iff ε0).1 k⟩) _) s m
  simp [ε0] at this

theorem exists_cen {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {X : Z.Family B.toZ L Λ} (h : HasLims B W X) (ω : h.forms.pts → ℕ → GQ → ℂ_[p])
    (cc : ∀ x : h.forms.pts, ∀ᶠ m in NatHyperfilter, IsCC B (X.π x m) (ω x m)) (s) (hs : ofSeq p s ∈ L.toSubgroup) :
    ∃ a, ∀ x, Ultra.HasLim (fun m => ω x m (s m)) (x.1 a) := by
  obtain ⟨pt, surj⟩ := (X.countable.mono (s₁ := h.forms.pts) fun _ => And.left).exists_surjective (by_contra fun n => one_ne_zero (h 1 fun x h => (n ⟨x, h⟩).elim))
  have fld (i) := X.field _ (pt i).2.1
  obtain ⟨v, hv⟩ := Eventually.choice <| ((fld 0 s).1 hs).mono fun m k =>
    ((frequently_near (I := {i : Fin m // ContinuousOn (ω (pt i) m) (X.π (pt 0) m).G}) _ (·.2) k (Nat.one_div_pos_of_nat (n := m))).and_eventually
      ((X.level.finite.eventually_all.2 fun c _ => (eventually_ne_atTop (Quotient.out c m)).comap QPlace.char).and
        (eventually_all.2 fun i : {i : Fin m // IsCC B (X.π (pt i) m) (ω (pt i) m)} => i.2.2))).exists
  have off : Place.ofSeq p v ∉ X.S₀ := fun m =>
    (hv.and (Filter.Germ.coe_eq.1 ((Place.char_ofSeq (p := p) v).symm.trans (Quotient.out_eq _).symm))).exists.elim fun _ h => h.1.2.1 _ ⟨_, m, rfl⟩ h.2
  refine ⟨-(X.H (.ofSeq p v)).coeff X.N, surj.forall.2 fun i => ?_⟩
  rw [map_neg]
  refine (X.euler _ (pt i).2.1 v off _).neg.of_sub (squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
  filter_upwards [hv, cc (pt i), (fld 0).unique (fld i), X.rank _ (pt i).2.1, Nat.hyperfilter_le_atTop (eventually_gt_atTop i)] with m ⟨⟨φ, f, d⟩, _, k⟩ c e r lt
  rw [← r, ← k ⟨⟨i, lt⟩, c⟩ φ (e ▸ f), ← dist_eq_norm']
  exact (d ⟨⟨i, lt⟩, e ▸ c.1.cont⟩).le

end ArtinSoluble.L.Multivectors.Germ
