import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LinearForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical Pointwise
theorem in_z {p : ℕ} [Fact p.Prime] {Q M : Type} [Group Q] [TopologicalSpace Q] [AddCommGroup M] [Module ℂ_[p] M] {K : Subgroup (MulAut Q)} {L : (Q → ℂ_[p]) → Q → ℂ_[p]} (Λ : (MulAut Q →₀ ℂ_[p]) →ₗ[ℂ_[p]] M) [FiniteDimensional ℂ_[p] (LinearMap.range Λ)]
    (w : ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ b : MulAut Q →₀ ℂ_[p], (∀ k ∈ b.support, k ∈ K) ∧ ∀ φ ∈ S, L φ = lw b φ) :
    ∃ z, ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ b : MulAut Q →₀ ℂ_[p], (∀ k ∈ b.support, k ∈ K) ∧ (∀ φ ∈ S, L φ = lw b φ) ∧ Λ b = z := by
  let D : Finset (Q → ℂ_[p]) → Submodule ℂ_[p] M := fun S => (Finsupp.supported _ ℂ_[p] K ⊓ ⨅ φ ∈ S, LinearMap.ker (Finsupp.linearCombination ℂ_[p] fun k => lg k φ)).map Λ
  have e (b φ) : lw b φ = Finsupp.linearCombination ℂ_[p] (fun k : MulAut Q => lg k φ) b := rfl
  obtain ⟨S, s, m⟩ := exists_minimalFor_of_wellFoundedLT (fun S : Finset (Q → ℂ_[p]) => ∀ φ ∈ S, IsPolynomialAlongLayer φ) (fun S => Module.finrank ℂ_[p] (D S)) ⟨∅, nofun⟩
  obtain ⟨b, b1, b2⟩ := w S s
  refine ⟨Λ b, fun T t => ?_⟩
  have u : ∀ φ ∈ T ∪ S, IsPolynomialAlongLayer φ := fun φ o => (Finset.mem_union.1 o).elim (t φ) (s φ)
  obtain ⟨c, c1, c2⟩ := w _ u
  have : FiniteDimensional ℂ_[p] (D S) := Submodule.finiteDimensional_of_le LinearMap.map_le_range
  have le : D (T ∪ S) ≤ D S := Submodule.map_mono (inf_le_inf_left _ (biInf_mono fun _ => Finset.mem_union_right _))
  obtain ⟨f, ⟨f1, f2⟩, f3⟩ := (Submodule.eq_of_le_of_finrank_le le (m u (Submodule.finrank_mono le))).ge ⟨c - b, ⟨(Finsupp.supported ℂ_[p] ℂ_[p] (K : Set (MulAut Q))).sub_mem c1 b1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]; exact fun φ o => by rw [map_sub, ← e, ← e, ← b2 φ o, ← c2 φ (Finset.mem_union_right _ o), sub_self]⟩, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at f2
  exact ⟨c - f, (Finsupp.supported ℂ_[p] ℂ_[p] (K : Set (MulAut Q))).sub_mem c1 f1, fun φ o => by rw [e, map_sub, f2 φ (Finset.mem_union_left _ o), sub_zero, c2 φ (Finset.mem_union_left _ o), e], by rw [map_sub, f3, map_sub, sub_sub_cancel]⟩
theorem in_co {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} (H : AdK p G) {U : Subgroup Q} (kg : U.map MulAut.conj ≤ G) {F : U →* PolynomialPowerSeries ℂ_[p]⟦X⟧} (n1 : ⇑F - 1 ≠ 0)
    {Λ : U → ℂ_[p] × Polynomial ℂ_[p]} (td : ∀ u, Tendsto (fun N : ℕ => ((p : ℂ_[p]) ^ N)⁻¹ • (F (u ^ p ^ N) - 1)) atTop (𝓝 (mp Polynomial.coeToPowerSeries.ringHom (lf (Λ u))))) {v : MulAut Q → U} (hv : ∀ k ∈ U.map MulAut.conj, MulAut.conj (v k).1 = k)
    {L s} (lo : Lo U L) (hs : ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ b : MulAut Q →₀ ℂ_[p], (∀ k ∈ b.support, k ∈ U.map MulAut.conj) ∧ (∀ φ ∈ S, L φ = lw b φ) ∧ Finsupp.linearCombination ℂ_[p] (fun k => Λ (v k)) b = s)
    {c c' n} (cz : c ∈ PlaneCocycles F) (o : c ∈ WordKilledCocycles (⁅U, U⁆.map MulAut.conj) F (n + 1)) (ax : IsCoefficientwiseImage L c c') (ea : ∀ k ∈ G, ∃ c', ActsOnCoefficients (lg k) c c') :
    c' - mp Polynomial.coeToPowerSeries.ringHom (if n = 1 then lf s else 0) • c ∈ WordKilledCocycles (⁅U, U⁆.map MulAut.conj) F n := by
  have w := fun S a => (hs S a).imp fun _ o => And.intro o.1 o.2.1
  have zq := mem_Zq_of_lw_approximation H kg (fun k w y => ⟨v k * y * (v k)⁻¹, (DFunLike.congr_fun (hv k w) y.1 :), by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]⟩) ea lo cz ax w
  choose! r hr using ea
  have T (k) (w : k ∈ U.map MulAut.conj) (y) := tendsto_inv_pow_smul_sub_of_ac_lg H (kg w) (fun i n j => (ax i n j).1) (hr k (kg w)) y (fun N => v k ^ p ^ N * y * (v k ^ p ^ N)⁻¹) fun N =>
    (DFunLike.congr_fun ((map_pow MulAut.conj (v k).1 (p ^ N)).trans (congrArg (· ^ p ^ N) (hv k w))) y.1 :)
  rcases n with _ | _ | n
  · have : c' = 0 := mem_of_ax_of_lw_approximation (T := {0}) isClosed_singleton ax (fun k w => hr k (kg w)) fun S a => (w S a).imp fun b f => ⟨f.1, f.2, Finset.sum_eq_zero fun k m => smul_eq_zero_of_right _ (funext fun y =>
      tendsto_nhds_unique (T k (f.1 k m) y) (tendsto_const_nhds.congr fun N => by
        have s : v k ^ p ^ N * y * (v k ^ p ^ N)⁻¹ * y⁻¹ ∈ commutator U := Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top y)
        rw [← inv_mul_cancel_right (_ * y * _) y, (mem_planeCocycles_iff.1 cz).2, (in_f F n1 cz).1.1 o _ s, in_1 F s]; simp))⟩
    simp [this]
  · refine (in_f F n1 (sub_mem zq (Submodule.smul_mem _ _ cz))).1.2 fun y m => sub_eq_zero.2 ?_
    have cl : IsClosed {f : U → PolynomialPowerSeries ℂ_[p]⟦X⟧ | f y = mp Polynomial.coeToPowerSeries.ringHom (lf s) * c y} := isClosed_eq (continuous_apply y) continuous_const
    refine mem_of_ax_of_lw_approximation cl ax (fun k w => hr k (kg w)) fun S a => (hs S a).imp fun b f => ⟨f.1, f.2.1, ?_⟩
    simp only [Set.mem_ofPred_eq, ← f.2.2, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k w => ?_
    rw [tendsto_nhds_unique (T k (f.1 k w) y) (((td (v k)).mul_const (c y)).congr fun N => by rw [cocycle_conj_sub F (mem_planeCocycles_iff.1 cz).2, in_1 F m]; simp), ← smul_mul_assoc]
    exact congrArg (· * _) (polynomialPowerSeries_coeff_ext fun i n j => by simp only [polynomialPowerSeries_coeff_smul, cf_linearForm]; split_ifs <;> simp)
  · exact (in_f F n1 (sub_mem zq (Submodule.smul_mem _ _ cz))).2 n
theorem exists_weight_mod_commutator_of_isOneWeightModulo (hl : LogarithmsOnPolynomialFunctions) (ev : CocyclesFromFoxValues) : P.ForallWeightPlanes fun p _ _ _ _ G θ d α β U x a => MulAut.conj.range ≤ G → ∀ m, IsOneWeightModulo (U.map MulAut.conj) θ d α β m → ∃ z, ∀ t ∈ FiniteOrderCharacters₂ p U, Lw (⁅U, U⁆.map MulAut.conj) θ d α β (PlaneCharacter x a t) m z := by
  rintro p _ Q _ _ _ _ _ _ g a b G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn le m w
  have H := ad_k hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 pp sf i1 i2 U op
  have ub := ub_of_uv pp u
  replace ev := fun t ht => ev p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn h z χ u t ht _ rfl
  have M (t) (ht : t ∈ FiniteOrderCharacters₂ p U) : ∃ F : U →* _, PlaneCharacter x A t = F ∧ Continuous F := (ev t ht).1.elim fun e o => ⟨e.toMonoidHom.comp χ, (funext o.1).symm, (continuous_iff_continuous_cf.2 o.2.1).comp u.2.2.1⟩
  choose! v hv using fun k (o : k ∈ U.map MulAut.conj) => show ∃ v : U, MulAut.conj v.1 = k from o.elim fun y q => ⟨⟨y, q.1⟩, q.2⟩
  obtain ⟨N, dN⟩ := pn.2.2.2.2.1
  have : FiniteDimensional ℂ_[p] (LinearMap.range (Finsupp.linearCombination ℂ_[p] fun k => (x (v k), A (v k)))) := Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (LinearMap.id.prodMap (Polynomial.degreeLT ℂ_[p] (N + 1)).subtype)) (by
    rw [Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨(_, ⟨_, Polynomial.mem_degreeLT.2 ((Polynomial.degree_le_of_natDegree_le (dN (v k))).trans_lt (Nat.cast_lt.2 N.lt_succ_self))⟩), rfl⟩)
  obtain ⟨s, hs⟩ := in_z (Finsupp.linearCombination ℂ_[p] fun k => (x (v k), A (v k))) w
  refine ⟨fun n => if n = 1 then lf s else 0, fun t ht n _ q => ⟨fun i l j o => by rw [q]; beta_reduce; split_ifs; exacts [by rw [cf_linearForm, if_neg (by omega), if_neg (by omega)], by simp], fun c o c' ac => ?_⟩⟩
  obtain ⟨-, -, e4, e5⟩ := ev t ht
  obtain ⟨F, e, cF⟩ := M t ht
  have td := tendsto_planeCharacter_pow_linearForm (t := t) pn.1 fun n => (pn.2.2.2.2.2 n _ rfl).1
  have n1 : ⇑F - 1 ≠ 0 := fun o => pn.2.1 (funext fun y => (em (y ∈ U)).elim (fun w => by
    have := cf_planeCharacter x A t ⟨y, w⟩ 1 0 0
    rw [e, sub_eq_zero.1 o] at this
    simpa [cf, coeff_one, ((Group.isUnit _).map t).ne_zero] using this.symm) (pn.1.2.1 y))
  obtain ⟨j, oj⟩ := ub.2.2.1 t.ker (IsLocallyConstant.isOpen_fiber ht 1) inferInstance
  replace td := fun u => td u ((eventually_ge_atTop j).mono fun n l => by rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, map_pow, ← oj, show t _ = 1 from t.ker.pow_index_mem _, one_pow])
  have cz : c ∈ PlaneCocycles (PlaneCharacter x A t) := (Submodule.span_le.2 fun c o => o.1 : WordKilledCocycles _ _ _ ≤ PlaneCocycles _) o
  have lo := (lo_lw_and_lo_ad (α := α) (β := β) H op su m).2
  have ax := lo.ax (e4 c cz).2 ac
  have ea : ∀ k ∈ κ.range, ∃ c', ActsOnCoefficients (lg k) c c' := fun k w => by
    choose R _ _ R3 using e5 k w
    exact ⟨_, fun i n j y => (R3 y c cz i n j).symm⟩
  rw [q]
  rw [e] at td cz o ⊢
  exact in_co H ((Subgroup.map_le_range ..).trans le) n1 td hv lo hs cz o ax ea
theorem in_of (hl : LogarithmsOnPolynomialFunctions) (ev : CocyclesFromFoxValues) : InnerMapsOnPlane := by
  rintro p _ Q _ _ _ _ _ _ g a b G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn le _ rfl
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 pp sf i1 i2 U op
  have ub := ub_of_uv pp u
  have := ub.1
  have lw := exists_weight_mod_commutator_of_isOneWeightModulo hl ev p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn le
  replace ev := fun t ht => ev p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn h z χ u t ht _ rfl
  have M (t) (ht : t ∈ FiniteOrderCharacters₂ p U) : ∃ F : U →* _, PlaneCharacter x A t = F ∧ Continuous F := (ev t ht).1.elim fun e o => ⟨e.toMonoidHom.comp χ, (funext o.1).symm, (continuous_iff_continuous_cf.2 o.2.1).comp u.2.2.1⟩
  refine ⟨(Subgroup.map_mono U.commutator_le_self).trans (in_nn le), ⟨MulAction.stabilizer _ U ⊓ κ.range, inf_le_right, ?_, fun k o => ?_⟩, fun ψ _ k o k' e c m => ⟨2, ?_⟩, in_s pn.1 pn.2.1, fun t ht t1 => ?_, lw⟩
  · have : IsOpen ((MulAction.stabilizer _ U).comap κ : Set E) := by
      have c : IsClopen (U : Set Q) := ⟨U.isClosed_of_isOpen op, op⟩
      rw [← isClosed_compl_iff]
      convert isClosedMap_fst_of_compactSpace _ (((c.preimage ct).diff (c.preimage continuous_snd)).union ((c.preimage continuous_snd).diff (c.preimage ct))).1 using 1
      ext e
      rw [Set.mem_compl_iff, SetLike.mem_coe, Subgroup.mem_comap, ← inv_mem_iff, MulAction.mem_stabilizer_iff, SetLike.ext_iff, not_forall]
      simp only [Subgroup.mem_inv_pointwise_smul_iff]
      exact ⟨fun ⟨y, w⟩ => ⟨(e, y), (em (y ∈ U)).elim (fun q => .inr ⟨q, fun s => w (iff_of_true s q)⟩) fun q => .inl ⟨by_contra fun s => w (iff_of_false s q), q⟩, rfl⟩, by
        rintro ⟨y, w, rfl⟩; exact ⟨y.2, fun q => w.elim (fun s => s.2 (q.1 s.1)) fun s => s.2 (q.2 s.1)⟩⟩
    have := Subgroup.quotient_finite_of_isOpen _ this
    rw [Subgroup.inf_relIndex_right, ← Subgroup.index_comap]
    exact Subgroup.index_ne_zero_of_finite
  · have : U.map k.toMonoidHom = U := o.1
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_map]
    conv_rhs => rw [← this, ← Subgroup.map_commutator, Subgroup.map_map]
    congr 1; ext; simp
  · obtain ⟨v, -, q, f⟩ := in_w ψ ⟨k, o, e⟩
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id, q c (mem_Zc_iff_continuous_cocycle.1 m).2, f]
  · obtain ⟨F, e, c⟩ := M t ht
    obtain ⟨y, w⟩ := DFunLike.ne_iff.1 t1
    rw [e]
    refine in_go F c (y := y) (isUnit_iff_constantCoeff.2 ?_)
    rw [← e, show constantCoeff (PlaneCharacter x A t y - 1) = Polynomial.C (t y • rescale (x y) (exp _) - 1) by simp [PlaneCharacter, Polynomial.smul_C], Polynomial.isUnit_C, isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, map_sub, map_smul, coeff_rescale]
    simpa [sub_eq_zero] using w
end ProPGrothendieck.SO.P
