import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOfCharacter.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Steps.InverseCharacter

noncomputable section
namespace ProPGrothendieck.SO.P
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {I : Type} [Fintype I] [DecidableEq I]
theorem exists_iterate_vecMul_sub_mem (σ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℤ_[p]) (c : Continuous σ) (J : Matrix I I (MvPowerSeries I ℤ_[p])) (hX : ∀ i, σ (X i) = ∑ j, J i j * X j)
    (hJ : ∀ i j, (p : ℤ_[p]) ∣ constantCoeff ((J - 1) i j)) : ∃ c, ∀ (I' : Type) [Fintype I'] [DecidableEq I'] (J' : Matrix I' I' (MvPowerSeries I ℤ_[p])), (∀ i j, (p : ℤ_[p]) ∣ constantCoeff ((J' - 1) i j)) → ∀ n (K : Ideal (MvPowerSeries I ℤ_[p])), (∀ a ∈ K, σ a ∈ K) → (∀ i, (1 + X i) ^ p ^ n - 1 ∈ K) →
      ∀ j α, ∃ β : I' → _, ∀ i, (fun α => (σ ∘ α) ᵥ* J')^[p ^ (n + c + j)] α i - α i - p ^ j * β i ∈ K := by
  let s : Finset (MvPowerSeries I ℤ_[p]) := insert (p : MvPowerSeries I ℤ_[p]) (Finset.univ.image X)
  let m := Ideal.span (s : Set (MvPowerSeries I ℤ_[p]))
  have mX : ∀ i, X i ∈ m := fun i => Ideal.subset_span (by simp [s])
  have mp : (p : MvPowerSeries I ℤ_[p]) ∈ m := Ideal.subset_span (by simp [s])
  have m0 : ∀ a, constantCoeff a = 0 → a ∈ m := fun a h => (SurfaceGroupOuterActions.B.ker_constantCoeff_eq_span_range_X.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 mX))) h
  have mJ : ∀ {a}, (p : ℤ_[p]) ∣ constantCoeff a → a ∈ m := fun {a} ⟨d, e⟩ =>
    (sub_add_cancel a ((p : MvPowerSeries I ℤ_[p]) * C d)).subst (motive := (· ∈ m)) (add_mem (m0 _ (by rw [map_sub, e]; simp)) (m.mul_mem_right (C d) mp))
  have cc : (constantCoeff (σ := I) (R := ℤ_[p])).comp σ = constantCoeff := continuous_eval_mvPowerSeries_ext ((WithPiTopology.continuous_constantCoeff _).comp c) (WithPiTopology.continuous_constantCoeff _) fun i => by simp [hX]
  have up := sub_mem_span_pow_succ_of_mem_span_pow σ s (fun a => m0 _ (by rw [map_sub]; exact sub_eq_zero.2 (RingHom.congr_fun cc a))) (fun a h => by
    obtain rfl | ⟨i, rfl⟩ : a = p ∨ ∃ i, X i = a := by simpa [s] using h
    · simp
    · rw [show σ (X i) - X i = ∑ j, (J - 1) i j * X j by simp [hX, sub_mul, one_apply], pow_two]
      exact sum_mem fun j _ => Ideal.mul_mem_mul (mJ (hJ i j)) (mX j))
  refine ⟨s.card, fun I' _ _ J' hJ' n K k x j α => ?_⟩
  let Φ : Module.End ℤ (I' → MvPowerSeries I ℤ_[p]) := (AddMonoidHom.mk' (fun α => (σ ∘ α) ᵥ* J') fun a b => by rw [← add_vecMul]; congr 1; exact funext fun i => map_add σ _ _).toIntLinearMap
  have dn : ∀ d α i, ((Φ - 1) ^ d) α i ∈ m ^ d := fun d α => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro i
      rw [pow_succ' (Φ - 1), Module.End.mul_apply]
      generalize ((Φ - 1) ^ d) α = β at ih
      rw [show (Φ - 1) β i = σ (β i) - β i + ∑ l, (σ (β l) - β l + β l) * (J' - 1) l i by simp [Φ, vecMul, dotProduct, mul_sub, one_apply]]
      exact add_mem (up d _ (ih i)) (sum_mem fun l _ => pow_succ m d ▸ Ideal.mul_mem_mul (add_mem (Ideal.pow_le_pow_right (Nat.le_succ d) (up d _ (ih l))) (ih l)) (mJ (hJ' l i)))
  have ni : m ^ p ^ (n + s.card) ≤ Ideal.span {(p : MvPowerSeries I ℤ_[p])} ⊔ K := (Ideal.pow_le_pow_right (by
    have := Nat.lt_pow_self (n := s.card) hp.out.one_lt
    have := Nat.one_le_pow n _ hp.out.pos
    rw [pow_add]; nlinarith)).trans (span_pow_card_mul_le_of_pow_mem _ (p ^ n) s fun a h => by
    obtain rfl | ⟨i, rfl⟩ : a = p ∨ ∃ i, X i = a := by simpa [s] using h
    · exact Ideal.mem_sup_left (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (pow_pos hp.out.pos n))
    · obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (1 : MvPowerSeries I ℤ_[p]) (X i) n
      exact Ideal.mem_span_singleton_sup.2 ⟨-(X i * r), _, x i, by rw [e]; ring⟩)
  have kΦ : ∀ d, ∀ a ∈ AddSubgroup.pi Set.univ fun _ : I' => K.toAddSubgroup, (Φ ^ d) a ∈ AddSubgroup.pi Set.univ fun _ : I' => K.toAddSubgroup := fun d a h => by
    induction d with
    | zero => exact h
    | succ d ih => rw [pow_succ']; exact fun i _ => K.sum_mem fun l _ => K.mul_mem_right _ (k _ (ih l trivial))
  obtain ⟨β, h⟩ := pow_prime_pow_sub_congr_mod_subgroup hp.out (Φ ^ p ^ (n + s.card)) _ (kΦ _) (fun a => by
    obtain ⟨r, e⟩ := (Commute.one_left (Φ - 1)).exists_add_pow_prime_pow_eq hp.out (n + s.card)
    choose u v h1 h2 using fun i => Ideal.mem_span_singleton_sup.1 (ni (dn _ a i))
    refine ⟨u + ((Φ - 1) * r) a, fun i _ => ?_⟩
    rw [add_sub_cancel, one_pow, mul_one, mul_assoc, ← nsmul_eq_mul] at e
    show (_ : MvPowerSeries I ℤ_[p]) ∈ K
    convert h1 i using 1
    rw [e]
    simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ← h2]
    simp only [nsmul_eq_mul]
    ring) j α
  refine ⟨p • β, fun i => ?_⟩
  convert h i trivial using 1
  rw [← pow_mul, ← pow_add, Module.End.pow_apply]
  simp [pow_succ, mul_assoc, Φ]
theorem exists_restrict_ker_trace_eq {K Z : Type} [Field K] [AddCommGroup Z] [Module K Z] (ι : Z →ₗ[K] I → K) (inj : Function.Injective ι) (μ : (I → K) →ₗ[K] K) (h : ∀ w, μ w = 0 ↔ w ∈ LinearMap.range ι) (M : Matrix I I K) {s : K}
    (hs : ∀ w, μ (M *ᵥ w) = s * μ w) : ∃ A : Module.End K Z, (∀ c, ι (A c) = M *ᵥ ι c) ∧ LinearMap.trace _ _ A = M.trace - if μ = 0 then 0 else s := by
  have := Module.Finite.of_injective ι inj
  let π : (I → K) →ₗ[K] Z := (LinearEquiv.ofInjective ι inj).symm.toLinearMap ∘ₗ (toLin' M - s • 1).codRestrict _ fun w => (h _).1 (by simp [hs])
  have e : ι ∘ₗ π = toLin' M - s • 1 := LinearMap.ext fun w => LinearEquiv.ofInjective_symm_apply _ (h := inj) _
  refine ⟨π ∘ₗ ι + s • 1, fun c => by simpa [eq_sub_iff_add_eq] using LinearMap.congr_fun e (ι c), ?_⟩
  rw [map_add, LinearMap.trace_comp_comm', e, map_sub, trace_toLin'_eq, map_smul, map_smul, LinearMap.trace_one, LinearMap.trace_one, ← LinearMap.finrank_range_of_inj inj, ← show LinearMap.ker μ = _ from Submodule.ext h]
  split_ifs with o
  · rw [o, LinearMap.ker_zero, finrank_top]; simp
  · rw [← Module.Dual.finrank_ker_add_one_of_ne_zero o]; simp only [smul_eq_mul]; push_cast; ring
end
variable {h : ℕ}
theorem coeff_single_X_mul₂ (s t) (f : SurfacePowerSeriesRing p h) : coeff (.single s 1) (X t * f) = if t = s then constantCoeff f else 0 := by
  split_ifs with e
  · simpa [e, X_def] using coeff_add_monomial_mul (.single s 1) 0 f 1
  · exact X_dvd_iff.1 (dvd_mul_right _ _) _ (by simp [e])
theorem exists_scalar_mu_mulVec (h0 : 0 < h) (J : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (SurfacePowerSeriesRing p h)) (c : ∀ i j, (p : ℤ_[p]) ∣ constantCoeff ((J - 1) i j)) (H : ∀ w, mu X w = 0 → mu (J *ᵥ X) (J *ᵥ w) = 0) :
    ∃ m, (p : ℤ_[p]) ∣ constantCoeff (m - 1) ∧ ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) w, mu (ev ∘ (J *ᵥ X)) (J.map ev *ᵥ w) = ev m * mu (ev ∘ X) w := by
  let i : Fin h := ⟨0, h0⟩
  let φ := kaPhi (X : _ → SurfacePowerSeriesRing p h)
  let a := kaPhi (J *ᵥ X) ∘ₗ toLin' J
  have ha : ∀ w, a w = mu (J *ᵥ X) (J *ᵥ w) := fun w => by simp [a, koszulMap_eq_mu]
  have b : φ (Pi.single (.inr i) 1) = X (.inl i) := by simp [φ, koszulMap_eq_mu, mu, Pi.single_apply]
  have b' : φ (Pi.single (.inl i) 1) = -X (.inr i) := by simp [φ, koszulMap_eq_mu, mu, Pi.single_apply]
  have k : ∀ w, X (.inl i) * a w = φ w * a (Pi.single (.inr i) 1) := fun w => by
    have : a ((X (.inl i) : SurfacePowerSeriesRing p h) • w - φ w • Pi.single (.inr i) 1) = 0 := (ha _).trans (H _ (by rw [← koszulMap_eq_mu, map_sub, map_smul, map_smul, b, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]))
    rwa [map_sub, map_smul, map_smul, sub_eq_zero] at this
  obtain ⟨m, hm⟩ : X (.inl i) ∣ a (Pi.single (.inr i) 1) := X_dvd_iff.2 fun d hd => by
    have := X_dvd_iff.1 ⟨_, (k (Pi.single (.inl i) 1)).symm⟩ (.single (.inr i) 1 + d) (by simpa using hd)
    rwa [b', neg_mul, map_neg, neg_eq_zero, X_def, coeff_add_monomial_mul, one_mul] at this
  have q : ∀ a : ℤ_[p], (p : ℤ_[p]) ∣ a ↔ PadicInt.toZMod a = 0 := fun a => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  refine ⟨m, ?_, fun ev w => ?_⟩
  · have c' : ∀ i j, PadicInt.toZMod (constantCoeff (J i j)) = if i = j then 1 else 0 := fun i j => by
      simpa [q, sub_eq_zero, one_apply, apply_ite constantCoeff, apply_ite PadicInt.toZMod] using c i j
    have cy : ∀ s t (f : SurfacePowerSeriesRing p h), coeff (.single s 1) ((J *ᵥ X) t * f) = constantCoeff f * constantCoeff (J t s) := fun s t f => by
      simp [mulVec, dotProduct, Finset.sum_mul, mul_comm (J _ _), mul_assoc, coeff_single_X_mul₂, -Fintype.sum_sum_type]
    have := congrArg (fun f => PadicInt.toZMod (coeff (.single (.inl i) 1) f)) hm
    simpa [q, sub_eq_zero, ha, mu, coeff_single_X_mul₂, cy, c'] using this.symm
  have : kaPhi (ev ∘ (J *ᵥ X)) ∘ₗ toLin' (J.map ev) = ev m • kaPhi (ev ∘ X) := (Pi.basisFun _ _).ext fun l => by
    have e : (Pi.single l 1 : _ → ℂ_[p]) = ev ∘ (Pi.single l 1 : _ → SurfacePowerSeriesRing p h) := funext fun j => by simp [Pi.single_apply, apply_ite ev]
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.smul_apply, koszulMap_eq_mu, koszulMap_eq_mu, toLin'_apply, e, ← show ev ∘ (J *ᵥ Pi.single l 1) = _ from funext (ev.map_mulVec J _), symplecticForm_comp_ringHom, symplecticForm_comp_ringHom, smul_eq_mul, ← map_mul]
    exact congrArg ev (mul_left_cancel₀ (a := X (.inl i)) (fun e => by simpa [e] using coeff_single_X_mul₂ (p := p) (.inl i) (.inl i) 1) (by rw [← ha, k, hm, koszulMap_eq_mu]; ring))
  simpa [koszulMap_eq_mu] using LinearMap.congr_fun this w
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
def logarithmMatrixRelation (x : Fin h ⊕ Fin h → U) (ψ : U →* ℂ_[p]) (t : ℂ_[p]) (T : (Q → ℂ_[p]) → Q → ℂ_[p]) (N : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]) (s e : ℂ_[p]) : Prop :=
  isMatrixOfScaledOperator x ψ t T N ∧ (∀ w, mu (fun i => ψ (x i) - 1) (N *ᵥ w) = s * mu (fun i => ψ (x i) - 1) w) ∧ (ψ = 1 → s = t * e)
theorem exists_logarithmMatrixRelation_log (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (cr : ∀ W : Set Q, IsOpen W → 1 ∈ W → ∃ N : Subgroup Q, IsOpenCharacteristicSubgroup N ∧ (N : Set Q) ⊆ W) {k : MulAut Q} (ck : ∀ n : ℕ, Continuous ⇑(k ^ n))
    (cv : ∀ φ : Q → ℂ_[p], IsPolynomialAlongLayer φ → Continuous (lg k φ) ∧ ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ ((k ^ p ^ n) y) - φ y)) atTop (𝓝 (lg k φ y))) :
    ∃ d e, ∀ n, ∃ (L : Matrix _ _ (SurfacePowerSeriesRing p h)) (l : SurfacePowerSeriesRing p h), ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ ψ, ψ = ev.toMonoidHom.comp χ → ψ ∈ FiniteOrderCharacters₂ p U → ψ ^ p ^ n = 1 → logarithmMatrixRelation x ψ (p ^ (n + d)) (lg k) (L.map ev) (ev l) e := by
  have ub := ub_of_uv hQ u
  obtain ⟨f0, f3, -⟩ := t_conj_range_of_uv foxVectorStatement_holds p2 hQ u
  choose F f2 f1 using fun y => f0 ⟨y, trivial⟩
  replace f1 : ∀ y, ∑ i, F y i * X i = χ y - 1 := f1
  have f4 := fun y => f2 y _ (.id _) continuous_id
  replace f2 : ∀ y (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]), Continuous ev → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c y = ∑ i, ev (F y i) * c (x i) := fun y ev c d m =>
    f2 y _ ev c (d ∘ Subtype.val) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_subtype_val, fun a b => (continuous_and_cocycle_of_mem_Zc₂ m).2 _ _⟩)
  have cf : ∀ y l, coeff (Finsupp.single l 1) (χ y) = constantCoeff (F y l) := fun y l => by
    rw [← sub_add_cancel (χ y) 1, ← f1, map_add, map_sum, Finset.sum_eq_single l (fun i _ n => X_dvd_iff.1 (dvd_mul_left _ _) _ (Finsupp.single_eq_of_ne n)) (by simp), coeff_one, if_neg (by simp), add_zero]
    simpa [X_def] using coeff_add_mul_monomial 0 (Finsupp.single l 1) (F y l) 1
  obtain ⟨c0, h0⟩ := (eventually_all.2 fun i => eventually_pow_prime_pow_apply_mem_open cr cv (u.1.isOpenMap_subtype_val (⋂ l, {y : U | ‖coeff (Finsupp.single l 1) (χ y) - (1 : Matrix _ _ ℤ_[p]) i l‖ < 1}) (isOpen_iInter_of_finite fun l =>
    isOpen_lt (((WithPiTopology.continuous_coeff _ _).comp u.2.2.1).sub continuous_const).norm continuous_const)) ⟨x i, Set.mem_iInter.2 fun l => by
      simp [u.2.2.2, coeff_one, coeff_index_single_X, one_apply, eq_comm], rfl⟩).exists
  let g : U →* U := ((k ^ p ^ c0).toMonoidHom.comp U.subtype).codRestrict U (mem_closed_subgroup_of_generators_mem₄ ub (U.comap _) ((U.isClosed_of_isOpen u.1).preimage ((ck _).comp continuous_subtype_val)) fun i => (h0 i).elim fun y e => show (k ^ p ^ c0) (x i) ∈ U from e.2 ▸ y.2)
  have cg : Continuous g := ((ck _).comp continuous_subtype_val).subtype_mk _
  have gi : ∀ r y, (g^[r] y : Q) = ((k ^ p ^ c0) ^ r) y := fun r y => by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ← ih]; rfl
  let J : Matrix _ _ (SurfacePowerSeriesRing p h) := fun i => F (g (x i))
  obtain ⟨σ, cσ, hσ⟩ := exists_continuous_eval_mvPowerSeries (fun i => ∑ j, J i j * X j) (by simp [-Fintype.sum_sum_type])
  have sχ : ∀ y, σ (χ y) = χ (g y) := mem_closed_subgroup_of_generators_mem₄ ub ((σ.toMonoidHom.comp χ).eqLocus (χ.comp g)) (isClosed_eq (cσ.comp u.2.2.1) (u.2.2.1.comp cg)) fun i => show σ (χ _) = χ (g _) by
    rw [u.2.2.2, map_add, map_one, hσ, f1, add_sub_cancel]
  have hJ : ∀ i l, (p : ℤ_[p]) ∣ constantCoeff ((J - 1) i l) := fun i l => by
    obtain ⟨y, e, e'⟩ := h0 i
    obtain rfl : y = g (x i) := Subtype.ext e'
    have : ‖_‖ < 1 := Set.mem_iInter.1 e l
    rw [cf, PadicInt.norm_lt_one_iff_dvd] at this
    convert this using 1
    rw [Matrix.sub_apply, map_sub]
    simp [one_apply, apply_ite constantCoeff, J]
  have pr : ∀ i r (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]), Continuous ev → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∑ l, ev ((fun α => (σ ∘ α) ᵥ* J)^[r] (Pi.single i 1) l) * c (x l) = c (g^[r] (x i)) := fun i r => by
    induction r with
    | zero => intro ev _ c _; simp [Pi.single_apply, apply_ite ev, -Fintype.sum_sum_type]
    | succ r ih =>
      intro ev ce c m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine .trans ?_ (ih (ev.comp σ) (ce.comp cσ) (c ∘ g) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp cg, fun a b => by simp [(continuous_and_cocycle_of_mem_Zc₂ m).2, sχ]⟩))
      simp only [vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, Function.comp_apply, f2 (g _) ev ce c m, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
  obtain ⟨c1, h1⟩ := exists_iterate_vecMul_sub_mem σ cσ J hσ hJ
  have jx : J *ᵥ X = σ ∘ X := funext fun i => (hσ i).symm
  obtain ⟨m₀, m1, m2⟩ := exists_scalar_mu_mulVec (zero_lt_two.trans_le u.2.1.1) J hJ fun w o => by
    obtain ⟨c, m, rfl⟩ := (f3 _ (.id _) continuous_id w).1 o
    exact jx ▸ (f3 _ σ cσ _).2 ⟨fun y => c ⟨g y.1, trivial⟩, Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp ((cg.comp continuous_subtype_val).subtype_mk _), fun a b =>
      (congrArg (c ⟨·, trivial⟩) (map_mul g a.1 b.1)).trans (((continuous_and_cocycle_of_mem_Zc₂ m).2 ⟨g a.1, trivial⟩ ⟨g b.1, trivial⟩).trans (congrArg (_ + · * _) (sχ _).symm))⟩, funext fun i => f4 _ c m⟩
  let Λ : ℕ → SurfacePowerSeriesRing p h := fun r => (fun α : Unit → SurfacePowerSeriesRing p h => (σ ∘ α) ᵥ* (of fun _ _ => m₀))^[r] 1 ()
  have qr : ∀ r (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) w, mu (fun i => ev (χ (g^[r] (x i))) - 1) ((of fun i => (fun α => (σ ∘ α) ᵥ* J)^[r] (Pi.single i 1)).map ev *ᵥ w) = ev (Λ r) * mu (ev ∘ X) w := fun r => by
    induction r with
    | zero =>
      intro ev w
      rw [show (of fun i => (fun α => (σ ∘ α) ᵥ* J)^[0] (Pi.single i 1)) = 1 from Matrix.ext fun i j => by simp [Pi.single_apply, one_apply, eq_comm], Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
      simp [Λ, u.2.2.2, Function.comp_def]
    | succ r ih =>
      intro ev w
      have := ih (ev.comp σ) (J.map ev *ᵥ w)
      rw [RingHom.coe_comp, Function.comp_assoc, ← jx, m2, mulVec_mulVec, ← Matrix.map_map, ← Matrix.map_mul, ← mul_assoc] at this
      simp only [Function.comp_apply, sχ, ← map_mul] at this
      simp only [Λ, Function.iterate_succ_apply']
      exact this.trans (by simp [Λ, vecMul, dotProduct])
  let a : ℕ → ℂ_[p] := fun T => ((p : ℂ_[p]) ^ (T + c0))⁻¹ * (zC p (constantCoeff (Λ (p ^ T))) - 1)
  refine ⟨c1 + c0, limUnder (hyperfilter ℕ) a, fun n => ?_⟩
  let K : Ideal (SurfacePowerSeriesRing p h) := ⨅ ev ∈ {ev : SurfacePowerSeriesRing p h →+* ℂ_[p] | Continuous ev ∧ ∀ y, ev (χ y) ^ p ^ n = 1}, RingHom.ker ev
  have mK : ∀ {a}, a ∈ K ↔ ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], (Continuous ev ∧ ∀ y, ev (χ y) ^ p ^ n = 1) → ev a = 0 := by simp only [K, Ideal.mem_iInf]; rfl
  have k1 : ∀ a ∈ K, σ a ∈ K := fun a m => mK.2 fun ev e => mK.1 m (ev.comp σ) ⟨e.1.comp cσ, fun y => (congrArg (ev · ^ p ^ n) (sχ y)).trans (e.2 _)⟩
  have k2 : ∀ i, (1 + X i) ^ p ^ n - 1 ∈ K := fun i => mK.2 fun ev e => by rw [← u.2.2.2, map_sub, map_pow, e.2, map_one, sub_self]
  choose β hβ using fun j i => h1 _ J hJ n K k1 k2 j (Pi.single i 1)
  choose γ hγ using fun j => h1 Unit (of fun _ _ => m₀) (fun _ _ => m1) n K k1 k2 j 1
  have : CompactSpace (SurfacePowerSeriesRing p h) := Pi.compactSpace
  obtain ⟨⟨L, l₀⟩, -, t⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map fun T => (β (T - (n + c1)), γ (T - (n + c1)) ())) (by simp)
  obtain ⟨t, t'⟩ := (Prod.tendsto_iff _ _).1 t
  refine ⟨L, l₀, fun ev ce ψ e l o => ?_⟩
  subst e
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have q := fun j i l => mK.1 (hβ j i l) ev ⟨ce, DFunLike.congr_fun o⟩
  have q' := fun j => mK.1 (hγ j ()) ev ⟨ce, DFunLike.congr_fun o⟩
  simp only [map_sub, map_mul, map_pow, map_natCast, sub_eq_zero, Pi.one_apply, map_one] at q q'
  have ge := (eventually_ge_atTop (n + c1)).filter_mono Nat.hyperfilter_le_atTop
  have sh := (tendsto_add_atTop_nat c0).mono_left Nat.hyperfilter_le_atTop
  have gk : ∀ T y, (k ^ p ^ (T + c0)) y.1 = (g^[p ^ T] y).1 := fun T y => by rw [gi, ← pow_mul, ← pow_add, add_comm]
  have te := fun i l => (ce.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) l)
  have ex : (fun i => (ev.toMonoidHom.comp χ) (x i) - 1) = ev ∘ X := funext fun i => by simp [u.2.2.2]
  refine ⟨fun c m => ?_, fun w => ?_, fun z => ?_⟩
  · obtain ⟨c', m', e'⟩ := exists_cocycle_log_extensionByZero cr cv u.1 l m
    refine ⟨c', m', e', funext fun i => ?_⟩
    have t1 := (((cv _ (Pq_odE_of_mem_cocycles cr u.1 l m)).2 (x i)).comp sh).const_mul ((p : ℂ_[p]) ^ (n + (c1 + c0)))
    rw [e', extensionByZero_coe c'] at t1
    refine tendsto_nhds_unique_of_eventuallyEq t1 (tendsto_finsetSum Finset.univ fun l _ => (te i l).mul_const (c (x l))) (ge.mono fun T b => ?_)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le b
    simp only [Function.comp_apply, Nat.add_sub_cancel_left]
    rw [gk, extensionByZero_coe, extensionByZero_coe, ← pr i _ ev ce c m, show c (x i) = _ from (pr i 0 ev ce c m).symm, ← Finset.sum_sub_distrib]
    simp only [← sub_mul, Function.iterate_zero, id, q, mul_assoc, ← Finset.mul_sum]
    simp only [pow_add]
    field_simp
  · rw [ex, ← koszulMap_eq_mu]
    refine tendsto_nhds_unique_of_eventuallyEq (((kaPhi (ev ∘ X)).continuous_of_finiteDimensional.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_finsetSum Finset.univ fun l _ => (te i l).mul_const (w l)))
      (((ce.tendsto _).comp t').mul_const _) ((ge.and (eventually_all.2 fun i => sh.eventually (eventually_pow_prime_pow_apply_mem_open cr cv (u.1.isOpenMap_subtype_val _ (IsLocallyConstant.isOpen_fiber l (ev (χ (x i))))) ⟨x i, rfl, rfl⟩))).mono fun T b => ?_)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le b.1
    have := qr (p ^ (n + c1 + j)) ev w
    rw [show (fun i => ev (χ (g^[p ^ (n + c1 + j)] (x i))) - 1) = ev ∘ X from ex ▸ funext fun i => (b.2 i).elim fun y e => congrArg (· - 1) ((Subtype.ext (e.2.trans (gk _ _)) : y = _) ▸ e.1), eq_add_of_sub_eq (q' j),
      show Matrix.map (of fun i => (fun α => (σ ∘ α) ᵥ* J)^[p ^ (n + c1 + j)] (Pi.single i 1)) ev = (p : ℂ_[p]) ^ j • (of (β j)).map ev + 1 from Matrix.ext fun i l => (eq_add_of_sub_eq (q j i l)).trans (by simp [Pi.single_apply, one_apply, eq_comm, apply_ite ev]),
      add_mulVec, one_mulVec, smul_mulVec, ← koszulMap_eq_mu, ← koszulMap_eq_mu, map_add, map_smul, add_mul, one_mul, add_left_inj, smul_eq_mul, mul_assoc] at this
    simp only [Function.comp_apply, Nat.add_sub_cancel_left, ← koszulMap_eq_mu]
    exact mul_left_cancel₀ (pow_ne_zero _ p0) this
  have e : ev = (zC p).comp constantCoeff := continuous_eval_mvPowerSeries_ext ce ((AddMonoidHomClass.continuous_of_bound (zC p) 1 fun x => by simp [SenTheoryCharts.norm_zC₂]).comp (WithPiTopology.continuous_constantCoeff _)) fun i => by
    have := (congrFun ex i).symm
    rw [z] at this
    simpa using this
  rw [Tendsto.limUnder_eq ((((ce.tendsto _).comp t').const_mul ((p : ℂ_[p]) ^ (n + (c1 + c0)))⁻¹).congr' (ge.mono fun T b => ?_)), mul_inv_cancel_left₀ (pow_ne_zero _ p0)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le b
  simp only [a, Function.comp_apply, Nat.add_sub_cancel_left]
  rw [show zC p _ - 1 = _ from e ▸ q' j, ← e]
  simp only [pow_add]
  field_simp
end ProPGrothendieck.SO.P
