import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Charts.Chart
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GeneralCharacters

noncomputable section
namespace ArtinSoluble.C.Crit
open scoped Mix.SpreadingBranches
open Mix Wt0 Iwasawa System Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {γ : Coords K σ}

open Classical in
def graph (ξ : P.Chars p σ) : Subalgebra (𝕌 p) (MvPowerSeries σ (𝕌 p) × 𝕌 p) where
  carrier := {a | Sums a.1 ξ a.2}
  algebraMap_mem' c := show Sums (.C c) ξ c from ⟨⟨‖c‖, fun m => by rw [MvPowerSeries.coeff_C]; split_ifs <;> simp⟩,
    (hasSum_ite_eq 0 c).congr_fun fun m => by rw [MvPowerSeries.coeff_C]; split_ifs with h <;> simp [h]⟩
  add_mem' := fun ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, fun n => norm_add_le_of_le (a n) (b n)⟩, by simpa [add_mul] using h.add k⟩
  mul_mem' := fun {x y} ⟨⟨M, a⟩, h⟩ ⟨⟨N, b⟩, k⟩ => by
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Sums, P.Bdd, MvPowerSeries.coeff_mul]
    have : NonarchimedeanRing (𝕌 p) := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
    have s := h.mul_of_nonarchimedean k
    refine ⟨⟨M * N, fun n => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨(0, n), by simp⟩ fun _ _ => norm_mul_le_of_le (a _) (b _)⟩,
      (s.tsum_fiberwise fun i => i.1 + i.2).congr_fun fun n => ?_⟩
    rw [show (fun i : (σ →₀ ℕ) × (σ →₀ ℕ) => i.1 + i.2) ⁻¹' {n} = ↑(Finset.HasAntidiagonal.antidiagonal n) by ext; simp, Finset.sum_mul, ← Finset.tsum_subtype']
    exact tsum_congr fun i => by
      rw [mul_mul_mul_comm, ← Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _, Finset.HasAntidiagonal.mem_antidiagonal.1 i.2]

theorem exists_factor (u : Z.UnrOut T γ) : ∃ q : Cl K.toSubgroup T →ₜ* Multiplicative (σ → ℤ_[p]), ∀ g, q (toCl _ T g) = γ g := by
  choose l e using fun i => Cl.exists_lift (p := p) (K := K.toSubgroup) (S := T) (A := Multiplicative ℤ_[p]) (fun a h => by
    obtain ⟨n, lt⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.2 (show a.toAdd ≠ 0 from h))
    let V := IsUltrametricDist.ball_openAddSubgroup ℤ_[p] (norm_pos_iff.2 (show a.toAdd ≠ 0 from h))
    refine ⟨⟨V.toAddSubgroup.toSubgroup, V.isOpen⟩, fun m => lt_irrefl ‖a.toAdd‖ (mem_ball_zero_iff.1 m), n, fun b => (mem_ball_zero_iff (a := p ^ n • b.toAdd)).2 ?_⟩
    rw [nsmul_eq_mul, norm_mul, Nat.cast_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt (by rwa [PadicInt.norm_p_pow]))
    ⟨.mk' (fun g => .ofAdd ((γ g).toAdd i)) (by simp), continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp γ.continuous))⟩
    fun w hw g hg => congrArg (fun x : Multiplicative (σ → ℤ_[p]) => Multiplicative.ofAdd (x.toAdd i)) (u w hw g hg)
  exact ⟨⟨.mk' (fun g => .ofAdd fun i => (l i g).toAdd) fun a b => funext fun i => map_mul (l i) a b, continuous_pi fun i => (l i).continuous⟩, fun g => funext fun i => e i g⟩

variable (p σ) in
theorem exists_binom : ∃ b : Multiplicative (σ → ℤ_[p]) →* MvPowerSeries σ ℤ_[p], ∀ v m, (b v).coeff m = m.prod fun i k => Ring.choose (v.toAdd i) k := by
  classical
  obtain ⟨b, e⟩ : ∃ b : Multiplicative (σ → ℤ_[p]) → MvPowerSeries σ ℤ_[p], ∀ v m, (b v).coeff m = ∏ i, Ring.choose (v.toAdd i) (m i) :=
    ⟨fun v m => ∏ i, Ring.choose (v.toAdd i) (m i), fun _ _ => rfl⟩
  refine ⟨⟨⟨b, MvPowerSeries.ext fun m => ?_⟩, fun v w => MvPowerSeries.ext fun m => ?_⟩, fun v m => (e v m).trans (Finsupp.prod_fintype _ _ (by simp)).symm⟩
  · simp [e, Ring.choose_zero_ite, MvPowerSeries.coeff_one, Finset.prod_boole, Finsupp.ext_iff]
  simp only [e, MvPowerSeries.coeff_mul, toAdd_mul, Pi.add_apply, Ring.add_choose_eq _ (Commute.all (S := ℤ_[p]) _ _), Finset.prod_univ_sum, Finset.prod_mul_distrib]
  exact Finset.sum_nbij' (fun x => (Finsupp.equivFunOnFinite.symm (x · |>.1), Finsupp.equivFunOnFinite.symm (x · |>.2))) (fun x i => (x.1 i, x.2 i))
    (by simp [Finsupp.ext_iff]) (by simp [Finsupp.ext_iff]) (by simp) (by simp) (by simp)

theorem lift_series {G R : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing R] [CA.IsCNL R] [Algebra W R] (hp : ¬ IsUnit (p : R))
    (c : G →* MvPowerSeries σ R) (h : ∀ g, ¬ IsUnit ((c g).constantCoeff - 1)) : ∃ s : Iwasawa W G →ₐ[W] MvPowerSeries σ R, ∀ g, s (of W g) = c g := by
  obtain ⟨s, a, b⟩ := exists_ringHom (p := p) (algebraMap W _) (IsLocalRing.maximalIdeal (MvPowerSeries σ R))
    (fun u => hp (by simpa using u.map MvPowerSeries.constantCoeff)) c fun g u => h g (by simpa using u.map MvPowerSeries.constantCoeff)
  exact ⟨⟨s, a⟩, b⟩

variable (W) in
theorem not_unit : ¬ IsUnit (p : W) := fun u => by
  obtain ⟨b, e⟩ := u.exists_right_inv
  have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (Coef.lt (p := p) _ (PadicInt.prime_p (p := p)).not_unit) (Coef.le (p := p) b)
  rw [map_natCast, ← map_natCast (algebraMap W (𝕌 p)), ← norm_mul, ← map_mul, e] at this
  simp at this

theorem binom_mem {b : Multiplicative (σ → ℤ_[p]) →* MvPowerSeries σ ℤ_[p]} (e : ∀ v m, (b v).coeff m = m.prod fun i k => Ring.choose (v.toAdd i) k)
    (ξ : P.Chars p σ) (v) : ((b v).map (algebraMap _ (𝕌 p)), emb (ξ v).1) ∈ graph ξ := by
  classical
  obtain ⟨s, hs⟩ := lift_series (p := p) (W := ℤ_[p]) (not_unit _) b fun g => by simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, e]
  obtain ⟨c, hc⟩ : ∃ c : Iwasawa ℤ_[p] (Multiplicative (σ → ℤ_[p])) ≃ₐ[ℤ_[p]] MvPowerSeries σ ℤ_[p], ∀ i, c (of _ (.ofAdd (Pi.single i 1))) = 1 + .X i :=
    ⟨Iwasawa.coords ℤ_[p] (.refl _), coords_of_basis (A := ℤ_[p]) (.refl (Multiplicative (σ → ℤ_[p])))⟩
  have si : ∀ i, s (of _ (.ofAdd (Pi.single i 1))) = 1 + .X i := fun i => MvPowerSeries.ext fun m => by rw [hs, e]; exact D.ChartCoefficients.choose_single i m
  have eq : ∀ x, s x = c x := DFunLike.congr_fun (ringHom_ext_basis (p := p) (ι := σ) (F := s.toRingHom) (F' := c.toRingHom) (.refl (Multiplicative (σ → ℤ_[p]))) (IsLocalRing.maximalIdeal _)
    (fun i => show s (of _ (.ofAdd (Pi.single i 1))) - 1 ∈ _ by simp [si, MvPowerSeries.isUnit_iff_constantCoeff])
    (fun a => (s.commutes a).trans (c.commutes a).symm) fun i => (si i).trans (hc i).symm)
  obtain ⟨f, hf, le, -⟩ := PointsOnArcs.exists_pt ℤ_[p] ξ (SpreadingBranches.near ξ)
  have X : ∀ i, f (c.symm (.X i)) = emb (P.coord ξ i) := fun i => by rw [eq_sub_of_add_eq' (hc i).symm]; simp [hf, P.coord]
  have := PointsOnArcs.hasSum_pt (f.comp c.symm.toAlgHom) (fun _ => le _) (fun i => ((congrArg norm (X i)).trans (PointsOnArcs.norm_emb _)).trans_lt (SpreadingBranches.near ξ _)) (b v)
  rw [show f.comp c.symm.toAlgHom (b v) = emb (ξ v).1 by simp [← hs, eq, hf]] at this
  refine ⟨⟨1, fun m => Coef.le (p := p) ((b v).coeff m)⟩, this.congr_fun fun m => ?_⟩
  simp [MvPowerSeries.monomial_eq', MvPowerSeries.c_eq_algebraMap, X]

theorem exists_value {R : Type} [CommRing R] [Algebra W R] (s : R →ₐ[W] MvPowerSeries σ (𝕌 p)) (h : ∀ x, P.Bdd (s x)) (ξ) :
    ∃ f : R →ₐ[W] 𝕌 p, ∀ x, (s x, f x) ∈ graph ξ := by
  have : ∀ x, ∃ v, (s x, v) ∈ graph ξ := fun x => ⟨_, h x, (P.Disc.hasSum_ev (h x) ξ).congr_fun fun m => by simp [P.Disc.mon, show algebraMap (Qp p) (𝕌 p) = emb from rfl]⟩
  choose f hf using this
  have un : ∀ {x}, ∀ a ∈ graph ξ, s x = a.1 → f x = a.2 := fun a h e => (e ▸ hf _ : (a.1, f _) ∈ graph ξ).2.unique h.2
  exact ⟨{ toFun := f, map_one' := un 1 (one_mem _) (map_one s), map_zero' := un 0 (zero_mem _) (map_zero s)
           map_mul' := fun x y => un _ (mul_mem (hf x) (hf y)) (map_mul s x y), map_add' := fun x y => un _ (add_mem (hf x) (hf y)) (map_add s x y)
           commutes' := fun a => un _ ((graph ξ).algebraMap_mem (algebraMap W _ a)) ((s.commutes a).trans (IsScalarTower.algebraMap_apply W (𝕌 p) _ a)) }, hf⟩

theorem onBranch (h : IsPt T χ) (u : Z.UnrOut T γ) (ξ : P.Chars p σ) : OnBranch T χ (χ * ξ.comp γ) := by
  obtain ⟨q, e⟩ := exists_factor u
  exact ⟨⟨fun w hw g hg => by simp [h.unr w hw g hg, u w hw g hg], fun g => PointsOnArcs.near_mul le_rfl (h.pro g) (SpreadingBranches.near ξ _)⟩,
    fun g hg => by simp [← e, show q (toCl _ T g) = 1 from (q.toMonoidHom.isOfFinOrder hg).eq_one']⟩

variable (W) in
theorem exists_comul (hT : IsLevel K T) (u : Z.UnrOut T γ) :
    ∃ s : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] MvPowerSeries σ (Iwasawa W (Cl K.toSubgroup T)),
      (∀ g m, (s (of W (toCl _ T g))).coeff m = of W (toCl _ T g) * algebraMap W _ (algebraMap ℤ_[p] W (m.prod fun i k => Ring.choose ((γ g).toAdd i) k))) ∧
      ∀ χ, IsPt T χ → ∀ ξ x, ((s x).map (ev T W χ).toRingHom, ev T W (χ * ξ.comp γ) x) ∈ graph ξ := by
  have := zpFinite hT
  obtain ⟨q, eq⟩ := exists_factor u
  obtain ⟨b, eb⟩ := exists_binom p σ
  have b0 : ∀ v, (b v).constantCoeff = 1 := fun v => by simpa using eb v 0
  obtain ⟨s, hs⟩ := lift_series (p := p) (W := W) (σ := σ) (R := Iwasawa W (Cl K.toSubgroup T)) (fun u => not_unit (p := p) W (by simpa using u.map (aug W _)))
    (MvPowerSeries.C.toMonoidHom.comp (of W) * (MvPowerSeries.map ((algebraMap W _).comp (algebraMap ℤ_[p] W))).toMonoidHom.comp (b.comp q.toMonoidHom))
    fun g u => by simpa [b0] using u.map (aug W _)
  replace hs : ∀ g m, (s (of W (toCl _ T g))).coeff m = of W (toCl _ T g) * algebraMap W _ (algebraMap ℤ_[p] W ((b (γ g)).coeff m)) := by simp [hs, eq]
  refine ⟨s, fun g m => by rw [hs, eb], fun χ pt ξ => ?_⟩
  obtain ⟨f, hf⟩ := exists_value ((MvPowerSeries.mapAlgHom (ev T W χ)).comp s) (fun x => ⟨1, fun m => pt.norm_le hT ((s x).coeff m)⟩) ξ
  rw [← (onBranch pt u ξ).toIsPt.eq_ev hT f fun g => ((hf _).2.unique (((binom_mem eb ξ (γ g)).2.mul_left (up χ g).1).congr_fun fun m => by
    simp [MvPowerSeries.mapAlgHom_apply, hs, pt.ev_of hT, Coef.zp, show ∀ a, algebraMap ℤ_[p] (𝕌 p) a = Z.ofZp p a from Coef.zp (W := ℤ_[p]), mul_assoc])).trans (by simp [up])]
  exact hf

theorem integersEmbedding_injective : Function.Injective (integersEmbedding (p := p)) := emb.injective.comp Subtype.val_injective

theorem exists_point (hT : IsLevel K T) (h : IsPt T χ) : ∃ f : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →ₐ[ℤ_[p]] IntegersOfPadicAlgCl p,
    (∀ x, integersEmbedding (f x) = ev T ℤ_[p] χ x) ∧ ∀ g, (f (of _ (toCl _ T g))).1 = χ g := by
  obtain ⟨A, e⟩ := SpreadingBranches.Chart.exists_of_pt hT h
  obtain ⟨ξ, rfl⟩ := (e χ).1 ⟨h, fun _ _ => rfl⟩
  obtain ⟨y, e, -⟩ := A.exists_isIwasawa_ringHom
  exact ⟨AlgHom.codRestrict ⟨y ξ, fun a => emb.injective ((e _ _).trans (AlgHom.commutes _ a))⟩ _ fun x =>
    PointsOnArcs.isIntegral_of_norm_le (z := y ξ x) (by rw [← PointsOnArcs.norm_emb, e]; exact h.norm_le hT x), e ξ, fun g => emb.injective ((e _ _).trans (h.ev_of hT g))⟩

theorem isRep_point (hT : IsLevel K T) (f : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →ₐ[ℤ_[p]] IntegersOfPadicAlgCl p) (e : ∀ g, (f (of _ (toCl _ T g))).1 = χ g) :
    ((univ K T).map f.toRingHom).IsRep ℤ_[p] T :=
  ⟨PadicInt.p_nonunit, fun _ _ => .of_injective (integralClosure ℤ_[p] (Qp p)).val.toLinearMap Subtype.val_injective (by simpa [e] using P.isCont_char χ),
    fun g h => (congrArg f.toRingHom.mapMatrix ((isRep_universalChar ℤ_[p] hT).unr g h)).trans (map_one _)⟩

theorem dvd_of_map {A A' : Type} [Field A] [Field A'] (f : A →+* A') {a b : MvPowerSeries σ A} {u} (h : a.map f = u * b.map f) :
    ∃ v, a = v * b ∧ (v = 1 ∨ v.map f = u) := by
  classical
  algebraize [f]
  obtain ⟨r, hr⟩ := (Algebra.linearMap A A').exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 f.injective)
  replace hr : ∀ x, r (f x) = x := DFunLike.congr_fun hr
  obtain ⟨v, hv⟩ : ∃ v : MvPowerSeries σ A, ∀ m, v.coeff m = r (u.coeff m) := ⟨fun m => r (u.coeff m), fun _ => rfl⟩
  obtain ⟨v, rfl⟩ : ∃ v : MvPowerSeries σ A, a = v * b := ⟨v, MvPowerSeries.ext fun m => by
    rw [← hr (a.coeff m), ← MvPowerSeries.coeff_map, h, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [MvPowerSeries.coeff_map, mul_comm, hv]; exact (r.map_smul (b.coeff i.2) _).trans (mul_comm _ _)⟩
  by_cases z : b = 0
  · exact ⟨1, by simp [z], .inl rfl⟩
  rw [map_mul] at h
  exact ⟨v, rfl, .inr (mul_right_cancel₀ (by simpa using z) h)⟩

end ArtinSoluble.C.Crit
