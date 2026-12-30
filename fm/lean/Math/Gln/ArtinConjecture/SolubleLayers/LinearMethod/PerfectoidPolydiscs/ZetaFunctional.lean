import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeltaOperator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.IwasawaDecomposition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.Modulus
namespace ArtinSoluble.L.BerkovichSpaces
open Loc
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ_[p] A]
  (η : Fin N → Kˣ →* Aˣ)

structure IsZeta (ζ : (GL (Fin N) K → ℂ_[p]) → A) : Prop where
  add : ∀ Φ Ψ, IsCc Φ → IsCc Ψ → ζ (Φ + Ψ) = ζ Φ + ζ Ψ
  smul : ∀ (c : ℂ_[p]) Φ, IsCc Φ → ζ (c • Φ) = c • ζ Φ
  eta : IsEta η (fun g h Φ x => Φ (g * x * h)) {Φ | IsCc Φ} ζ
  supp : ∀ Φ, IsCc Φ → (∀ b : GL (Fin N) K, b.1.BlockTriangular id → Φ b = 0) → ζ Φ = 0

structure IsUnitFn (Φ : GL (Fin N) K → ℂ_[p]) : Prop extends IsCc Φ where
  group : ∃ J : Subgroup (GL (Fin N) K), ∀ b d, Multivectors.Upper b d → (b ∈ J → Φ b • ∏ k, (η k (d k) : A) = 1) ∧ (b ∉ J → Φ b = 0)

variable {η}
namespace Haar
open Multivectors Multivectors.PS Filter Topology
variable {Φ Ψ : GL (Fin N) K → ℂ_[p]} {ζ : (GL (Fin N) K → ℂ_[p]) → A}

omit [FiniteDimensional ℚ_[p] K] in
theorem eventually_inv (h : IsCc Φ) : ∀ᶠ c in atTop, ∀ x, ∀ u ∈ CongruenceSubgroupOfDepth K N c, Φ (x * u) = Φ x := by
  have : ∀ᶠ u in 𝓝 (1 : GL (Fin N) K), ∀ x ∈ tsupport Φ, Φ (x * u) = Φ x := h.2.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(h.1.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x),
      (h.1.comp_continuous continuous_snd).eventually_eq ((1 : GL (Fin N) K), x)] with z a b
    exact a.trans ((congrArg Φ (mul_one x)).trans b.symm)
  filter_upwards [basis.eventually_subset this] with c hc x u hu
  by_cases a : Φ x = 0
  · by_cases b : Φ (x * u) = 0
    · rw [a, b]
    · simpa using (hc (inv_mem hu) _ (subset_tsupport _ b)).symm
  · exact hc hu x (subset_tsupport _ a)

noncomputable def ind (c : ℕ) (b x : GL (Fin N) K) : ℂ_[p] := open scoped Classical in if b⁻¹ * x ∈ CongruenceSubgroupOfDepth K N c then 1 else 0

theorem isCc_ind (c : ℕ) (b : GL (Fin N) K) : IsCc (ind c b) :=
  ⟨(LocallyConstant.charFn ℂ_[p] ⟨(CongruenceSubgroupOfDepth K N c).isClosed_of_isOpen isOpen_congruenceSubgroupOfDepth, isOpen_congruenceSubgroupOfDepth⟩).2.comp_continuous (continuous_const_mul b⁻¹),
    .of_support_subset_isCompact (isCompact_range (f := fun u : CongruenceSubgroupOfDepth K N c => b * u) (by fun_prop)) fun x hx =>
      ⟨⟨b⁻¹ * x, by simpa [ind] using hx⟩, by simp⟩⟩

omit [FiniteDimensional ℚ_[p] K] in
theorem exists_sum (h : IsCc Φ) {c} (i : ∀ x, ∀ u ∈ CongruenceSubgroupOfDepth K N c, Φ (x * u) = Φ x) :
    ∃ S : Finset (UpperBorel K N), (∀ b ∈ S, Φ b ≠ 0) ∧ ∀ x ∈ UpperBorel K N, Φ x = ∑ b ∈ S, Φ b * ind c b.1 x := by
  have := QuotientGroup.discreteTopology (isOpen_congruenceSubgroupOfDepth (K := K) (N := N) (c := c))
  obtain ⟨S, sub, bij⟩ := Set.exists_subset_bijOn {b : UpperBorel K N | Φ b ≠ 0} fun b => (b.1 : _ ⧸ CongruenceSubgroupOfDepth K N c)
  lift S to Finset (UpperBorel K N) using .of_finite_image ((h.2.image QuotientGroup.continuous_mk).finite_of_discrete.subset <|
    Set.image_subset_iff.2 fun b m => ⟨b.1, subset_tsupport _ (sub m), rfl⟩) bij.injOn
  refine ⟨S, fun b m => sub m, fun x hx => ?_⟩
  have e (b) : Φ b * ind c b x = Φ x * ind c b x := by
    unfold ind; split_ifs with m
    · rw [← i b _ m, mul_inv_cancel_left]
    · simp
  by_cases z : Φ x = 0
  · simp [e, z]
  obtain ⟨b, m, hb⟩ := bij.surjOn ⟨⟨x, hx⟩, z, rfl⟩
  rw [S.sum_eq_single_of_mem b m, e, ind, if_pos (QuotientGroup.eq.1 hb), mul_one]
  exact fun a ha n => mul_eq_zero_of_right _ (if_neg fun q => n (bij.injOn ha m ((QuotientGroup.eq.2 q).trans hb.symm)))

theorem zeta_ind (z : IsZeta η ζ) (c) (b : UpperBorel K N) : ζ (ind c b.1) = Multivectors.borel η true (dg · b) * ζ (ind c 1) := by
  rw [← z.eta _ (isCc_ind c b.1) _ _ _ _ (upper b) (upper 1), show Multivectors.borel η false (dg · 1) = 1 by simp [Multivectors.borel, modul], mul_one]
  exact congrArg (_ * ζ ·) (funext fun x => by simp only [ind]; rw [OneMemClass.coe_one, mul_one, inv_mul_cancel_left, inv_one, one_mul])

theorem zeta_sum (z : IsZeta η ζ) (h : IsCc Φ) {c} {S : Finset (UpperBorel K N)} {a : UpperBorel K N → ℂ_[p]}
    (e : ∀ x ∈ UpperBorel K N, Φ x = ∑ b ∈ S, a b * ind c b.1 x) : ζ Φ = (∑ b ∈ S, a b • Multivectors.borel η true (dg · b)) * ζ (ind c 1) := by
  induction S using Finset.cons_induction generalizing Φ with
  | empty => simpa using z.supp Φ h e
  | cons b S n ih =>
    have i := isCc_ind c b.1
    have j : IsCc (-a b • ind c b.1) := ⟨i.1.comp (-a b • ·), i.2.comp_left (g := (-a b • ·)) (smul_zero _)⟩
    rw [Finset.sum_cons, add_mul, ← ih ⟨h.1.add j.1, h.2.add j.2⟩ fun x m => by simp [e x m], z.add _ _ h j, z.smul _ _ i, zeta_ind z]
    simp

theorem ne_zero [Nontrivial A] {c : ℂ_[p]} {a : A} (h : c • a = 1) : c ≠ 0 := left_ne_zero_of_smul (ne_zero_of_eq_one h)

theorem smul_borel [Nontrivial A] (h : IsUnitFn η Φ) {b : UpperBorel K N} (n : Φ b ≠ 0) : Φ b • Multivectors.borel η true (dg · b) = 1 := by
  obtain ⟨J, hJ⟩ := h.group
  have le (a : UpperBorel K N) (m : a.1 ∈ J) (k) : ‖(dg k a).1‖ ≤ 1 := not_lt.1 fun lt => by
    obtain ⟨C, hC⟩ := h.compact.isCompact.exists_bound_of_continuousOn (f := fun g : GL (Fin N) K => g.1 k k) (Units.continuous_val.matrix_elem k k).continuousOn
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C lt
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← (upper (a ^ j)).2] at hj
    exact hj.not_ge (hC (a ^ j).1 (subset_tsupport _ (ne_zero ((hJ _ _ (upper (a ^ j))).1 (pow_mem m j)))))
  have m := not_not.1 (mt (hJ _ _ (upper b)).2 n)
  have e (k) : modul (dg k b).1 = 1 := modulus_eq_one_of_norm_eq_one <| (le b m k).antisymm <| by
    have := le b⁻¹ (inv_mem m) k
    rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at this
  simpa only [Multivectors.borel, e, one_pow, one_smul] using (hJ _ _ (upper b)).1 m

theorem eventually_ratio [Nontrivial A] (η : Fin N → Kˣ →* Aˣ) (h : IsCc Φ) :
    ∀ᶠ c in atTop, ∃ a : A, (IsUnitFn η Φ → IsUnit a) ∧ ∀ ζ, IsZeta η ζ → ζ Φ = a * ζ (ind c 1) := by
  filter_upwards [eventually_inv h] with c i
  obtain ⟨S, n, e⟩ := exists_sum h i
  refine ⟨_, fun u => ?_, fun ζ z => zeta_sum z h e⟩
  rw [S.sum_congr rfl fun b m => smul_borel u (n b m), Finset.sum_const, nsmul_one, ← map_natCast (algebraMap ℂ_[p] A)]
  refine .map _ (.mk0 _ (Nat.cast_ne_zero.2 fun z => ?_))
  obtain ⟨J, hJ⟩ := u.group
  exact ne_zero ((hJ _ _ (upper 1)).1 J.one_mem) ((e 1 (one_mem _)).trans (by simp [Finset.card_eq_zero.1 z]))
end Haar

theorem IsUnitFn.exists_ratio {Φ₀ Φ} (h : IsUnitFn η Φ₀) (hΦ : IsCc Φ) :
    ∃ a : A, (IsUnitFn η Φ → IsUnit a) ∧ ∀ ζ, IsZeta η ζ → ζ Φ = a * ζ Φ₀ := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨1, fun _ => isUnit_one, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨c, ⟨a, ua, ha⟩, b, ub, hb⟩ := ((Haar.eventually_ratio η hΦ).and (Haar.eventually_ratio η h.toIsCc)).exists
  obtain ⟨b, rfl⟩ := ub h
  exact ⟨a * ↑b⁻¹, fun u => (ua u).mul b⁻¹.isUnit, fun ζ z => by simp [ha ζ z, hb ζ z, mul_assoc]⟩
end ArtinSoluble.L.BerkovichSpaces
