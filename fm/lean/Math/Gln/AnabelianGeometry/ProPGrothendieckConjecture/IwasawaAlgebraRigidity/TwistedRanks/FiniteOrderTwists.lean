import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.RankFromCount
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B Module Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
theorem finrank_leftCocycleSubmodule_ker_eq_sum [IsTopologicalGroup G] (η θ : G →* ℂ_[p]) {q : ℕ} [NeZero q] (e : θ ^ q = 1) {g : G} (z : IsPrimitiveRoot (θ g) q) [Module.Finite ℂ_[p] (leftCocycleSubmodule ℂ_[p] η θ.ker)] :
    finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] η θ.ker) = ∑ j : Fin q, finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] ⇑(η * θ ^ j.1) ⊤) := by
  have le : ∀ j : Fin q, leftCocycleSubmodule ℂ_[p] ⇑(η * θ ^ j.1) ⊤ ≤ leftCocycleSubmodule ℂ_[p] η θ.ker := fun j f a => ⟨a.1, fun x (m : θ x = 1) u => by simp [a.2 x trivial, m]⟩
  have := fun j => Submodule.finiteDimensional_of_le (le j)
  let V := vandermonde fun i : Fin q => θ (g ^ i.1)
  have v : IsUnit V.det := (det_vandermonde_ne_zero_iff.2 fun i j o => Fin.ext (z.pow_inj i.2 j.2 (by simpa using o))).isUnit
  have u1 : ∀ y : Fin q → ℂ_[p], (∀ a, ∑ j, θ a ^ j.1 * y j = 0) → y = 0 := fun y h => eq_zero_of_mulVec_eq_zero v.ne_zero (funext fun i => h _)
  have n0 : ∀ a, η a ≠ 0 := fun a => ((Group.isUnit a).map η).ne_zero
  let Φ := LinearMap.lsum ℂ_[p] _ ℂ_[p] fun j => Submodule.inclusion (le j)
  have f : ∀ c u, (Φ c).1 u = ∑ j, (c j).1 u := fun c u => by simp [Φ]
  rw [← finrank_pi_fintype, (LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero _).2 fun c o => ?_, fun c => ?_⟩).finrank_eq]
  · refine funext fun j => Subtype.ext (funext fun u => congrFun (u1 (fun j => (c j).1 u) fun a => mul_left_cancel₀ (n0 a) ?_) j)
    have := f c (a * u)
    simp only [(c _).2.2 a trivial, Finset.sum_add_distrib, ← f, o] at this
    simpa [Finset.mul_sum, mul_assoc] using this.symm
  let δ : G → G → ℂ_[p] := fun a u => (η a)⁻¹ * (c.1 (a * u) - c.1 a)
  let y : G → Fin q → ℂ_[p] := fun u => V⁻¹ *ᵥ fun i => δ (g ^ i.1) u
  have k : ∀ a u, ∑ j, θ a ^ j.1 * y u j = δ a u := fun a u => by
    obtain ⟨i, l, o⟩ := z.eq_pow_of_pow_eq_one (show θ a ^ q = 1 from DFunLike.congr_fun e a)
    have m : a * (g ^ i)⁻¹ ∈ θ.ker := by rw [MonoidHom.mem_ker, map_mul, ← o, ← map_pow, ← map_mul, mul_inv_cancel, map_one]
    have := congrFun ((mulVec_mulVec (fun i => δ (g ^ i.1) u) V V⁻¹).trans (by rw [mul_nonsing_inv _ v, one_mulVec])) ⟨i, l⟩
    rw [← o, ← map_pow]
    refine this.trans ?_
    obtain ⟨x, rfl⟩ : ∃ x, a = x * g ^ i := ⟨_, (inv_mul_cancel_right a _).symm⟩
    rw [mul_inv_cancel_right] at m
    have := n0 x
    simp only [δ, mul_assoc, c.2.2 x m, map_mul, smul_eq_mul]
    field_simp; ring
  refine ⟨fun j => ⟨(y · j), (continuous_apply j).comp (continuous_const.matrix_mulVec (continuous_pi fun i => continuous_const.mul ((c.2.1.comp (continuous_const_mul _)).sub continuous_const))),
    fun u _ w => sub_eq_zero.1 (congrFun (u1 (fun j => y (u * w) j - (y u j + (η * θ ^ j.1) u • y w j)) fun a => ?_) j)⟩, Subtype.ext (funext fun u => ?_)⟩
  · have : δ a (u * w) - (δ a u + η u * δ (a * u) w) = 0 := by
      have := n0 a; have := n0 u
      simp only [δ, mul_assoc, map_mul]; field_simp; ring
    rw [← this, ← k, ← k, ← k, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, map_mul, smul_eq_mul]; ring
  simpa [f, δ, a1_one c.2] using k 1 u
theorem finrank_leftCocycleSubmodule_comp_aut (η : G → ℂ_[p]) (σ : ℂ_[p] ≃+* ℂ_[p]) (c : Continuous σ) (c' : Continuous σ.symm) : finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] (σ ∘ η) ⊤) = finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] η ⊤) :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ ⟨⟨fun a => ⟨σ ∘ a.1, c.comp a.2.1, fun x i u => by simp [a.2.2 x i]⟩, fun a => ⟨σ.symm ∘ a.1, c'.comp a.2.1, fun x i u => by simp [a.2.2 x i]⟩,
    fun a => Subtype.ext (funext fun _ => σ.symm_apply_apply _), fun a => Subtype.ext (funext fun _ => σ.apply_symm_apply _)⟩, fun a b => Subtype.ext (funext fun _ => map_add σ _ _)⟩ σ.bijective
    fun r a => Subtype.ext (funext fun u => map_mul σ r (a.1 u))).symm
theorem a1_gal (k : ℕ) {j : ℕ} (h : ¬ p ∣ j) : ∃ σ : ℂ_[p] ≃+* ℂ_[p], Continuous σ ∧ Continuous σ.symm ∧ (∀ a, σ (NumberFieldCase₂.padicIntToPadicComplex₆ p a) = NumberFieldCase₂.padicIntToPadicComplex₆ p a) ∧ ∀ z : ℂ_[p], z ^ p ^ (k + 1) = 1 → σ z = z ^ j := by
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (k + 1))
  obtain ⟨s, hs⟩ := IsConjRoot.exists_algEquiv (K := ℚ_[p]) ((SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic k.succ_pos (z.pow_of_coprime j ((hp.out.coprime_iff_not_dvd.2 h).symm.pow_right _))).trans (SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic k.succ_pos z).symm)
  refine ⟨MulSemiringAction.toRingEquiv (padicAbsGaloisGroup p) ℂ_[p] s, galoisExtendCompletion_continuous s, galoisExtendCompletion_continuous s⁻¹, fun a => (padicAbsGalois_smul_coe s (algebraMap ℚ_[p] _ a)).trans (congrArg _ (s.commutes _)), fun y e => ?_⟩
  obtain ⟨i, -, rfl⟩ := (z.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective).eq_pow_of_pow_eq_one e
  rw [pow_right_comm, ← map_pow _ ζ j, ← hs]
  exact (map_pow _ _ i).trans (congrArg (· ^ i) (padicAbsGalois_smul_coe s ζ))
theorem a1_tw [IsTopologicalGroup G] (η : G →* ℤ_[p]) {h a : ℕ} (H : ∀ H : Subgroup G, IsOpen (H : Set G) → finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] (NumberFieldCase₂.padicIntToPadicComplex₆ p ∘ η) H) = (h + 1) * H.index + a)
    (k : ℕ) : ∀ θ : G →* ℂ_[p], IsLocallyConstant θ → θ ^ p ^ k = 1 → θ ≠ 1 → finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] (NumberFieldCase₂.padicIntToPadicComplex₆ p ∘ η * ⇑θ) ⊤) = h + 1 := by
  induction k with
  | zero => exact fun θ _ e n => (n (by simpa using e)).elim
  | succ k ih =>
  intro θ c e n
  by_cases o : θ ^ p ^ k = 1
  · exact ih θ c o n
  obtain ⟨g, o⟩ := DFunLike.ne_iff.1 o
  have z : IsPrimitiveRoot (θ g) (p ^ (k + 1)) := orderOf_eq_prime_pow o (DFunLike.congr_fun e g) ▸ IsPrimitiveRoot.orderOf _
  have i : θ.ker.index = p ^ (k + 1) := by
    rw [show θ.ker = θ.toHomUnits.ker from Subgroup.ext fun u => (Units.ext_iff (u := θ.toHomUnits u) (v := 1)).symm, Subgroup.index_ker, show θ.toHomUnits.range = Subgroup.zpowers (θ.toHomUnits g) from le_antisymm ?_ (by simp),
      Nat.card_zpowers, ← orderOf_units]
    · exact z.eq_orderOf.symm
    rintro _ ⟨u, rfl⟩
    obtain ⟨i, -, o⟩ := z.eq_pow_of_pow_eq_one (show θ u ^ _ = 1 from DFunLike.congr_fun e u)
    exact ⟨i, Units.ext (by simpa using o)⟩
  let η' := (NumberFieldCase₂.padicIntToPadicComplex₆ p).toMonoidHom.comp η
  have b : finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] η' θ.ker) = _ := H _ (c.isOpen_fiber 1)
  have := Module.finite_of_finrank_pos (b.trans_gt (by rw [i]; have := hp.out.pos; positivity))
  obtain ⟨q, hq⟩ : ∃ q, p ^ (k + 1) = q + 2 := Nat.exists_eq_add_of_le' (Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt)
  rw [finrank_leftCocycleSubmodule_ker_eq_sum η' θ (hq ▸ e) (hq ▸ z), i, hq, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, show finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] η' ⊤) = _ from H ⊤ isOpen_univ, Subgroup.index_top] at b
  have d : ∀ j : Fin (q + 1), finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] ⇑(η' * θ ^ j.succ.1) ⊤) = if p ∣ j.succ.1 then h + 1 else finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] (NumberFieldCase₂.padicIntToPadicComplex₆ p ∘ η * ⇑θ) ⊤) := fun j => by
    split_ifs with l
    · obtain ⟨m, l⟩ := l
      exact ih (θ ^ j.succ.1) (by convert c.comp (· ^ j.succ.1) using 1; exact funext fun u => MonoidHom.pow_apply _ _ _) (by rw [l, ← pow_mul, mul_right_comm, ← pow_succ', pow_mul, e, one_pow]) fun o =>
        z.pow_ne_one_of_pos_of_lt (by simp) (j.succ.2.trans_eq hq.symm) (DFunLike.congr_fun o g)
    obtain ⟨σ, c1, c2, s1, s2⟩ := a1_gal k l
    rw [← finrank_leftCocycleSubmodule_comp_aut (NumberFieldCase₂.padicIntToPadicComplex₆ p ∘ η * ⇑θ) σ c1 c2]
    refine congrArg (fun η : G → ℂ_[p] => finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] η ⊤)) (funext fun u => ?_)
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply]
    exact ((map_mul σ _ _).trans (congrArg₂ _ (s1 _) (s2 _ (DFunLike.congr_fun e u)))).symm
  simp only [d] at b
  generalize finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] (NumberFieldCase₂.padicIntToPadicComplex₆ p ∘ η * ⇑θ) ⊤) = r at b
  have s : ∑ j : Fin (q + 1), (if p ∣ j.succ.1 then h + 1 else r) = ∑ j : Fin (q + 1), (h + 1) := by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; linarith
  have p1 : ¬ p ∣ (0 : Fin (q + 1)).succ.1 := by simpa using hp.out.ne_one
  obtain l | l := le_total r (h + 1)
  · simpa only [if_neg p1] using (Finset.sum_eq_sum_iff_of_le fun j _ => by split_ifs <;> omega).1 s 0 (Finset.mem_univ _)
  simpa only [if_neg p1] using ((Finset.sum_eq_sum_iff_of_le fun j _ => by split_ifs <;> omega).1 s.symm 0 (Finset.mem_univ _)).symm
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
