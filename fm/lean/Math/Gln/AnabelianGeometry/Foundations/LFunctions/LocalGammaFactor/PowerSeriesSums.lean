import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.ChangeOfCharacter
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2 ConverseTheoremTwists DoubleCosetMass
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
variable {x : P ka K} {T : Finset (P ka K)}
theorem mulSingle_mem_subgroupPi_iff {J : P ka K → Subgroup (GL (Fin k) K)} {c} : (Pi.mulSingle x c : Fam ka K k) ∈ Subgroup.pi Set.univ J ↔ c ∈ J x :=
  ⟨fun h => by simpa using h x trivial, fun h V _ => by
    change Pi.mulSingle (M := fun _ => GL (Fin k) K) x c V ∈ J V
    by_cases e : V = x
    · subst e; simpa using h
    · simp [e]⟩
theorem isRightInvariantFiniteSupport_mulSingle {J : P ka K → Subgroup (GL (Fin k) K)} {F : Fam ka K k → Om} (h : IsRightInvariantFiniteSupport (Subgroup.pi Set.univ J) F) (q : Fam ka K k) : IsRightInvariantFiniteSupport (J x) fun c => F (q * Pi.mulSingle x c) := by
  refine ⟨fun c u hu => by simp only [Pi.mulSingle_mul, ← mul_assoc, h.1 _ _ (mulSingle_mem_subgroupPi_iff.2 hu)],
    (h.2.preimage (f := fun c : _ ⧸ J x => ((q * Pi.mulSingle x c.out : Fam ka K k) : _ ⧸ Subgroup.pi Set.univ J)) fun a _ b _ e => ?_).subset fun c a => ?_⟩
  · rw [← a.out_eq', ← b.out_eq']
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using QuotientGroup.eq.1 e x trivial)
  · exact (out_mk _ F h.1 _).trans_ne a
theorem cosetSum_pi_eq_of_fibre_eq {J : P ka K → Subgroup (GL (Fin k) K)} (hJ : ∀ V ∉ T, J V = Kx k V) (hJ' : ∀ V, J V ≤ Kx k V) (hx : x ∈ T) {F F' : Fam ka K k → Om} (h : IsRightInvariantFiniteSupport (Subgroup.pi Set.univ J) F)
    (h' : IsRightInvariantFiniteSupport (Subgroup.pi Set.univ J) F') (e : ∀ q : Fam ka K k, q x = 1 → CosetSum₅ (J x) (fun c => F (q * Pi.mulSingle x c)) = CosetSum₅ (J x) fun c => F' (q * Pi.mulSingle x c)) :
    CosetSum₅ (Subgroup.pi Set.univ J) F = CosetSum₅ (Subgroup.pi Set.univ J) F' := by
  have le : Subgroup.pi Set.univ J ≤ Subgroup.pi {x}ᶜ J := fun _ a V _ => a V trivial
  have o : ∀ {F : Fam ka K k → Om}, IsRightInvariantFiniteSupport (Subgroup.pi Set.univ J) F → ∀ q, CosetSum₅ (Subgroup.pi Set.univ J) (fun y => if y ∈ Subgroup.pi {x}ᶜ J then F (q * y) else 0) =
      CosetSum₅ (J x) fun c => F (oneOnPlaces {x} q * Pi.mulSingle x c) := fun {F} h q => by
    have := SS_pi_eq_finsum_mulSingle hJ hJ' (fun _ => 1) (H := fun y => if y ∈ Subgroup.pi {x}ᶜ J then F (q * y) else 0)
      (fun g v hv => by simp only [← mul_assoc, h.1 _ v hv, mul_mem_cancel_right (le hv)]) hx fun y a V _ b => (by_contra fun c => a (if_neg c) : y ∈ Subgroup.pi {x}ᶜ J) V b
    rw [← (Sm_comp_mul_left _ (isRightInvariantFiniteSupport_mulSingle h _).1 (q x)).1]
    refine Eq.trans (congrArg (CosetSum₅ _) (funext fun y => ?_)) (this.trans (finsum_congr fun c => ?_))
    · by_cases a : y ∈ Subgroup.pi {x}ᶜ J
      · rw [one_mul, if_pos fun V b => hJ' V (a V (ne_of_mem_of_not_mem hx b).symm)]
      · simp [a]
    · beta_reduce
      rw [one_mul, if_pos (show Pi.mulSingle x c.out ∈ Subgroup.pi {x}ᶜ J from fun V (b : V ≠ x) => by simp [b]), Pi.mulSingle_mul, ← mul_assoc, ← split_x]
  rw [cosetSum_fubini le h, cosetSum_fubini le h']
  exact finsum_congr fun q => by rw [o h, o h', e _ (by simp [oneOnPlaces])]
theorem finsum_zc_mul_eq_zc_mul_expand (R : PowerSeries Om) {δ : ℤ → Om} {j : ℤ} (h : ∀ β, j < β → δ β = 0) {d : ℕ} (hd : d ≠ 0) (i : ℤ) :
    ∑ᶠ β : ℤ, zc R (i + β * d) * δ β = zc (R * PowerSeries.expand d hd (PowerSeries.mk fun n => δ (j - n))) (i + j * d) := by
  rw [zc_mul_expand_eq_finsum, ← finsum_mem_univ, finsum_mem_inter_support_eq' (fun β : ℤ => zc R (i + β * d) * δ β) Set.univ (Set.range fun n : ℕ => j - n) fun β a => ⟨fun _ => ⟨(j - β).toNat, by
    have := not_lt.1 (mt (h β) (right_ne_zero_of_mul a)); dsimp only; omega⟩, fun _ => trivial⟩, finsum_mem_range fun a b e => by simpa using e]
  exact finsum_congr fun n => by rw [PowerSeries.coeff_mk]; congr 2; ring
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem finite_support_semilocal_zeta_sum {N : B.HDiv ka K} (hN : 0 ≤ N) {H : Fam ka K k → Om} (hH : IsRightInvariantUnder₆ (AdelicCongruenceSubgroup k N) H) (M : ℕ) (h : ∀ y, H y ≠ 0 → ∀ V ∈ T, MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) y V) (-M))
    (R : PowerSeries Om) (a : ℤ) : IsRightInvariantFiniteSupport (AdelicCongruenceSubgroup k N) fun y => if ∀ V ∉ T, y V ∈ Kx k V then zc R (dg y + a) * H y else 0 := by
  obtain ⟨A, -, A1, A0⟩ := lev T M
  have bd : ∀ y, (∀ V ∉ T, y V ∈ Kx k V) → H y ≠ 0 → ∀ V : P ka K, MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) y V) (-A V) := fun y a b V => by
    by_cases c : V ∈ T
    · rw [A1 V c]; exact h y b V c
    · rw [A0 V c]; exact mdK (zpow_mem (a V c) _)
  have fi : ∀ n, IsRightInvariantFiniteSupport (AdelicCongruenceSubgroup k N) fun y => if (∀ V ∉ T, y V ∈ Kx k V) ∧ dg y = n then H y else 0 := fun n => E.fin_bd (E.JN_le_pi_Kx hN) (E.relIndex_JN_pi_Kx_ne_zero hN) (-1) n A (fun g u hu => by
      have : ∀ V, u V ∈ Kx k V := fun V => E.JN_le_pi_Kx hN hu V trivial
      simp only [degree_mul_of_mem_Kx g this, hH g u hu, Pi.mul_apply, mul_mem_cancel_right (this _)]) fun y a => by
    have b : _ ∧ _ := by_contra fun b => a (if_neg b)
    exact ⟨ad_of T b.1, b.2, bd y b.1 (by simpa only [if_pos b] using a)⟩
  refine ⟨fun g u hu => ?_, ((Set.finite_Icc (-a) (dg (pD pi k A))).biUnion fun n _ => (fi n).2).subset fun c hc => ?_⟩
  · have : ∀ V, u V ∈ Kx k V := fun V => E.JN_le_pi_Kx hN hu V trivial
    simp only [degree_mul_of_mem_Kx g this, hH g u hu, Pi.mul_apply, mul_mem_cancel_right (this _)]
  have s : ∀ V ∉ T, _ := by_contra fun b => hc (if_neg b)
  obtain ⟨t, b⟩ := mul_ne_zero_iff.1 ((if_pos s).symm.trans_ne hc)
  have ay := ad_of T s
  have u := E.degree_nonneg_of_forall_integral (adelic_mul (isAdelicFamily_pD (pi := pi) A) (ad_inv ay)) fun V => md_neg_iff_int_scalar_mul.1 (by simpa only [vl, Pi.inv_apply, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one] using bd _ s b V)
  rw [E.dg_mul_of_isAdelicFamily (isAdelicFamily_pD A) (ad_inv ay), E.family_degree_inv ay] at u
  have := not_lt.1 (mt (intCoeff_of_neg₂ R) t)
  exact Set.mem_biUnion (x := dg c.out) ⟨by omega, by omega⟩ ((if_pos ⟨s, rfl⟩).trans_ne b)
theorem semilocal_zeta_sum_insert_place {N : B.HDiv ka K} (hN : 0 ≤ N) (N0 : ∀ V ∉ T, N V = 0) (hx : x ∈ T) {H H' : Fam ka K k → Om} (hH : IsRightInvariantUnder₆ (AdelicCongruenceSubgroup k N) H) (hH' : IsRightInvariantUnder₆ (AdelicCongruenceSubgroup k N) H') (M : ℕ)
    (h : ∀ y, H y ≠ 0 → ∀ V ∈ T, MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) y V) (-M)) (h' : ∀ y, H' y ≠ 0 → ∀ V ∈ T, MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) y V) (-M)) (h'' : ∀ y, H' y ≠ 0 → y x ∈ LocalCongruenceSubgroup₂ x k (N x))
    {δ : ℤ → Om} {j : ℤ} (hδ : ∀ β, j < β → δ β = 0) (e : ∀ q, IsAdelicFamily q → q x = 1 → ∀ β : ℤ,
      CosetSum₅ (LocalCongruenceSubgroup₂ x k (N x)) (fun c => if x.1.valuation c.val.det = x.1.valuation (pi x) ^ β then H (q * Pi.mulSingle x c) else 0) = δ β * H' q) (R : PowerSeries Om) (a : ℤ) :
    RestrictedCosetSum T (AdelicCongruenceSubgroup k N) (fun d => zc R (d + a)) H =
      RestrictedCosetSum T (AdelicCongruenceSubgroup k N) (fun d => zc (R * PowerSeries.expand _ (E.deg_ne x) (PowerSeries.mk fun n => δ (j - n))) (d + (a + j * x.deg))) H' := by
  have := E.fr.2.2.1
  have f1 := E.finite_support_semilocal_zeta_sum hN hH M h R a
  have f2 := E.finite_support_semilocal_zeta_sum hN hH' M h' (R * PowerSeries.expand _ (E.deg_ne x) (PowerSeries.mk fun n => δ (j - n))) (a + j * x.deg)
  rw [E.JN_eq_pi_localCongruenceSubgroup hN] at f1 f2 hH' ⊢
  refine cosetSum_pi_eq_of_fibre_eq (fun V a => by rw [N0 V a, E.cg_zero]) (fun V => E.cg_le (hN V)) hx f1 f2 fun q q1 => ?_
  have s : ∀ c, (∀ V ∉ T, (q * Pi.mulSingle x c : Fam ka K k) V ∈ Kx k V) ↔ ∀ V ∉ T, q V ∈ Kx k V := fun c => forall₂_congr fun V b => by simp [(ne_of_mem_of_not_mem hx b).symm]
  have f3 := (isRightInvariantFiniteSupport_mulSingle (x := x) f1 q).2
  by_cases b : ∀ V ∉ T, q V ∈ Kx k V
  swap
  · simp only [s, if_neg b]
  simp only [s, if_pos b] at f3 ⊢
  have aq := ad_of T b
  choose p hp using fun c : GL (Fin k) K => (E.loc x).2.choose_spec.1.2.2.1 _ c.det_ne_zero
  refine (fib (fun c => p c.out) _ f3).trans ((finsum_congr (g := fun β : ℤ => zc R (dg q + a + β * x.deg) * δ β * H' q) fun β => ?_).trans ?_)
  · rw [mul_assoc, ← e q aq q1, ← Sm_const_mul]
    refine finsum_congr fun c => finsum_eq_if.trans ?_
    beta_reduce
    rw [mul_ite, mul_zero]
    refine if_ctx_congr ⟨fun z => z ▸ hp _, fun z => valuation_zpow_injective₃ (E.hp x).1 ((hp _).symm.trans z)⟩ (fun z => ?_) fun _ => rfl
    rw [E.dg_mul_of_isAdelicFamily aq (ad_single _ _), E.dg_mulSingle_of_valuation_det z, add_right_comm]
  rw [← finsum_mul, finsum_zc_mul_eq_zc_mul_expand R hδ (E.deg_ne x), ← mul_one (_ * H' q), ← Nat.cast_one, ← Subgroup.relIndex_self (LocalCongruenceSubgroup₂ x k (N x)), ← Sm_indicator_eq_relIndex E.kf.2.2.1 le_rfl (by simp), ← Sm_const_mul]
  refine congrArg (CosetSum₅ _) (funext fun c => ?_)
  split_ifs with z
  · rw [hH' _ _ (mulSingle_mem_subgroupPi_iff.2 z), degree_mul_of_mem_Kx _ (single_K (E.cg_le (hN x) z)), mul_one, add_assoc]
  · have u := of_not_not (mt (h'' (q * Pi.mulSingle x c)) (by simpa [q1] using z))
    rw [u, mul_zero, mul_zero]
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
