import Gln.Functoriality.SmallRank.GaloisRepresentations.FermatFibre.StickelbergerWeight
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.D.w
open DworkFamily PolarisedDeformation CyclotomicEmbeddingExponent
variable {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}

theorem zmod_val_neg_one_dwork (h : RankTwoDworkParameters N) : (-1 : ZMod N).val = N - 1 := by
  have := neZ h
  have n0 := one_ne_zero' h
  rw [ZMod.neg_val, if_neg n0, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := h.2; omega)]

theorem om_neg_one_of_inv (h : RankTwoDworkParameters N) {c : G} (hc : ∀ z : Qb, z ^ N = 1 → c z = z⁻¹) : ActsOnRootsOfUnityByPow N c (-1) := fun z hz => by
  rw [zmod_val_neg_one_dwork h, hc z hz]
  have z0 : z ≠ 0 := fun e => by
    rw [e, zero_pow (by have := h.2; omega)] at hz
    exact zero_ne_one hz
  exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (by have := h.2; omega), hz])).symm

theorem complexConj_apply_rootOfUnity {c : G} (hc : GreenbergWilesCohomology.Conj c) {z : Qb} {N : ℕ} (N0 : N ≠ 0) (hz : z ^ N = 1) : c z = z⁻¹ := by
  obtain ⟨φ, h⟩ := hc
  apply φ.injective
  have n : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := N) (by rw [← map_pow, hz, map_one]) N0
  rw [h, map_inv₀, Complex.inv_eq_conj n]

theorem exists_complexConj : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := by
    obtain ⟨f⟩ : Nonempty (Qb →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    exact ⟨f.toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, φ, hc⟩

theorem mem_Gal_K0_of_inverts_rootsOfUnity (h : RankTwoDworkParameters N) {τ : G} (hτ : ∀ z : Qb, z ^ N = 1 → τ z = z⁻¹) : τ ∈ Gal (K0 N 2 (N - 1)) := by
  have := (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ
    (S := {y | ∃ z : Qb, z ^ N = 1 ∧ y = ∑ j ∈ Finset.range 2, z ^ ((N - 1) ^ j)}) τ).2 (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      show τ _ = _
      have z0 : z ≠ 0 := fun e => by
        rw [e, zero_pow (by have := h.2; omega)] at hz
        exact zero_ne_one hz
      have e : z ^ (N - 1) = z⁻¹ := eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, Nat.sub_add_cancel (by have := h.2; omega), hz])
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, e, map_add, map_inv₀, hτ z hz, inv_inv]
      ring)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 this

def sg (s : G) : Fin 2 → G := ![1, s]

theorem sg_mem_gal_and_om (h : RankTwoDworkParameters N) {k : Fld} {s : G} (hs : s ∈ Gal k) (om : ActsOnRootsOfUnityByPow N s (-1)) (i : Fin 2) :
    sg s i ∈ Gal k ∧ ActsOnRootsOfUnityByPow N (sg s i) (un N i) := by
  have := neZ h
  fin_cases i
  · refine ⟨one_mem _, fun z hz => ?_⟩
    have e : (un N 0).val = 1 := by
      simp [un, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < N by have := h.2; omega)]
    simp [sg, e]
  · refine ⟨hs, ?_⟩
    simpa [sg, un, u_neg h] using om

theorem wt_pair (h : RankTwoDworkParameters N) {x b a : ZMod N} (hx : IsUnit x) (hb : b = 1 ∨ b = -1) (ha : a = 1 ∨ a = -1) {s : G}
    (om : ActsOnRootsOfUnityByPow N s a) (j' : Qb →+* Ql l) : Z.wt N N (aa N b) (x * Z.tOf N (j'.comp (s : Qb →+* Qb)) j) =
      (((N - 3) / 2 : ℕ) : ℤ) + wb N (a * (x * Z.tOf N j' j * b)) := by
  have N0 : 0 < N := by have := h.2; omega
  have t := (tOf_spec N0 (j'.comp (s : Qb →+* Qb)) j).1
  have e := tOf_comp N0 j' j om
  have a2 : a * a = 1 := by rcases ha with rfl | rfl <;> simp
  rw [wt_eq h (hx.mul t) hb, ← e]
  congr 2
  linear_combination (-x * b * Z.tOf N (j'.comp (s : Qb →+* Qb)) j) * a2 + (x * b * Z.tOf N (j'.comp (s : Qb →+* Qb)) j)

theorem ms2 (f : Fin 2 → ℤ) : (Finset.univ : Finset (Fin 2)).val.map f = {f 0, f 1} := rfl

theorem stickelberger_weight_fermat_exponents (stk : Z.StickelbergerHodgeTateWeights) (h : RankTwoDworkParameters N) (h1 : l ≡ 1 [MOD N]) : ∃ x : ZMod N, IsUnit x ∧ ∀ (j : Qb →+* Ql l) (J : Jac l j)
    (a : Fin N → ZMod N), (∀ i, a i ≠ 0) → ∑ i, a i = 0 → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.dR 1 l (cyc N) P (c1 (J.th N N a)) fun τ => {Z.wt N N a (x * Z.tOf N τ j)} := by
  obtain ⟨σ, hσ, S⟩ := stk
  refine ⟨(σ : ZMod N), ?_, fun j J a a0 as P hP lP => S l j J N N a (by have := h.2; omega) h1 (two_le h) a0 as P hP lP⟩
  rcases hσ with rfl | rfl <;> simp

theorem dr0 (stk : Z.StickelbergerHodgeTateWeights) (h : RankTwoDworkParameters N) (h1 : l ≡ 1 [MOD N]) (hlN : ¬ l ∣ N) (F : RankTwoDworkFamily N l j J) {K : Fld}
    (fK : FiniteDimensional ℚ K) {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∈ P) :
    PadicHodge.deRhamWithHodgeTateWeights 2 l K P (F.R 1 0) fun _ => {(((N - 3) / 2 : ℕ) : ℤ), (((N - 3) / 2 : ℕ) : ℤ) + 1} := by
  have N0 : 0 < N := by have := h.2; omega
  have hl : l.Prime := Fact.out
  have fdc : FiniteDimensional ℚ (cyc N) := fd_cyc N0
  have fdK : FiniteDimensional ℚ (K0 N 2 (N - 1)) := hf.fd_le K0_le
  have hNP : (N : Zb) ∉ P := LocalLiftingRing.B.not_mem_cop hP lP ((Nat.Prime.coprime_iff_not_dvd hl).2 hlN).symm
  have hc : Dec P ≤ Gal (cyc N) := dec_cyc hl h1 hP lP hNP
  obtain ⟨x, ux, H⟩ := stickelberger_weight_fermat_exponents (l := l) stk h h1
  have sup : K0 N 2 (N - 1) ⊔ cyc N = cyc N := sup_eq_right.2 K0_le
  obtain ⟨c, hc'⟩ := exists_complexConj
  have ci := fun z (hz : z ^ N = 1) => complexConj_apply_rootOfUnity hc' N0.ne' hz
  have om := om_neg_one_of_inv h ci
  have sp := sg_mem_gal_and_om h (mem_Gal_K0_of_inverts_rootsOfUnity h ci) om
  obtain ⟨b, θ, W, hb, -, hθ, iW, X, hX⟩ := fermat_fibre_iso_induced_jacobi_character h F fdK le_rfl sp
  set χ : Fin 2 → G → (Ol l)ˣ := fun i g => J.th N N (aa N b) ((sg c i)⁻¹ * g * sg c i) with hχ
  have dgW : ∀ g ∈ Gal (cyc N), W g = TensorProductLifting.dg χ g := fun g hg =>
    induced_eq_diagonal_conj_jacobiSum h (fun i => (sp i).1) (fun i => (sp i).2) hθ iW (sup.symm ▸ hg)
  have cw := fun i => cw_jacobiSum_conj h hlN (aa_ne_zero_of_eq_one_or_neg_one h hb) (sum_aa_eq_zero h b) (H j J _ (aa_ne_zero_of_eq_one_or_neg_one h hb) (sum_aa_eq_zero h b)) (sg c i) hP lP
  have d := deRham_diagonal_of_crystallineChars (k := cyc N) ⟨fdc, hP, lP⟩ cw
  have iso : Iso (loc K P) (gen (TensorProductLifting.dg χ)) (gen (F.R 1 0)) := Iso.gen ⟨X, fun g hg => by
    rw [hX g (Gal_anti K0_le (hc hg.1)), dgW g (hc hg.1)]⟩
  refine deRham_congr_weights (PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fK (fun g hg => ⟨hg.1, hc hg.1⟩) iso d) fun j' _ => ?_
  rw [ms2]
  have o0 : ActsOnRootsOfUnityByPow N (sg c 0) 1 := by
    have := (sp 0).2
    rwa [show un N 0 = 1 by simp [un]] at this
  have o1 : ActsOnRootsOfUnityByPow N (sg c 1) (-1) := om
  rw [wt_pair h ux hb (.inl rfl) o0, wt_pair h ux hb (.inr rfl) o1, one_mul, neg_one_mul]
  have y0 : x * Z.tOf N j' j * b ≠ 0 := by
    have u := ((ux.mul (tOf_spec N0 j' j).1).mul (show IsUnit b by
      rcases hb with rfl | rfl <;> simp))
    have := neZ h
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 (by have := h.2; omega)
    exact u.ne_zero
  have w := wb_add_wb_neg_eq_one h y0
  rcases wb_eq_zero_or_eq_one (x * Z.tOf N j' j * b) with e | e
  · have e' : wb N (-(x * Z.tOf N j' j * b)) = 1 := by omega
    rw [e, e', add_zero]
  · have e' : wb N (-(x * Z.tOf N j' j * b)) = 0 := by omega
    rw [e, e', add_zero]
    exact Multiset.pair_comm _ _

theorem dd {A : Type} [CommRing A] [IsDedekindDomain A] {v : Ideal A} (hv : v.IsPrime) (v0 : v ≠ ⊥) {x d : A} (x0 : x ≠ 0)
    (d0 : d ≠ 0) : ∃ y w : A, y ∉ v ∧ (y * x = d * w ∨ (y * d = x * w ∧ w ∈ v)) := by
  have nu : ¬ IsUnit v := fun u => hv.ne_top (Ideal.isUnit_iff.1 u)
  have fm : ∀ I : Ideal A, I ≠ ⊥ → ∃ (n : ℕ) (c : Ideal A) (y : A), I = v ^ n * c ∧ y ∈ c ∧ y ∉ v := fun I hI => by
    obtain ⟨c, e, nd⟩ := (FiniteMultiplicity.of_not_isUnit nu hI).exists_eq_pow_mul_and_not_dvd
    obtain ⟨y, hy, yv⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 nd)
    exact ⟨_, c, y, e, hy, yv⟩
  obtain ⟨n, c, y, e, hy, yv⟩ := fm (Ideal.span {d}) (by simpa using d0)
  obtain ⟨m, c', y', e', hy', yv'⟩ := fm (Ideal.span {x}) (by simpa using x0)
  rcases le_or_gt n m with nm | mn
  · have : y * x ∈ Ideal.span {d} := by
      rw [e]
      have h2 : y * x ∈ c * (v ^ m * c') := Ideal.mul_mem_mul hy (e' ▸ Ideal.mem_span_singleton_self x)
      refine (?_ : c * (v ^ m * c') ≤ v ^ n * c) h2
      rw [mul_comm (v ^ n)]
      exact Ideal.mul_mono_right (Ideal.mul_le_left.trans (Ideal.pow_le_pow_right nm))
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨y, w, yv, .inl (by rw [← hw, mul_comm])⟩
  · have : y' * d ∈ Ideal.span {x} * v := by
      have h2 : y' * d ∈ c' * (v ^ n * c) := Ideal.mul_mem_mul hy' (e ▸ Ideal.mem_span_singleton_self d)
      refine (?_ : c' * (v ^ n * c) ≤ Ideal.span {x} * v) h2
      rw [e']
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt mn
      have : v ^ (m + t + 1) * c ≤ v ^ m * v := by
        rw [show m + t + 1 = m + 1 + t by ring, pow_add, pow_succ]
        exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans le_rfl)
      calc c' * (v ^ (m + t + 1) * c) ≤ c' * (v ^ m * v) := Ideal.mul_mono_right this
        _ = v ^ m * c' * v := by ring
    obtain ⟨w, hw, e3⟩ := Ideal.mem_span_singleton_mul.1 this
    exact ⟨y', w, yv', .inr ⟨e3.symm, hw⟩⟩

theorem exO (P : Ideal Zb) (hP : P.IsMaximal) : ∃ O, IsValuationRingOf O P := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (integralClosure ℤ Qb).toSubring) P hP.ne_top
  have a : ∀ x : Zb, O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff _).2 (h1 x.2)
  have b : ∀ x ∈ P, O.valuation (x : Qb) < 1 := fun x hx => O.mem_nonunits_iff.1 (h2 ⟨x, hx, rfl⟩)
  refine ⟨O, fun x => ⟨h1 x.2, b x, fun h => by_contra fun hx => ?_⟩⟩
  obtain ⟨y, p, hp, e⟩ := hP.exists_inv hx
  have : O.valuation ((y : Qb) * x + p) < 1 := Valuation.map_add_lt _
    (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (a y) zero_le h) (b p hp)
  rw [show (y : Qb) * x + p = 1 by simpa using congrArg (algebraMap Zb Qb) e] at this
  simp at this

theorem ex_lam {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {a : Qb} (aK : a ∈ K)
    (ha : ∀ O, IsValuationRingOf O P → O.valuation a < 1) : ∃ (lam : Qb) (y x : Zb), lam ∈ K ∧ lam ≠ 0 ∧ (y : Qb) = lam ∧
      (x : Qb) = a * lam ∧ y ∉ P ∧ x ∈ P := by
  obtain ⟨O, hO⟩ := exO P hP
  have ha := ha O hO
  by_cases a0 : a = 0
  · exact ⟨1, 1, 0, one_mem _, one_ne_zero, by simp, by simp [a0], fun m => hP.ne_top ((Ideal.eq_top_iff_one _).2 m), zero_mem _⟩
  obtain ⟨x, d, hd, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, aK⟩ : K)
  have d0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have x0 : x ≠ 0 := fun c => a0 (by simpa [c] using (congrArg (fun t : K => (t : Qb)) e).symm)
  have hv : (TotallyRealModularity.pl K P hP).asIdeal.IsPrime := (TotallyRealModularity.pl K P hP).isPrime
  have mem : ∀ y : 𝓞 K, y ∈ (TotallyRealModularity.pl K P hP).asIdeal ↔ algebraMap (𝓞 K) Zb y ∈ P := fun y => by
    rw [TotallyRealModularity.pl, ← (pt K P hP).ov]; rfl
  have co : ∀ y : 𝓞 K, ((algebraMap (𝓞 K) Zb y : Zb) : Qb) = ((y : K) : Qb) := fun _ => rfl
  obtain ⟨y, w, yv, hh⟩ := dd hv (TotallyRealModularity.pl K P hP).ne_bot x0 d0
  have ad : a * ((d : K) : Qb) = ((x : K) : Qb) := by
    have d0' : (d : K) ≠ 0 := by simpa using d0
    have : (⟨a, aK⟩ : K) * (d : K) = (x : K) := by
      rw [← e]
      exact div_mul_cancel₀ _ d0'
    exact congrArg (fun t : K => (t : Qb)) this
  have D0 : ((d : K) : Qb) ≠ 0 := by simpa using d0
  have y0 : ((y : K) : Qb) ≠ 0 := fun c => yv (by
    have : y = 0 := by simpa using c
    rw [this]; exact zero_mem _)
  have vy : O.valuation ((y : K) : Qb) ≤ 1 := (O.valuation_le_one_iff _).2 (hO (algebraMap (𝓞 K) Zb y)).1
  have yP : algebraMap (𝓞 K) Zb y ∉ P := mt (mem y).2 yv
  have cast : ∀ p q : 𝓞 K, (((p * q : 𝓞 K) : K) : Qb) = ((p : K) : Qb) * ((q : K) : Qb) := fun p q => by simp
  rcases hh with hh | ⟨hh, wv⟩
  · have e1 := congrArg (fun t : 𝓞 K => ((t : K) : Qb)) hh
    simp only [cast] at e1
    have e2 : ((w : K) : Qb) = a * ((y : K) : Qb) := by
      refine mul_left_cancel₀ D0 ?_
      rw [← e1, ← ad]; ring
    refine ⟨_, _, _, ((y : K)).2, y0, co y, (co w).trans e2, yP, ?_⟩
    refine ((hO _).2).2 ?_
    rw [co, e2, map_mul, mul_comm]
    exact mul_lt_one_of_nonneg_of_lt_one_right vy zero_le ha
  · exfalso
    have e1 := congrArg (fun t : 𝓞 K => ((t : K) : Qb)) hh
    simp only [cast] at e1
    have e2 : ((y : K) : Qb) = a * ((w : K) : Qb) := by
      refine mul_right_cancel₀ D0 ?_
      rw [e1, ← ad]; ring
    have vw : O.valuation ((w : K) : Qb) < 1 := ((hO (algebraMap (𝓞 K) Zb w)).2).1 ((mem w).1 wv)
    refine yP (((hO _).2).2 ?_)
    rw [co, e2, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ha.le zero_le vw

end TotallyRealModularity.D.w
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.D.w
open DworkFamily PolarisedDeformation CyclotomicEmbeddingExponent
variable {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}

open LocalLiftingRing in
theorem fw' {n h : ℕ} (hl : 4 * h + 7 ≤ l) {K : Fld} {P : Ideal Zb} {R R' : Rep n (Ol l)} {μ : LocalLiftingRing.HodgeTateWeightFamily l} (t : LocalLiftingRing.At l K P)
    (hd : Dec P ≤ Gal K) (r : IsRep (loc K P) R) (r' : IsRep (loc K P) R') (iso : Iso (loc K P) (red R) (red R'))
    (b : TameTaylorWilesSystems.Box n h K P R) (b' : TameTaylorWilesSystems.Box n h K P R') (d' : PadicHodge.D.dR n l K P R' μ) : PadicHodge.D.dR n l K P R μ := by
  obtain ⟨X, hX⟩ := iso
  obtain ⟨Y, rfl⟩ := LiftingRingHypotheses.lift_gl X
  have r2 : IsRep (loc K P) (LocalLiftingRing.cj Y R) := isRep_conjRep₂ r Y
  have b2 := FamilyDeRhamWeights.box_conj₂ t r Y b
  have l' : R' ∈ Lifts (loc K P) (red R') := ⟨r', fun _ _ => rfl⟩
  have l2 : LocalLiftingRing.cj Y R ∈ Lifts (loc K P) (red R') :=
    ⟨r2, fun g hg => (FamilyDeRhamWeights.red_conj_eq_conj_red₂ Y R g).trans (hX g hg).symm⟩
  have gd : LocalLiftingRing.Good l (loc K P) := goodLoc l K P (Fact.out) t.1 t.2.1
  obtain ⟨E, fd, -, ov⟩ := A.alg.over_lift gd l'
  obtain ⟨Rg, ρ, u⟩ := univEx l n E (loc K P) (red R') fd gd ov
  obtain ⟨x, hx⟩ := A.alg.pt_ex fd gd u l'
  obtain ⟨μ₀, -, hμ⟩ := TameTaylorWilesSystems.FontaineLaffailleLifts.weights (TameTaylorWilesSystems.fLess' l) hl t hd fd u ⟨x, R', hx, b'⟩
  exact FamilyDeRhamWeights.deRham_weights_transfer t r r' (FamilyDeRhamWeights.deRham_of_conj t r Y (hμ _ l2 b2)) (hμ _ l' b') d'

theorem iso_red_of_iso_red_twist {n : ℕ} {H : Subgroup G} {r r' : Rep n (Ol l)} {θ : G → (Ol l)ˣ}
    (h : Iso H (red (TensorProductLifting.tw r θ)) (red (TensorProductLifting.tw r' θ))) : Iso H (red r) (red r') := by
  obtain ⟨X, hX⟩ := h
  refine ⟨X, fun g hg => ?_⟩
  have e := hX g hg
  have s : ∀ (t : Rep n (Ol l)), red (TensorProductLifting.tw t θ) g = rd (TensorProductLifting.dg (fun _ => θ) g) * red t g := fun t => by
    simp [red, TensorProductLifting.tw, rd, map_mul]
  rw [s, s] at e
  set D := rd (TensorProductLifting.dg (fun _ : Fin n => θ) g) with hD
  have c : Commute X D := by
    have v : D.val = (IsLocalRing.residue (Ol l) (θ g : Ol l)) • (1 : Matrix (Fin n) (Fin n) (kl l)) := by
      rw [Matrix.smul_one_eq_diagonal]
      ext a b
      by_cases q : a = b
      · subst q; simp [hD, rd, TensorProductLifting.diagonalCharacters_val₂]
      · simp [hD, rd, TensorProductLifting.diagonalCharacters_val₂, q]
    refine Units.ext ?_
    show X.val * D.val = D.val * X.val
    rw [v]; simp
  have : D * red r' g = D * (X * red r g * X⁻¹) := by
    rw [e]
    calc X * (D * red r g) * X⁻¹ = (X * D) * red r g * X⁻¹ := by group
      _ = (D * X) * red r g * X⁻¹ := by rw [c.eq]
      _ = _ := by group
  exact mul_left_cancel this

theorem cp (x : Zb) (n : ℕ) : ((x ^ n : Zb) : Qb) = (x : Qb) ^ n := map_pow (algebraMap Zb Qb) x n

theorem box_a (h : RankTwoDworkParameters N) (F : RankTwoDworkFamily N l j J) {K : Fld} (fK : FiniteDimensional ℚ K) (hK : K0 N 2 (N - 1) ≤ K) {P : Ideal Zb}
    {a : Qb} (hP : P.IsMaximal) (lP : (l : Zb) ∈ P) (NP : (N : Zb) ∉ P) (aK : a ∈ K)
    (ha : ∀ O, IsValuationRingOf O P → O.valuation a < 1) : a ^ N ≠ 1 ∧ IsRep (loc K P) (F.R 1 a) ∧ TameTaylorWilesSystems.Box 2 (N - 2) K P (F.R 1 a) := by
  have : NumberField K := nf K
  have N0 : N ≠ 0 := by have := h.2; omega
  obtain ⟨lam, y, x, lK, l0, ey, ex, yP, xP⟩ := ex_lam hP aK ha
  have an : a ^ N ≠ 1 := fun e => by
    have e1 : x ^ N = y ^ N := by
      refine RingOfIntegers.ext ?_
      rw [cp, cp, ex, ey, mul_pow, e, one_mul]
    exact yP (hP.isPrime.mem_of_pow_mem N (e1 ▸ P.pow_mem_of_mem xP N (Nat.pos_of_ne_zero N0)))
  have r : IsRep (loc K P) (F.R 1 a) := (F.rep K 1 a fK hK (one_mem _) aK one_ne_zero an).mono inf_le_right
  have t : LocalLiftingRing.At l K P := ⟨fK, hP, lP⟩
  have hg : DworkFamily.Good N P (1 * lam ^ N) (a * lam) (Ideal.Quotient.mk P (y ^ N)) (Ideal.Quotient.mk P x) :=
    ⟨y ^ N, x, by rw [cp, ey, one_mul], ex, fun m => yP (hP.isPrime.mem_of_pow_mem N m), fun m => yP (by
      have : y ^ N ∈ P := by
        have := P.sub_mem (P.pow_mem_of_mem xP N (Nat.pos_of_ne_zero N0)) m
        simpa using this
      exact hP.isPrime.mem_of_pow_mem N this), rfl, rfl⟩
  have b := F.cris K _ _ P _ _ fK hK (mul_mem (one_mem _) (pow_mem lK N)) (mul_mem aK lK) hP lP NP hg
  have iso := (F.scale₃ K 1 a lam fK hK (one_mem _) aK lK l0).symm.gen
  have iso' : Iso (loc K P) (gen (F.R (1 * lam ^ N) (a * lam))) (gen (F.R 1 a)) := iso.mono inf_le_right
  obtain ⟨c, M, d, w⟩ := b
  exact ⟨an, r, PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fK le_rfl iso' c, M, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fK le_rfl iso' d, w⟩

theorem wt0 : DworkFibreWeightsImplication := by
  intro stk N l _ j J F K P a pr h1 hl fK hK hP lP hD aK ha iso
  have lp : l.Prime := Fact.out
  have hlN : ¬ l ∣ N := fun d => by
    have := Nat.le_of_dvd (by have := pr.2; omega) d
    omega
  have NP : (N : Zb) ∉ P := LocalLiftingRing.B.not_mem_cop hP lP ((Nat.Prime.coprime_iff_not_dvd lp).2 hlN).symm
  have N0 : 0 < N := by have := pr.2; omega
  obtain ⟨an, r, b⟩ := box_a pr F fK hK hP lP NP aK ha
  have t : LocalLiftingRing.At l K P := ⟨fK, hP, lP⟩
  have r0 : IsRep (loc K P) (F.R 1 0) := (F.rep K 1 0 fK hK (one_mem _) (zero_mem _) one_ne_zero (by
    rw [zero_pow N0.ne']; exact zero_ne_one)).mono inf_le_right
  have b0 := F.cris K 1 0 P 1 0 fK hK (one_mem _) (zero_mem _) hP lP NP (CyclotomicEmbeddingExponent.good10 hP N0)
  have d0 := dr0 stk pr h1 hlN F fK hP lP
  have d := fw' (by omega) t hD r r0 (iso_red_of_iso_red_twist iso).symm b b0 d0
  refine ⟨tw_cris _ b.1, _, deRham_twist_cyclotomic_pow _ d, fun j' _ x hx => ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp

end TotallyRealModularity.D.w
end
end
