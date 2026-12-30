import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.JacobianCriterion
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
noncomputable section
namespace ArtinAllFields.EF.Smo
open IsLocalRing ArtinSoluble.CA MvPowerSeries Function
variable {A R S U : Type} [CommRing A] [CommRing R] [CommRing S] [CommRing U] {n k : ℕ}

theorem complete_of_nil {J : Ideal S} (z : J ^ k = ⊥) : IsAdicComplete J S where
  haus' x h := by simpa [z] using h k
  prec' f h := ⟨f k, fun n => (le_total n k).elim h fun l => by rw [show f k = f n by simpa [z] using h l]⟩

open TrivSqZeroExt in
theorem taylor [IsCNL A] (E : Derivation A (PS n A) (PS n A)) : ∃ T : PS n A →+* PS n (PS n A), (∀ a, T (C a) = C (C a)) ∧
    ∀ x, ∃ g : Fin n → PS n (PS n A), T x = C x + ∑ i, g i * X i ∧ E x = ∑ i, constantCoeff (g i) * E (X i) := by
  obtain ⟨T, c, x⟩ := ev (C.comp C) (maximalIdeal (PS n (PS n A))) (fun i => C (X i) + X i) fun i u => by simpa using (u.map constantCoeff).map constantCoeff
  have hX := X_mem (π := .id (PS n A)) surjective_id
  have e : ∀ x, x = constantCoeff (T x) := ps_ext (.id _) (constantCoeff.comp T) hX (by simp [c]) (by simp [x])
  choose g q _ using fun x => ArtinSoluble.Iwasawa.Adic.exists_decomp (T x)
  simp only [← e] at q
  have := complete_of_nil (kerIdeal_sq (PS n A) (PS n A))
  obtain ⟨w, wc, wx⟩ := ev (inlHom (PS n A) (PS n A)) (kerIdeal _ _) (fun i => inr (E (X i))) fun _ => rfl
  have f (x) : (w (T x)).fst = x := by simp [q, wc, wx, fst_sum]
  exact ⟨T, c, fun y => ⟨g y, q y, ((der_of E (.id _)).ext hX (d' := fun x => (w (T x)).snd) ⟨by simp, fun x y => by simp [f]; ring⟩
    (fun a => (E.map_algebraMap a).trans (by simp [c, wc])) (by simp [x, wc, wx]) y).trans (by simp [q, wc, wx, snd_sum, mul_comm (E _), show ∀ z, (w z).fst = constantCoeff z from
      fun z => (ps_ext constantCoeff ((fstHom (PS n A) (PS n A) (PS n A)).toRingHom.comp w) (by simp) (by simp [wc]) (by simp [wx]) z).symm])⟩⟩

theorem move [IsCNL A] (E : Derivation A (PS n A) (PS n A)) (ι : PS n A →+* S) {J : Ideal S} (z : J ^ k = ⊥) (m : ∀ x, ι (E x) ∈ J) (t : S) :
    ∃ θ : PS n A →+* S, (∀ a, θ (C a) = ι (C a)) ∧ ∀ x, θ x - ι x - t * ι (E x) ∈ J * J := by
  obtain ⟨T, c, h⟩ := taylor E
  have := complete_of_nil z
  obtain ⟨w, wc, wx⟩ := ev ι J (fun i => t * ι (E (X i))) fun _ => J.mul_mem_left _ (m _)
  have mx (i) : w (X i) ∈ J := wx i ▸ J.mul_mem_left _ (m _)
  have le : Ideal.span (.range X) ≤ J.comap w := Ideal.span_le.2 (Set.range_subset_iff.2 mx)
  refine ⟨w.comp T, by simp [c, wc], fun x => ?_⟩
  obtain ⟨g, a, b⟩ := h x
  rw [RingHom.comp_apply, a, b, map_add, wc, add_sub_cancel_left, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact sum_mem fun i _ => by
    convert Ideal.mul_mem_mul (Ideal.mem_comap.1 (le (ArtinSoluble.Iwasawa.Adic.sub_C_mem (g i)))) (mx i) using 1
    simp only [map_mul, map_sub, wc, wx]; ring

theorem newton [IsCNL A] (E : Derivation A (PS n A) (PS n A)) (M : Submonoid (PS n A)) [Algebra (PS n A) R] [IsLocalization M R] {K : Ideal (PS n A)} (u : M)
    (m : ∀ x, E x ∈ K) (h : ∀ x ∈ K, E x - u * x ∈ K * K) (q : R →+* S) {J : Ideal S} (z : J ^ k = ⊥) (le : K ≤ J.comap (q.comp (algebraMap _ R))) :
    ∃ θ : R →+* S, (∀ a, θ (algebraMap (PS n A) R (C a)) = q (algebraMap (PS n A) R (C a))) ∧ (∀ x, θ x - q x ∈ J) ∧ K.map (algebraMap _ R) ≤ (J ^ 2).comap θ := by
  set ι := q.comp (algebraMap (PS n A) R)
  have un (s : M) : IsUnit (ι s) := (IsLocalization.map_units R s).map q
  obtain ⟨t, ht⟩ := (un u).exists_left_inv
  obtain ⟨θ, c, e⟩ := move E ι z (fun x => le (m x)) (-t)
  have e1 (x) : θ x - ι x ∈ J := (J.sub_mem_iff_left (J.mul_mem_left _ (le (m x)))).1 (Ideal.mul_le_left (e x))
  refine ⟨IsLocalization.lift (M := M) (g := θ) fun s => ?_, fun a => (IsLocalization.lift_eq ..).trans (c a), fun x => ?_, Ideal.map_le_iff_le_comap.2 fun x k => ?_⟩
  · simpa using IsNilpotent.isUnit_add_right_of_commute ⟨k, z.le (Ideal.pow_mem_pow (e1 s) k)⟩ (un s) (.all ..)
  · rw [← Ideal.Quotient.eq, ← RingHom.comp_apply, ← RingHom.comp_apply]
    exact RingHom.congr_fun (IsLocalization.ringHom_ext M (RingHom.ext fun x => by simpa [Ideal.Quotient.eq, ι] using e1 x)) x
  · rw [Ideal.mem_comap, Ideal.mem_comap, IsLocalization.lift_eq, sq]
    convert sub_mem (e x) (Ideal.mul_mem_left _ t (Ideal.mem_comap.1 (Ideal.le_comap_mul ι (Ideal.mul_mono le le (h x k))))) using 1
    rw [map_sub, map_mul]; linear_combination (-ι x) * ht

theorem newton_ann [IsCNL A] (E : Derivation A (PS n A) (PS n A)) (M : Submonoid (PS n A)) (R : Type) [CommRing R] [Algebra (PS n A) R] [IsLocalization M R]
    {K : Ideal (PS n A)} (u : M) (m : ∀ x, E x ∈ K) (h : ∀ x ∈ K, E x - u * x ∈ K * K) {a r} {𝔞 : Ideal A} (an : ∀ x, a * x = 0 → x ∈ 𝔞) (z : C a * r ∈ K) :
    ∃ v ∈ M, v * r ∈ 𝔞.map C ⊔ K := by
  have := IsLocalization.isNoetherianRing M R inferInstance
  have := IsLocalization.flat R M
  rw [← IsLocalization.algebraMap_mem_map_algebraMap_iff M R, Ideal.map_sup]
  set ι := algebraMap (PS n A) R
  have key (k : ℕ) : ∃ y, y - ι r ∈ K.map ι ∧ ι (C a) * y ∈ K.map ι ^ (k + 1) := by
    induction k with
    | zero => exact ⟨ι r, by simp, by simpa using Ideal.mem_map_of_mem ι z⟩
    | succ k ih =>
      obtain ⟨y, y1, y2⟩ := ih
      let q := Ideal.Quotient.mk (K.map ι ^ (k + 2))
      have z : (K.map ι).map q ^ (k + 2) = ⊥ := by rw [← Ideal.map_pow q]; exact Ideal.map_quotient_self _
      obtain ⟨θ, c, e, le⟩ := newton E M u m h q z fun x m => Ideal.mem_map_of_mem q (Ideal.mem_map_of_mem ι m)
      obtain ⟨w, w1, w2⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).1 (e y)
      refine ⟨w + y, add_sub_assoc w y _ ▸ add_mem w1 y1, Ideal.Quotient.eq_zero_iff_mem.1 (z.le (x := q _) ?_)⟩
      rw [map_mul, map_add, w2, sub_add_cancel, ← c, ← map_mul]
      exact Ideal.pow_le_pow_right (n := 2 * (k + 1)) (by omega) (by rw [pow_mul]; exact Ideal.le_comap_pow θ _ (Ideal.pow_right_mono le _ y2))
  obtain ⟨k, ar⟩ := Ideal.exists_pow_inf_eq_pow_smul (K.map ι) (R ∙ ι (C a))
  obtain ⟨y, y1, y2⟩ := key k
  have := (ar (k + 1) k.le_succ).le (x := ι (C a) * y) ⟨by simpa using y2, Ideal.mem_span_singleton.2 ⟨y, rfl⟩⟩
  rw [Nat.add_sub_cancel_left, pow_one] at this
  obtain ⟨c, hc, e : c * _ = _⟩ := Submodule.mem_smul_span_singleton.1 (Submodule.smul_mono le_rfl inf_le_right this)
  rw [show ι r = y - c + (c - (y - ι r)) by ring]
  exact Submodule.add_mem_sup (ArtinSoluble.FlatColon.mem (I := ⊥) (a := (C a : PS n A)) (fun x (e : _ = _) => mem_map_C fun d => an _ (by simpa using congrArg (coeff d) e))
    (by rw [Ideal.map_bot, Ideal.mem_bot]; linear_combination -e)) (sub_mem hc y1)

variable {f : A →+* U} {𝔭 : Ideal U} [pr : 𝔭.IsPrime]
theorem flat [IsCNL A] (h : Jacobian f 𝔭) {a r} {𝔞 : Ideal A} (an : ∀ x, a * x = 0 → x ∈ 𝔞) (z : f a * r = 0) : ∃ v ∉ 𝔭, v * r ∈ 𝔞.map f := by
  obtain ⟨n, π, E, u, s, c, hu, m, sq⟩ := split h
  obtain ⟨r, rfl⟩ := s r
  obtain ⟨v, hv, e⟩ := newton_ann E (𝔭.comap π).primeCompl (Localization.AtPrime (𝔭.comap π)) ⟨u, hu⟩ m sq an (r := r) (by simpa [c])
  refine ⟨π v, hv, ?_⟩
  rw [← map_mul, ← Ideal.mem_comap]
  exact sup_le (c := (𝔞.map f).comap π) (Ideal.map_le_iff_le_comap.2 fun x m => by simpa [c] using Ideal.mem_map_of_mem f m) (Ideal.ker_le_comap π) e

theorem loc_equiv (π : R →+* U) (s : Surjective π) {𝔮 J : Ideal R} [q : 𝔮.IsPrime] (e : 𝔮 = 𝔭.comap π) (l : J ≤ RingHom.ker π) (l' : RingHom.ker π ≤ sat J 𝔮) :
    Nonempty (Localization.AtPrime 𝔮 ⧸ J.map (algebraMap R (Localization.AtPrime 𝔮)) ≃+* Localization.AtPrime 𝔭) := by
  subst e
  refine ⟨(Ideal.quotEquivOfEq (le_antisymm ?_ fun x m => ?_)).trans (RingHom.quotientKerEquivOfSurjective (RingHom.surjectiveOnStalks_of_surjective s 𝔭 pr))⟩
  · exact Ideal.map_le_iff_le_comap.2 fun x m => by simp [show π x = 0 from l m]
  obtain ⟨x, t, rfl⟩ := IsLocalization.exists_mk'_eq (𝔭.comap π).primeCompl x
  rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at m
  obtain ⟨⟨v, hv⟩, m⟩ := m
  obtain ⟨v, rfl⟩ := s v
  obtain ⟨u, hu, m⟩ := sat_iff.1 (l' (x := v * x) (by simpa using m))
  exact (IsLocalization.mk'_mem_map_algebraMap_iff ..).2 ⟨u * v, q.mul_notMem hu hv, by rwa [mul_assoc]⟩

open TrivSqZeroExt in
theorem Der.loc (M : Submonoid A) [Algebra A R] [IsLocalization M R] (φ : R →+* S) {δ} (h : Der (φ.comp (algebraMap A R)) δ) : ∃ d, Der φ d ∧ ∀ a, d (algebraMap A R a) = δ a := by
  obtain ⟨g, g1, g2⟩ : ∃ g : A →+* DualNumber S, (∀ a, (g a).fst = φ (algebraMap A R a)) ∧ ∀ a, (g a).snd = δ a :=
    ⟨.mk' ⟨⟨fun a => inl (φ (algebraMap A R a)) + inr (δ a), by simp [show δ 1 = 0 by simpa using h.mul 1 1]⟩, fun a b => by ext <;> simp [h.mul, mul_comm]⟩
      fun a b => by ext <;> simp [h.add], fun _ => add_zero _, fun _ => zero_add _⟩
  obtain ⟨G, e⟩ : ∃ G : R →+* DualNumber S, ∀ a, G (algebraMap A R a) = g a :=
    ⟨_, IsLocalization.lift_eq (M := M) fun s => isUnit_iff_isUnit_fst.2 (g1 s ▸ (IsLocalization.map_units R s).map φ)⟩
  have f : ∀ x, (G x).fst = φ x := RingHom.congr_fun (IsLocalization.ringHom_ext M (j := (fstHom ℤ S S).toRingHom.comp G) (by ext; simp [e, g1]))
  exact ⟨fun x => (G x).snd, ⟨by simp, fun x y => by simp [f]; ring⟩, by simp [e, g2]⟩

theorem indep [Algebra A U] (R : Type) [CommRing R] [Algebra U R] [IsLocalization.AtPrime R 𝔭] [IsLocalRing R] {e : Fin n → U} (m : ∀ i, e i ∈ 𝔭)
    {d : Fin n → Derivation A U U} (det : (Matrix.of fun i k => d i (e k)).det ∉ 𝔭) : RegularLocalRings.Indep (algebraMap U R ∘ e) := by
  have z (x) : (residue R).comp (algebraMap U R) x = 0 ↔ x ∈ 𝔭 := (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔭 x)
  have ze (i) : residue R (algebraMap U R (e i)) = 0 := (z _).2 (m i)
  rw [← z, RingHom.map_det] at det
  refine ⟨fun i => (residue_eq_zero_iff _).1 (ze i), fun c h i => (residue_eq_zero_iff _).1 (congrFun (Matrix.eq_zero_of_mulVec_eq_zero det (v := residue R ∘ c) (funext fun i => ?_)) i)⟩
  obtain ⟨D, hD, q⟩ := (der_of (d i) _).loc 𝔭.primeCompl (residue R)
  rw [sq] at h
  have := Submodule.mul_induction_on (C := (D · = 0)) h (fun x a y b => by simp [hD.mul, (residue_eq_zero_iff _).2 a, (residue_eq_zero_iff _).2 b]) (by simp +contextual [hD.add])
  simp only [hD.sum, hD.mul, comp_apply, q, ze, zero_mul, add_zero] at this
  exact (dotProduct_comm ..).trans this

theorem regular [IsRegularLocalRing A] (h : Jacobian f 𝔭) : IsRegularLocalRing (Localization.AtPrime 𝔭) := by
  obtain ⟨n, c, π, e, d, s, -, z, le, det⟩ := h
  have := RegularLocalRings.isRegularRing (PS n A)
  have := (indep (𝔭 := 𝔭.comap π) (Localization.AtPrime (𝔭.comap π)) (by simp [z]) det).quotient
  rw [Set.range_comp, ← Ideal.map_span] at this
  exact .of_ringEquiv (loc_equiv (𝔭 := 𝔭) π s rfl (Ideal.span_le.2 (Set.range_subset_iff.2 z)) le).some

theorem exists_lt (h : (k + 1 : ℕ) ≤ 𝔭.height) : ∃ 𝔮 : Ideal U, 𝔮.IsPrime ∧ 𝔮 < 𝔭 ∧ k ≤ 𝔮.height := by
  by_contra! c
  exact absurd (Nat.cast_le.1 (h.trans (Ideal.height_le_iff.2 c))) (by omega)

theorem height_eq [IsNoetherianRing A] [IsNoetherianRing U]
    (gd : ∀ 𝔮 ≤ 𝔭, 𝔮.IsPrime → ∀ 𝔞 ≤ 𝔮.comap f, 𝔞.IsPrime → ∃ 𝔯 ≤ 𝔮, 𝔯.IsPrime ∧ 𝔯.comap f = 𝔞) : 𝔭.height = (𝔭.comap f).height + codim ((𝔭.comap f).map f) 𝔭 := by
  let _ := f.toAlgebra
  refine (Ideal.height_le_height_add_of_liesOver (𝔭.under A) 𝔭).antisymm (show (𝔭.comap f).height + codim ((𝔭.comap f).map f) 𝔭 ≤ _ from ?_)
  have a (k : ℕ) : ∀ 𝔮 ≤ 𝔭, 𝔮.IsPrime → k ≤ (𝔮.comap f).height → k ≤ 𝔮.height := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro 𝔮 l q h
      obtain ⟨𝔞, p, lt, h'⟩ := exists_lt h
      obtain ⟨𝔯, l', r, rfl⟩ := gd 𝔮 l q 𝔞 lt.le p
      exact (add_le_add (ih 𝔯 (l'.trans l) r h') (le_refl 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime (l'.lt_of_ne fun e => lt.ne (e ▸ rfl)))
  let π := Ideal.Quotient.mk ((𝔭.comap f).map f)
  have b (k : ℕ) : ∀ 𝔮 : Ideal _, 𝔮.IsPrime → 𝔮.comap π ≤ 𝔭 → k ≤ 𝔮.height → (𝔭.comap f).height + k ≤ (𝔮.comap π).height := by
    induction k with
    | zero =>
      intro 𝔮 q l _
      rw [Nat.cast_zero, add_zero]
      exact ENat.forall_natCast_le_iff_le.1 fun k h => a k _ l inferInstance (h.trans (Ideal.height_mono (Ideal.map_le_iff_le_comap.1 (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap π)))))
    | succ k ih =>
      intro 𝔮 q l h
      obtain ⟨𝔯, r, lt, h⟩ := exists_lt h
      replace lt : 𝔯.comap π < 𝔮.comap π := (Ideal.orderEmbeddingOfSurjective π Ideal.Quotient.mk_surjective).strictMono lt
      rw [Nat.cast_succ, ← add_assoc]
      exact (add_le_add (ih 𝔯 r (lt.le.trans l) h) le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)
  have q : (𝔭.map π).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime Ideal.map_comap_le
  have e : (𝔭.map π).comap π = 𝔭 := Ideal.comap_map_mk Ideal.map_comap_le
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top q.ne_top)
  have := b k _ q e.le hk.le
  rwa [e, hk] at this

theorem noeth_inf (I J : Ideal R) [IsNoetherianRing (R ⧸ I)] [IsNoetherianRing (R ⧸ J)] : IsNoetherianRing (R ⧸ I ⊓ J) := by
  have (I : Ideal R) [h : IsNoetherianRing (R ⧸ I)] : IsNoetherian R (R ⧸ I) :=
    (LinearMap.isNoetherian_iff_of_bijective (σ := Ideal.Quotient.mk I) ⟨.id (R ⧸ I), fun a b => Algebra.smul_def a b⟩ bijective_id).2 h
  have := isNoetherian_of_linearEquiv (I.mkQ.prod J.mkQ).quotKerEquivRange.symm
  rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ] at this
  exact isNoetherian_of_tower R this

end ArtinAllFields.EF.Smo
