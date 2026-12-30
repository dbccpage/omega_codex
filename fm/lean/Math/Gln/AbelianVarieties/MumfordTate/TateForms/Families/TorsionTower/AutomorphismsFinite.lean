import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] {n g N : ℕ} {c : TowerCoefficients ι g A} {Z Z' : Tab n ι g A} {ζ : A}

theorem exists_map_jet_ne_zero_of_unimodular {F : Type} [Field F] (φ : A →+* F) (hu : Uni ⊤ Z) (p : Fin n → ℤ) : ∃ i, φ (Z p i 0) ≠ 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨r, -, hr⟩ := hu p
  have h1 := congrArg φ hr
  rw [map_sum, map_one] at h1
  have h2 : ∑ i, φ (r i * Z p i 0) = 0 := Finset.sum_eq_zero fun i _ => by rw [map_mul, hc i, mul_zero]
  rw [h2] at h1
  exact zero_ne_one h1

theorem proportional_origin_sub_of_proportional {F : Type} [Field F] (φ : A →+* F) {M : ℕ} (h : Rel c M Z) (hu : Uni ⊤ Z)
    {m m' : Fin n → ℤ} {a : F} (e : ∀ i, φ (Z m i 0) = a * φ (Z m' i 0)) :
    ∃ b : F, ∀ j, φ (Z (m - m') j 0) = b * φ (Z 0 j 0) := by
  obtain ⟨i, hi⟩ := exists_map_jet_ne_zero_of_unimodular φ hu (m + m')
  have key : ∀ j, φ (Z (m + m') i 0) * φ (Z (m - m') j 0) = a ^ 2 * (φ (Z (m' + m') i 0) * φ (Z 0 j 0)) := by
    intro j
    have e1 := congrArg φ (h.add m m' i j)
    have e0 := congrArg φ (h.add m' m' i j)
    rw [sub_self] at e0
    simp only [map_mul, map_sum] at e1 e0
    rw [e1, e0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [e p.1, e p.2.1]
    ring
  refine ⟨a ^ 2 * φ (Z (m' + m') i 0) / φ (Z (m + m') i 0), fun j => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination key j

theorem proportional_origin_add {F : Type} [Field F] (φ : A →+* F) {M : ℕ} (h : Rel c M Z) (hu : Uni ⊤ Z) {u v : Fin n → ℤ}
    (hu' : ∃ b : F, ∀ j, φ (Z u j 0) = b * φ (Z 0 j 0)) (hv : ∃ b : F, ∀ j, φ (Z v j 0) = b * φ (Z 0 j 0)) :
    ∃ b : F, ∀ j, φ (Z (v + u) j 0) = b * φ (Z 0 j 0) := by
  obtain ⟨bu, hbu⟩ := hu'
  obtain ⟨bv, hbv⟩ := hv
  obtain ⟨j, hj⟩ := exists_map_jet_ne_zero_of_unimodular φ hu (v - u)
  have key : ∀ i, φ (Z (v + u) i 0) * φ (Z (v - u) j 0) = (bv ^ 2 * bu ^ 2) * (φ (Z 0 i 0) * φ (Z 0 j 0)) := by
    intro i
    have e1 := congrArg φ (h.add v u i j)
    have e0 := congrArg φ (h.add 0 0 i j)
    rw [add_zero, sub_zero] at e0
    simp only [map_mul, map_sum] at e1 e0
    rw [e1, e0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hbv p.1, hbv p.2.1, hbu p.2.2.1, hbu p.2.2.2]
    ring
  refine ⟨bv ^ 2 * bu ^ 2 * φ (Z 0 j 0) / φ (Z (v - u) j 0), fun i => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination key i

theorem proportional_origin_nsmul {F : Type} [Field F] (φ : A →+* F) {M : ℕ} (h : Rel c M Z) (hu : Uni ⊤ Z) {u : Fin n → ℤ}
    (hP : ∃ b : F, ∀ j, φ (Z u j 0) = b * φ (Z 0 j 0)) (k : ℕ) :
    ∃ b : F, ∀ j, φ (Z (k • u) j 0) = b * φ (Z 0 j 0) := by
  induction k with
  | zero => exact ⟨1, fun j => by simp⟩
  | succ k ih =>
    have hs : (k + 1) • u = k • u + u := succ_nsmul u k
    rw [hs]
    exact proportional_origin_add φ h hu hP ih

theorem Rel.sep {l ν : ℕ} (h : Rel c (l ^ ν) Z) (hu : Uni ⊤ Z) (ha : Apt ⊤ l (l ^ ν) Z) {F : Type} [Field F] (φ : A →+* F)
    {m m' : Fin n → ℤ} {a : F} (e : ∀ i, φ (Z m i 0) = a * φ (Z m' i 0)) (s) : (m s : ZMod (l ^ ν)) = m' s := by
  classical
  have hP := proportional_origin_sub_of_proportional φ h hu e
  have hdiv : ∀ s, ((l ^ ν : ℕ) : ℤ) ∣ (m - m') s := by
    by_contra hc
    have ex : ∃ j, ∀ s, ((l ^ ν : ℕ) : ℤ) ∣ (l : ℤ) ^ j * (m - m') s :=
      ⟨ν, fun s => ⟨(m - m') s, by push_cast; ring⟩⟩
    have h0 : Nat.find ex ≠ 0 := by
      intro h0
      have h2 := Nat.find_spec ex
      rw [h0] at h2
      exact hc fun s => by simpa using h2 s
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hspec := Nat.find_spec ex
    rw [hk] at hspec
    have hmin := Nat.find_min ex (show k < Nat.find ex by omega)
    have hw : ∀ s, ((l ^ k) • (m - m')) s = (l : ℤ) ^ k * (m - m') s := fun s => by simp [nsmul_eq_mul]
    obtain ⟨r, -, hr⟩ := ha ((l ^ k) • (m - m'))
      (fun s => by
        have h2 := hspec s
        rw [hw, ← mul_assoc, ← pow_succ']
        exact h2)
      (fun hall => hmin fun s => by
        have h2 := hall s
        rw [hw] at h2
        exact h2)
    obtain ⟨b, hb⟩ := proportional_origin_nsmul φ h hu hP (l ^ k)
    have h1 : φ (∑ s, r s * (Z ((l ^ k) • (m - m')) s.1 0 * Z 0 s.2 0 - Z ((l ^ k) • (m - m')) s.2 0 * Z 0 s.1 0)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [map_mul, map_sub, map_mul, map_mul, hb, hb]
      ring
    rw [hr, map_one] at h1
    exact one_ne_zero h1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h3 := dvd_neg.mpr (hdiv s)
  rwa [Pi.sub_apply, neg_sub] at h3

theorem root_one [IsDomain A] [Nontrivial B] (φ : A →+* B) (hN : IsUnit (N : A)) {x : A} (hx : x ^ N = 1) (e : φ x = 1) :
    x = 1 := by
  by_contra hx1
  have hs : ∑ i ∈ Finset.range N, x ^ i = 0 := by
    have h1 := mul_geom_sum x N
    rw [hx, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hx1)
  have h2 := congrArg φ hs
  rw [map_sum, map_zero] at h2
  simp only [map_pow, e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have hu := hN.map φ
  rw [map_natCast, h2] at hu
  exact not_isUnit_zero hu

theorem conj_hom (G : Subgroup (A ≃+* A)) [Finite G] {F : Type} [Field F] (φ φ' : A →+* F)
    (e : ∀ f, (∀ σ ∈ G, σ f = f) → φ' f = φ f) : ∃ σ ∈ G, ∀ f, φ' f = φ (σ f) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  by_contra hne
  push_neg at hne
  choose f hf using fun τ : G => hne τ.1 τ.2
  obtain ⟨idx, hidx⟩ : ∃ idx : G → ℕ, Function.Injective idx :=
    ⟨fun τ => (Fintype.equivFin G τ : ℕ), fun a b h => (Fintype.equivFin G).injective (Fin.ext h)⟩
  obtain ⟨P, hPc⟩ : ∃ P : Polynomial A, ∀ τ : G, P.coeff (idx τ) = f τ := by
    refine ⟨∑ σ : G, Polynomial.C (f σ) * Polynomial.X ^ idx σ, fun τ => ?_⟩
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single τ]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro σ _ hσ
      rw [Polynomial.coeff_C_mul_X_pow, if_neg fun h => hσ (hidx h).symm]
    · intro h
      exact absurd (Finset.mem_univ τ) h
  have hMM : ∀ σ τ : G, (P.map (τ.1 : A →+* A)).map (σ.1 : A →+* A) = P.map ((σ * τ).1 : A →+* A) := by
    intro σ τ
    ext k
    simp only [Polynomial.coeff_map]
    rfl
  set Q : Polynomial (Polynomial A) := ∏ τ : G, (Polynomial.X - Polynomial.C (P.map (τ.1 : A →+* A))) with hQ_def
  have hinv : ∀ σ : G, Q.map (Polynomial.mapRingHom (σ.1 : A →+* A)) = Q := by
    intro σ
    rw [hQ_def, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.coe_mapRingHom, hMM]
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  have hQφ : Q.map (Polynomial.mapRingHom φ') = Q.map (Polynomial.mapRingHom φ) := by
    ext k j
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    apply e
    intro σ hσ
    have h1 := congrArg (fun q => (Polynomial.coeff q k).coeff j) (hinv ⟨σ, hσ⟩)
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom] at h1
    exact h1
  have h1P : P.map ((1 : G).1 : A →+* A) = P := by
    ext k
    simp only [Polynomial.coeff_map]
    rfl
  have hQ0 : Q.eval P = 0 := by
    rw [hQ_def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G))
      (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h1P, sub_self])
  have h3 : (Q.map (Polynomial.mapRingHom φ')).eval (Polynomial.mapRingHom φ' P) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, hQ0, map_zero]
  rw [hQφ, hQ_def, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h3
  obtain ⟨τ, -, hτ⟩ := h3
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero, Polynomial.coe_mapRingHom] at hτ
  have h5 := congrArg (fun q => Polynomial.coeff q (idx τ)) hτ
  simp only [Polynomial.coeff_map, hPc] at h5
  exact hf τ h5

theorem aut_finite [IsDomain A] (R : Subring A) (t : Set A) (ht : t.Finite) (gen : Subring.closure (R ∪ t) = ⊤)
    (int : ∀ x ∈ t, IsIntegral R x) : {s : A ≃+* A | ∀ x ∈ R, s x = x}.Finite := by
  classical
  haveI : Finite t := ht.to_subtype
  have hint : ∀ x : t, ∃ p : Polynomial R, p.Monic ∧ p.eval₂ (algebraMap R A) x = 0 := fun x => int x.1 x.2
  choose p hpm hp using hint
  have hfin : ∀ x : t, {y : A | (p x).eval₂ (algebraMap R A) y = 0}.Finite := by
    intro x
    have hq : (p x).map (algebraMap R A) ≠ 0 := ((hpm x).map _).ne_zero
    refine (((p x).map (algebraMap R A)).roots.toFinset.finite_toSet).subset fun y hy => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hy
  refine Set.Finite.of_finite_image (f := fun (s : A ≃+* A) (x : t) => s x) ((Set.Finite.pi hfin).subset ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hs0 : ∀ x ∈ R, s x = x := hs
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    intro x
    have hc : (s : A →+* A).comp (algebraMap R A) = algebraMap R A := by
      ext r
      exact hs0 r r.2
    have h1 := congrArg (s : A →+* A) (hp x)
    rw [Polynomial.hom_eval₂, hc, map_zero] at h1
    exact h1
  · intro s hs s' hs' hss
    have hs0 : ∀ x ∈ R, s x = x := hs
    have hs0' : ∀ x ∈ R, s' x = x := hs'
    have hss' : ∀ x ∈ t, s x = s' x := fun x hx => congrFun hss ⟨x, hx⟩
    have hst : (s : A →+* A) = s' := RingHom.eq_of_eqOn_set_dense gen (fun x hx => by
      rcases hx with hx | hx
      · exact (hs0 x hx).trans (hs0' x hx).symm
      · exact hss' x hx)
    exact RingEquiv.ext fun x => RingHom.congr_fun hst x

end MumfordTateTateForms.LG
