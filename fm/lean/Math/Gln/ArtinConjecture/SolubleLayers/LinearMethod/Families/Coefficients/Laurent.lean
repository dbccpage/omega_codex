import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
noncomputable section
namespace ArtinSoluble.L.Fam.LaurentCoefficients
open IsLocalRing Filter Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {G A R : Type} [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G] (E : Edge p G)
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [PComplete p R] [IsAdicComplete (maximalIdeal R) R]

theorem eq_of_pow {a b : A} (h : ∀ k : ℕ, a - b ∈ maximalIdeal A ^ k) : a = b :=
  sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top).le (Ideal.mem_iInf.2 h))

theorem coeff_mul {S : Type} [CommRing S] [IsNoetherianRing S] {I : Ideal S} {T : S} {j : A →+* S} (K : Bdry.Coord I T j) (n s x) :
    K.coeff n (algebraMap S _ (j s) * x) = s * K.coeff n x := by
  revert x
  refine Bdry.eq_of_terms (maximalIdeal A) _ _ (fun k x y h => ?_) (fun k x y h => ?_) fun a i => ?_
  · rw [← map_sub, ← mul_sub]; exact K.coeff_mem (Ideal.mul_mem_left _ _ h) n
  · rw [← mul_sub, ← map_sub]; exact Ideal.mul_mem_left _ _ (K.coeff_mem h n)
  rw [← mul_assoc, ← map_mul, K.coeff_term, K.coeff_term]
  simp [Bdry.Coord.co, K.Φ_j]

theorem coeff_small {S : Type} [CommRing S] [IsNoetherianRing S] {I : Ideal S} {T : S} {j : A →+* S} (K : Bdry.Coord I T j) (n : ℤ) (k : ℕ) (y) :
    ∃ N : ℕ, ∀ a ∈ (.span {T} ⊔ I) ^ N, K.coeff n (algebraMap S _ a * y) ∈ maximalIdeal A ^ k := by
  obtain ⟨b, i, h⟩ := Bdry.approx y k
  have z (M : ℕ) (a) : ∀ n < (M : ℤ), K.co n (T ^ M * a) = 0 := by
    induction M with
    | zero => exact fun n h => K.co_neg h _
    | succ M ih => intro n h; rw [pow_succ', mul_assoc, ← sub_add_cancel n 1, K.co_T_mul, ih _ (by omega)]
  obtain ⟨M, lt⟩ := exists_nat_gt (n + i)
  refine ⟨M + k, fun a m => ?_⟩
  have := Ideal.sup_pow_add_le_pow_sup_pow m
  rw [Ideal.span_singleton_pow] at this
  obtain ⟨c, d, m, e⟩ := Ideal.mem_span_singleton_sup.1 this
  have := K.coeff_mem (Ideal.mul_mem_left _ (algebraMap S _ a) h) n
  rw [mul_sub, map_sub, ← mul_assoc, ← map_mul, K.coeff_term] at this
  refine (Submodule.sub_mem_iff_left _ ?_).1 this
  rw [← e, add_mul, map_add, mul_comm c, mul_assoc, z _ _ _ lt, zero_add]
  exact K.co_mem (Ideal.mul_mem_right _ _ m) _

variable (p A) in
include hp hG in
theorem proj_small (U : OpenSubgroup G) (k : ℕ) : ∃ N : ℕ, ∀ a ∈ maximalIdeal (Iwasawa A G) ^ N, ∀ g, (proj U a).coeff g ∈ maximalIdeal A ^ k := by
  let J := RingHom.ker ((proj U).toRingHom.comp (mapCoeff G (Ideal.Quotient.mk (maximalIdeal A ^ k))))
  have c : ∀ a ∈ maximalIdeal A, algebraMap A _ a ∈ J.radical := fun a m => ⟨k, by
    rw [← map_pow, RingHom.mem_ker, RingHom.comp_apply, mapCoeff_algebraMap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow m k)]; simp⟩
  have : maximalIdeal (Iwasawa A G) ≤ J.radical := by
    rw [Iwasawa.maximalIdeal_eq (p := p)]
    refine sup_le (Ideal.map_le_iff_le_comap.2 c) (augIdeal_le.2 fun g _ => ?_)
    obtain ⟨n, m⟩ := hG.pow_mem U g
    obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.1 (of A g - 1) 1 n
    refine Ideal.mem_radical_of_pow_mem (m := p ^ n) ?_
    rw [show (of A g - 1) ^ p ^ n = of A (g ^ p ^ n) - of A 1 - algebraMap A _ p * ((of A g - 1) * r) by
      rw [sub_add_cancel, one_pow] at e; rw [map_pow, e, map_one, map_natCast]; ring]
    refine sub_mem (Ideal.le_radical ((RingHom.sub_mem_ker_iff _).2 ?_)) (Ideal.mul_mem_right _ _ (c _ (PComplete.mem_maximalIdeal p A)))
    show proj U (mapCoeff _ _ _) = proj U (mapCoeff _ _ _)
    rw [proj_mapCoeff, proj_mapCoeff, proj_of, proj_of, (QuotientGroup.eq_one_iff _).2 m]; rfl
  refine (Ideal.exists_pow_le_of_le_radical_of_fg this (Ideal.fg_of_isNoetherianRing _)).imp fun N h a m g => ?_
  simpa [Ideal.Quotient.eq_zero_iff_mem] using congrArg (·.coeff g) (RingHom.mem_ker.1 (h m))

variable (G) in
structure Idx where
  n : ℤ
  U : OpenSubgroup G
  g : G ⧸ U.toSubgroup

variable (A) in
def co (n : ℤ) : E.𝔸 A →+ Iwasawa A G :=
  .mk' (fun x => push A E.top.incl₀ ((E.top.coord A rfl).coeff n (Edge.map E.isHom_top (.id A) x))) fun _ _ => by simp only [map_add]

theorem co_mul (n s x) : co A E n (algebraMap _ _ (push A E.top.incl₀ s) * x) = push A E.top.incl₀ s * co A E n x := by
  simpa [co] using congrArg (push A E.top.incl₀) (coeff_mul (E.top.coord A rfl) n s (Edge.map E.isHom_top (.id A) x))

variable (i : Idx G)

variable (A) in
def cf : E.𝔸 A →ₗ[A] A where
  toFun x := (proj i.U (co A E i.n x)).coeff i.g
  map_add' _ _ := by simp
  map_smul' a x := by
    have := co_mul E i.n (algebraMap A _ a) x
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def] at this
    simp [this]

theorem laurentCoeff_apply (x) : cf A E i x = (proj i.U (co A E i.n x)).coeff i.g := rfl

theorem laurentCoeff_univ_mul (x) {g} (h : g ∈ i.U) (e : E.ℓ g = 1) : cf A E i ((E.univ A g).1 * x) = cf A E i x := by
  have := co_mul E i.n (of A ⟨g, trivial, e⟩) x
  rw [push_of, Edge.incl₀_apply] at this
  rw [laurentCoeff_apply, E.coe_univ A, this, map_mul, proj_of, (QuotientGroup.eq_one_iff _).2 h, ← MonoidAlgebra.one_def, one_mul, laurentCoeff_apply]

theorem laurentCoeff_specialisation (f : A →+* R) [IsLocalHom f] (x) : cf R E i (E.spec f x) = f (cf A E i x) := by
  simp only [laurentCoeff_apply, co, AddMonoidHom.mk'_apply]
  rw [← Edge.spec_map, (E.top.coord A rfl).coeff_map (E.top.coord R rfl) (E.top.extends_spec f) (mapCoeff _ f) (by simp) (by simp [push_mapCoeff])]
  simp [push_mapCoeff]

theorem ext_of_laurentCoeff {x y : E.𝔸 A} (h : ∀ i, cf A E i x = cf A E i y) : x = y := by
  refine Edge.map_id_injective A E.isHom_top (sub_eq_zero.1 ((E.top.coord A rfl).eq_zero fun n => ?_))
  rw [map_sub, sub_eq_zero]
  refine push_injective (p := p) (φ := E.top.incl₀) Subtype.val_injective (Iwasawa.ext fun U => ?_)
  ext g
  exact h ⟨n, U, g⟩

theorem mem_iff {J : Ideal A} {x : E.𝔸 A} : x ∈ J.map (algebraMap A _) ↔ ∀ i, cf A E i x ∈ J := by
  obtain rfl | ne := eq_or_ne J ⊤
  · simp [Ideal.map_top]
  have := Ideal.Quotient.nontrivial_iff.2 ne
  obtain ⟨S, _, _, _, _, _, π, _, g, _, inj, e⟩ := Edge.exists_image p (Ideal.Quotient.mk J)
  have : RingHom.ker π = J := by rw [← RingHom.ker_comp_of_injective π inj, ← e, Ideal.mk_ker]
  simp only [← this, ← E.ker_spec, RingHom.mem_ker, ← laurentCoeff_specialisation]
  exact ⟨fun h => by simp [h], fun h => ext_of_laurentCoeff E (by simp [h])⟩

variable (A)

theorem exists_cf_mem_maximalIdeal_pow (k : ℕ) : ∃ N : ℕ, ∀ x, (E.top.coord A rfl).coeff i.n (Edge.map E.isHom_top (.id A) x) ∈ maximalIdeal _ ^ N →
    cf A E i x ∈ maximalIdeal A ^ k := by
  refine (proj_small p A i.U k).imp fun N h x m => h _ (Ideal.le_comap_pow (push A E.top.incl₀) N (Ideal.pow_right_mono ?_ N m)) _
  exact fun a m u => m (isUnit_of_map_unit _ _ u)

theorem eventually_cf_mem_maximalIdeal_pow (k : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ x ∈ E.𝕀 A ^ N, cf A E i x ∈ maximalIdeal A ^ k := by
  obtain ⟨N, h⟩ := exists_cf_mem_maximalIdeal_pow A E i k
  filter_upwards [eventually_ge_atTop N] with M le x m
  refine h x (Bdry.Coord.coeff_mem _ (Ideal.le_comap_pow _ N (Ideal.pow_right_mono ?_ N (Ideal.pow_le_pow_right le m))) _)
  refine Ideal.map_le_iff_le_comap.2 fun a m => ?_
  rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]
  exact Ideal.mem_map_of_mem _ (E.isHom_top.I_le (.id A) m)

theorem cf_sub_riemannSum_mem (y : E.𝔸 A) (k : ℕ) : ∀ᶠ U : OpenSubgroup G in atBot, ∀ [Fintype (G ⧸ U.toSubgroup)] (a : Iwasawa A G),
    cf A E i (algebraMap _ _ a * y) - ∑ g, (proj U a).coeff g * cf A E i (algebraMap _ _ (of A g.out) * y) ∈ maximalIdeal A ^ k := by
  classical
  obtain ⟨N, h⟩ := exists_cf_mem_maximalIdeal_pow A E i k
  obtain ⟨M, s⟩ := coeff_small (E.top.coord A rfl) i.n N (Edge.map E.isHom_top (.id A) y)
  obtain ⟨V, hV⟩ := AdicCont.of_sub_one_mem (χ := univChar A G) (Ideal.mem_sup_right (E.top.natCast_mem_I A))
    (fun g => E.top.of_sub_one_mem_sup A (d := g) trivial) M
  filter_upwards [eventually_le_atBot V] with U le _ a
  have key (a : Iwasawa A G) (z : proj U a = 0) : cf A E i (a • y) ∈ maximalIdeal A ^ k :=
    h _ (by simpa [Algebra.smul_def] using s a (augIdeal_le.2 (fun g m => hV g (le m)) ((ker_proj (p := p) U).le z)))
  simpa [← Algebra.smul_def, sub_smul, Finset.sum_smul] using key (a - ∑ g, (proj U a).coeff g • of A g.out)
    (by ext g; simp [Finsupp.single_apply])

variable {A} (l : (ℕ → A) →+* R) [IsLocalHom (l.comp (Pi.constRingHom ℕ A))] [IsPrincipalIdealRing A]

theorem lim_mem {k : ℕ} {a b : ℕ → A} (h : ∀ j, a j - b j ∈ maximalIdeal A ^ k) : l a - l b ∈ maximalIdeal R ^ k := by
  have := Submodule.IsPrincipal.generator_mem (maximalIdeal A ^ k)
  rw [← map_sub]
  exact Ideal.mem_of_dvd _ (map_dvd l (pi_dvd_iff.2 fun j => (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 (h j)))
    (Ideal.le_comap_pow (l.comp (Pi.constRingHom ℕ A)) k (Ideal.pow_right_mono (map_nonunit _) k this))

theorem laurentCoeff_limit {a : ℕ → Iwasawa A G} {b : Iwasawa R G} (h : ∀ U g, (proj U b).coeff g = l fun j => (proj U (a j)).coeff g) (n : ℕ) :
    cf R E i (algebraMap _ _ b * Bdry.inv _ _ ^ n) = l fun j => cf A E i (algebraMap _ _ (a j) * Bdry.inv _ _ ^ n) := eq_of_pow fun k => by
  obtain ⟨U, hA, hR⟩ := ((cf_sub_riemannSum_mem A E i (Bdry.inv _ _ ^ n) k).and (cf_sub_riemannSum_mem R E i (Bdry.inv _ _ ^ n) k)).exists
  have := hG.2; have := hG.3
  let _ := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [← Ideal.Quotient.eq, Ideal.Quotient.eq.2 (hR b), Ideal.Quotient.eq.2 (lim_mem l fun j => hA (a j)), ← Finset.sum_fn, map_sum l]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  rw [h, ← mapCoeff_of (l.comp (Pi.constRingHom ℕ A)), ← E.spec_term, laurentCoeff_specialisation]
  exact (map_mul l _ _).symm

theorem laurentCoeff_limit₂ {c m : ℕ} {x : ℕ → E.𝔸 A} {y : E.𝔸 R} {a : ℕ → ℕ → Iwasawa A G} {b} (hx : ∀ j, Bdry.HasExp c m (x j) (a j)) (hy : Bdry.HasExp c m y b)
    (h : ∀ k U g, (proj U (b k)).coeff g = l fun j => (proj U (a j k)).coeff g) : cf R E i y = l fun j => cf A E i (x j) := eq_of_pow fun k => by
  obtain ⟨N, hA, hR⟩ := ((eventually_cf_mem_maximalIdeal_pow A E i k).and (eventually_cf_mem_maximalIdeal_pow R E i k)).exists
  have hA := fun j => hA _ ((hx j).2 N)
  have hR := hR _ (hy.2 N)
  simp only [map_sub, map_sum, laurentCoeff_limit E i l (h _)] at hA hR
  rw [← Ideal.Quotient.eq, Ideal.Quotient.eq.2 hR, Ideal.Quotient.eq.2 (lim_mem l hA), ← Finset.sum_fn, map_sum l]

end ArtinSoluble.L.Fam.LaurentCoefficients
