import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ModuleMeasures
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.MeasureNonZeroDivisors
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa MC Function CancellationLemmas₂
variable {p : ℕ} [Fact p.Prime] {B R K K' G : Type} [CommRing B] [IsCNL B] [CommRing R] [CommGroup G] [TopologicalSpace G] {N : Subgroup G}

variable (N) in
def Ind (a : OpenSubgroup G → G → ℤ → R) : Prop := ∀ (ι : Type) [Fintype ι] (δ : ι → G), (∃ V : OpenSubgroup G, N ≤ V.toSubgroup ∧ Injective fun i => (δ i : G ⧸ V.toSubgroup)) →
  ∃ c : ι → {U : OpenSubgroup G // N ≤ U.toSubgroup} × G × ℤ, (Matrix.of fun l i => a (c l).1 ((δ i)⁻¹ * (c l).2.1) (c l).2.2).det ≠ 0

variable {a : OpenSubgroup G → G → ℤ → K} {a' : OpenSubgroup G → G → ℤ → K'} {r : OpenSubgroup G → G → ℤ → R}

theorem Ind.transfer [CommRing K] [CommRing K'] (h : Ind N a') (f : R →+* K) (f' : R →+* K') (le : ∀ x, f x = 0 → f' x = 0)
    (e : ∀ U g k, ∃ x, a U g k = f x ∧ a' U g k = f' x) : Ind N a := fun ι _ δ d => (h ι δ d).imp fun c => mt <| by
  choose r e e' using e
  have := le (Matrix.of fun l i => r (c l).1 ((δ i)⁻¹ * (c l).2.1) (c l).2.2).det
  rw [f.map_det, f'.map_det] at this
  simp only [e, e']; exact this

theorem ind_congr [CommRing K] [IsDomain K] {φ : R →+* K} (inj : Injective φ) {x} (ne : x ≠ 0) (e : ∀ U g k, φ (r U g k) = x * a U g k) : Ind N r ↔ Ind N a := by
  refine forall₄_congr fun ι _ δ _ => exists_congr fun c => ?_
  rw [← map_ne_zero_iff φ inj, φ.map_det, show φ.mapMatrix (.of fun l i => r (c l).1 ((δ i)⁻¹ * (c l).2.1) (c l).2.2) =
    x • Matrix.of fun l i => a (c l).1 ((δ i)⁻¹ * (c l).2.1) (c l).2.2 from Matrix.ext fun _ _ => e _ _ _, Matrix.det_smul]
  exact mul_ne_zero_iff_left (pow_ne_zero _ ne)

theorem Ind.gen [Field K] [Field K'] (h : Ind N a') {s : R →+* K} {s' : R →+* K'} (le : RingHom.ker s ≤ RingHom.ker s')
    (e : ∀ U g k, ∃ x c, s' c ≠ 0 ∧ s c * a U g k = s x ∧ s' c * a' U g k = s' x) : Ind N a := by
  have := RingHom.ker_isPrime s'
  have u (c : (RingHom.ker s').primeCompl) : IsUnit (s c) := Ne.isUnit fun z => c.2 (le z)
  have u' (c : (RingHom.ker s').primeCompl) : IsUnit (s' c) := Ne.isUnit c.2
  refine h.transfer (R := Localization.AtPrime (RingHom.ker s')) (IsLocalization.lift u) (IsLocalization.lift u') (fun x => ?_) fun U g k => ?_
  · obtain ⟨x, c, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker s').primeCompl x
    simp only [IsLocalization.lift_mk'_spec, mul_zero]; exact @le x
  · obtain ⟨x, c, ne, e, e'⟩ := e U g k
    exact ⟨_, ((IsLocalization.lift_mk'_spec u x _ ⟨c, ne⟩).2 e.symm).symm, ((IsLocalization.lift_mk'_spec u' x _ ⟨c, ne⟩).2 e'.symm).symm⟩

theorem Ind.ne (h : Ind N r) : ∃ U g k, N ≤ U.toSubgroup ∧ r U g k ≠ 0 := by
  obtain ⟨c, ne⟩ := h Unit 1 ⟨⊤, le_top, injective_of_subsingleton _⟩
  exact ⟨_, _, _, (c ()).1.2, fun z => ne ((@Matrix.det_unique _ _ _ _ (_) _ _).trans z)⟩

theorem co_of (δ : G) (μ : 𝔸 B G) (U g k) : co (of _ δ * μ) U g k = co μ U (δ⁻¹ * g) k := by simp [co]

theorem co_zero (U g k) : co (0 : 𝔸 B G) U g k = 0 := (MC.BoundaryRing₂.cf U _ k).map_zero

theorem co_trans {ι : Type} [Fintype ι] (c : ι → B) (δ : ι → G) (μ : 𝔸 B G) (U g k) :
    co ((∑ i, algebraMap B _ (c i) * of _ (δ i)) * μ) U g k = ∑ i, c i * co μ U ((δ i)⁻¹ * g) k := by
  simp only [Finset.sum_mul, co_sum, mul_assoc, co_smul, co_of]

theorem ind_of_noDiv [IsDomain B] {μ : 𝔸 B G} (h : NoDiv N ⊥ μ) : Ind N (co μ) := by
  refine (ind_congr (IsFractionRing.injective B (FractionRing B)) one_ne_zero fun _ _ _ => (one_mul _).symm).2 fun ι _ δ ⟨V, le, inj⟩ => ?_
  let v (i) (c : {U : OpenSubgroup G // N ≤ U.toSubgroup} × G × ℤ) := algebraMap B (FractionRing B) (co μ c.1 ((δ i)⁻¹ * c.2.1) c.2.2)
  have h : LinearIndependent (FractionRing B) v := (LinearIndependent.iff_fractionRing B _).1 <| Fintype.linearIndependent_iff.2 fun c z i => by
    have := h (∑ i, algebraMap B _ (c i) * of _ (δ i)) (fun U g k l => IsFractionRing.injective B (FractionRing B) (by
      rw [mul_comm, co_trans]; simpa [v, Algebra.smul_def] using congrFun z (⟨U, l⟩, g, k))) V (δ i) 0 le
    have e (j) : co (of _ (δ j) : 𝔸 B G) V (δ i) 0 = if j = i then 1 else 0 := by
      split_ifs with q
      · simpa [co, q] using 𝕆.coeff_of (R := B) 0 1
      · simpa [co, inj.ne q] using 𝕆.coeff_of (R := B) 0 0
    simpa [co_sum, co_smul, e] using this
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' (FractionRing B) (flip v)
  have e := (Pi.basisFun (FractionRing B) ι).indexEquiv (.mk li (s.trans (span_flip_eq_top_iff_linearIndependent.2 h)).ge)
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero⟩

theorem branches {Δ : Type} [CommGroup Δ] [Fintype Δ] [IsDomain B] [CharZero B] [HasEnoughRootsOfUnity B (Monoid.exponent Δ)] (j : B →+* R) (o : Δ →* R)
    (pr : ∀ χ : Δ →* Bˣ, (Ideal.span (Set.range fun δ => j (χ δ) * o δ - 1)).IsPrime) {μ ν : R} (ne : ∀ χ : Δ →* Bˣ, (∑ δ, j (χ δ) * o δ) * μ ≠ 0) (z : μ * ν = 0) :
    ∃ c ≠ 0, j c * ν = 0 := by
  have : Fintype (Δ →* Bˣ) := .ofEquiv _ (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ B).some.symm.toEquiv
  have kill (χ : Δ →* Bˣ) : Ideal.span (Set.range fun δ => j (χ δ) * o δ - 1) ≤ LinearMap.ker (LinearMap.mulLeft R (∑ δ, j (χ δ) * o δ)) := by
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun d => ?_)
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_sub_one, sub_eq_zero, Finset.sum_mul]
    exact Fintype.sum_equiv (.mulRight d) _ _ fun δ => by simp [mul_mul_mul_comm]
  have : ∑ χ : Δ →* Bˣ, (∑ δ, j (χ δ) * o δ) * ν = 0 := Finset.sum_eq_zero fun χ _ => kill χ (((pr χ).mem_or_mem_of_mul_eq_zero z).resolve_left fun m => ne χ (kill χ m))
  rw [← Finset.sum_mul, Finset.sum_comm, Fintype.sum_eq_single 1] at this
  · exact ⟨Fintype.card (Δ →* Bˣ), by simp, by simpa using this⟩
  intro δ n
  obtain ⟨χ, h⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ B n
  have : ∑ χ : Δ →* Bˣ, (χ δ).1 = 0 := sum_hom_units_eq_zero ((Units.coeHom B).comp (MonoidHom.eval δ)) fun e => h (Units.ext (DFunLike.congr_fun e χ))
  rw [← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]

variable [IsFiniteZpModule p G]

theorem prime_tors [IsDomain R] [PComplete p R] : (augIdeal R (CommGroup.torsion G : Set G)).IsPrime := by
  obtain ⟨n, q, -, -, h⟩ := IsFiniteZpModule.exists_torus (p := p) G
  rw [show (CommGroup.torsion G : Set G) = {g | q g = 1} from Set.ext h, ← ker_push (p := p)]
  exact RingHom.ker_isPrime _

theorem prime_branch [IsDomain R] [PComplete p R] (χ : CommGroup.torsion G →* Rˣ) : (Ideal.span (Set.range fun δ => algebraMap R _ (χ δ) * of R δ.1 - 1)).IsPrime := by
  obtain ⟨e, one, mem⟩ := exists_retr (p := p) (N := CommGroup.torsion G) (by simp)
  let t : G →* CommGroup.torsion G := (e.toMonoidHom⁻¹ * MonoidHom.id G).codRestrict _ mem
  have ht (δ : CommGroup.torsion G) : t δ = δ := Subtype.ext (by simp [t, one _ δ.2])
  have := PComplete.out (p := p) (A := R)
  have := prime_tors (p := p) (R := R) (G := G)
  have c : AdicCont (.span {(p : R)}) (χ.comp t) := (AdicCont.of_isOpen_ker _ (isOpen_discrete _)).comp ⟨t, IsFiniteZpModule.continuous (p := p) t⟩
  have := Ideal.map_isPrime_of_equiv (twist (p := p) _ (Ideal.mem_span_singleton_self _) _ c) (I := augIdeal R (CommGroup.torsion G : Set G))
  rw [augIdeal, Ideal.map_span, Set.image_image, Set.image_eq_range] at this
  simpa [ht] using this

variable [PComplete p B] {μ : 𝔸 B G}

include p in
theorem mem_aug : (∀ U g k, N ≤ U.toSubgroup → co μ U g k ∈ (⊥ : Ideal B)) ↔ μ ∈ augIdeal _ (N : Set G) := by
  rw [mem_augIdeal_iff (p := p)]
  refine ⟨fun h U l => ?_, fun h U g k l => by rw [co, h U l]; exact (𝕆.isLinear_coeff k).map_zero⟩
  ext ⟨g⟩ k
  exact (h U g k l).trans (𝕆.isLinear_coeff k).map_zero.symm

theorem eq_zero_iff : μ = 0 ↔ ∀ U g k, co μ U g k = 0 :=
  ⟨fun e => e ▸ co_zero, fun h => MC.BoundaryRing₂.eq_of_forall_cf_eq fun U => QuotientGroup.mk_surjective.forall.2 fun g k => (h U g k).trans (co_zero U g k).symm⟩

variable [IsDomain B] [CharZero B]

include p in
theorem Ind.split [HasEnoughRootsOfUnity B (Monoid.exponent (CommGroup.torsion G))] (h : Ind ⊥ (co μ)) {ν} (z : μ * ν = 0) (U g k) : co ν U g k = 0 := by
  have := Fintype.ofFinite (CommGroup.torsion G)
  obtain ⟨V, hV⟩ := IsFiniteZpModule.exists_openSubgroup (p := p) ((Set.toFinite ((CommGroup.torsion G : Set G) \ {1})).isClosed.compl_mem_nhds (x := 1) (by simp))
  obtain ⟨c, det⟩ := h (CommGroup.torsion G) Subtype.val ⟨V, bot_le, fun x y e => Subtype.ext (inv_mul_eq_one.1 (by_contra fun n => hV (QuotientGroup.eq.1 e) ⟨(x⁻¹ * y).2, n⟩))⟩
  obtain ⟨d, ne, e⟩ := branches (algebraMap B (𝔸 B G)) ((of (𝕆 B)).comp (CommGroup.torsion G).subtype)
    (fun χ => prime_branch (p := p) ((Units.map (algebraMap B (𝕆 B)).toMonoidHom).comp χ)) (fun χ e => by
      have := eq_zero_iff.1 e
      simp only [MonoidHom.comp_apply, co_trans] at this
      exact (χ 1).ne_zero (congrFun (@Matrix.eq_zero_of_mulVec_eq_zero _ _ _ _ (_) _ _ det (fun δ => (χ δ).1) (funext fun l => (dotProduct_comm _ _).trans (this _ _ _))) 1)) z
  simpa [co_smul, ne] using eq_zero_iff.1 e U g k

include p in
theorem Ind.noDiv (hN : N ∈ [⊥, CommGroup.torsion G]) (h : Ind N (co μ)) : NoDiv N ⊥ μ := fun ν z => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  obtain rfl | rfl := hN.symm
  · obtain ⟨U, g, k, l, ne⟩ := h.ne
    exact (mem_aug (p := p)).2 (((prime_tors (p := p)).mem_or_mem ((mem_aug (p := p)).1 z)).resolve_left fun m => ne ((mem_aug (p := p)).2 m U g k l))
  obtain ⟨E, f, loc, inj, -, sp⟩ := LocalAtP.Lat.exists_scal (O := B) ⟨fun _ => id⟩ (Polynomial.cyclotomic.monic (Monoid.exponent (CommGroup.torsion G)) B)
  rw [Polynomial.map_cyclotomic] at sp
  have : CharZero E.Λ := (RingHom.charZero_iff (ϕ := f.toRingHom) inj).1 ‹_›
  have : HasEnoughRootsOfUnity E.Λ (Monoid.exponent (CommGroup.torsion G)) :=
    ⟨(sp.exists_eval_eq_zero (Polynomial.degree_cyclotomic_pos _ _ (NeZero.pos _)).ne').imp fun _ => Polynomial.isRoot_cyclotomic_iff.1, inferInstance⟩
  have : IsLocalHom f.toRingHom := ⟨loc.1⟩
  have : PComplete p E.Λ := .of_mem (maximalIdeal _) (map_natCast f.toRingHom p ▸ map_nonunit f.toRingHom _ (PComplete.mem_maximalIdeal p B))
  have h : Ind ⊥ (co (measureRingMap f.toRingHom μ)) := (ind_congr (φ := f.toRingHom) inj one_ne_zero fun _ _ _ => by rw [coeff_measureMap, one_mul]).1 h
  intro U g k _
  refine (map_eq_zero_iff f.toRingHom inj).1 ((coeff_measureMap ..).symm.trans (h.split (p := p) ?_ U g k))
  rw [← RingHom.map_mul, eq_zero_iff.2 fun U g k => z U g k bot_le, RingHom.map_zero]

include p in
theorem Ind.mul [Field K] [Algebra B K] [IsFractionRing B K] (hN : N ∈ [⊥, CommGroup.torsion G]) {a' c : _ → _ → _ → K} (h : Ind N a) (h' : Ind N a') {f : 𝔸 B G} (u : IsUnit f)
    {m} {x x' : Fin m → K} {μ μ' : Fin m → 𝔸 B G} (e : ∀ U g k, a U g k = ∑ i, x i * algebraMap B K (co (μ i) U g k))
    (e' : ∀ U g k, a' U g k = ∑ i, x' i * algebraMap B K (co (μ' i) U g k))
    (ec : ∀ U g k, c U g k = ∑ i : Fin m × Fin m, x i.1 * x' i.2 * algebraMap B K (co (f * μ i.1 * μ' i.2) U g k)) : Ind N c := by
  have inj := IsFractionRing.injective B K
  have one {a} {x : Fin m → K} {μ : Fin m → 𝔸 B G} (h : Ind N a) (e : ∀ U g k, a U g k = ∑ i, x i * algebraMap B K (co (μ i) U g k)) :
      ∃ d ≠ 0, ∃ y : Fin m → B, (∀ i, algebraMap B K (y i) = d * x i) ∧ NoDiv N ⊥ (∑ i, algebraMap B _ (y i) * μ i) := by
    obtain ⟨d, H⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) x
    choose y hy using H
    simp only [Algebra.smul_def] at hy
    have ne := (IsLocalization.map_units K d).ne_zero
    exact ⟨_, ne, y, hy, Ind.noDiv (p := p) hN ((ind_congr inj ne fun U g k => by simp only [co_sum, co_smul, map_sum, map_mul, hy, e, Finset.mul_sum, mul_assoc]).2 h)⟩
  obtain ⟨d, ne, y, hy, h⟩ := one h e
  obtain ⟨d', ne', y', hy', h'⟩ := one h' e'
  refine (ind_congr inj (mul_ne_zero ne ne') fun U g k => ?_).1 (ind_of_noDiv ((NoDiv.unit (p := p) ⊥ u).mul (h.mul h')))
  rw [ec, Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum, Finset.mul_sum, co_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, mul_left_comm, ← mul_assoc f, ← RingHom.map_mul, co_smul, RingHom.map_mul, RingHom.map_mul, hy, hy']; ring

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.MeasureNonZeroDivisors
