import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Weierstrass
noncomputable section
namespace ArtinAllFields.EF.MC.BoundaryRing₂
open ArtinSoluble ArtinSoluble.CA Iwasawa Function IsLocalRing
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {A B R R' G : Type} [CommRing A] [CommRing B] [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R'] [CommGroup G] [TopologicalSpace G]
  (f : R →+* R') [IsLocalHom f] {J : Ideal R} {U : OpenSubgroup G} {θ Ξ x y : 𝔸 R G}

theorem mapAdd_of (ℓ : A →+ B) (g : G) (x) : mapAdd G ℓ (of A g * x) = of B g * mapAdd G ℓ x := ext_coeff fun U q => by simp
theorem mapAdd_mem (ℓ : A →+ B) {j : ℕ} {x} (h : x ∈ augIdeal A (.univ : Set G) ^ j) : mapAdd G ℓ x ∈ augIdeal B (.univ : Set G) ^ j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ'] at h ⊢
    refine Submodule.mul_induction_on h (fun a m => ?_) fun a b u v => map_add (mapAdd G ℓ) a b ▸ add_mem u v
    induction m using Submodule.span_induction with intro b k
    | mem a m => obtain ⟨g, m, rfl⟩ := m; simpa [sub_mul, mapAdd_of] using Ideal.mul_mem_mul (of_sub_one_mem_augIdeal m) (ih k)
    | zero => simp
    | add a c _ _ u v => rw [add_mul, map_add]; exact add_mem (u b k) (v b k)
    | smul c a _ u => rw [smul_mul_assoc, ← mul_smul_comm]; exact u _ (Submodule.smul_mem _ c k)
theorem mul_zero_of (ℓ : A →+ B) {x y : Iwasawa A G} (h : ∀ a b, ℓ ((proj U x).coeff a * (proj U y).coeff b) = 0) (q) : ℓ ((proj U (x * y)).coeff q) = 0 := by
  classical simp [MonoidAlgebra.coeff_mul, Finsupp.sum, apply_ite ℓ, h]

@[simps!] def laurentCoeffAddHom₂ (k : ℤ) : 𝕆 R →+ R := .mk' (𝕆.coeff k) (lin k).1
def cf (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) (k : ℤ) : 𝔸 R G →+ R := .mk' (fun x => ((proj U x).coeff q).coeff k) fun _ _ => (lin k).1 _ _
theorem measureCoeff_apply (q k) : cf U q k x = ((proj U x).coeff q).coeff k := rfl
theorem eq_of_forall_cf_eq (h : ∀ U q k, cf U q k x = cf U q k y) : x = y := ext_coeff fun U q => ext_coeff₂ (h U q)
def pos : 𝔸 R G →+ 𝕀 R G := mapAdd G (.mk' (fun x => .mk fun n => x.coeff n) fun x y => by ext n; simp [(lin (R := R) n).1])
theorem coeff_pos (q n) : ((proj U (pos x)).coeff q).coeff n = cf U q n x := by simp [pos, measureCoeff_apply]
theorem cf_inc_eq_ite (u q k) : cf U q k (inc R G u) = if 0 ≤ k then ((proj U u).coeff q).coeff k.toNat else 0 := by rw [measureCoeff_apply, inc, coeff_proj_mapCoeff, coeffOf]
theorem cf_amap_eq_map_cf (q k) : cf U q k (measureRingMap f x) = f (cf U q k x) := by rw [measureCoeff_apply, measureRingMap, coeff_proj_mapCoeff, coeffMap]; rfl
theorem pos_inc (u) : pos (inc R G u) = u := ext_coeff fun U q => by ext; simp [coeff_pos, cf_inc_eq_ite]
theorem measureRingMap_inc_apply (u) : measureRingMap f (inc R G u) = inc R' G (mapCoeff G (PowerSeries.map f) u) := ext_coeff fun U q => by simp only [measureRingMap, inc, coeff_proj_mapCoeff, mapOf]

def Fil (j : ℕ) (x : 𝔸 R G) : Prop := ∀ U q, ∀ k > -(j : ℤ), cf U q k x = 0
theorem Fil.add {j} (a : Fil j x) (b : Fil j y) : Fil j (x + y) := fun U q k l => by simp [a U q k l, b U q k l]
theorem Fil.sub {j} (a : Fil j x) (b : Fil j y) : Fil j (x - y) := fun U q k l => by simp [a U q k l, b U q k l]
theorem Fil.mul {i j n} (a : Fil i x) (b : Fil j y) (le : n ≤ i + j := by omega) : Fil n (x * y) := fun U q k l =>
  mul_zero_of (laurentCoeffAddHom₂ k) (fun r s => closed (J := ⊥) fun I e _ m => m <| by
    have := coeffMul (tends ((proj U x).coeff r) e).choose_spec (tends ((proj U y).coeff s) e).choose_spec k
    rwa [Finset.sum_eq_zero, sub_zero] at this
    exact fun t _ => (lt_or_ge (-(i : ℤ)) t).elim (fun h => mul_eq_zero_of_left (a U r t h) _) fun h => mul_eq_zero_of_right _ (b U s _ (by omega))) q
theorem Fil.pow (a : Fil 1 (x - 1)) (n : ℕ) : Fil 1 (x ^ n - 1) := by
  induction n with
  | zero => simp [Fil]
  | succ n ih => convert (a.add ih).add (a.mul ih) using 1; ring
theorem fil_iff : Fil 1 (x - 1) ↔ pos x = 1 := by
  rw [← pos_inc 1, map_one, ← sub_eq_zero, ← map_sub]
  refine ⟨fun h => ext_coeff fun U q => by ext n; rw [coeff_pos, h U q n (by omega)]; simp, fun h U q k l => ?_⟩
  lift k to ℕ using by omega
  rw [← coeff_pos, h]; simp

theorem supp_root [IsDomain R] [CharZero R] (h : Fil 1 (x - 1)) {n} (n0 : n ≠ 0) (s : Supp U (x ^ n)) : Supp U x := by
  classical
  have st {V} (l : V ≤ U) : Sat V U := fun a b e m => by simpa using mul_mem (show a ∈ U from m) (l (QuotientGroup.eq.1 e))
  have z {y : 𝔸 R G} (s : Supp U y) {V} (l : V ≤ U) {g : G} (m : g ∉ U) (k) : cf V g k y = 0 := by rw [measureCoeff_apply, (st l).zero s m]; exact (laurentCoeffAddHom₂ k).map_zero
  have one : Supp U (1 : 𝔸 R G) := map_one (algebraMap (𝕆 R) (𝔸 R G)) ▸ supp_alg 1 (one_mem U)
  obtain ⟨a, sa, key⟩ : ∃ a, Supp U a ∧ ∀ j y, Fil j y → ∀ m : ℕ, m ≠ 0 → Supp U (y - m • x) → Fil j (x - a) := by
    refine ⟨_, ((st le_rfl).spec x).1, fun j y h m m0 s V q k l => ?_⟩
    suffices mapAdd G (laurentCoeffAddHom₂ k) (x - part U x) = 0 from (coeff_proj_mapAdd (laurentCoeffAddHom₂ k) _ V q).symm.trans (by rw [this]; rfl)
    refine ext_le U fun V le => ?_
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    by_cases e : g ∈ U
    · simp [(st le).proj, (st le).coeff, e]
    · have := z s le e k
      rw [map_sub, h _ _ k l, map_nsmul] at this
      simpa [(st le).proj, (st le).coeff, e, m0, measureCoeff_apply, (lin (R := R) k).map_zero] using this
  have c1 := key 1 _ h 1 one_ne_zero (by rw [one_smul, sub_sub_cancel_left]; exact (supportedMeasures _ _).neg_mem one)
  have a1 : Fil 1 (a - 1) := by simpa using h.sub c1
  have c (j) : Fil (j + 1) (x - a) := by
    induction j with
    | zero => exact c1
    | succ j ih =>
      have (n : ℕ) : Fil (j + 2) (a ^ n - x ^ n + (n : 𝔸 R G) * (x - a)) ∧ Supp U (a ^ n) := by
        induction n with
        | zero => simpa [Fil]
        | succ n k =>
          refine ⟨?_, pow_succ a n ▸ supp_mul k.2 sa fun _ a _ b => mul_mem (s := U) a b⟩
          have d : Fil (j + 1) (a ^ n - x ^ n) := fun V q i l => by
            simpa only [map_add, ← nsmul_eq_mul, map_nsmul, ih V q i l, smul_zero, add_zero] using k.1 V q i (by omega)
          convert (k.1.add (d.mul a1)).sub (ih.mul (h.pow n)) using 1; push_cast; ring
      refine key _ _ (this n).1 n n0 (show _ ∈ supportedMeasures (𝕆 R) (U : Set G) from ?_)
      convert sub_mem ((supportedMeasures _ _).sub_mem (this n).2 s) (nsmul_mem (show a ∈ supportedMeasures (𝕆 R) (U : Set G) from sa) n) using 1
      simp only [nsmul_eq_mul]; ring
  rwa [show x = a from eq_of_forall_cf_eq fun V q k => sub_eq_zero.1 ((map_sub ..).symm.trans (c k.natAbs V q k (by omega)))]

variable [hG : IsFiniteZpModule p G]
include hG
theorem mem_map_iff_forall_measureCoeff_mem : x ∈ J.map (algebraMap R _) ↔ ∀ U q k, cf U q k x ∈ J := by
  rw [IsScalarTower.algebraMap_eq R (𝕆 R), ← Ideal.map_map, ← (J.map (algebraMap R (𝕆 R))).mk_ker, ← ker_mapCoeff _ (IsNoetherian.noetherian _)]
  exact ⟨fun (h : _ = _) U q => memMap.1 (by rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_proj_mapCoeff, h]; rfl),
    fun h => ext_coeff fun U q => (coeff_proj_mapCoeff ..).trans (Ideal.Quotient.eq_zero_iff_mem.2 (memMap.2 (h U q)))⟩
theorem existsInc : (∃ u, x - inc R G u ∈ J.map (algebraMap R _)) ↔ ∀ U q, ∀ k < 0, cf U q k x ∈ J := by
  simp only [mem_map_iff_forall_measureCoeff_mem (p := p), map_sub, cf_inc_eq_ite]
  refine ⟨fun ⟨u, h⟩ U q k l => by simpa [l.not_ge] using h U q k, fun h => ⟨pos x, fun U q k => ?_⟩⟩
  split_ifs with l
  · simp [coeff_pos, l]
  · simpa using h U q k (not_le.1 l)
theorem amap_nm_eq_nm_amap : measureRingMap f (nm U x) = nm U (measureRingMap f x) := mapCoeff_measureNorm ..
theorem star_iff : Star ⊥ U (measureRingMap f θ) (measureRingMap f Ξ) ↔ ∃ u, measureRingMap f (nm U θ * Ξ ^ U.index) = inc R' G u * measureRingMap f (θ ^ U.index * nm U Ξ) := by
  simp only [Star, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero, map_mul, map_pow, amap_nm_eq_nm_amap, mul_assoc]

theorem descend [Algebra R R'] [IsLocalHom (algebraMap R R')] (s : R' →ₗ[R] R ⧸ J) (one : s 1 = 1) {u}
    (h : measureRingMap (algebraMap R R') x = inc R' G u * measureRingMap (algebraMap R R') y) : ∃ v, x - inc R G v * y ∈ J.map (algebraMap R _) := by
  have sm (a r) : s (a * algebraMap R R' r) = Ideal.Quotient.mk J r * s a := by rw [mul_comm, ← Algebra.smul_def, map_smul, Algebra.smul_def]; rfl
  have sa (r) : s (algebraMap R R' r) = Ideal.Quotient.mk J r := by simpa [one] using sm 1 r
  obtain ⟨v, e⟩ := mapCoeff_surjective (G := G) (PowerSeries.map_surjective _ (Ideal.Quotient.mk_surjective (I := J)))
    (mapAdd G (.mk' (fun x : R'⟦X⟧ => .mk fun n => s (x.coeff n)) fun _ _ => by ext; simp) u)
  have z (U q k) : s (cf U q k (inc R' G u - measureRingMap (algebraMap R R') (inc R G v))) = 0 := by
    rw [map_sub, map_sub, cf_amap_eq_map_cf, sa, cf_inc_eq_ite, cf_inc_eq_ite, sub_eq_zero]; split
    · simpa using congrArg (fun x => PowerSeries.coeff k.toNat ((proj U x).coeff q)) e.symm
    · simp
  refine ⟨v, mem_map_iff_forall_measureCoeff_mem.2 fun U q k => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← sa, ← cf_amap_eq_map_cf, map_sub (measureRingMap _), map_mul, h, ← sub_mul]
  rw [measureRingMap_inc_apply, ← map_sub (inc R' G)] at z ⊢
  generalize u - _ = w at z ⊢
  refine mul_zero_of (s.toAddMonoidHom.comp (laurentCoeffAddHom₂ k)) (fun a b => ?_) q
  refine ((maximalIdeal R).iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) Ideal.IsPrime.ne_top').le ((Submodule.mem_iInf _).2 fun n => ?_)
  obtain ⟨t, ht⟩ := tends ((proj U y).coeff b) n
  have := Submodule.smul_top_le_comap_smul_top _ s ((Ideal.smul_top_eq_map (maximalIdeal R ^ n)).ge (coeffMul (J := (maximalIdeal R ^ n).map (algebraMap R R'))
    (x := (proj U (inc R' G w)).coeff a) (y := (proj U (measureRingMap (algebraMap R R') y)).coeff b) (a := 0) (b := t)
    (fun k l => by rw [← measureCoeff_apply, cf_inc_eq_ite, if_neg l.not_ge]; exact zero_mem _) (fun k l => by rw [← measureCoeff_apply, cf_amap_eq_map_cf]; exact Ideal.mem_map_of_mem _ (ht k l)) k))
  simp only [Submodule.mem_comap, map_sub, map_sum, ← measureCoeff_apply, cf_amap_eq_map_cf, sm, z, mul_zero, Finset.sum_const_zero, sub_zero] at this
  exact this

theorem Fil.nm (h : Fil 1 (x - 1)) : Fil 1 (nm U x - 1) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have sm {y : 𝔸 R G} (n : ℤ) (a : Fil 1 y) : Fil 1 ((n : 𝔸 R G) * y) := fun V q k l => by rw [← zsmul_eq_mul, map_zsmul, a V q k l, smul_zero]
  let S : Subring (𝔸 R G × ℤ) :=
    { carrier := {y | Fil 1 (y.1 - (y.2 : 𝔸 R G))}
      one_mem' := by simp [Fil]
      zero_mem' := by simp [Fil]
      add_mem' a b := show Fil 1 _ by convert Fil.add a b using 1; simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
      neg_mem' a := show Fil 1 _ by convert sm (-1) a using 1; simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring
      mul_mem' {y z} a b := show Fil 1 _ by convert ((sm z.2 a).add (sm y.2 b)).add (Fil.mul a b) using 1; simp only [Prod.fst_mul, Prod.snd_mul, Int.cast_mul]; ring }
  have one {s : Set G} (m : 1 ∈ s) : Supp s (1 : 𝔸 R G) := map_one (algebraMap (𝕆 R) (𝔸 R G)) ▸ supp_alg 1 m
  have (q : G ⧸ U.toSubgroup) : ∃ n : ℤ, pt U (1 : 𝔸 R G) q = n := by
    by_cases e : 1 = q
    · exact ⟨1, (sat q).part_eq.2 (by rw [Int.cast_one, sub_self]; exact ⟨one e, (supportedMeasures _ _).zero_mem⟩)⟩
    · exact ⟨0, (sat q).part_eq.2 (by rw [Int.cast_zero, sub_zero]; exact ⟨(supportedMeasures _ _).zero_mem, one e⟩)⟩
  choose n e using this
  have m (q) : Fil 1 (pt U x q - (n q : 𝔸 R G)) := fun V r k l => by
    rw [← e, map_sub, sub_eq_zero]
    suffices mapAdd G (laurentCoeffAddHom₂ k) (pt U x q) = mapAdd G (laurentCoeffAddHom₂ k) (pt U 1 q) by simpa [measureCoeff_apply] using congrArg (fun y => (proj V y).coeff r) this
    refine ext_le U fun V le => ?_
    ext r
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
    simp only [coeff_proj_mapAdd, pt, ((sat q).mono le).proj, ((sat q).mono le).coeff]
    split_ifs
    exacts [sub_eq_zero.1 ((map_sub (cf V g k) x 1).symm.trans (h V g k l)), rfl]
  let c (q) : S := ⟨(pt U x q, n q), m q⟩
  have a : (gd c).1.1 = MC.nm U x := (map_groupDeterminant ((RingHom.fst _ _).comp S.subtype) c).trans (measureNorm_eq_groupDeterminant_parts x U).symm
  have b : ((gd c).1.2 : 𝔸 R G) = 1 := (map_groupDeterminant ((Int.castRingHom (𝔸 R G)).comp ((RingHom.snd _ _).comp S.subtype)) c).trans <|
    ((measureNorm_eq_groupDeterminant_parts 1 U).trans (congrArg gd (funext e))).symm.trans ((measureNorm_eq_pow_of_supp 1 U (one (one_mem U))).trans (one_pow _))
  rw [← a, ← b]; exact (gd c).2

variable [PComplete p R]
omit hG in
scoped instance pComplete : PComplete p (𝕆 R) := .of_mem (maximalIdeal _) (by rw [max_eq, ← map_natCast (algebraMap R _)]; exact Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p R))
theorem cancel (h : IsPrimitive θ) (m : θ * x ∈ J.map (algebraMap R _)) : x ∈ J.map (algebraMap R _) := by
  obtain ⟨q, e⟩ := h.exists_retraction
  exact e x ▸ (Ideal.smul_top_eq_map J).le (Submodule.smul_top_le_comap_smul_top J (q.restrictScalars R) ((Ideal.smul_top_eq_map J).ge m))
theorem residue_measureNorm_eq_pow_index (x : 𝔸 R G) : mapCoeff G (residue _) (nm U x) = mapCoeff G (residue _) x ^ U.index := by
  have := charP_residueField (𝕆 R) (Fact.out : p.Prime)
  simpa [sub_eq_zero] using map_dvd (mapCoeff G (residue _)) (prime_dvd_measureNorm_sub_pow x U)
variable (U) in
theorem prim (hθ : IsPrimitive θ) (hΞ : IsPrimitive Ξ) : IsPrimitive (θ ^ U.index * nm U Ξ) :=
  isPrimitive_mul.2 ⟨fun h => hθ (.of_pow (m := U.index) (by rwa [← map_pow])), fun h => hΞ (.of_pow (m := U.index) (by rwa [← residue_measureNorm_eq_pow_index]))⟩

theorem points (hy : IsPrimitive y) (h : ∀ r ≠ (0 : R), ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (z : R →+* O) (_ : IsLocalHom z), z r ≠ 0 ∧ ∃ u, measureRingMap z x = inc O G u * measureRingMap z y) :
    ∃ u, x = inc R G u * y := by
  obtain ⟨r, ⟨c, e⟩, k⟩ := hy.exists_remainder x
  obtain rfl : r = 0 := eq_of_forall_cf_eq fun U q i => by_contra fun n => by
    obtain ⟨O, _, _, z, _, ne, u, e⟩ := h _ (map_zero (cf (R := R) U q i) ▸ n)
    have := localMap z
    exact ne (by rw [← cf_amap_eq_map_cf, measureRingMap, k _ (𝕆.map z) (maximalIdeal _) (fun a m => Ideal.le_radical (map_nonunit _ a m)) (Dvd.intro_left _ e.symm), map_zero])
  rw [sub_zero, mul_comm] at e
  subst e
  obtain ⟨u, m⟩ := (existsInc (x := c) (J := ⊥)).2 fun U q i l => by_contra fun n => by
    obtain ⟨O, _, _, z, _, ne, u, e⟩ := h _ n
    have := localMap z
    rw [map_mul, mul_cancel_right_mem_nonZeroDivisors (r := measureRingMap z y) (hy.mapCoeff_mem_nonZeroDivisors (𝕆.map z) (maximalIdeal _) fun a m => Ideal.le_radical (map_nonunit _ a m))] at e
    exact ne (by rw [← cf_amap_eq_map_cf, e, cf_inc_eq_ite, if_neg l.not_ge])
  exact ⟨u, congrArg (· * y) (by simpa [sub_eq_zero] using m)⟩

omit hG [Fact p.Prime] [PComplete p R] in
theorem contraction (ne : J ≠ ⊤) (L : R →+ R) (h : ∀ j : ℕ, ∀ u ∈ J ^ j, u - L u ∈ J ^ (j + 1)) : Bijective L := by
  have z {u} (k : ∀ j : ℕ, u ∈ J ^ j) : u = 0 := (J.iInf_pow_eq_bot_of_isLocalRing ne).le (Ideal.mem_iInf.2 k)
  refine ⟨(injective_iff_map_eq_zero L).2 fun u e => z fun j => j.rec (by simp) fun j m => by simpa [e] using h j u m, fun v => ?_⟩
  obtain ⟨u, e⟩ : ∃ u : ℕ → R, ∀ n, u (n + 1) = u n + (v - L (u n)) := ⟨fun n => n.rec 0 fun _ u => u + (v - L u), fun _ => rfl⟩
  have a (n : ℕ) : v - L (u n) ∈ J ^ n := n.rec (by simp) fun n m => by rw [e, map_add, ← sub_sub]; exact h n _ m
  have b (m n) (l : m ≤ n) : u m - u n ∈ J ^ m := by
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n l ih => rw [e, ← sub_sub]; exact sub_mem ih (Ideal.pow_le_pow_right l (a n))
  obtain ⟨w, c⟩ := Adic.exists_lim (maximalIdeal R) u fun m n l => Ideal.pow_right_mono (le_maximalIdeal ne) _ (b m n l)
  refine ⟨w, (sub_eq_zero.1 (z fun n => ?_)).symm⟩
  have d : u n - w ∈ J ^ n := closed fun I k l l' => by simpa using add_mem (l (b n (n + k) (by omega))) (l' (Ideal.pow_le_pow_right (by omega) (c (n + k))))
  simpa using add_mem (a n) (sub_mem d (Ideal.pow_le_pow_right n.le_succ (h n _ d)))

theorem birkhoff (h : aug _ G x = 1) : (Bijective fun u => pos (x * inc R G u)) ∧ ∀ u, aug _ G u = aug _ G (pos (x * inc R G u)) := by
  have k (j : ℕ) (u) (m : u ∈ augIdeal R⟦X⟧ (.univ : Set G) ^ j) : u - pos (x * inc R G u) ∈ augIdeal R⟦X⟧ (.univ : Set G) ^ (j + 1) := by
    rw [show u - pos (x * inc R G u) = pos ((1 - x) * inc R G u) by simp [sub_mul, pos_inc]]
    refine mapAdd_mem _ ?_
    rw [pow_succ', show inc R G u = mapAdd G (𝕆.of R).toAddMonoidHom u from ext_coeff (by simp [inc])]
    exact Ideal.mul_mem_mul (ker_aug.le (by simp [h])) (mapAdd_mem _ m)
  have : IsCNL R⟦X⟧ := {}
  exact ⟨contraction (R := 𝕀 R G) (by rw [← ker_aug]; exact RingHom.ker_ne_top _) (.mk' (fun u => pos (x * inc R G u)) (by simp [mul_add])) k,
    fun u => by simpa [← ker_aug, sub_eq_zero] using k 0 u⟩

omit [PComplete p R] in
theorem supp_cyclic {N : Subgroup G} {x : Iwasawa A G} (h : ∀ U : OpenSubgroup G, N ≤ U → IsCyclic (G ⧸ U.toSubgroup) → Supp U x) : Supp N x := fun V q n => by
  by_contra m
  obtain ⟨χ, ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ ((QuotientGroup.eq_one_iff (N := N.map (QuotientGroup.mk' V.toSubgroup)) q).not.2 m)
  let ψ := (χ.comp (QuotientGroup.mk' _)).comp (QuotientGroup.mk' _)
  let U : OpenSubgroup G := ⟨ψ.ker, Subgroup.isOpen_mono (H₁ := V) (fun g m => by simp [ψ, (QuotientGroup.eq_one_iff g).2 m]) V.isOpen⟩
  have e : G ⧸ U.toSubgroup ≃* ψ.range := QuotientGroup.quotientKerEquivRange ψ
  have fin (U : OpenSubgroup G) : Finite (G ⧸ U.toSubgroup) := inferInstance
  have := e.toEquiv.finite_iff.1 (fin U)
  obtain ⟨g, k, rfl⟩ := h U (fun g m => (congrArg χ ((QuotientGroup.eq_one_iff _).2 (N.mem_map_of_mem _ m))).trans χ.map_one) (e.isCyclic.2 inferInstance) V q n
  exact ne k

theorem sim [IsDomain R] [CharZero R] {N : Subgroup G} (γ : G →ₜ* Multiplicative ℤ_[p]) (hγ : ∀ g ∈ N, γ g = 1) (hθ : IsPrimitive (push _ γ θ)) (hΞ : IsPrimitive (push _ γ Ξ))
    (h : ∀ U : OpenSubgroup G, N ≤ U → IsCyclic (G ⧸ U.toSubgroup) → Star ⊥ U θ Ξ) : Sim N θ Ξ := by
  simp only [Star, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero, mul_assoc] at h
  have := domain R
  have : CharZero (𝕆 R) := charZero_of_injective_algebraMap (R := R) fun a b e => by simpa [← ofC, coeffOf] using congrArg (𝕆.coeff 0) e
  obtain ⟨Φ, rfl⟩ := Associated.symm <| assoc γ hθ hΞ fun U l c => let ⟨u, e⟩ := h U (fun g m => l g (hγ g m)) c
    ((prim U (hθ.of_push γ) (hΞ.of_push γ)).associated_of_dvd (Dvd.intro_left _ e.symm) (by simp only [map_mul, map_pow, residue_measureNorm_eq_pow_index, dvd_refl])).symm
  obtain ⟨v, c, x, uc, sc, x1, fx, e⟩ : ∃ (v : (𝕀 R G)ˣ) (c x : 𝔸 R G), IsUnit c ∧ Supp N c ∧ aug _ G x = 1 ∧ Fil 1 (x - 1) ∧ Φ = inc R G v * (c * x) := by
    obtain ⟨c, e⟩ := Φ.isUnit.map (aug _ G)
    obtain ⟨b, a⟩ := birkhoff (x := algebraMap (𝕆 R) (𝔸 R G) c⁻¹.val * Φ.val) (by simp [← e])
    obtain ⟨v, q : pos _ = _⟩ := b.2 1
    replace a := a v
    rw [q, map_one] at a
    obtain ⟨v, rfl⟩ := (Iwasawa.isUnit_iff v).2 (a ▸ isUnit_one)
    refine ⟨v⁻¹, _, _, c.isUnit.map (algebraMap _ _), supp_alg _ N.one_mem, ?_, fil_iff.2 q, ?_⟩
    · simp [← e, inc, a]
    · have a := map_mul_eq_one (inc R G) v.inv_mul
      have b := map_mul_eq_one (algebraMap _ (𝔸 R G)) c.inv_mul
      linear_combination (-Φ.val) * congrArg₂ (· * ·) a b
  refine ⟨v, c * x, v.isUnit, uc.mul ((Iwasawa.isUnit_iff x).2 (x1 ▸ isUnit_one)), supp_mul sc (supp_cyclic fun U l cy => ?_) fun _ a _ b => N.mul_mem a b, by rw [e, mul_comm]⟩
  obtain ⟨u, q⟩ := h U l cy
  have one {A : Type} [CommRing A] : Supp U (1 : Iwasawa A G) := map_one (algebraMap A (Iwasawa A G)) ▸ supp_alg 1 (one_mem U)
  obtain ⟨w, q⟩ : ∃ w, nm U x = x ^ U.index * inc R G w := by
    refine ⟨u * v ^ U.index * nm U v⁻¹.val, (mul_cancel_left_mem_nonZeroDivisors (mul_mem (prim U (hΞ.of_push γ) (hΞ.of_push γ)).mem_nonZeroDivisors (uc.pow U.index).mem_nonZeroDivisors)).1 ?_⟩
    have i : nm U (inc R G v) * inc R G (nm U v⁻¹.val) = 1 := by rw [inc, mapCoeff_measureNorm, ← measureNorm_mul, map_mul_eq_one _ v.mul_inv, measureNorm_eq_pow_of_supp _ _ one, one_pow]
    simp only [e, measureNorm_mul, measureNorm_eq_pow_of_supp c U (supp_mono sc l), mul_pow, map_mul, map_pow] at q ⊢
    linear_combination inc R G (nm U v⁻¹.val) * q - Ξ ^ U.index * nm U Ξ * c ^ U.index * nm U x * i
  obtain rfl : w = 1 := (birkhoff (x := x ^ U.index) (by simp [x1])).1.1 (by simp only [← q, map_one, mul_one, fil_iff.1 (fx.pow _), fil_iff.1 fx.nm])
  rw [map_one, mul_one] at q
  exact supp_root fx Subgroup.index_ne_zero_of_finite (q ▸ supp_measureNorm x U)

end ArtinAllFields.EF.MC.BoundaryRing₂
