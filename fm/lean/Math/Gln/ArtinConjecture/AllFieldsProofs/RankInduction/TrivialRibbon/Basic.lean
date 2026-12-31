import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TrivialRibbonBlocks
open ArtinAllFields.EF
open ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing
open scoped ArtinAllFields.EF.RankInduction₂.Rep

section Ring
variable {R : Type} [CommRing R] (φ : R →+* R) (w : R) (J : Ideal R)

def triv (m : ℕ) : Ideal R := Ideal.span (φ '' (J : Set R)) ⊔ Ideal.span {w ^ m}

theorem mul_triv {m : ℕ} {r : R} (h : r ∈ triv φ w J m) : w * r ∈ triv φ w J (m + 1) := by
  obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact Submodule.mem_sup.2 ⟨w * i, Ideal.mul_mem_left _ _ hi, c * w ^ (m + 1),
    Ideal.mem_span_singleton'.2 ⟨c, rfl⟩, by ring⟩

variable {φ w J} (hw : φ w = 0) (dv : ∀ r, ∃ q, r = φ r + w * q) (idem : ∀ r, φ (φ r) = φ r) (wJ : w ∈ J)
  {K : Ideal R} (KJ : K ≤ J) (Kφ : ∀ r ∈ K, φ r ∈ K) (Kw : ∀ q, w * q ∈ K → q ∈ K)

include dv wJ in
theorem phi_mem {r : R} (h : r ∈ J) : φ r ∈ J := by
  obtain ⟨q, e⟩ := dv r
  rw [show φ r = r - w * q by linear_combination -e]
  exact sub_mem h (Ideal.mul_mem_right _ _ wJ)

include dv idem in
theorem exists_div {i : R} (h : i ∈ Ideal.span (φ '' (J : Set R))) :
    ∃ i' ∈ Ideal.span (φ '' (J : Set R)), i - φ i = w * i' := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, -, rfl⟩ := hx
    exact ⟨0, zero_mem _, by rw [idem, sub_self, mul_zero]⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [map_add, mul_add, ← ea, ← eb]; ring⟩
  | smul c x hx0 hx =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨q, eq⟩ := dv c
    refine ⟨φ c * a + q * x, add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hx0), ?_⟩
    simp only [smul_eq_mul, map_mul]
    linear_combination φ c * ea + x * eq

include dv idem KJ Kφ Kw in
theorem le_triv (m : ℕ) : K ≤ triv φ w J m := by
  induction m with
  | zero => simp [triv]
  | succ m ih =>
    intro r hr
    obtain ⟨q, e⟩ := dv r
    rw [e]
    refine add_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨φ r, KJ (Kφ r hr), idem r⟩)) (mul_triv φ w J (ih (Kw q ?_)))
    rw [show w * q = r - φ r by linear_combination -e]
    exact sub_mem hr (Kφ r hr)

include dv wJ in
theorem triv_one : triv φ w J 1 = J := by
  refine le_antisymm (sup_le (Ideal.span_le.2 ?_) (by simpa [Ideal.span_le] using wJ)) fun r hr => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact phi_mem dv wJ hy
  · obtain ⟨q, e⟩ := dv r
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨r, hr, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨q, by ring⟩))

theorem triv_anti : Antitone (triv φ w J) := fun a b h =>
  sup_le_sup_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow w h)) _

include hw dv idem KJ Kφ Kw in
theorem mul_triv_iff (m : ℕ) (r : R) : w * r ∈ triv φ w J (m + 1) ↔ r ∈ triv φ w J m := by
  refine ⟨fun h => ?_, mul_triv φ w J⟩
  obtain ⟨i, hi, y, hy, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨i', hi', e'⟩ := exists_div dv idem hi
  have e0 : φ i = 0 := by
    have := congrArg φ e
    simpa [hw] using this
  have k : r - (i' + c * w ^ m) ∈ K := Kw _ (by
    have z : w * (r - (i' + c * w ^ m)) = 0 := by linear_combination -e + e' + e0
    rw [z]; exact zero_mem _)
  have : i' + c * w ^ m ∈ triv φ w J m :=
    add_mem (Ideal.mem_sup_left hi') (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨c, rfl⟩))
  simpa using add_mem (le_triv dv idem KJ Kφ Kw m k) this

include dv in
theorem flat_triv {𝔭 : Ideal R} (one : triv φ w J 1 = J) (h : 𝔭.IsPrime) : FlatAt w (triv φ w J) 𝔭 := fun m r hr => by
  obtain ⟨q, e⟩ := dv r
  refine ⟨1, h.one_notMem, q, ?_⟩
  rw [show 1 * r - w * q = φ r by linear_combination e]
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨r, one.le hr, rfl⟩)

include hw dv idem wJ KJ Kφ Kw in
theorem isRibbon_triv (hJ : J.IsPrime) : IsRibbon w (triv φ w J) J where
  prime := hJ
  zero := by simp [triv]
  one := triv_one dv wJ
  anti := triv_anti
  mul := mul_triv_iff hw dv idem KJ Kφ Kw
  cancel m := by
    induction m with
    | zero => simp [triv]
    | succ m ih =>
      intro r u hu h
      have hr : r ∈ J := (hJ.mem_or_mem ((triv_one dv wJ).le (triv_anti (Nat.le_add_left 1 m) h))).resolve_left hu
      obtain ⟨q, e⟩ := dv r
      have hφ : φ r ∈ triv φ w J (m + 1) := Ideal.mem_sup_left (Ideal.subset_span ⟨r, hr, rfl⟩)
      rw [e]
      refine add_mem hφ (mul_triv φ w J (ih q u hu ((mul_triv_iff hw dv idem KJ Kφ Kw m _).1 ?_)))
      rw [show w * (u * q) = u * r - u * φ r by linear_combination -u * e]
      exact sub_mem h (Ideal.mul_mem_left _ _ hφ)
  flat := flat_triv dv (triv_one dv wJ) hJ

end Ring

open PowerSeries in
theorem eq_zero_of_mul_eq_zero {B : Type} [CommRing B] [IsLocalRing B] [IsHausdorff (maximalIdeal B) B] {a : B}
    (ha : a ∈ maximalIdeal B) {g : PowerSeries B} (e : (C a + X) * g = 0) : g = 0 := by
  have h : ∀ k, coeff k g = -(a * coeff (k + 1) g) := fun k => by
    have := congrArg (coeff (k + 1)) e
    rw [add_mul, map_add, coeff_C_mul, coeff_succ_X_mul, map_zero] at this
    linear_combination this
  have m : ∀ n k, coeff k g ∈ maximalIdeal B ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro k
      rw [h k, pow_succ']
      exact neg_mem (Ideal.mul_mem_mul ha (ih _))
  ext k
  rw [map_zero]
  exact ArtinSoluble.CA.eq_zero_of_mem_pow _ fun n => m n k

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

variable (O D) in
def φ : 𝔹 O D →ₐ[O] 𝔹 O D := Blk.hom O { uB O D with w := 0 }

theorem univBlock_coord_eq_X (a : BlockCoordinate D) : (uB O D).co a = Ser.X O a := Rep.blk_co_of _ a

theorem co0_mem (a : BlockCoordinate D) : ({ uB O D with w := 0 } : Blk D (𝔹 O D)).co a ∈ maximalIdeal (𝔹 O D) := by
  cases a with
  | w => exact zero_mem _
  | δ v g i => exact (univBlock_coord_eq_X (O := O) (.δ v g i)).symm ▸ Ser.X_mem _
  | c v g i k => exact (univBlock_coord_eq_X (O := O) (.c v g i k)).symm ▸ Ser.X_mem _

theorem map_trivialRibbon_eq : (uB O D).map (φ O D) = { uB O D with w := 0 } := Blk.map_hom co0_mem
theorem φ_w : φ O D (uB O D).w = 0 := congrArg Blk.w map_trivialRibbon_eq
theorem φ_X (a : BlockCoordinate D) : φ O D (Ser.X O a) = ({ uB O D with w := 0 } : Blk D (𝔹 O D)).co a := by
  rw [← univBlock_coord_eq_X a, ← Rep.blk_co_map, map_trivialRibbon_eq]

theorem φ_idem (r : 𝔹 O D) : φ O D (φ O D r) = φ O D r := by
  refine AlgHom.congr_fun (Ser.hom_ext ((φ O D).comp (φ O D)) (φ O D) fun a => ?_) r
  cases a with
  | w => simp [φ_X, Blk.co]
  | δ v g i =>
    rw [AlgHom.comp_apply, φ_X]
    exact (congrArg (φ O D) (univBlock_coord_eq_X (.δ v g i))).trans (φ_X _)
  | c v g i k =>
    rw [AlgHom.comp_apply, φ_X]
    exact (congrArg (φ O D) (univBlock_coord_eq_X (.c v g i k))).trans (φ_X _)

theorem φ_div (r : 𝔹 O D) : ∃ q, r = φ O D r + (uB O D).w * q := by
  have : AlgHom.id O _ r - φ O D r ∈ Ideal.span {(uB O D).w} := by
    refine Ser.sub_mem (AlgHom.id O _) (φ O D) (fun a => ?_) r
    cases a with
    | w =>
      rw [φ_X, AlgHom.id_apply, ← univBlock_coord_eq_X]
      exact Ideal.subset_span (by simp [Blk.co])
    | δ v g i =>
      rw [φ_X, AlgHom.id_apply, ← univBlock_coord_eq_X]
      simp [Blk.co]
    | c v g i k =>
      rw [φ_X, AlgHom.id_apply, ← univBlock_coord_eq_X]
      simp [Blk.co]
  obtain ⟨q, e⟩ := Ideal.mem_span_singleton.1 this
  exact ⟨q, by rw [AlgHom.id_apply] at e; linear_combination e⟩

theorem isBlk_w {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B] {P : Blk D B} (h : IsBlk O P) (x : B) :
    IsBlk O { P with w := x } := ⟨h.chr, h.wt, h.mul, h.cont⟩

variable (O D) in
abbrev Q : Type := 𝔹 O D ⧸ blks O D

theorem isLocalHom_mk : IsLocalHom (Ideal.Quotient.mkₐ O (blks O D)) :=
  ⟨fun a u => (Ideal.Quotient.mk_surjective (I := blks O D)).isLocalHom.1 a u⟩

instance isLocalHom_algebraMap : IsLocalHom (algebraMap O (Q O D)) := ⟨fun a u =>
  (AnalyticLocalRing.loc (O := O) (B := 𝔹 O D)).1 a ((isLocalHom_mk (O := O) (D := D)).1 _ (by simpa using u))⟩

theorem isBlk_mk : IsBlk O ((uB O D).map (Ideal.Quotient.mkₐ O (blks O D))) :=
  have := isLocalHom_mk (O := O) (D := D)
  (blks_le_ker_iff_isBlk _).1 fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 hr

theorem phi_mem_blocks {r : 𝔹 O D} (hr : r ∈ blks O D) : φ O D r ∈ blks O D := by
  have := isLocalHom_mk (O := O) (D := D)
  have := Rep.local_comp (Ideal.Quotient.mkₐ O (blks O D)) (φ O D)
  have h : blks O D ≤ RingHom.ker ((Ideal.Quotient.mkₐ O (blks O D)).comp (φ O D)) := by
    rw [blks_le_ker_iff_isBlk]
    have e : (uB O D).map ((Ideal.Quotient.mkₐ O (blks O D)).comp (φ O D)) =
        ((uB O D).map (φ O D)).map (Ideal.Quotient.mkₐ O (blks O D)) := rfl
    rw [e, map_trivialRibbon_eq]
    exact isBlk_w isBlk_mk _
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h hr)

open PowerSeries in
theorem mem_blocks_of_w_mul_mem {q : 𝔹 O D} (hq : (uB O D).w * q ∈ blks O D) : q ∈ blks O D := by
  have : IsCNL (PowerSeries (Q O D)) := IsCNL.mk (R := MvPowerSeries Unit (Q O D))
  have := isLocalHom_mk (O := O) (D := D)
  have hC : IsLocalHom (C : Q O D →+* PowerSeries (Q O D)) := ⟨fun a u => by simpa using u.map (constantCoeff (R := Q O D))⟩
  have : IsLocalHom (algebraMap O (PowerSeries (Q O D))) := ⟨fun a u => by
    have u' := u.map (constantCoeff (R := Q O D))
    exact (AnalyticLocalRing.loc (O := O) (B := Q O D)).1 a (by simpa [PowerSeries.algebraMap_apply] using u')⟩
  let ι : Q O D →ₐ[O] PowerSeries (Q O D) := { C with commutes' := fun a => (PowerSeries.algebraMap_apply (r := a)).symm }
  let P : Blk D (PowerSeries (Q O D)) := ((uB O D).map (Ideal.Quotient.mkₐ O (blks O D))).map ι
  let P' : Blk D (PowerSeries (Q O D)) := { P with w := P.w + X }
  have hP' : IsBlk O P' := isBlk_w (Rep.blk_map ι hC isBlk_mk) _
  have co (a) : constantCoeff (P'.co a) = Ideal.Quotient.mkₐ O (blks O D) (Ser.X O a) := by
    rw [← univBlock_coord_eq_X a, ← Rep.blk_co_map]
    cases a with
    | c v g i k => by_cases hik : i = k <;> simp [P', P, ι, Blk.co, hik]
    | _ => simp [P', P, ι, Blk.co]
  have hm (a) : P'.co a ∈ maximalIdeal _ := fun u => Ser.X_mem a ((isLocalHom_mk (O := O) (D := D)).1 _ (co a ▸ u.map (constantCoeff (R := Q O D))))
  have e : (uB O D).map (P'.hom O) = P' := Blk.map_hom hm
  have : IsLocalHom (P'.hom O) := (Ser.isLocalHom_iff _).2 fun i => by
    rw [← univBlock_coord_eq_X, ← Rep.blk_co_map, e]; exact hm i
  have k : blks O D ≤ RingHom.ker (P'.hom O) := (blks_le_ker_iff_isBlk _).2 (e.symm ▸ hP')
  have ew : P'.hom O (uB O D).w = C (Ideal.Quotient.mkₐ O (blks O D) (uB O D).w) + X := congrArg Blk.w e
  have hw : Ideal.Quotient.mkₐ O (blks O D) (uB O D).w ∈ maximalIdeal (Q O D) := fun u =>
    Ser.X_mem BlockCoordinate.w ((isLocalHom_mk (O := O) (D := D)).1 _ (by rw [← univBlock_coord_eq_X BlockCoordinate.w]; exact u))
  have z : P'.hom O q = 0 := eq_zero_of_mul_eq_zero hw (by rw [← ew, ← map_mul]; exact k hq)
  have id' : ∀ r, constantCoeff (P'.hom O r) = Ideal.Quotient.mkₐ O (blks O D) r := by
    let cc : PowerSeries (Q O D) →ₐ[O] Q O D := { constantCoeff with commutes' := fun a => by simp [PowerSeries.algebraMap_apply] }
    have : IsLocalHom cc := ⟨fun a u => isUnit_iff_constantCoeff.2 u⟩
    have := Rep.local_comp cc (P'.hom O)
    refine AlgHom.congr_fun (Ser.hom_ext (cc.comp (P'.hom O)) (Ideal.Quotient.mkₐ O (blks O D)) fun a => ?_)
    rw [AlgHom.comp_apply, ← univBlock_coord_eq_X a, ← Rep.blk_co_map, e, univBlock_coord_eq_X]
    exact co a
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [z] using (id' q).symm)

theorem X_mem_max (a : BlockCoordinate D) : (uB O D).co a ∈ maximalIdeal (𝔹 O D) := by
  rw [univBlock_coord_eq_X]; exact Ser.X_mem _

theorem one_notMem_base : (1 : 𝔹 O D) ∉ ordinaryBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} := by
  have hb : blks O D ≤ maximalIdeal (𝔹 O D) := le_maximalIdeal fun e => by
    have : Nontrivial (Q O D) := inferInstance
    exact Ideal.Quotient.nontrivial_iff.1 this e
  have hne (v : DistinguishedWildPrimes D) (g) {i k : Fin D.N} (n : i ≠ k) : (uB O D).c v g i k ∈ maximalIdeal (𝔹 O D) := by
    simpa [Blk.co, n] using X_mem_max (BlockCoordinate.c v g i k)
  refine fun h => (maximalIdeal.isMaximal (𝔹 O D)).isPrime.one_notMem ((sup_le (sup_le hb (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)) h)
  · rintro r (rfl | ⟨v, g, i, k, hr⟩)
    · exact X_mem_max BlockCoordinate.w
    · rcases hr with ⟨o, rfl⟩ | rfl
      · exact hne v g fun e => by subst e; simp [Out] at o
      · have := sub_mem (X_mem_max (O := O) (BlockCoordinate.c v g i i)) (X_mem_max (O := O) (BlockCoordinate.δ v g i))
        simpa [Blk.co] using this
  · rintro r ⟨v, g, i, k, n, rfl⟩
    exact hne v g n

theorem triangularIdeal_le_ordinaryIdeal : ordinaryBlockIdeal O D ≤ ordinaryBlockComponent O D := fun r hr => Ideal.subset_span ⟨1, one_notMem_base, by rw [one_mul]; exact hr⟩

theorem blocks_le_ordB : blks O D ≤ ordinaryBlockComponent O D := le_sup_left.trans triangularIdeal_le_ordinaryIdeal

theorem univBlock_w_mem_ordinaryBlocks : (uB O D).w ∈ ordinaryBlockComponent O D :=
  triangularIdeal_le_ordinaryIdeal (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert ..)))

theorem gauge_mem (m : ℕ) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) {i k : Fin D.N} (o : Out (up v.1.1) i k) :
    (uB O D).c v g i k ∈ triv (φ O D).toRingHom (uB O D).w (ordinaryBlockComponent O D) m :=
  Ideal.mem_sup_left (Ideal.subset_span ⟨(uB O D).c v g i k,
    triangularIdeal_le_ordinaryIdeal (Ideal.mem_sup_right (Ideal.subset_span (Or.inr ⟨v, g, i, k, Or.inl ⟨o, rfl⟩⟩))),
    congrArg (fun P : Blk D (𝔹 O D) => P.c v g i k) map_trivialRibbon_eq⟩)

theorem exists_isLocal_outside_entries_mem {𝔩 : Ideal (𝔹 O D)} (h : 𝔩.IsPrime) (q : (ordinaryBlockComponent O D).IsPrime) :
    ∃ V : ℕ → Ideal (𝔹 O D), IsLocal V 𝔩 ∧ ∀ m (v : DistinguishedWildPrimes D) (g : Dec v.1.1) i k, Out (up v.1.1) i k → (uB O D).c v g i k ∈ V m :=
  ⟨triv (φ O D).toRingHom (uB O D).w (ordinaryBlockComponent O D),
    ⟨isRibbon_triv φ_w φ_div φ_idem univBlock_w_mem_ordinaryBlocks blocks_le_ordB (fun _ => phi_mem_blocks) (fun _ => mem_blocks_of_w_mul_mem) q,
      le_triv φ_div φ_idem blocks_le_ordB (fun _ => phi_mem_blocks) (fun _ => mem_blocks_of_w_mul_mem),
      flat_triv φ_div (triv_one φ_div univBlock_w_mem_ordinaryBlocks) h⟩,
    fun m v g _ _ o => gauge_mem m v g o⟩

theorem exists_isLocal {𝔩 : Ideal (𝔹 O D)} (h : 𝔩.IsPrime) (q : (ordinaryBlockComponent O D).IsPrime) : ∃ V, IsLocal V 𝔩 :=
  (exists_isLocal_outside_entries_mem h q).imp fun _ h => h.1

end ArtinAllFieldsProofs.TrivialRibbonBlocks
