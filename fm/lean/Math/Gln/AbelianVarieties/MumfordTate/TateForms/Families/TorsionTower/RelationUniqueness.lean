import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.SubringMembership

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] {n g N : ℕ} {c : TowerCoefficients ι g A} {Z Z' : Tab n ι g A} {ζ : A}

theorem jetRelations_of_jointly_injective {B' : Type} [CommRing B'] (φ : A →+* B) (ψ : A →+* B') (hj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y)
    (h : Rel (c.map φ) N fun m i α => φ (Z m i α)) (h' : Rel (c.map ψ) N fun m i α => ψ (Z m i α)) : Rel c N Z := by
  refine ⟨⟨fun i => hj _ _ ?_ ?_, hj _ _ ?_ ?_⟩, fun m i => hj _ _ ?_ ?_, fun m m' i j => hj _ _ ?_ ?_,
    fun k m m' i j => hj _ _ ?_ ?_, fun m k i j α => hj _ _ ?_ ?_, fun m k k' i α => hj _ _ ?_ ?_,
    fun m => funext fun i => funext fun α => hj _ _ ?_ ?_⟩
  · simpa only [TowerCoefficients.map] using h.zero.1 i
  · simpa only [TowerCoefficients.map] using h'.zero.1 i
  · simpa only [TowerCoefficients.map, map_sum, map_mul, map_one] using h.zero.2
  · simpa only [TowerCoefficients.map, map_sum, map_mul, map_one] using h'.zero.2
  · simpa only [TowerCoefficients.map, map_sum, map_mul, map_pow] using h.null m i
  · simpa only [TowerCoefficients.map, map_sum, map_mul, map_pow] using h'.null m i
  · simpa only [TowerCoefficients.map, map_sum, map_mul] using h.add m m' i j
  · simpa only [TowerCoefficients.map, map_sum, map_mul] using h'.add m m' i j
  · simpa only [TowerCoefficients.map, sh, map_sum, map_mul, map_add, map_ofNat] using h.add1 k m m' i j
  · simpa only [TowerCoefficients.map, sh, map_sum, map_mul, map_add, map_ofNat] using h'.add1 k m m' i j
  · simpa only [TowerCoefficients.map, hm, sh, map_sum, map_mul, map_sub, map_natCast] using h.wr m k i j α
  · simpa only [TowerCoefficients.map, hm, sh, map_sum, map_mul, map_sub, map_natCast] using h'.wr m k i j α
  · simpa only [TowerCoefficients.map, hm, sh, map_sum, map_mul, map_sub, map_natCast] using h.hs m k k' i α
  · simpa only [TowerCoefficients.map, hm, sh, map_sum, map_mul, map_sub, map_natCast] using h'.hs m k k' i α
  · exact congrFun (congrFun (h.top m) i) α
  · exact congrFun (congrFun (h'.top m) i) α

theorem Rel.map (h : Rel c N Z) (φ : A →+* B) : Rel (c.map φ) N fun m i α => φ (Z m i α) := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun m i => ?_, fun m m' i j => ?_, fun k m m' i j => ?_, fun m k i j α => ?_,
    fun m k k' i α => ?_, fun m => ?_⟩
  · simp only [TowerCoefficients.map, h.zero.1 i]
  · simpa only [TowerCoefficients.map, map_sum, map_mul, map_one] using congrArg φ h.zero.2
  · simpa only [TowerCoefficients.map, map_sum, map_mul, map_pow] using congrArg φ (h.null m i)
  · simpa only [TowerCoefficients.map, map_sum, map_mul] using congrArg φ (h.add m m' i j)
  · simpa only [TowerCoefficients.map, sh, map_sum, map_mul, map_add, map_ofNat] using congrArg φ (h.add1 k m m' i j)
  · simpa only [TowerCoefficients.map, hm, sh, map_sum, map_mul, map_sub, map_natCast] using congrArg φ (h.wr m k i j α)
  · simpa only [TowerCoefficients.map, hm, sh, map_sum, map_mul, map_sub, map_natCast] using congrArg φ (h.hs m k k' i α)
  · simp only [h.top m]

theorem Rel.of_inj (φ : A →+* B) (hφ : Function.Injective φ) (h : Rel (c.map φ) N fun m i α => φ (Z m i α)) : Rel c N Z :=
  jetRelations_of_jointly_injective φ φ (fun _ _ hx _ => hφ hx) h h

theorem TowerCoefficients.lift (c : TowerCoefficients ι g A) (S : Subring A) (h : c.All (· ∈ S)) : ∃ c' : TowerCoefficients ι g S, c'.map S.subtype = c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨fun i => ⟨c.t i, h1 i⟩, fun i => ⟨c.r i, h2 i⟩, fun i p => ⟨c.nu i p, h3 i p⟩, fun i j p => ⟨c.ad i j p, h4 i j p⟩,
    fun k i j p => ⟨c.wr k i j p, h5 k i j p⟩, fun k k' i p => ⟨c.hs k k' i p, h6 k k' i p⟩⟩, rfl⟩

theorem TowerCoefficients.map_fix {φ : A → A} (h : c.All fun x => φ x = x) : c.map φ = c := by
  cases c
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [TowerCoefficients.map, TowerCoefficients.mk.injEq]
  exact ⟨funext h1, funext h2, funext fun i => funext (h3 i), funext fun i => funext fun j => funext (h4 i j),
    funext fun k => funext fun i => funext fun j => funext (h5 k i j), funext fun k => funext fun k' => funext fun i => funext (h6 k k' i)⟩

theorem Rel.comp (h : Rel c N Z) (U : Matrix (Fin n) (Fin n) ℤ) : Rel c N fun m => Z (U *ᵥ m) := by
  refine ⟨⟨fun i => ?_, h.zero.2⟩, fun m i => ?_, fun m m' i j => ?_, fun k m m' i j => ?_,
    fun m k i j α => h.wr (U *ᵥ m) k i j α, fun m k k' i α => h.hs (U *ᵥ m) k k' i α, fun m => ?_⟩
  · simp only [mulVec_zero]; exact h.zero.1 i
  · simp only [mulVec_add]; exact h.null (U *ᵥ m) i
  · simp only [mulVec_add, mulVec_sub]; exact h.add (U *ᵥ m) (U *ᵥ m') i j
  · simp only [mulVec_add, mulVec_sub]; exact h.add1 k (U *ᵥ m) (U *ᵥ m') i j
  · show Z (U *ᵥ ((N : ℤ) • m)) = Z (U *ᵥ 0)
    rw [mulVec_smul, mulVec_zero, h.top]

theorem Rel.uni (h : Rel c N Z) (hp : Per N ζ Z) (hN : Odd N) (S : Subring A) (hc : c.All (· ∈ S)) (hζ : ζ ∈ S)
    (hY : ∀ m i, Z m i 0 ∈ S) (nz : ∀ m e, (∀ i, e * Z m i 0 = 0) → e = 0) : Uni S Z := by
  obtain ⟨-, hr, -, had, -, -⟩ := hc
  let L : (Fin n → ℤ) → Submodule S A := fun x => Submodule.span S (Set.range fun i => Z x i 0)
  let I : (Fin n → ℤ) → Ideal S := fun x => (L x).comap (Algebra.linearMap S A)
  have hL : ∀ x i, Z x i 0 ∈ L x := fun x i => Submodule.subset_span ⟨i, rfl⟩
  have hmul : ∀ (K : Submodule S A) {s v : A}, s ∈ S → v ∈ K → s * v ∈ K := fun K s v hs hv => K.smul_mem (⟨s, hs⟩ : S) hv
  have hP : ∀ y, L (y + y) ≤ I y • L y := by
    intro y
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have e : Z (y + y) i 0 = ∑ j, c.r j * (Z (y + y) i 0 * Z (y - y) j 0) := by
      rw [sub_self]; simp only [h.zero.1]
      rw [show ∑ j, c.r j * (Z (y + y) i 0 * c.t j) = Z (y + y) i 0 * ∑ j, c.r j * c.t j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, h.zero.2, mul_one]
    show Z (y + y) i 0 ∈ I y • L y
    rw [e]
    refine Submodule.sum_mem _ fun j _ => hmul _ (hr j) ?_
    rw [h.add]
    refine Submodule.sum_mem _ fun p _ => hmul _ (had i j p) ?_
    rw [mul_assoc]
    have hb : Z y p.2.1 0 * (Z y p.2.2.1 0 * Z y p.2.2.2 0) ∈ L y := by
      rw [mul_comm]; exact hmul _ (S.mul_mem (hY _ _) (hY _ _)) (hL y _)
    exact Submodule.smul_mem_smul (r := (⟨_, hY y p.1⟩ : S)) (hL y p.1) hb
  have hQ : ∀ y, L (y + y) ≤ L y := fun y => (hP y).trans Submodule.smul_le_right
  have hK : ∀ x (j : ℕ), L (2 ^ j • x) ≤ L x := by
    intro x j
    induction j with
    | zero => rw [pow_zero, one_smul]
    | succ j ih => rw [pow_succ, mul_two, add_smul]; exact (hQ _).trans ih
  intro x
  obtain ⟨k, rfl⟩ := hN
  obtain ⟨r, hr0, h2r⟩ : ∃ r, 0 < r ∧ (2 : ZMod (2 * k + 1)) ^ r = 1 :=
    ⟨Nat.totient (2 * k + 1), Nat.totient_pos.2 (by omega), by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2
        (Nat.ModEq.pow_totient (x := 2) (n := 2 * k + 1) (Nat.coprime_two_left.2 ⟨k, rfl⟩))⟩
  obtain ⟨e, he⟩ := hp.2 x (2 ^ r • x) fun s => by simp [h2r]
  have hlast : ∀ i, Z (2 ^ r • x) i 0 ∈ I x • L x := by
    intro i
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have : (2 ^ (r' + 1) • x) = 2 ^ r' • x + 2 ^ r' • x := by rw [pow_succ, mul_two, add_smul]
    rw [this]
    exact Submodule.smul_mono (Submodule.comap_mono (hK x r')) (hK x r') (hP _ (hL _ i))
  have hle : L x ≤ I x • L x := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have hz : Z x i 0 = ζ ^ (e * (2 * k)) * Z (2 ^ r • x) i 0 := by
      rw [he, ← mul_assoc, ← pow_add, show e * (2 * k) + e = (2 * k + 1) * e by ring, pow_mul, hp.1, one_pow, one_mul]
    show Z x i 0 ∈ I x • L x
    rw [hz]
    exact hmul _ (S.pow_mem hζ _) (hlast i)
  obtain ⟨a, ha1, ha0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (I x) (L x)
    (Submodule.fg_span (Set.finite_range _)) hle
  have hz : (a : A) = 0 := nz x a fun i => ha0 _ (hL x i)
  have h1 : (1 : A) ∈ L x := by
    have : (a : A) - 1 ∈ L x := ha1
    rw [hz, zero_sub] at this
    simpa using (L x).neg_mem this
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := S)).1 h1
  exact ⟨fun i => cc i, fun i => (cc i).2, hcc⟩

theorem Rel.integral (h : Rel c N Z) (hp : Per N ζ Z) (hN : N ≠ 0) (R : Subring A) (hc : c.All (· ∈ R)) (m i) :
    IsIntegral R (Z m i 0) := by
  classical
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨-, -, hnu, -, -, -⟩ := hc
  let W : Finset A := Finset.univ.image fun t : Fin N × (Fin n → ZMod N) × ι =>
    ζ ^ (t.1 : ℕ) * Z (fun s => ((t.2.1 s).val : ℤ)) t.2.2 0
  have hW : ∀ (k : ℕ) x j, ζ ^ k * Z x j 0 ∈ W := by
    intro k x j
    obtain ⟨e, he⟩ := hp.2 (fun s => ((x s : ZMod N).val : ℤ)) x fun s => by simp
    refine Finset.mem_image.2 ⟨(⟨(k + e) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩, fun s => (x s : ZMod N), j),
      Finset.mem_univ _, ?_⟩
    show ζ ^ ((k + e) % N) * Z (fun s => ((x s : ZMod N).val : ℤ)) j 0 = _
    rw [he, ← pow_eq_pow_mod _ hp.1, pow_add, mul_assoc]
  have h4 : ∀ w ∈ W, w ^ 4 ∈ Submodule.span R (W : Set A) := by
    intro w hw
    obtain ⟨⟨k, x, j⟩, -, rfl⟩ := Finset.mem_image.1 hw
    show (ζ ^ (k : ℕ) * Z (fun s => ((x s).val : ℤ)) j 0) ^ 4 ∈ _
    rw [mul_pow, h.null, Finset.mul_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [mul_left_comm, ← pow_mul]
    exact Submodule.smul_mem _ (⟨c.nu j p, hnu j p⟩ : R) (Submodule.subset_span (hW _ _ _))
  exact isIntegral_of_pow_four_mem_span W h4 _ (by simpa using hW 0 m i)

theorem Rel.mem (h : Rel c N Z) (S : Subring A) (hc : c.All (· ∈ S)) (hY : ∀ m i, Z m i 0 ∈ S) (hu : Uni S Z)
    (h2 : ∃ u ∈ S, u * ((2 * N : ℕ) : A) = 1) (m i α) : Z m i α ∈ S := by
  classical
  obtain ⟨-, -, -, hcad, hcwr, hchs⟩ := hc
  obtain ⟨u, huS, hu1⟩ := h2
  have hu2 : u * (2 * (N : A)) = 1 := by simpa using hu1
  have two : (2 : A) ∈ S := by simpa using natCast_mem S 2
  have hinv : ∀ x, 2 * (N : A) * x ∈ S → x ∈ S := fun x hx => by
    have e : x = u * (2 * N * x) := by linear_combination (-x) * hu2
    rw [e]; exact S.mul_mem huS hx
  have half : ∀ x, 2 * x ∈ S → x ∈ S := fun x hx => hinv x (by
    have := S.mul_mem (natCast_mem S N) hx; convert this using 1; ring)
  have hdiv : ∀ y (x : A), (∀ j, x * Z y j 0 ∈ S) → x ∈ S := by
    intro y x hx
    obtain ⟨r, hr, hr1⟩ := hu y
    have e : x = ∑ j, r j * (x * Z y j 0) := by
      calc x = x * ∑ j, r j * Z y j 0 := by rw [hr1, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; exact S.sum_mem fun j _ => S.mul_mem (hr j) (hx j)
  have hd1 : ∀ k y j, sh k (Z y j) 0 ∈ S := by
    intro k
    choose r hr hr1 using hu
    obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → ℤ) → A, ∀ y, φ y = ∑ i, r y i * sh k (Z y i) 0 := ⟨_, fun _ => rfl⟩
    have hF1 : ∀ y j, sh k (Z y j) 0 - φ y * Z y j 0 ∈ S := by
      intro y j
      have e1 : ∑ i, r y i * (sh k (Z y i) 0 * Z y j 0 - Z y i 0 * sh k (Z y j) 0) =
          φ y * Z y j 0 - (∑ i, r y i * Z y i 0) * sh k (Z y j) 0 := by
        simp only [hφ, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
      rw [hr1 y, one_mul] at e1
      have e2 : sh k (Z y j) 0 - φ y * Z y j 0 =
          -∑ i, r y i * (sh k (Z y i) 0 * Z y j 0 - Z y i 0 * sh k (Z y j) 0) := by rw [e1]; ring
      rw [e2]
      refine S.neg_mem (S.sum_mem fun i _ => S.mul_mem (hr y i) ?_)
      have hw := h.wr y k i j 0
      simp only [hurwitzMul_apply_zero] at hw
      rw [hw]
      exact S.sum_mem fun p _ => S.mul_mem (hcwr k i j p) (S.mul_mem (hY _ _) (hY _ _))
    have hF3 : ∀ y y', Z y = Z y' → φ y - φ y' ∈ S := by
      intro y y' hZ
      refine hdiv y' _ fun j => ?_
      have h1 := hF1 y j
      rw [hZ] at h1
      have e : (φ y - φ y') * Z y' j 0 = (sh k (Z y' j) 0 - φ y' * Z y' j 0) - (sh k (Z y' j) 0 - φ y * Z y' j 0) := by ring
      rw [e]; exact S.sub_mem (hF1 y' j) h1
    obtain ⟨s, hs⟩ : ∃ s : (Fin n → ℤ) → ι → A, ∀ x a, s x a = sh k (Z x a) 0 - φ x * Z x a 0 := ⟨_, fun _ _ => rfl⟩
    have hsS : ∀ x a, s x a ∈ S := fun x a => by rw [hs]; exact hF1 x a
    have hsh : ∀ x a, sh k (Z x a) 0 = φ x * Z x a 0 + s x a := fun x a => by rw [hs]; ring
    have hF4 : ∀ y y', 2 * (φ (y + y') - φ y - φ y') ∈ S := by
      intro y y'
      refine hdiv (y + y') _ fun i0 => hdiv (y - y') _ fun j0 => ?_
      obtain ⟨T, hTS, hT⟩ : ∃ T ∈ S, ∑ p, c.ad i0 j0 p * ((sh k (Z y p.1) 0 * Z y p.2.1 0 + Z y p.1 0 * sh k (Z y p.2.1) 0) *
          (Z y' p.2.2.1 0 * Z y' p.2.2.2 0) + Z y p.1 0 * Z y p.2.1 0 * (sh k (Z y' p.2.2.1) 0 * Z y' p.2.2.2 0 +
          Z y' p.2.2.1 0 * sh k (Z y' p.2.2.2) 0)) =
          2 * (φ y + φ y') * ∑ p, c.ad i0 j0 p * (Z y p.1 0 * Z y p.2.1 0 * (Z y' p.2.2.1 0 * Z y' p.2.2.2 0)) + T := by
        refine ⟨∑ p, c.ad i0 j0 p * ((s y p.1 * Z y p.2.1 0 + Z y p.1 0 * s y p.2.1) * (Z y' p.2.2.1 0 * Z y' p.2.2.2 0) +
            Z y p.1 0 * Z y p.2.1 0 * (s y' p.2.2.1 * Z y' p.2.2.2 0 + Z y' p.2.2.1 0 * s y' p.2.2.2)),
          S.sum_mem fun p _ => S.mul_mem (hcad i0 j0 p) ?_, ?_⟩
        · exact S.add_mem (S.mul_mem (S.add_mem (S.mul_mem (hsS _ _) (hY _ _)) (S.mul_mem (hY _ _) (hsS _ _)))
            (S.mul_mem (hY _ _) (hY _ _))) (S.mul_mem (S.mul_mem (hY _ _) (hY _ _))
            (S.add_mem (S.mul_mem (hsS _ _) (hY _ _)) (S.mul_mem (hY _ _) (hsS _ _))))
        · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => by simp only [hsh]; ring
      have E := (h.add1 k y y' i0 j0).trans hT
      rw [hsh] at E
      have hadd := h.add y y' i0 j0
      have e : 2 * (φ (y + y') - φ y - φ y') * Z (y + y') i0 0 * Z (y - y') j0 0 =
          T - 2 * s (y + y') i0 * Z (y - y') j0 0 := by linear_combination E - 2 * (φ y + φ y') * hadd
      rw [e]
      exact S.sub_mem hTS (S.mul_mem (S.mul_mem two (hsS _ _)) (hY _ _))
    have hφ0 : φ 0 ∈ S := by
      have := hF4 0 0
      simp only [add_zero] at this
      simpa using S.neg_mem (half _ this)
    have hmul : ∀ y (t : ℕ), 2 * (φ (t • y) - t * φ y) ∈ S := by
      intro y t
      induction t with
      | zero => simpa using S.mul_mem two hφ0
      | succ t ih =>
        have := S.add_mem ih (hF4 (t • y) y)
        rw [succ_nsmul]; push_cast
        convert this using 1; ring
    have hφ : ∀ y, φ y ∈ S := by
      intro y
      have ht := h.top y
      rw [natCast_zsmul] at ht
      have h3 := hF3 _ _ ht
      refine hinv _ ?_
      have := S.sub_mem (S.add_mem (S.mul_mem two h3) (S.mul_mem two hφ0)) (hmul y N)
      convert this using 1; ring
    intro y j
    simpa using S.add_mem (hF1 y j) (S.mul_mem (hφ y) (hY y j))
  have hall : ∀ d (β : Fin g →₀ ℕ), ∑ k, β k ≤ d → ∀ i, Z m i β ∈ S := by
    intro d
    induction d with
    | zero => intro β hβ i; rw [finsupp_eq_zero_of_sum_apply_eq_zero (Nat.le_zero.1 hβ)]; exact hY m i
    | succ d ih =>
      intro β hβ i
      rcases Nat.lt_or_ge (∑ k, β k) (d + 1) with hlt | hge
      · exact ih β (by omega) i
      obtain ⟨k', β', rfl, hβ'⟩ := exists_eq_add_single_of_sum_apply_pos β (by omega)
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [finsupp_eq_zero_of_sum_apply_eq_zero (by omega : ∑ k, β' k = 0)]
        exact hd1 k' m i
      obtain ⟨k, α, rfl, hα⟩ := exists_eq_add_single_of_sum_apply_pos β' (by omega)
      have hA : ∀ i, Z m i 0 * Z m i (α + Finsupp.single k 1 + Finsupp.single k' 1) ∈ S := by
        intro i
        show Z m i 0 * sh k (sh k' (Z m i)) α ∈ S
        have e := h.hs m k k' i α
        have h1 := hurwitzMul_sub_left_term_mem_subring S (Z m i) (sh k (sh k' (Z m i))) α fun x hx hx1 =>
          ⟨ih x.1 (by have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) i,
           ih (x.2 + Finsupp.single k 1 + Finsupp.single k' 1)
            (by rw [finsupp_sum_apply_add_single_one, finsupp_sum_apply_add_single_one]; have := finsupp_sum_apply_add_of_mem_antidiagonal hx; have := finsupp_sum_apply_pos_of_ne_zero hx1; omega) i⟩
        have h2 : hm (sh k (Z m i)) (sh k' (Z m i)) α ∈ S := hurwitzMul_mem_subring S _ _ α fun x hx =>
          ⟨ih (x.1 + Finsupp.single k 1) (by rw [finsupp_sum_apply_add_single_one]; have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) i,
           ih (x.2 + Finsupp.single k' 1) (by rw [finsupp_sum_apply_add_single_one]; have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) i⟩
        have h3 : ∑ p, c.hs k k' i p * hm (Z m p.1) (Z m p.2) α ∈ S := S.sum_mem fun p _ =>
          S.mul_mem (hchs k k' i p) (hurwitzMul_mem_subring S _ _ α fun x hx =>
            ⟨ih x.1 (by have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) _, ih x.2 (by have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) _⟩)
        have := S.sub_mem (S.add_mem h2 h3) h1
        convert this using 1
        linear_combination e
      have hB : ∀ i j, Z m i (α + Finsupp.single k 1 + Finsupp.single k' 1) * Z m j 0 -
          Z m i 0 * Z m j (α + Finsupp.single k 1 + Finsupp.single k' 1) ∈ S := by
        intro i j
        show sh k' (Z m i) (α + Finsupp.single k 1) * Z m j 0 - Z m i 0 * sh k' (Z m j) (α + Finsupp.single k 1) ∈ S
        have e := h.wr m k' i j (α + Finsupp.single k 1)
        have h1 := hurwitzMul_sub_right_term_mem_subring S (sh k' (Z m i)) (Z m j) (α + Finsupp.single k 1) fun x hx hx2 =>
          ⟨ih (x.1 + Finsupp.single k' 1) (by rw [finsupp_sum_apply_add_single_one]; have := finsupp_sum_apply_add_of_mem_antidiagonal hx; have := finsupp_sum_apply_pos_of_ne_zero hx2; omega) i,
           ih x.2 (by have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) j⟩
        have h2 := hurwitzMul_sub_left_term_mem_subring S (Z m i) (sh k' (Z m j)) (α + Finsupp.single k 1) fun x hx hx1 =>
          ⟨ih x.1 (by have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) i,
           ih (x.2 + Finsupp.single k' 1) (by rw [finsupp_sum_apply_add_single_one]; have := finsupp_sum_apply_add_of_mem_antidiagonal hx; have := finsupp_sum_apply_pos_of_ne_zero hx1; omega) j⟩
        have h3 : ∑ p, c.wr k' i j p * hm (Z m p.1) (Z m p.2) (α + Finsupp.single k 1) ∈ S := S.sum_mem fun p _ =>
          S.mul_mem (hcwr k' i j p) (hurwitzMul_mem_subring S _ _ _ fun x hx =>
            ⟨ih x.1 (by have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) _, ih x.2 (by have := finsupp_sum_apply_add_of_mem_antidiagonal hx; omega) _⟩)
        have := S.add_mem (S.sub_mem h3 h1) h2
        convert this using 1
        linear_combination e
      obtain ⟨r, hr, hr1⟩ := hu m
      refine mem_subring_of_mul_sq_mem_of_unimodular S (fun j => Z m j 0) r (fun j => hY m j) hr hr1 _ fun j => ?_
      show Z m i (α + Finsupp.single k 1 + Finsupp.single k' 1) * Z m j 0 ^ 2 ∈ S
      have e : Z m i (α + Finsupp.single k 1 + Finsupp.single k' 1) * Z m j 0 ^ 2 =
          Z m j 0 * (Z m i (α + Finsupp.single k 1 + Finsupp.single k' 1) * Z m j 0 -
            Z m i 0 * Z m j (α + Finsupp.single k 1 + Finsupp.single k' 1)) +
          Z m i 0 * (Z m j 0 * Z m j (α + Finsupp.single k 1 + Finsupp.single k' 1)) := by ring
      rw [e]
      exact S.add_mem (S.mul_mem (hY m j) (hB i j)) (S.mul_mem (hY m i) (hA j))
  exact hall _ α le_rfl i

theorem Rel.unique (h : Rel c N Z) (h' : Rel c N Z') (hY : ∀ m i, Z m i 0 = Z' m i 0) (hu : Uni ⊤ Z)
    (h2 : ∃ u, u * ((2 * N : ℕ) : A) = 1) : Z = Z' := by
  obtain ⟨u, hu1⟩ := h2
  let D : Subring (A × A) := (RingHom.fst A A).eqLocus (RingHom.snd A A)
  have hD : ∀ x : A × A, x ∈ D ↔ x.1 = x.2 := fun x => Iff.rfl
  have hW : Rel (c.map fun a => (a, a)) N fun m i α => (Z m i α, Z' m i α) :=
    jetRelations_of_jointly_injective (RingHom.fst A A) (RingHom.snd A A) (fun x y h1 h2 => Prod.ext h1 h2) h h'
  have hc : (c.map fun a => (a, a)).All (· ∈ D) := ⟨fun _ => (hD _).2 rfl, fun _ => (hD _).2 rfl,
    fun _ _ => (hD _).2 rfl, fun _ _ _ => (hD _).2 rfl, fun _ _ _ _ => (hD _).2 rfl, fun _ _ _ _ => (hD _).2 rfl⟩
  have hUni : Uni D fun m i α => (Z m i α, Z' m i α) := by
    intro m
    obtain ⟨r, -, hr⟩ := hu m
    refine ⟨fun i => (r i, r i), fun i => (hD _).2 rfl, ?_⟩
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, ← hY, hr]
  have h2D : ∃ v ∈ D, v * ((2 * N : ℕ) : A × A) = 1 := ⟨(u, u), (hD _).2 rfl, by ext <;> simpa using hu1⟩
  funext m i α
  exact (hD _).1 (hW.mem D hc (fun m i => (hD _).2 (hY m i)) hUni h2D m i α)

end MumfordTateTateForms.LG
