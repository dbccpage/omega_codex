import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity.Strictness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.EisensteinContinuation₃
open IsLocalRing RegAux
variable {A B C X ι : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing X]
  {φ : B →+* X} {𝔪 : Ideal X} {𝔤 𝔶 : Ideal B} {x y : X}

theorem regAt_iff_inAt : RegAt φ 𝔪 𝔤 x ↔ InAt φ 𝔪 𝔤 ⊤ x := by simp [RegAt, InAt]

theorem RegAt.mono (h : RegAt φ 𝔪 𝔶 x) (le : 𝔤 ≤ 𝔶) : RegAt φ 𝔪 𝔤 x := fun n =>
  let ⟨s, hs, r⟩ := h n; ⟨s, fun e => hs (le e), r⟩

theorem regAt_map [h : 𝔤.IsPrime] (b : B) : RegAt φ 𝔪 𝔤 (φ b) := fun _ =>
  ⟨1, h.one_notMem, b, by simp⟩

theorem RegAt.add [𝔤.IsPrime] (h : RegAt φ 𝔪 𝔤 x) (h' : RegAt φ 𝔪 𝔤 y) : RegAt φ 𝔪 𝔤 (x + y) := by
  exact fun n => (regMod φ (𝔪 ^ n) 𝔤).add_mem (h n) (h' n)

theorem RegAt.mul [𝔤.IsPrime] (h : RegAt φ 𝔪 𝔤 x) (h' : RegAt φ 𝔪 𝔤 y) : RegAt φ 𝔪 𝔤 (x * y) := by
  exact fun n => (regMod φ (𝔪 ^ n) 𝔤).mul_mem (h n) (h' n)

theorem RegAt.neg (h : RegAt φ 𝔪 𝔤 x) : RegAt φ 𝔪 𝔤 (-x) := by
  intro n
  obtain ⟨s, hs, r, e⟩ := h n
  exact ⟨s, hs, -r, by convert neg_mem e using 1; rw [map_neg]; ring⟩

theorem RegAt.of_approx (h : ∀ n : ℕ, ∃ y, RegAt φ 𝔪 𝔤 y ∧ x - y ∈ 𝔪 ^ n) : RegAt φ 𝔪 𝔤 x := by
  intro n
  obtain ⟨y, hy, e⟩ := h n
  obtain ⟨s, hs, r, e'⟩ := hy n
  exact ⟨s, hs, r, by convert add_mem (Ideal.mul_mem_left _ (φ s) e) e' using 1; ring⟩

theorem RegAt.of_mul [𝔤.IsPrime] (le : 𝔪.comap φ ≤ 𝔤)
    (h : ∀ n : ℕ, ∃ u y, RegAt φ 𝔪 𝔤 u ∧ RegAt φ 𝔪 𝔤 y ∧ u * x - y ∈ 𝔪 ^ n ∧
      ∃ s, ∃ r ∉ 𝔤, φ s * u - φ r ∈ 𝔪) : RegAt φ 𝔪 𝔤 x := by
  intro n
  obtain ⟨u, y, hu, hy, e, s, r, hr, m⟩ := h n
  let R := regMod φ (𝔪 ^ n) 𝔤
  let ψ := φ.codRestrict R map_mem_regMod
  obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow (ψ r) (ψ r - ψ s * ⟨u, hu n⟩) n
  replace hw : φ r ^ n - (φ r - φ s * u) ^ n = (φ r - (φ r - φ s * u)) * w := congrArg Subtype.val hw
  refine regMod_of_congr (R.mul_mem (R.mul_mem (map_mem_regMod s) w.2) (hy n)) (t := r ^ n)
    (fun k => hr (Ideal.IsPrime.mem_of_pow_mem ‹_› _ k)) ?_
  convert add_mem (Ideal.mul_mem_left _ (φ s * w) e) 
    (Ideal.mul_mem_left _ x (Ideal.pow_mem_pow (sub_mem_comm_iff.1 m) n)) using 1
  rw [map_pow]; linear_combination x * hw

theorem RegAt.map (h : RegAt φ 𝔪 𝔤 x) {φ' : A →+* C} (f : B →+* A) (g : X →+* C)
    (comm : ∀ b, g (φ b) = φ' (f b)) {𝔪' : Ideal C} (le : 𝔪 ≤ 𝔪'.comap g) {z : Ideal A}
    (hz : z.comap f ≤ 𝔤) : RegAt φ' 𝔪' z (g x) := by
  intro n
  obtain ⟨s, hs, r, e⟩ := h n
  exact ⟨f s, fun k => hs (hz k), f r, by
    simpa [comm] using Ideal.le_comap_pow g n (Ideal.pow_right_mono le n e)⟩

theorem RegAt.trans (h : RegAt φ 𝔪 𝔤 x) {φ' : A →+* C} (g : X →+* C) {𝔪' : Ideal C}
    (le : 𝔪 ≤ 𝔪'.comap g) {z : Ideal A} [z.IsPrime] (hz : 𝔪'.comap φ' ≤ z)
    (reg : ∀ b, RegAt φ' 𝔪' z (g (φ b)))
    (unit : ∀ b ∉ 𝔤, ∃ s, ∃ r ∉ z, φ' s * g (φ b) - φ' r ∈ 𝔪') : RegAt φ' 𝔪' z (g x) := by
  refine .of_mul hz fun n => ?_
  obtain ⟨s, hs, r, e⟩ := h n
  exact ⟨_, _, reg s, reg r, by simpa using Ideal.le_comap_pow g n (Ideal.pow_right_mono le n e), unit s hs⟩

theorem regAt_of_root [𝔤.IsPrime] (le : 𝔪.comap φ ≤ 𝔤) (P : Polynomial B) (b : B)
    (root : P.eval₂ φ x = 0) (near : x - φ b ∈ 𝔪) (simple : P.derivative.eval b ∉ 𝔤) :
    RegAt φ 𝔪 𝔤 x := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := P) (a := b)
  obtain ⟨R, hR⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have d : P.derivative.eval b = Q.eval b := by
    simpa using congrArg (fun P : Polynomial B => P.derivative.eval b) hQ
  replace hQ := congrArg (Polynomial.eval₂ φ x) hQ
  replace hR := congrArg (Polynomial.eval₂ φ x) hR
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, root] at hQ hR
  intro n
  induction n with
  | zero => exact ⟨_, simple, 0, by simp⟩
  | succ n ih =>
    have a : x - φ b ∈ regMod φ (𝔪 ^ n) 𝔤 := Subring.sub_mem _ ih (map_mem_regMod b)
    have c : R.eval₂ φ x ∈ regMod φ (𝔪 ^ n) 𝔤 := by
      rw [Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (map_mem_regMod _) (Subring.pow_mem _ ih _)
    refine regMod_of_congr (sub_mem (map_mem_regMod (Q.eval b * b - P.eval b))
      (regMod_mul a (mul_mem c a) near (𝔪.mul_mem_left _ near))) simple ?_
    convert zero_mem (𝔪 ^ (n + 1)) using 1
    rw [d, map_sub, map_mul]; linear_combination -hQ - (x - φ b) * hR

theorem InAt.exists_eq [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    (sep : ⨅ n : ℕ, 𝔪 ^ n = ⊥) {I : Ideal B} (h : InAt φ 𝔪 (maximalIdeal B) I x) :
    ∃ b ∈ I, φ b = x := by
  have (n : ℕ) : ∃ r ∈ I, x - φ r ∈ 𝔪 ^ n := by
    obtain ⟨s, hs, r, hr, e⟩ := h n
    obtain ⟨t, ht⟩ := (notMem_maximalIdeal.1 hs).exists_left_inv
    refine ⟨t * r, I.mul_mem_left _ hr, ?_⟩
    have := Ideal.mul_mem_left _ (φ t) e
    rwa [mul_sub, ← mul_assoc, ← map_mul, ← map_mul, ht, map_one, one_mul] at this
  choose r hr e using this
  obtain ⟨b, -, hb⟩ := ArtinSoluble.CA.exists_mem_cosets (fun n : ℕ => I ⊓ (𝔪 ^ n).comap φ)
    (Antitone.directed_ge fun _ _ h => inf_le_inf_left _ (Ideal.comap_mono (Ideal.pow_le_pow_right h))) r
    (fun i j => (le_total i j).elim
      (fun l => Ideal.mem_sup_left ⟨sub_mem (hr i) (hr j), by
        simpa using sub_mem (Ideal.pow_le_pow_right l (e j)) (e i)⟩)
      fun l => Ideal.mem_sup_right ⟨sub_mem (hr i) (hr j), by
        simpa using sub_mem (e j) (Ideal.pow_le_pow_right l (e i))⟩) 0 0 (by simp)
  exact ⟨b, (I.sub_mem_iff_left (hr 0)).1 (hb 0).1, sub_eq_zero.1 (sep.le (Ideal.mem_iInf.2 fun n => by
    simpa using sub_mem (Ideal.mem_comap.1 (hb n).2) (e n)))⟩

theorem exists_pow_mul_of_regAt (b : B)
    (h : ∀ 𝔤 : Ideal B, 𝔤.IsPrime → 𝔪.comap φ ≤ 𝔤 → b ∉ 𝔤 → RegAt φ 𝔪 𝔤 x) (n : ℕ) :
    ∃ (k : ℕ) (r : B), φ b ^ k * x - φ r ∈ 𝔪 ^ n := by
  let J : Ideal B :=
    { carrier := {s | ∃ r, φ s * x - φ r ∈ 𝔪 ^ n}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨r, e⟩ ⟨r', e'⟩ => ⟨r + r', by
        convert add_mem e e' using 1; simp only [map_add]; ring⟩
      smul_mem' := fun c _ ⟨r, e⟩ => ⟨c * r, by
        convert Ideal.mul_mem_left _ (φ c) e using 1; simp only [smul_eq_mul, map_mul]; ring⟩ }
  obtain ⟨k, r, e⟩ : b ∈ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine Ideal.mem_sInf.2 fun 𝔤 ⟨le, hg⟩ => by_contra fun hb => ?_
    obtain ⟨s, hs, e⟩ := h 𝔤 hg (fun a ha => hg.mem_of_pow_mem n (le ⟨0, by
      simpa using Ideal.mul_mem_right x _ (Ideal.pow_mem_pow (Ideal.mem_comap.1 ha) n)⟩)) hb n
    exact hs (le e)
  exact ⟨k, r, by simpa using e⟩

variable [Fintype ι]

theorem IsCoord.comp {κ : Type} [Fintype κ] {τ : ι → X} (h : IsCoord τ) {f : κ → ι}
    (hf : Function.Injective f) : IsCoord (τ ∘ f) := by
  obtain ⟨r, m, ind⟩ := h
  refine ⟨r, fun _ => m _, fun c e k => ?_⟩
  rw [← hf.extend_apply c 0 k]
  refine ind _ ?_ _
  rwa [← Fintype.sum_of_injective f hf (fun k => c k * (τ ∘ f) k) _
    (fun i hi => by simp [Function.extend_apply' _ _ _ hi]) fun k => by simp [hf.extend_apply]]

theorem IsCoord.isFrame {τ : ι → X} (h : IsCoord τ) : IsFrame τ := by
  classical
  have prime {κ : Type} [Fintype κ] {σ : κ → X} (h : IsCoord σ) : (ideal σ).IsPrime := by
    obtain ⟨_, m, i⟩ := h
    have := RegularLocalRings.Indep.quotient ⟨m, i⟩
    exact (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)
  refine isFrame_of_regular (prime h) fun T i hi x hx => ?_
  have p := prime (h.comp (Subtype.val_injective (p := (· ∈ T))))
  rw [ideal, Set.range_comp, Subtype.range_coe] at p
  refine (p.mem_or_mem hx).resolve_left fun m => ?_
  obtain ⟨_, -, ind⟩ := h
  obtain ⟨l, hl, e⟩ := (Finsupp.mem_span_image_iff_linearCombination X).1 m
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at e
  simp only [smul_eq_mul] at e
  have one : ∑ j, (Pi.single i 1 : ι → X) j * τ j = τ i := single_one_dotProduct i τ
  have := ind (Pi.single i 1 - ⇑l) (by simp [sub_mul, e, one]) i
  simp [(Finsupp.mem_supported' _ _).1 hl i hi] at this

theorem IsFrame.mem_of_mul_mem {τ : ι → X} (h : IsFrame τ) (hy : y ∉ ideal τ) {n : ℕ}
    (e : y * x ∈ ideal τ ^ n) : x ∈ ideal τ ^ n := by
  exact primary h hy e

section frame
variable {τ : ι → B} (frame : IsFrame (φ ∘ τ)) [𝔤.IsPrime] (le : (ideal (φ ∘ τ)).comap φ ≤ 𝔤)
  (smooth : ∀ b, φ b ∈ ideal (φ ∘ τ) → InAt φ (ideal (φ ∘ τ)) 𝔤 (ideal τ) (φ b))
include frame le smooth

theorem RegAt.inAt_monomials (h : RegAt φ (ideal (φ ∘ τ)) 𝔤 x) (M : Set (ι → ℕ))
    (mem : x ∈ (Ideal.span ((fun d => ∏ i, τ i ^ d i) '' M)).map φ) :
    InAt φ (ideal (φ ∘ τ)) 𝔤 (Ideal.span ((fun d => ∏ i, τ i ^ d i) '' M)) x := by
  exact strict frame smooth h M mem

theorem RegAt.of_pow_mul (i : ι) (m : ℕ) (h : RegAt φ (ideal (φ ∘ τ)) 𝔤 (φ (τ i) ^ m * x)) :
    RegAt φ (ideal (φ ∘ τ)) 𝔤 x := by
  classical
  intro n
  have hM : mons τ {Pi.single i m} = Ideal.span {τ i ^ m} := by simp [mons, mon_single]
  obtain ⟨s, hs, r, hr, e⟩ := strict frame smooth h {Pi.single i m} (by
    rw [hM, ← map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))) (n + m)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (hM.le hr)
  refine ⟨s, hs, r, cancel frame (Pi.single i m) ?_⟩
  simpa [mon_single, mul_sub, mul_left_comm] using e

end frame

theorem regAt_of_height_le_one [IsNoetherianRing B] {τ : ι → B} (frame : IsFrame (φ ∘ τ))
    (comap : (ideal (φ ∘ τ)).comap φ = ideal τ) [IsIntegrallyClosed (B ⧸ ideal τ)] [𝔶.IsPrime]
    (h : ∀ 𝔤 : Ideal B, 𝔤.IsPrime → ideal τ ≤ 𝔤 → 𝔤 ≤ 𝔶 →
      (𝔤.map (Ideal.Quotient.mk (ideal τ))).height ≤ 1 → RegAt φ (ideal (φ ∘ τ)) 𝔤 x) :
    RegAt φ (ideal (φ ∘ τ)) 𝔶 x := by
  intro n
  by_cases le : ideal τ ≤ 𝔶
  swap
  · obtain ⟨s, hs, k⟩ := SetLike.not_le_iff_exists.1 le
    exact ⟨s ^ n, fun m => k (Ideal.IsPrime.mem_of_pow_mem ‹_› _ m), 0, by
      simpa using Ideal.mul_mem_right x _ (map_mem_pow φ (Ideal.pow_mem_pow hs n))⟩
  have prime : (ideal τ).IsPrime := comap ▸ frame.prime.comap φ
  induction n with
  | zero => exact ⟨1, Ideal.IsPrime.one_notMem ‹_›, 0, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, r, e⟩ := ih
    refine regMod_of_congr (Subring.add_mem _ (x := φ s * x - φ r) ?_ (map_mem_regMod r)) hs (by simp)
    have ex (𝔤 : Ideal B) (hg : 𝔤.IsPrime) a b c := exists_initial (𝔤 := 𝔤) frame
      (fun _ hb _ => InMod.map (comap.le hb))
      (Subring.sub_mem _ (Subring.mul_mem _ (map_mem_regMod s) (h 𝔤 hg a b c _)) (map_mem_regMod r)) e
    generalize φ s * x - φ r = y at ex ⊢
    obtain ⟨a, ha, c, e⟩ := ex _ prime le_rfl le (by simp)
    obtain ⟨t, ht, r, hr, e⟩ : InMod φ (ideal (φ ∘ τ) ^ (n + 1)) 𝔶 (Ideal.span {a}) (φ a * y) := by
      refine .of_congr (.sum fun d hd => ?_) (Ideal.IsPrime.one_notMem ‹_›) (by rw [map_one, one_mul]; exact e)
      obtain ⟨t, ht, r, m⟩ := hartogs_quotient (𝔤 := 𝔶) (b := c d) ha fun 𝔤 hg h1 h2 h3 => by
        obtain ⟨t, ht, c', e'⟩ := ex 𝔤 hg h1 h2 h3
        refine ⟨t, ht, c' d, comap.le (coeff_mem frame le_rfl (c := fun d => φ (t * c d - a * c' d)) ?_ hd)⟩
        convert sub_mem (Ideal.mul_mem_left _ (φ a) e') (Ideal.mul_mem_left _ (φ t) e) using 1
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
      refine ⟨t, ht, a * (r * mon τ d), Ideal.mem_span_singleton.2 (dvd_mul_right _ _), ?_⟩
      convert map_mem_pow φ (mul_mon_mem m hd) using 1
      simp only [map_sub, map_mul, map_mon]; ring
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hr
    exact ⟨t, ht, r, primary frame (y := φ a) (fun m => ha (comap.le m)) (by
      convert e using 1; rw [map_mul]; ring)⟩

theorem RegAt.descend {τ : ι → B} (frame : IsFrame (φ ∘ τ))
    (rat : RegAt φ (ideal (φ ∘ τ)) ((ideal (φ ∘ τ)).comap φ) x)
    {φ' : A →+* C} (f : B →+* A) (flat : f.Flat) (g : X →+* C) (comm : ∀ b, g (φ b) = φ' (f b))
    (frame' : IsFrame (φ' ∘ f ∘ τ)) (comap : (ideal (φ' ∘ f ∘ τ)).comap φ' = ideal (f ∘ τ))
    {z : Ideal A} [z.IsPrime] (h : RegAt φ' (ideal (φ' ∘ f ∘ τ)) z (g x)) :
    RegAt φ (ideal (φ ∘ τ)) (z.comap f) x := by
  intro n
  obtain ⟨s, hs, r, e⟩ := rat n
  obtain ⟨s', hs', r', e'⟩ := h n
  have eg := map_mem_pow g e
  rw [show g ∘ φ ∘ τ = φ' ∘ f ∘ τ from funext fun _ => comm _] at eg
  have m : s' * f r - f s * r' ∈ (ideal τ ^ n).map f := by
    rw [Ideal.map_pow, map_ideal]
    refine mem_pow_of_map frame' comap ?_
    convert sub_mem (Ideal.mul_mem_left _ (φ' (f s)) e') (Ideal.mul_mem_left _ (φ' s') eg) using 1
    simp only [map_sub, map_mul, comm]; ring
  by_contra no
  let _ := f.toAlgebra
  have : Module.Flat B A := flat
  refine hs' (Ideal.map_comap_le (f := f) (ArtinSoluble.FlatColon.mem (I := Ideal.span {s} ⊔ ideal τ ^ n) (a := r)
    (fun t ht => by_contra fun nt => ?_) ?_))
  · obtain ⟨a, k, hk, E⟩ := Ideal.mem_span_singleton_sup.1 ht
    refine no ⟨t, nt, a, primary frame (y := φ s) hs ?_⟩
    convert add_mem (Ideal.mul_mem_left _ (φ t) e) (map_mem_pow φ hk) using 1
    replace E := congrArg φ E
    simp only [map_add, map_mul] at E
    linear_combination -E
  · rw [mul_comm]
    exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right r' _ (Ideal.mem_map_of_mem f
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self s))))).1 (Ideal.map_mono le_sup_right m)

end ArtinAllFields.EisensteinContinuation₃
