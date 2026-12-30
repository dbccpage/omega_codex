import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
set_option autoImplicit false
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter IsLocalRing ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.UltralimitLink
variable {p : ℕ} [Fact p.Prime] {E : Cf p} (B : CompleteNoetherianLocalAlgebra E)

theorem finite_quotient_maximalIdeal (fd : FiniteDimensional ℚ_[p] E) : Finite (B.R ⧸ maximalIdeal B.R) := by
  obtain ⟨T, hT⟩ := LocalLiftingRing.net fd one_pos
  refine Finite.of_surjective (fun t : T => Ideal.Quotient.mk (maximalIdeal B.R) (algebraMap _ B.R t.1)) fun x => ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨o, ho⟩ := B.res r
  obtain ⟨t, ht, h⟩ := hT o
  refine ⟨⟨t, ht⟩, (Ideal.Quotient.eq.2 ?_).symm⟩
  have h1 := B.lam _ h
  rw [map_sub] at h1
  simpa using add_mem ho h1

theorem finite_quotient_maximalIdeal_pow₂ (fd : FiniteDimensional ℚ_[p] E) (j : ℕ) : Finite (B.R ⧸ maximalIdeal B.R ^ j) := by
  have := finite_quotient_maximalIdeal B fd
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) j

theorem closed (I : Ideal B.R) {a : B.R} (h : ∀ j : ℕ, a ∈ I ⊔ maximalIdeal B.R ^ j) : a ∈ I := by
  by_cases hI : I = ⊤
  · simp [hI]
  have : Nontrivial (B.R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hne : (maximalIdeal B.R).map (Ideal.Quotient.mk I) ≠ ⊤ := fun e => by
    have e2 := congrArg (Ideal.comap (Ideal.Quotient.mk I)) e
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 (le_maximalIdeal hI), Ideal.comap_top] at e2
    exact (maximalIdeal.isMaximal B.R).ne_top e2
  have : IsLocalRing (B.R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [← Submodule.mem_bot (R := B.R ⧸ I), ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hne, Submodule.mem_iInf]
  intro j
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (h j)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow] at this

theorem haus {a : B.R} (h : ∀ j : ℕ, a ∈ maximalIdeal B.R ^ j) : a = 0 :=
  (Submodule.mem_bot (R := B.R)).1 (closed B ⊥ fun j => by simpa using h j)

theorem ulim (fd : FiniteDimensional ℚ_[p] E) (f : ℕ → B.R) :
    ∃ a : B.R, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n - a ∈ maximalIdeal B.R ^ j := by
  have key : ∀ j : ℕ, ∃ b : B.R, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n - b ∈ maximalIdeal B.R ^ j := fun j => by
    have := finite_quotient_maximalIdeal_pow₂ B fd j
    obtain ⟨c, -, hc⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_univ (α := B.R ⧸ maximalIdeal B.R ^ j))
      (f := (hyperfilter ℕ).map fun n => Ideal.Quotient.mk (maximalIdeal B.R ^ j) (f n)) Filter.univ_mem
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨b, ?_⟩
    have h : {Ideal.Quotient.mk (maximalIdeal B.R ^ j) b} ∈
        (hyperfilter ℕ).map fun n => Ideal.Quotient.mk (maximalIdeal B.R ^ j) (f n) := by
      rw [hc]; exact Set.mem_singleton _
    exact Filter.mem_of_superset (Ultrafilter.mem_map.1 h) fun n hn => Ideal.Quotient.eq.1 hn
  choose b hb using key
  have := B.complete
  obtain ⟨a, ha⟩ := LocalLiftingRing.prec_ex (I := maximalIdeal B.R) b fun i j hij => by
    obtain ⟨n, h1, h2⟩ := ((hb i).and (hb j)).exists
    simpa using sub_mem (Ideal.pow_le_pow_right hij h2) h1
  exact ⟨a, fun j => (hb j).mono fun n hn => by simpa using add_mem hn (ha j)⟩

theorem exists_ultralimit_matrix (fd : FiniteDimensional ℚ_[p] E) {N : ℕ} (M : ℕ → Matrix (Fin N) (Fin N) B.R) :
    ∃ X : Matrix (Fin N) (Fin N) B.R, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      Cong (maximalIdeal B.R ^ j) (M n) X := by
  choose X hX using fun a b => ulim B fd fun n => M n a b
  exact ⟨X, fun j => eventually_all.2 fun a => eventually_all.2 fun b => hX a b j⟩

variable {B}

theorem cong_map {N : ℕ} {J : Ideal B.R} {X Y : Matrix (Fin N) (Fin N) B.R} :
    Cong J X Y ↔ X.map (Ideal.Quotient.mk J) = Y.map (Ideal.Quotient.mk J) := by
  simp [Cong, ← Matrix.ext_iff, Ideal.Quotient.eq]

theorem haus_mat {N : ℕ} {X Y : Matrix (Fin N) (Fin N) B.R}
    (h : ∀ j : ℕ, X.map (Ideal.Quotient.mk (maximalIdeal B.R ^ j)) = Y.map (Ideal.Quotient.mk _)) : X = Y :=
  Matrix.ext fun a b => sub_eq_zero.1 (haus B fun j => cong_map.2 (h j) a b)

theorem haus_GL {N : ℕ} {X Y : GL (Fin N) B.R} (h : ∀ j : ℕ, Matrix.GeneralLinearGroup.map
    (Ideal.Quotient.mk (maximalIdeal B.R ^ j)) X = Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _) Y) : X = Y :=
  Units.ext (haus_mat fun j => congrArg Units.val (h j))

theorem unit_of {N : ℕ} {J : Ideal B.R} (hJ : J ≤ maximalIdeal B.R) (M : Matrix (Fin N) (Fin N) B.R)
    (h : IsUnit (M.map (Ideal.Quotient.mk J)).det) : IsUnit M := by
  refine (Matrix.isUnit_iff_isUnit_det M).2 (notMem_maximalIdeal.1 fun hm => ?_)
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  have h2 := h.map (Ideal.Quotient.factor hJ)
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.2 hm] at h2
  exact not_isUnit_zero h2

theorem GL_surj {N : ℕ} {J : Ideal B.R} (hJ : J ≤ maximalIdeal B.R) (X : GL (Fin N) (B.R ⧸ J)) :
    ∃ Y : GL (Fin N) B.R, Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Y = X := by
  choose M hM using fun a b => Ideal.Quotient.mk_surjective (X.val a b)
  have e : (Matrix.of M).map (Ideal.Quotient.mk J) = X.val := Matrix.ext hM
  obtain ⟨u, hu⟩ := unit_of hJ (Matrix.of M) (e ▸ (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit)
  exact ⟨u, Units.ext ((congrArg (fun Z => Matrix.map Z (Ideal.Quotient.mk J)) hu).trans e)⟩

variable (B) in
theorem exists_ultralimit_generalLinearGroup (fd : FiniteDimensional ℚ_[p] E) {N : ℕ} (U : ℕ → GL (Fin N) B.R) :
    ∃ X : GL (Fin N) B.R, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal B.R ^ j)) X =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _) (U n) := by
  obtain ⟨X, hX⟩ := exists_ultralimit_matrix B fd fun n => (U n).val
  obtain ⟨n, hn⟩ := (hX 1).exists
  obtain ⟨u, hu⟩ := unit_of (pow_one (maximalIdeal B.R)).le X (by
    rw [← cong_map.1 hn]
    exact (Matrix.isUnit_iff_isUnit_det _).1
      ((U n).isUnit.map (Ideal.Quotient.mk (maximalIdeal B.R ^ 1)).mapMatrix))
  exact ⟨u, fun j => (hX j).mono fun n hn => Units.ext (by simpa [hu] using (cong_map.1 hn).symm)⟩

def sat (𝔞 : Ideal B.R) (n : ℕ) : Ideal B.R where
  carrier := {a | ∃ k : ℕ, (p : B.R) ^ k * a ∈ 𝔞 ^ n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    convert add_mem (Ideal.mul_mem_left _ ((p : B.R) ^ l) hk) (Ideal.mul_mem_left _ ((p : B.R) ^ k) hl) using 1
    ring
  smul_mem' := by
    rintro c a ⟨k, hk⟩
    refine ⟨k, ?_⟩
    convert Ideal.mul_mem_left _ c hk using 1
    simp only [smul_eq_mul]; ring

theorem sat_anti (𝔞 : Ideal B.R) {n l : ℕ} (h : n ≤ l) : sat 𝔞 l ≤ sat 𝔞 n :=
  fun _ ⟨k, hk⟩ => ⟨k, Ideal.pow_le_pow_right h hk⟩

theorem cast_p (x : B.R →ₐ[OE E] OE E) (k : ℕ) : x ((p : B.R) ^ k) ≠ 0 := by
  rw [map_pow, map_natCast]
  exact pow_ne_zero _ fun h => LocalLiftingRing.l_ne (l := p) (by simpa using congrArg Subtype.val h)

section pts
variable {𝔞 : Ideal B.R} {x₀ x₁ : B.R →ₐ[OE E] OE E} (hk : 𝔞 = RingHom.ker x₀ ⊓ RingHom.ker x₁)
include hk

theorem sat_le {n : ℕ} (hn : 1 ≤ n) : sat 𝔞 n ≤ 𝔞 := by
  rintro a ⟨k, hka⟩
  have h := Ideal.pow_le_self (by omega) hka
  rw [hk] at h ⊢
  obtain ⟨h0, h1⟩ := h
  rw [SetLike.mem_coe, RingHom.mem_ker, map_mul] at h0 h1
  exact ⟨(mul_eq_zero.1 h0).resolve_left (cast_p x₀ k), (mul_eq_zero.1 h1).resolve_left (cast_p x₁ k)⟩

theorem a_le : 𝔞 ≤ maximalIdeal B.R := fun a ha => by
  rw [hk] at ha
  refine (mem_maximalIdeal a).2 fun hu => not_isUnit_zero (M₀ := OE E) ?_
  simpa [(RingHom.mem_ker.1 ha.1 : x₀ a = 0)] using hu.map x₀

theorem sat_bot (hd : IsDomain B.R) {a : B.R} (h : ∀ n, a ∈ sat 𝔞 n) : a = 0 := by
  let P : Ideal B.R := RingHom.ker x₀
  have : P.IsPrime := RingHom.ker_isPrime _
  have : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  refine hinj ?_
  rw [map_zero, ← Submodule.mem_bot (R := Localization.AtPrime P),
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top,
    Submodule.mem_iInf]
  intro n
  obtain ⟨k, hka⟩ := h n
  have h1 : (p : B.R) ^ k * a ∈ P ^ n := Ideal.pow_right_mono (hk ▸ inf_le_left) n hka
  have h2 := Ideal.mem_map_of_mem (algebraMap B.R (Localization.AtPrime P)) h1
  rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal, map_mul] at h2
  exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (⟨_, cast_p x₀ k⟩ : P.primeCompl))).1 h2

theorem sat_small (fd : FiniteDimensional ℚ_[p] E) (hd : IsDomain B.R) (j : ℕ) :
    ∃ n, sat 𝔞 n ≤ maximalIdeal B.R ^ j := by
  by_contra! hc
  choose a ha hna using fun n => SetLike.not_le_iff_exists.1 (hc n)
  obtain ⟨c, hc'⟩ := ulim B fd a
  have h0 : c = 0 := sat_bot hk hd fun n => closed B _ fun i => by
    obtain ⟨l, h1, h2⟩ := ((hc' i).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))).exists
    have h3 := sub_mem (Submodule.mem_sup_left (T := maximalIdeal B.R ^ i) (sat_anti 𝔞 h2 (ha l)))
      (Submodule.mem_sup_right (S := sat 𝔞 n) h1)
    simpa using h3
  obtain ⟨l, hl⟩ := (hc' j).exists
  exact hna l (by simpa [h0] using hl)

theorem fin_a (fd : FiniteDimensional ℚ_[p] E) : Module.Finite (OE E) (B.R ⧸ 𝔞) := by
  have : IsNoetherianRing (OE E) := LocalLiftingRing.noethO fd
  let f : (B.R ⧸ 𝔞) →ₐ[OE E] OE E × OE E := Ideal.Quotient.liftₐ 𝔞 (x₀.prod x₁) fun a ha => by
    rw [hk] at ha
    exact Prod.ext ha.1 ha.2
  refine Module.Finite.of_injective f.toLinearMap ((injective_iff_map_eq_zero f).2 fun y hy => ?_)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq_zero_iff_mem, hk]
  exact ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩

theorem fin_sat (fd : FiniteDimensional ℚ_[p] E) (n : ℕ) : Module.Finite (OE E) (B.R ⧸ sat 𝔞 n) := by
  have := fin_a hk fd
  have key : ∀ n : ℕ, ∃ N : Submodule (OE E) B.R, N.FG ∧ ∀ b : B.R, ∃ m ∈ N, b - m ∈ 𝔞 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨⊥, Submodule.fg_bot, fun b => ⟨0, zero_mem _, by simp⟩⟩
    | succ n ih =>
      obtain ⟨N, hN, hb⟩ := ih
      obtain ⟨s, hs⟩ := (this.fg_top : (⊤ : Submodule (OE E) (B.R ⧸ 𝔞)).FG)
      choose σ hσ using fun y : B.R ⧸ 𝔞 => Ideal.Quotient.mk_surjective y
      let M : Submodule (OE E) B.R := Submodule.span _ (σ '' (s : Set (B.R ⧸ 𝔞)))
      have hM : ∀ b : B.R, ∃ m ∈ M, b - m ∈ 𝔞 := fun b => by
        have h : (Ideal.Quotient.mk 𝔞 b) ∈ Submodule.map (Ideal.Quotient.mkₐ (OE E) 𝔞).toLinearMap M := by
          rw [Submodule.map_span, ← Set.image_comp]
          simp [Function.comp_def, hσ, hs]
        obtain ⟨m, hm, e⟩ := h
        exact ⟨m, hm, Ideal.Quotient.eq.1 e.symm⟩
      obtain ⟨t, ht⟩ := IsNoetherian.noetherian (𝔞 ^ n)
      refine ⟨N ⊔ M * Submodule.span _ (t : Set B.R), hN.sup ((Submodule.fg_span
        (s.finite_toSet.image σ)).mul (Submodule.fg_span t.finite_toSet)), fun b => ?_⟩
      obtain ⟨m, hm, h⟩ := hb b
      suffices ∀ z ∈ 𝔞 ^ n, ∃ w ∈ M * Submodule.span (OE E) (t : Set B.R), z - w ∈ 𝔞 ^ (n + 1) by
        obtain ⟨w, hw, hw'⟩ := this _ h
        exact ⟨m + w, Submodule.add_mem_sup hm hw, by rwa [sub_sub] at hw'⟩
      intro z hz
      rw [← ht] at hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_finset'.1 hz
      choose m' hm' hd using fun g : t => hM (c g)
      refine ⟨∑ g, m' g * (g : B.R), Submodule.sum_mem _ fun g _ =>
        Submodule.mul_mem_mul (hm' g) (Submodule.subset_span g.2), ?_⟩
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun g _ => ?_
      rw [smul_eq_mul, ← sub_mul, pow_succ']
      exact Ideal.mul_mem_mul (hd g) (ht ▸ Submodule.subset_span g.2)
  obtain ⟨N, hN, hb⟩ := key n
  have := Module.Finite.iff_fg.2 hN
  refine Module.Finite.of_surjective ((Ideal.Quotient.mkₐ (OE E) (sat 𝔞 n)).toLinearMap.comp N.subtype) fun y => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨m, hm, h⟩ := hb b
  exact ⟨⟨m, hm⟩, Ideal.Quotient.eq.2 ⟨0, by simpa using neg_mem h⟩⟩

theorem free_sat (fd : FiniteDimensional ℚ_[p] E) (n : ℕ) : Module.Free (OE E) (B.R ⧸ sat 𝔞 n) := by
  have : IsPrincipalIdealRing (OE E) := DworkFamily.StableLatticeBoundedMonoid.pid E fd
  have := fin_sat hk fd n
  have : Module.IsTorsionFree (OE E) (B.R ⧸ sat 𝔞 n) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.2 fun r y hr => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    by_contra hcon
    push Not at hcon
    obtain ⟨hr0, hb⟩ := hcon
    apply hb
    obtain ⟨k, hk'⟩ : ∃ k : ℕ, r ∣ (p : OE E) ^ k := by
      have h0 : (r : Ql p) ≠ 0 := fun e => hr0 (Subtype.ext e)
      obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) (LocalLiftingRing.norm_l (l := p))
      exact ⟨k, LocalLiftingRing.dvd_of_norm h0 (by simpa [norm_pow] using hk'.le)⟩
    obtain ⟨u, hu⟩ := hk'
    rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hr
    obtain ⟨l, hl⟩ := hr
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨k + l, ?_⟩
    have e : (p : B.R) ^ k = algebraMap (OE E) B.R r * algebraMap _ _ u := by
      rw [← map_mul, ← hu, map_pow, map_natCast]
    convert Ideal.mul_mem_left _ (algebraMap (OE E) B.R u) hl using 1
    rw [pow_add, e]; ring
  exact Module.free_of_finite_type_torsion_free'

omit hk in
theorem pt_small (fd : FiniteDimensional ℚ_[p] E) (x : B.R →ₐ[OE E] OE E) (j : ℕ) :
    ∃ i : ℕ, ∀ a ∈ maximalIdeal B.R ^ i, x a ∈ Ideal.span {(p : OE E) ^ j} := by
  obtain ⟨ϖ, h0, h1, h2⟩ := LocalLiftingRing.unif fd
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (pow_ne_zero j (LocalLiftingRing.l_ne (l := p)))) h1
  refine ⟨i, fun a ha => ?_⟩
  have hm : (maximalIdeal B.R).map x ≤ Ideal.span {ϖ} := Ideal.map_le_iff_le_comap.2 fun b hb => by
    refine Ideal.mem_span_singleton.2 (h2 _ (not_not.1 fun hn => ?_))
    have hu : IsUnit (algebraMap (OE E) B.R (x b)) := (LocalLiftingRing.unit_iff.2 hn).map _
    have hker : b - algebraMap (OE E) B.R (x b) ∈ RingHom.ker x := by simp [RingHom.mem_ker]
    refine (mem_maximalIdeal _).1 ?_ hu
    have := le_maximalIdeal (RingHom.ker_ne_top x) hker
    simpa using sub_mem hb this
  have h3 := Ideal.pow_right_mono hm i (Ideal.map_pow (f := x) (maximalIdeal B.R) i ▸ Ideal.mem_map_of_mem x ha)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3
  refine Ideal.mem_span_singleton.2 ((dvd_trans ?_) h3)
  refine LocalLiftingRing.dvd_of_norm (by simp [(Fact.out : p.Prime).ne_zero]) ?_
  simpa [norm_pow] using hi.le

end pts
end ArtinGaloisProofs.UltralimitLink
