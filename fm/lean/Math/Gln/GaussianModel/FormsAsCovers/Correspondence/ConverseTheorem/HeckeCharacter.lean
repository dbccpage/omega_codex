import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.InfinityTypes
import Gln.GaussianModel.Foundations.Hecke.Characters

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Close.Converse

open NumberField AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement.Hecke InfinitePlace.Completion
open GaussianFoundations.Statement (Hecke)
open AutomorphicGLn.Family (orderSet)

variable {k : Type} [Field k] [NumberField k] [q : IsImaginaryQuadratic k]

theorem subsingleton_infinite : Subsingleton (InfinitePlace k) := Fintype.card_le_one_iff_subsingleton.1 <| by
  have := q.complex
  have := IsTotallyComplex.finrank k
  have := q.degree
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]; omega

variable (k) in
theorem exists_apart : ∃ ψ : Hecke k, ψ.𝔪 = ⊤ ∧ ∀ {v w : Place k} {j : ℕ}, ResidueFieldSize v = ResidueFieldSize w → j ≠ 0 → ψ.χ v.asIdeal ^ j = ψ.χ w.asIdeal ^ j → v = w := by
  have := subsingleton_infinite (k := k)
  have i : InfinitePlace k := Classical.arbitrary _
  obtain ⟨C, h⟩ := Automorphic.Fourth.Resolve.exists_near k
  obtain ⟨ψ, top, -, le⟩ := h ⊤ (by simp) 1 fun _ => ⟨0, C + 1⟩
  have ne : ψ.n i ≠ 0 := fun z => by
    have := (Complex.im_le_norm _).trans ((norm_le_pi_norm _ i).trans le)
    norm_num [Automorphic.Fourth.Resolve.typeOf, z] at this
  refine ⟨ψ, top, fun {v w j} norm pos e => ?_⟩
  obtain ⟨h, card, order⟩ : ∃ h ≠ 0, ∀ c : ClassGroup (𝓞 k), c ^ (h : ℕ) = 1 := ⟨_, Fintype.card_ne_zero (α := ClassGroup (𝓞 k)), fun _ => pow_card_eq_one⟩
  have gen (v : Place k) : ∃ a : 𝓞 k, v.asIdeal ^ (j * h) = .span {a} := by
    have m := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j v.ne_bot)
    have e : ClassGroup.mk0 ⟨_, m⟩ ^ h = 1 := order _
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff, ← pow_mul] at e
    exact e.1
  choose a gen using gen
  have nz v : a v ≠ 0 := fun z => pow_ne_zero _ v.ne_bot ((gen v).trans (by simp [z]))
  have size v : i (a v) ^ i.mult = (ResidueFieldSize v ^ (j * h) : ℕ) := by
    rw [← Fintype.prod_subsingleton (fun i : InfinitePlace k => i (a v) ^ i.mult), InfinitePlace.prod_eq_abs_norm,
      show ResidueFieldSize v ^ (j * h) = _ from (map_pow Ideal.absNorm ..).symm, gen]
    simp [← Algebra.coe_norm_int]
  have same : i (a v) = i (a w) := (pow_left_inj₀ (apply_nonneg ..) (apply_nonneg ..) i.mult_ne_zero).1 (by rw [size, size, norm])
  replace e := congr($e ^ h)
  have value v := ψ.eq_arch (nz v) (by simp [top])
  simp only [← pow_mul, ← map_pow, gen, value, GaussianFoundations.Statement.Hecke.arch, MonoidHom.coe_mk, OneHom.coe_mk,
    Fintype.prod_subsingleton _ i, unitaryComplexCharacter, InfinitePlace.norm_embedding_eq, same, div_zpow] at e
  have z : (i (a w) : ℂ) ≠ 0 := by simp [nz]
  rw [mul_right_inj' (by simp [z]), div_left_inj' (zpow_ne_zero _ z), ← map_zpow₀ i.embedding, ← map_zpow₀ i.embedding, i.embedding.injective.eq_iff] at e
  obtain ⟨n, ne, e⟩ : ∃ n ≠ 0, a v ^ (n : ℕ) = a w ^ n := by
    obtain ⟨n, s | s⟩ := (ψ.n i).eq_nat_or_neg <;> exact ⟨n, by omega, RingOfIntegers.ext (by simpa [s] using e)⟩
  replace e := congrArg (fun x => Ideal.span {x}) e
  simp only [← Ideal.span_singleton_pow, ← gen, ← pow_mul] at e
  exact IsDedekindDomain.HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq v.prime w.prime).1
    (v.prime.dvd_of_dvd_pow ((dvd_pow_self _ (by simp [pos, ne, card])).trans e.dvd)))

theorem exists_completion (w : InfinitePlace k) : ∃ ι : ℂ →+* w.Completion, Continuous ι ∧ ∀ a, ι (emb k a) = algebraMap k _ a := by
  have c := q.complex.isComplex w
  obtain ⟨σ, cont, e⟩ : ∃ σ : ℂ →+* ℂ, Continuous σ ∧ ∀ a, σ (emb k a) = w.embedding a := by
    obtain rfl := subsingleton_infinite.elim w (.mk (emb k))
    obtain e | e := InfinitePlace.embedding_mk_eq (emb k) <;> rw [e]
    exacts [⟨.id _, continuous_id, fun _ => rfl⟩, ⟨starRingEnd _, continuous_star, fun _ => rfl⟩]
  exact ⟨(ringEquivComplexOfIsComplex c).symm.toRingHom.comp σ, (isometryEquivComplexOfIsComplex c).symm.continuous.comp cont,
    fun a => (ringEquivComplexOfIsComplex c).symm_apply_eq.2 ((e a).trans (by simp))⟩

theorem exists_adelic {ψ : Hecke k} (top : ψ.𝔪 = ⊤) : ∃ Λ : G k 1 →ₜ* Circle, (∀ γ ∈ global k 1, Λ γ = 1) ∧ (∀ a ∈ congruence 1 .univ 0, Λ a = 1) ∧
    ∀ v, ∀ a ∈ orderSet 1 v 1, Λ a = ψ.χ v.asIdeal := by
  choose ι cont val using exists_completion (k := k)
  let J : Adele k →+* AdeleRing (𝓞 k) k := (RingHom.pi ι).prodMap (.id _)
  let j : G k 1 →* GaussianFoundations.Ideles.Idele k := Units.map (J.toMonoidHom.comp Matrix.detMonoidHom)
  replace cont : Continuous J := (continuous_pi cont).prodMap continuous_id
  replace cont : Continuous j := Continuous.units_map _ (cont.comp (f := Matrix.det) continuous_id.matrix_det)
  let c (v : Place k) : Circle := ⟨_, mem_sphere_zero_iff_norm.2 (ψ.norm_eq _ v.ne_bot (by simp [top, Ideal.isCoprime_iff_sup_eq]))⟩
  let f : GaussianFoundations.Ideles.Idele k →* Circle := .mk' (fun x => onIdeles c x / ∏ w, archimedeanCharacter₂ w (ψ.t w) (ψ.n w) (GaussianFoundations.Ideles.inf w x)) fun x y => by
    simp only [map_mul, Finset.prod_mul_distrib, mul_div_mul_comm]
  have ray {a : 𝓞 k} {x : kˣ} (e : x.1 = a) : f (GaussianFoundations.Ideles.diag x) = 1 := by
    have a0 : a ≠ 0 := RingOfIntegers.coe_ne_zero_iff.1 (e.symm.trans_ne x.ne_zero)
    have n : Ideal.span {a} ≠ ⊥ := by simpa
    refine div_eq_one.2 (Circle.ext ?_)
    rw [prod_archimedeanCharacter₂, e, ← ψ.eq_arch a0 (top ▸ trivial), ← Ideal.finprod_heightOneSpectrum_pow_multiplicity n, map_finprod _ (finite_pow _ n),
      onIdeles_diag c e]
    exact (map_finprod Circle.coeHom (finite_pow c n)).trans (finprod_congr fun v => by rw [map_pow, map_pow]; rfl)
  have finite {a : G k 1} (h : Agree a 1 none) {o : Place k → ℕ} (e : ∀ v, HasOrder a v (o v)) : f (j a) = ∏ᶠ v, c v ^ o v := by
    have one w : GaussianFoundations.Ideles.inf w (j a) = 1 := Units.ext (show ι w a.1.det.1 = 1 by simp [h 0 0])
    have ord v : ord (GaussianFoundations.Ideles.fin v (j a)) = o v := show -(Valued.v (a.1.det.2 v)).log = _ by rw [(e v).2]; simp
    simp [f, one, onIdeles_apply, ord]
  refine ⟨⟨f.comp j, ((onIdeles c).continuous.div' (continuous_finsetProd _ fun w _ =>
    (archimedeanCharacter₂ w _ _).continuous.comp (GaussianFoundations.Ideles.continuous_inf w))).comp cont⟩, ?_, fun a m => ?_, fun v a m => ?_⟩
  · rintro _ ⟨γ, rfl⟩
    have : j (Matrix.GeneralLinearGroup.map (principal k) γ) = GaussianFoundations.Ideles.diag γ.det := Units.ext <|
      (congrArg J ((principal k).map_det γ.1).symm).trans (Prod.ext (funext fun w => val w _) rfl)
    obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 k)) γ.det.1
    have h := ray (x := γ.det * .mk0 b.1 (by simp)) e
    rw [map_mul, map_mul, ray (x := .mk0 b.1 _) rfl, mul_one, ← this] at h
    exact h
  · exact (finite (m.1 none (by simp)) fun v => (m.2 v).1).trans (by simp)
  classical
  refine congrArg Subtype.val (a₂ := c v) ((finite (m.1 none (by simp)) (o := Pi.single v 1) fun w => ?_).trans ?_)
  · obtain rfl | ne := eq_or_ne w v
    · simpa using m.2
    · simpa [ne] using (AutomorphicGLn.Family.hasOrder_one w).of_agree (m.1 _ (by simpa))
  · rw [finprod_eq_single _ v fun w n => by simp [n]]; simp

end FormsAsCovers.Close.Converse
