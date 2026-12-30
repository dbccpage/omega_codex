import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.UnitaryTrace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Conductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.GrowthOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NoPole
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NoPoleInduced

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.Link.G GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.B.growthK
open GeneralLinearForms.Proofs₂.GammaFactorReduction (finiteOrder_fun_mul)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Arcs (FinOrder IsStd FarRight eulerTw)
open Automorphic (IsChar)
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.ParameterTwists

def SharpK {K : Type} [Field K] [NumberField K] (a : ℕ → Pl K → ℂ) (n k : ℕ) (C : ℝ) (β : Sys K) : Prop :=
  ∃ Λ L, FinOrder Λ ∧ IsStd β L ∧ (FarRight fun s => Λ s = ∏ i ∈ Finset.range n, eulerTw (a i) β s) ∧
  ∀ s : ℂ, s.re = 1 / 2 - k → ∃ s' : ℂ, s'.re = s.re ∧ |s'.im - s.im| ≤ 1 ∧ ‖Λ s‖ ≤ C * ‖L s'‖ ^ n

theorem SharpK.mono {K : Type} [Field K] [NumberField K] {a : ℕ → Pl K → ℂ} {n k : ℕ} {C C' : ℝ} {β : Sys K} (h : SharpK a n k C β) (l : C ≤ C') : SharpK a n k C' β :=
  let ⟨Λ, L, h1, h2, h3, h4⟩ := h
  ⟨Λ, L, h1, h2, h3, fun s hs => (h4 s hs).imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans (by gcongr)⟩⟩

variable {Z : GaussianFoundations.Flow} {θ : Nat.Primes → Z} {X : Nat.Primes → Slices Z} {A : C(Z, ℂ) → B.LFunctionData}

theorem conductor (H : B.Analytic θ X A) {n : ℕ} {φ : C(Z, ℂ)} (hφ : IsChar n φ) {c τ : ℝ} (cn : ∀ u, Cone n c τ (Z.pos u) (φ u)) (m : ℕ) :
    ∃ K > (0 : ℝ), ∀ (ψ : C(Z, ℂ)) (t : ℝ), IsChar m ψ → (A (φ * ψ)).C t ≤ K * (A ψ).C t ^ n := by
  obtain ⟨c₀, P⟩ := H.pos
  have h1 : IsChar 1 (1 : C(Z, ℂ)) := Automorphic.isChar_one
  obtain ⟨K, K0, h⟩ := cond (fun d (φ : C(Z, ℂ)) => IsChar d φ) (fun φ u => φ u) (fun φ t => (A φ).C t) Z.pos P
    (fun d φ t h => B.cond.C_pos (H.ok d φ h) t) h1 (fun _ => rfl) hφ cn m
  refine ⟨K, K0, fun ψ t hψ => h ψ (φ * ψ) t hψ (hφ.mul hψ) (fun _ => rfl) hψ.norm_le ?_⟩
  have o := H.ok m ψ hψ
  have := mul_le_mul_of_nonneg_left (shift _ o.gamma.2 t τ) (sq_nonneg (A ψ).Q)
  rw [o.gamma.1, mul_left_comm] at this
  exact this

theorem growthK (size : B.Size) (H : B.Analytic θ X A) {n : ℕ} {φ : C(Z, ℂ)} (hφ : IsChar n φ) {c₀ τ : ℝ} (cn : ∀ u, Cone n c₀ τ (Z.pos u) (φ u)) :
    ∃ P₀ : Finset Nat.Primes, ∀ (K : Type) [Field K] [NumberField K] (P : Finset Nat.Primes) (a : ℕ → Pl K → ℂ), P₀ ⊆ P →
    (∀ (p : Nat.Primes) (v : Pl K), ((p : ℕ) : 𝓞 K) ∈ v.asIdeal → (∀ i, ‖a i v‖ = if p ∈ P then 0 else 1) ∧
      (p ∉ P → ∀ j : ℕ+, ∑ i ∈ Finset.range n, a i v ^ (j : ℕ) = φ (θ p ^ (primeDegreeK v * j)))) →
    ∀ (m k : ℕ), 1 ≤ k → ∃ C, ∀ (ψ : C(Z, ℂ)) (β : Sys K), IsChar m ψ → (∀ v, 0 ∉ β v) →
      (∀ p (j : ℕ+), (X p).E j ψ = sm β p j) → ∫ g : Z.ker, (φ * ψ) g ∂GaussianFoundations.Zeros.haar Z = 0 → SharpK a n k C β := by
  obtain ⟨e, he⟩ := Cmp.rat_places
  have hq v := (he v).1
  refine ⟨(eventually_cofinite.1 (H.const n φ hφ)).toFinset, fun K _ _ P a hP ha m k hk => ?_⟩
  have hc (p) (hp : p ∉ P) : ∀ k : ℕ+, ∀ u ∈ (X p).T k, φ u = φ (θ p ^ (k : ℕ)) := by simpa using mt (@hP p) hp
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl ℚ), ∀ v, v ∈ S ↔ e v ∈ P := ⟨P.map e.symm.toEmbedding, by simp⟩
  have nm (w : Pl K) (i) : ‖a i w‖ = if w.under (𝓞 ℚ) ∈ S then 0 else 1 := by simpa only [hS] using (ha _ w ((above hq w _).2 rfl)).1 i
  have bd : Arcs.Bdd a := fun i w => by rw [nm]; split_ifs <;> simp
  obtain ⟨c, c0, cd⟩ := conductor H hφ cn m
  obtain ⟨c₁, p₁, up⟩ := size k (n * m) hk
  obtain ⟨c₂, p₂, low⟩ := size k m hk
  refine ⟨c₁ * (c ^ k * c₂ ^ n) * ∏ v ∈ S, (1 + q v ^ (-(1 / 2 - k : ℝ))) ^ (n * m), fun ψ β hψ β0 hβ h0 => ?_⟩
  have hχ : Automorphic.IsChar (n * m) (φ * ψ) := hφ.mul hψ
  have o := H.ok m ψ hψ
  have o' := H.ok _ _ hχ
  have vd {x y : Multiset ℂ} (hx : 0 ∉ x) (hy : ∀ z ∈ y, z ≠ 0 ∧ ‖z‖ ≤ 1) (h : ∀ j : ℕ+, ps j x = ps j y) : x = y :=
    vandermonde_moment_uniqueness.2 x y (fun z => (Multiset.mem_add.1 z).elim hx fun z => (hy 0 z).1 rfl) fun j hj => h ⟨j, hj⟩
  have eβ (v) : inductionToRat β v = (A ψ).β (e v) := vd (fun z => let ⟨w, f, f0, _, z⟩ := of_mem_ind z; β0 w (by rwa [zero_pow f0] at z)) (o.roots _).2 fun j => by
    rw [← (he v).2, LocalRootsTwistInduction.localSum_induced_eq, ← hβ, H.terms m ψ hψ]
  have bβ := down (β := β) fun v => eβ v ▸ o.roots _
  set γ : Sys K := fun w => ten ((Multiset.range n).map (a · w)) (β w)
  have zero (v z) (hz : z ∈ inductionToRat γ v) : z = 0 ↔ v ∈ S := by
    obtain ⟨w, f, f0, rfl, h⟩ := of_mem_ind hz
    simp only [γ, ten, Multiset.mem_bind, Multiset.mem_map] at h
    obtain ⟨_, ⟨i, -, rfl⟩, y, hy, h⟩ := h
    rw [← pow_eq_zero_iff f0, ← h, mul_eq_zero, or_iff_left (fun h : y = 0 => β0 w (h ▸ hy)), ← norm_eq_zero, nm]; simp
  have fac (v) (hv : v ∉ S) : inductionToRat γ v = (A (φ * ψ)).β (e v) := by
    refine vd (fun z => hv ((zero v 0 z).1 rfl)) (o'.roots _).2 fun j => ?_
    rw [hS] at hv
    rw [← (he v).2, LocalRootsTwistInduction.localSum_induced_eq, ← H.terms _ _ hχ, (X (e v)).smul (φ := φ * ψ) fun u hu => congrArg (· * ψ u) (hc _ hv j u hu), hβ, sm, sm, mul_finsum_mem]
    refine finsum_mem_congr rfl fun w hw => ?_
    split_ifs with d
    · have := (ha _ w hw).2 hv ⟨j / primeDegreeK w, Nat.div_pos (Nat.le_of_dvd j.pos d) (Nat.pos_of_dvd_of_pos d j.pos)⟩
      rw [PNat.mk_coe, Nat.mul_div_cancel' d] at this
      rw [← this, mul_left_comm]
      exact congrArg _ ((FunctorialLifts₂.powerSum_tensor₅ ..).trans (by rw [FunctorialLifts₂.ps, Multiset.map_map]; rfl))
    · simp
  have T0 : (A (φ * ψ)).T = 0 := by simpa [h0] using (h0.symm.trans (H.poles _ _ hχ)).symm
  have le (v) : ∀ z ∈ (A (φ * ψ)).β (e v), ‖z‖ ≤ 1 := fun z hz => ((o'.roots _).2 z hz).2
  refine ⟨fun s => (A (φ * ψ)).L s * ∏ v ∈ S, eulerFactorPolynomial ((A (φ * ψ)).β (e v)) (qs v s), (A ψ).L, finiteOrder_fun_mul _ _ (finiteOrder_lFunction o' T0) (finiteOrder_multiset_prod S.val fun v => finiteOrder_eulerFactor v _),
    ⟨(std o).1, (std o).2, 1, fun s hs => ?_⟩, ⟨1, fun s hs => ?_⟩, fun s hs => ?_⟩
  · refine (places hq o hs).unique ?_
    simpa [ten, eβ] using tw (a := fun _ => 1) (n := 1) (fun _ _ => by simp) bβ hs
  · refine HasProd.unique ?_ (tw bd bβ hs)
    convert (places hq o' hs).mul (hasProd_prod_of_ne_finset_one (s := S) (f := fun v => if v ∈ S then eulerFactorPolynomial ((A (φ * ψ)).β (e v)) (qs v s) else 1)
      fun v hv => by simp [hv]) using 2 with v
    · split_ifs with hv
      · rw [inv_mul_cancel₀ (Proofs₂.SelbergMembership_one.eul_ne v ((numberFieldPlaces_residueCard_holds ℚ).1 v) _ (le v) s (by linarith)), inv_eq_one]
        exact Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 fun z hz => by simp [(zero v z hz).2 hv])
      · rw [fac v hv, mul_one]
    · exact Finset.prod_congr rfl fun v hv => by simp [hv]
  · obtain ⟨y0, u, -⟩ := up _ s.im o'
    obtain ⟨x0, -, t, ht, l⟩ := low _ s.im o
    rw [show (1 / 2 - k + s.im * I : ℂ) = s from Complex.ext (by simp [hs]) (by simp)] at u
    refine ⟨1 / 2 - k + t * I, by simp [hs], by simpa using ht, ?_⟩
    have b := u.trans (mul_le_mul_of_nonneg_left (ParameterTwists.bound c0 x0 y0 (cd ψ s.im hψ) l) p₁.le)
    rw [norm_mul, norm_prod, mul_right_comm, mul_assoc c₁]
    refine mul_le_mul b (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_) (by positivity) ((norm_nonneg _).trans b)
    simpa only [qs, norm_cpow_eq_rpow_re_of_pos (q_pos v), neg_re, hs] using eul_le (o'.roots _).1 (le v) (qs v s)

theorem growthQ (size : B.Size) (H : B.Analytic θ X A) {n : ℕ} {φ : C(Z, ℂ)} (hφ : IsChar n φ) {c₀ τ : ℝ} (cn : ∀ u, Cone n c₀ τ (Z.pos u) (φ u))
    {e : Pl ℚ ≃ Nat.Primes} (he : ∀ v, q v = (e v : ℕ)) :
    ∃ P₀ : Finset Nat.Primes, ∀ (P : Finset Nat.Primes) (a : ℕ → Pl ℚ → ℂ), P₀ ⊆ P → (∀ i v, ‖a i v‖ = if e v ∈ P then 0 else 1) →
      (∀ v, e v ∉ P → ∀ j : ℕ, ∑ i ∈ Finset.range n, a i v ^ j = φ (θ (e v) ^ j)) →
    ∀ (m k : ℕ), 1 ≤ k → ∃ C, ∀ (ψ : C(Z, ℂ)) (β : Sys ℚ), IsChar m ψ → (∀ v, 0 ∉ β v) →
      (∀ p (j : ℕ+), (X p).E j ψ = sm β p j) → ∫ g : Z.ker, (φ * ψ) g ∂GaussianFoundations.Zeros.haar Z = 0 → SharpK a n k C β := by
  obtain ⟨P₀, hP⟩ := growthK size H hφ cn
  have N (v : Pl ℚ) : Ideal.absNorm v.asIdeal = e v := Nat.cast_injective (R := ℝ) (he v)
  refine ⟨P₀, fun P a sub h1 h2 => hP ℚ P a sub (e.surjective.forall.2 fun v w h => ?_)⟩
  obtain rfl : w = v := by
    rw [← (above he w v).1 h, (above he w w).1 (N w ▸ Ideal.absNorm_mem _)]
  refine ⟨fun i => h1 i w, fun hv j => ?_⟩
  rw [primeDegreeK, N, ArithmeticFunction.cardFactors_apply_prime (e w).2, one_mul, h2 w hv]

def Twisted (φ : Z → ℂ) : Prop := ∃ χ ∈ GaussianFoundations.Zeros.Irr Z, ∃ τ : ℝ, ∀ z, φ z = χ z * exp (τ * Z.pos z * I)

theorem Twisted.star {φ : C(Z, ℂ)} (h : Twisted φ) : Twisted (Star.star φ : C(Z, ℂ)) :=
  let ⟨_, hχ, τ, e⟩ := h
  ⟨_, GaussianFoundations.Zeros.Irr.star hχ, -τ, fun z => (congrArg conj (e z)).trans (conj_twist _ _ _)⟩

theorem integral_mul_characters_ker_eq_zero {n m : ℕ} {φ ψ : C(Z, ℂ)} (hφ : IsChar n φ) (hψ : IsChar m ψ) (h : n < m ∧ Twisted ψ ∨ m < n ∧ Twisted φ) :
    ∫ g : Z.ker, (φ * ψ) g ∂GaussianFoundations.Zeros.haar Z = 0 := by
  rcases h with ⟨l, χ, hχ, τ, e⟩ | ⟨l, χ, hχ, τ, e⟩
  · exact B.InducedProductMeanZero.small hφ hχ hψ e l
  · rw [mul_comm]
    exact B.InducedProductMeanZero.small hψ hχ hφ e l

theorem irr_level {K : Type} [Field K] [NumberField K] {R : Sys K → Prop} (Λ : Level K R) (ip : ∀ α β, R α → R β → ∃ m : ℕ, HasMeanInnerProduct (tr α) (tr β) m)
    {d : ℕ} (ρ : Param Λ.H d) {γ : Sys K} (hρ : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = γ v) (h : HasMeanInnerProduct (tr γ) (tr γ) 1) :
    ∃ (e : ℕ) (σ : Param Λ.H e), Schur σ ∧ ∀ g, (ρ g).val.trace = (σ g).val.trace := by
  obtain ⟨r, e, σ, s1, s2⟩ := LanglandsGroupStatements.s_dec.2 Λ.H d ρ
  choose β b1 b2 using fun i => Λ.param _ (σ i)
  have mn := dirichletMeanRulesImplication_holds s_chr
  have dg := s_deg mn
  have bd (i) := (mn K).tm _ (Λ.tm s_uni _ (b1 i))
  have one (i) := Λ.ip (mn K) (dg K) (s_ad LanglandsGroupStatements.s_dec.1 LanglandsGroupStatements.s_dec.2) (s_abel mn dg) (σ i) (s2 i).1 _ (bd i) (b2 i)
  have eq : ∀ᶠ v in cofinite, tr γ v = ∑ t, tr (β t) v := by
    refine (Λ.ex.and (hρ.and (eventually_all.2 b2))).mono fun v ⟨⟨u, hu⟩, h1, h2⟩ => ?_
    rw [tr, ← h1 u hu, ← Matrix.trace_eq_sum_roots_charpoly, s1]
    exact Finset.sum_congr rfl fun i _ => h2 i u hu
  choose m hm using fun i j => ip _ _ (b1 i) (b1 j)
  let F (x : Fin r × Fin r) (v : Pl K) : ℂ := tr (β x.1) v * conj (tr (β x.2) v)
  have bb (x) : Bd (F x) := by
    obtain ⟨C, hC⟩ := bd x.1
    obtain ⟨D, hD⟩ := bd x.2
    refine ⟨C * D, fun v => (norm_mul_le _ _).trans (mul_le_mul (hC v) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC v)))⟩
    rw [norm_conj]; exact hD v
  have s := (mn K).sum _ Finset.univ F (fun x => (m x.1 x.2 : ℂ)) fun x _ => ⟨bb x, hm _ _⟩
  have s' := (mn K).ae _ (fun v => tr γ v * conj (tr γ v)) _ (Finset.sum_induction _ Bd (fun _ _ => spl_bd_add) ⟨0, by simp⟩ fun x _ => bb x)
    (eq.mono fun v hv => by
      beta_reduce
      rw [Finset.sum_apply, hv]
      exact sum_pairs fun i => tr (β i) v) s
  obtain rfl : r = 1 := card_one m (fun i => tendsto_nhds_unique (hm i i) (one i)) (tendsto_nhds_unique s' h)
  exact ⟨e 0, σ 0, (s2 0).1, fun g => (s1 g).trans (Fin.sum_univ_one _)⟩

open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory in
theorem par {L : Lin} [World L] [Large L] {Θ : Theta L} {N : Cover Θ Z} (hA : IsAbsolute N)
    (ip : ∀ α β : Sys ℚ, LanglandsGroupTheory.Represents Θ α → LanglandsGroupTheory.Represents Θ β → ∃ m : ℕ, HasMeanInnerProduct (tr α) (tr β) m)
    {e : Pl ℚ ≃ Nat.Primes} (he : ∀ v, q v = (e v : ℕ)) {γ : Sys ℚ} {n : ℕ} (h : LanglandsGroupTheory.Represents Θ γ) (rk : ∀ᶠ v in cofinite, (γ v).card = n) :
    ∃ (ρ : Param Z n) (φ : C(Z, ℂ)), IsChar n φ ∧ (∀ z, φ z = (ρ z).val.trace) ∧
      (∀ᶠ v in cofinite, ∀ u, IsFrobenius N (e v) u → (ρ u).val.charpoly.roots = γ v) ∧ (HasMeanInnerProduct (tr γ) (tr γ) 1 → Twisted φ) := by
  obtain ⟨⟨Λ⟩, h⟩ := h.absolute hA
  obtain ⟨d, σ, hσ⟩ := h Λ
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain rfl : d = n := by
    obtain ⟨v, ⟨u, hu⟩, a, b⟩ := (Λ.eventually_exists.and (hσ.and rk)).exists
    rw [← b, ← a u hu, uni_card]
  have top : ∀ z, z ∈ Λ.group := fun z => by rw [Subgroup.index_eq_one.1 (Λ.index.trans (Module.finrank_self ℚ))]; trivial
  let i : Z →ₜ* Λ.group := ⟨(MonoidHom.id Z).codRestrict _ top, continuous_id.subtype_mk _⟩
  let φ : C(Z, ℂ) := ⟨fun z => (σ (i z)).val.trace, (continuous_subtype_val.comp (σ.continuous.comp i.continuous)).matrix_trace⟩
  have fr : ∀ᶠ v in cofinite, ∀ z, IsFrobenius N (e v) z → Λ.IsFrob v (i z) := by
    filter_upwards [e.injective.tendsto_cofinite.eventually Λ.eventually_prime] with v h z hz
    obtain ⟨w, hw, dv, u, hu, h'⟩ := h _ hz
    obtain ⟨e', he'⟩ := rational_places_aux_one
    obtain ⟨l, rfl⟩ := e'.surjective w
    have : (l : ℕ) = e v := (Nat.prime_dvd_prime_iff_eq l.2 (e v).2).1 (((he' l).2 _).1.1 (Maass.Legs.mem_primesAbove.1 hw))
    obtain rfl : e' l = v := e.injective (Subtype.ext (by have t := he (e' l); rw [q, (he' l).1, this] at t; exact_mod_cast t.symm))
    rw [Nat.dvd_one.1 ((dv 1).1 (top _)), pow_one] at hu
    exact (Subtype.ext hu : u = i _) ▸ h'
  refine ⟨σ.comp i, φ, Automorphic.isChar_iff.2 ⟨(σ.comp i).toMonoidHom, (σ.comp i).continuous, fun _ => rfl⟩, fun _ => rfl,
    (fr.and hσ).mono fun v h u hu => h.2 _ (h.1 u hu), fun one => ?_⟩
  obtain ⟨d', σ', s, t⟩ : ∃ (d' : ℕ) (σ' : Param Λ.group d'), Schur σ' ∧ ∀ g, (σ g).val.trace = (σ' g).val.trace := irr_level (Link.level hA Λ) ip σ hσ one
  exact B.NonzeroMeanCharacterProduct.twist (n := d') ⟨σ'.comp i, ⟨s.1, fun M h => s.2 M fun g => h g.1⟩, fun z => t (i z)⟩

open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory in
theorem cone_of {L : Lin} [World L] [Large L] {Θ : Theta L} (N : Cover Θ Z) {e : Pl ℚ ≃ Nat.Primes} (he : ∀ v, q v = (e v : ℕ)) {γ : Sys ℚ} {n M : ℕ} {t : ℝ}
    (ρ : Param Z n) (hρ : ∀ᶠ v in cofinite, ∀ u, IsFrobenius N (e v) u → (ρ u).val.charpoly.roots = γ v) (n0 : 0 < n) (M0 : 0 < M)
    (fin : ∀ᶠ v in cofinite, ((γ v).prod * qs v (t * I)) ^ M = 1) (z : Z) : ParameterTwists.Cone n (2 ^ (M * n) + 1) (t / n) (Z.pos z) (ρ z).val.trace := by
  obtain ⟨η, hη⟩ := circle ρ Z.pos Z.continuous_pos Z.pos_mul t
  refine cone n0 _ (s_uni _ _) M0 ?_
  rw [← hη]
  refine mem_of_frobenius N η (closed_pow M) ?_ z
  filter_upwards [e.symm.injective.tendsto_cofinite.eventually (hρ.and fin)] with p ⟨a, b⟩ u hu
  have c := he (e.symm p)
  rw [e.apply_symm_apply] at a c
  change (η u : ℂ) ^ M = 1
  rw [hη, Matrix.det_eq_prod_roots_charpoly, a u hu, hu.pos, ParameterTwists.exp_log p.2.ne_zero, ← b, qs, c]

end UnramifiedPlaces.PotentialAutomorphy.ParameterTwists
