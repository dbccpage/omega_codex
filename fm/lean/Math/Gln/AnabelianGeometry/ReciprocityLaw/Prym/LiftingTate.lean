import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingFull
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Determinant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DualIdempotents

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open ProPGrothendieck.CurveTowers.L (AutomorphismPlaceCondition)

namespace IsCurveAction
variable {p : ℕ} [Fact p.Prime] {Ω κ F G E : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [Group G] [AddCommGroup E] [Module ℚ_[p] E] {b : ConstantFieldWithResidueMap p Ω κ} {k₁ : FinitePadicSubfield p} {τ : Au p → ConstantPreservingAut₃ Ω F} {t : F}
  {π : G →* Au p} {s : G → ConstantPreservingAut₃ Ω F} {d : G} {N : ℕ} (act : IsCurveAction b k₁ τ t π s d N)
  (T : PicardTorsionBasis p Ω F)
include act

def onField : G →* RingAut F := .mk' (fun γ => (s γ).σ) act.map_mul

def onTate : G →* End ℚ_[p] (Fin T.w → ℚ_[p]) where
  toFun γ := ms T (s γ)
  map_one' := lq_one T act.onField.map_one
  map_mul' γ γ' := lq_mul T (act.map_mul γ γ')

theorem field_pow (γ : G) (n : ℕ) : (s (γ ^ n)).σ = (s γ).σ ^ n := act.onField.map_pow γ n

theorem tate_pow (γ : G) (n : ℕ) : ms T (s (γ ^ n)) = ms T (s γ) ^ n := (act.onTate T).map_pow γ n

theorem tate_commute (γ : G) : Commute (ms T (s γ)) (ms T (s d)) :=
  (lq_mul T (act.map_mul γ d)).symm.trans (lq_mul T ((act.map_mul γ d).trans (act.commute γ).eq))

theorem tate_pow_eq_one : ms T (s d) ^ N = 1 :=
  (act.tate_pow T d N).symm.trans (lq_one T ((act.field_pow d N).trans act.pow_eq_one))

theorem isOfFinOrder (hN : N ≠ 0) : IsOfFinOrder (ms T (s d)) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN.bot_lt, act.tate_pow_eq_one T⟩

theorem fixes_constants {γ : G} (h : π γ = 1) : OnK (s γ) 1 := fun c => by
  obtain ⟨f, hf, hj⟩ : AutLiesOver b (s γ) 1 := h ▸ act.liesOver γ
  exact (hf c).trans (congrArg _ (b.j.injective (hj c)))

theorem deck_pow (h : p ∣ N) : IsCommutingOrderPrimeAut τ t k₁ (s (d ^ (N / p))) := by
  refine ⟨act.fixes_constants (by simp [act.deck]), ?_, act.fixes _, fun σ hσ => ?_⟩
  · rw [act.field_pow, ← pow_mul, Nat.div_mul_cancel h, act.pow_eq_one]
  · obtain ⟨γ, -, hγ⟩ := act.lifts σ hσ
    rw [← hγ, act.field_pow]
    exact ((act.commute γ).pow_right _).eq

variable {T} (descent : Ac b.j k₁ τ) {C : Cy p (Au p) E} (deep : ∀ σ ∈ C.H, IsIsometryFixingField k₁ σ)

def descentGroup : Subgroup G :=
  let τ₀ : C.H.comap π →* RingAut F := .mk' (fun γ => (τ (π γ)).σ) fun γ γ' =>
    (congrArg (fun σ => (τ σ).σ) (π.map_mul γ γ')).trans
      (descent.mul _ _ (deep _ γ.2) (deep _ γ'.2))
  (((act.onField.comp (C.H.comap π).subtype).eqLocus τ₀).map (C.H.comap π).subtype).copy
    {γ | π γ ∈ C.H ∧ s γ = τ (π γ)} <| Set.ext fun γ =>
      ⟨fun h => ⟨⟨γ, h.1⟩, congrArg ConstantPreservingAut₃.σ h.2, rfl⟩, by rintro ⟨γ, h, rfl⟩; exact ⟨γ.2, lq_ext h⟩⟩

theorem descentGroup_onto (σ : Au p) (hσ : σ ∈ C.H) :
    ∃ γ ∈ act.descentGroup descent deep, π γ = σ := by
  obtain ⟨γ, rfl, hγ⟩ := act.lifts σ (deep σ hσ)
  exact ⟨γ, ⟨hσ, hγ⟩, rfl⟩

def pullback : Cy p G E := C.pb π _ (act.descentGroup_onto descent deep)

theorem pullback_inv (γ : G) : (act.pullback descent deep).t γ⁻¹ = C.t (π γ)⁻¹ :=
  congrArg C.t (π.map_inv γ)

variable {U : Submodule ℚ_[p] (Fin T.w → ℚ_[p])} {L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)}

theorem isLattice (h : IsStableMapLattice b C τ L t) : IsLattice (act.pullback descent deep) (act.onTate T) L where
  independent := h.1
  quaternion := h.2.1
  equivariant γ hγ := by
    have := h.2.2.1 _ hγ.1
    rwa [← hγ.2] at this
  inertia γ hγ := by
    rw [pullback_inv]
    exact h.2.2.2 (π γ) hγ _ (act.liesOver γ) (act.fixes γ)

theorem count_part (count : DimensionCount) (lattice : IsStableMapLattice b C τ L t) {P : ValuationSubring F}
    (tail : HasTailMap b C L t (s d) N P) {S : Set G} (inertial : ∀ γ ∈ S, π γ ∈ C.I) (hd : d ∈ S)
    {n : ℕ} (apart : ToldApart S d (p ^ N.factorization p) n fun δ => AutomorphismPlaceCondition (s δ) P)
    (irreducible : Irreducible (Polynomial.cyclotomic N ℚ_[p]))
    (bounded : PartsBounded (ms T (s d)) N n) {M : ℕ} (hM : M ∣ N) (hM' : ¬ M ∣ N / p)
    {V : Submodule ℚ_[p] (Fin T.w → ℚ_[p])} (hV : V = cyclotomicPart (ms T (s d)) M)
    {g : G →* End ℚ_[p] V} (hg : ∀ γ v, (g γ v).1 = ms T (s γ) v) :
    ∃ le : V ≤ U, finrank ℚ_[p] V = n * M.totient ∧ IsFull L le ∧
      (act.pullback descent deep).AttainsHomBound g ∧ IsSimple g d ∧
      HasRationalMaps (act.pullback descent deep) g ((· ∘ₗ Submodule.inclusion le) '' L) S d := by
  obtain ⟨j, hj, ne, equivariant⟩ := tail
  exact count p G E _ _ (act.onTate T) U V L g S d M n (act.isLattice descent deep lattice) inertial
    hd ((congrArg C.t act.deck).trans C.mul.1)
    (act.isOfFinOrder T (ne_zero_of_irreducible_cyclotomic irreducible)) (act.tate_commute T)
    (Divisors.irreducible_cyclotomic irreducible hM) hV hg (hV ▸ bounded M hM hM') j hj
    (hV ▸ ne M hM hM') (apart.of_dvd (Divisors.ordProj_dvd Fact.out hM hM') fun δ trivial hδ =>
      equivariant (π δ) hδ _ (act.liesOver δ) (act.fixes δ) trivial)

variable {F' : Type} [Field F'] [Algebra Ω F'] {τ' : Au p → ConstantPreservingAut₃ Ω F'} {T' : PicardTorsionBasis p Ω F'}
  {U' : Submodule ℚ_[p] (Fin T'.w → ℚ_[p])} {L' : Submodule (RationalSubfieldOfPadics p) (U' →ₗ[ℚ_[p]] E)}

theorem separates_image (h : DetectsFullImages C τ' L') {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] {g : G → End ℚ_[p] V} (full : (act.pullback descent deep).AttainsHomBound g)
    (ψ : V →ₗ[ℚ_[p]] Fin T'.w → ℚ_[p])
    (hψ : ∀ γ, IsIsometryFixingField k₁ (π γ) → s γ = τ (π γ) → ∀ v, ψ (g γ v) = ms T' (τ' (π γ)) (ψ v)) (v : V) :
    ∃ h : ψ v ∈ U', (∀ j ∈ L', j ⟨_, h⟩ = 0) → ψ v = 0 := by
  obtain ⟨bijective, j, hj, independent⟩ := full
  choose! γ mem proj using act.descentGroup_onto descent deep
  refine h V (g ∘ γ) ψ ⟨fun σ hσ => bijective _ (mem σ hσ), j, fun i σ hσ => ?_, independent⟩
    (fun σ hσ => LinearMap.ext fun v => ?_) v
  · exact (hj i _ (mem σ hσ)).trans (congrArg (C.t · ∘ₗ j i) (proj σ hσ))
  · exact (hψ _ (deep _ (mem σ hσ).1) (mem σ hσ).2 v).trans (by rw [proj σ hσ]; rfl)

include descent in
theorem exists_correspondence (odd : p ≠ 2) (hN : N ≠ 0) (dvd : p ∣ N) (lattice : IsStableMapLattice b C τ L t)
    {k : FinitePadicSubfield p} (hk : k₁.1 ≤ k.1) (serreTate : LatticeMapsAreCorrespondences τ L τ' L' k (s (d ^ (N / p))))
    (full : ∀ M, M ∣ N → ¬ M ∣ N / p → IsEvenFull L (cyclotomicPart (ms T (s d)) M))
    {V : Submodule ℚ_[p] (Fin T.w → ℚ_[p])} (hV : V = cyclotomicPart (ms T (s d)) N) (le : V ≤ U)
    {g : G → End ℚ_[p] V} (hg : ∀ γ v, (g γ v).1 = ms T (s γ) v) (ψ : V →ₗ[ℚ_[p]] U')
    (hψ : ∀ γ, IsIsometryFixingField k₁ (π γ) → s γ = τ (π γ) → ∀ v, (ψ (g γ v)).1 = ms T' (τ' (π γ)) (ψ v))
    (rational : ∀ j ∈ L', j ∘ₗ ψ ∈ (· ∘ₗ Submodule.inclusion le) '' (L : Set (U →ₗ[ℚ_[p]] E))) :
    ∃ φ, ∃ m ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v : V, φ (T.b v) = T'.b (m • (ψ v).1) := by
  obtain ⟨D, hD, hL⟩ := lattice.2.2.2 1 (one_mem _) _ (act.deck ▸ act.liesOver d) (act.fixes d)
  simp only [inv_one, C.mul.1, End.one_eq_id, LinearMap.id_comp] at hL
  have power := act.tate_pow T d (N / p)
  have constants : AutLiesOver b (s (d ^ (N / p))) 1 := by simpa [act.deck] using act.liesOver (d ^ (N / p))
  generalize s (d ^ (N / p)) = z at serreTate power constants
  have commute (γ : G) : Commute (ms T (s γ)) (ms T z) := power ▸ (act.tate_commute T γ).pow_right _
  obtain ⟨moved, even, j, hj⟩ : IsEvenFull L (ms T z - 1).range :=
    power ▸ isEvenFull_range hD hL hN (Nat.div_dvd_of_dvd dvd) (act.tate_pow_eq_one T) full
  obtain ⟨n, hn⟩ := even.two_dvd
  have stable (γ : G) : ∀ v ∈ (ms T z - 1).range, ms T (s γ) v ∈ (ms T z - 1).range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (LinearMap.congr_fun ((commute γ).sub_right (.one_right _)).eq v).symm⟩
  obtain ⟨Q, into, inverts⟩ := exists_partial_inverse (act.isOfFinOrder T hN) hN
    (Divisors.isCoprime_X_pow_sub_one (Divisors.not_dvd_div Fact.out hN dvd))
  rw [map_sub, map_pow, map_one, ratEval_X, ← power] at inverts
  rw [← hV] at into inverts
  let e : (ms T z - 1).range →ₗ[ℚ_[p]] V := (ratEval (ms T (s d)) Q).restrict fun v _ => into v
  have natural (γ : G) (v) : e ((ms T (s γ)).restrict (stable γ) v) = g γ (e v) := Subtype.ext
    ((hg γ (e v)).trans (map_ratEval _ (LinearMap.congr_fun (act.tate_commute T γ).eq) Q _)).symm
  choose! γ proj acts using act.lifts
  have size : 4 * n = 2 * finrank ℚ_[p] (ms T z - 1).range := by omega
  refine (serreTate _ moved (fun σ => (ms T (s (γ σ))).restrict (stable _)) n (ψ ∘ₗ e) rfl hn
    (fun σ hσ => ?_) ⟨j ∘ Fin.cast size, hj.comp _ (Fin.cast_injective size)⟩ fun j' hj' => ?_).imp
    fun φ ⟨m, hm, hφ, lifts⟩ => ⟨m, hm, hφ, fun v => ?_⟩
  · replace hσ : IsIsometryFixingField k₁ σ := ⟨hσ.1, fun c hc => hσ.2 c (hk hc)⟩
    have equivariant := hψ (γ σ)
    have above := act.liesOver (γ σ)
    rw [proj σ hσ] at equivariant above
    refine ⟨lq_det s6_holds odd descent.ff.2.1 T constants above ?_ (commute _) _ (fun _ => rfl) hn,
      fun v => ⟨congrArg (ms T · v.1) (acts σ hσ), ?_⟩⟩
    · rw [power, ← pow_mul, Nat.div_mul_cancel dvd, act.tate_pow_eq_one]
    · rw [LinearMap.comp_apply, natural, equivariant hσ (acts σ hσ), LinearMap.comp_apply]
  · obtain ⟨j, hj, eq⟩ := rational j' hj'
    exact ⟨_, comp_ratEval_mem L hL Q hj, LinearMap.ext fun v => (LinearMap.congr_fun eq (e v)).symm.trans
      (congrArg j (Subtype.ext (map_ratEval U.subtype hD Q (Submodule.inclusion moved v)).symm))⟩
  · have mem : v.1 ∈ (ms T z - 1).range := ⟨_, (map_ratEval _ (LinearMap.congr_fun
      ((commute d).symm.sub_left (.one_left _)).eq) Q v.1).trans (inverts v v.2)⟩
    rw [lifts ⟨v, mem⟩ ⟨_, v, rfl⟩ rfl, LinearMap.comp_apply,
      show e ⟨_, v, rfl⟩ = v from Subtype.ext (inverts v v.2)]

end IsCurveAction

theorem tateRigidity (count : DimensionCount) (lattices : LatticesExist) : TateRigidity := by
  intro p _ Ω κ F _ _ _ _ b a ε k₁ τ T odd supersingular descent G _ π s k₀ d N n t x w P V g act
    irreducible hV hg bounded tail apart
  have hN := ne_zero_of_irreducible_cyclotomic irreducible
  have faithful := Divisors.not_dvd_div Fact.out hN tail.dvd
  obtain ⟨S, inertial, finite, hd, apart⟩ := apart.exists_finite <|
    show PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ (π d) from act.deck ▸ ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun c _ => by simp⟩
  have package (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis p Ω F') t' m a' descent' ht' :=
    lattices p Ω κ F b a ε k₁ τ T odd supersingular descent F' τ' T' k₀ t x w (s d) _ N P t' m a'
      descent' act.transcendental ht' (act.deck_pow tail.dvd) (act.fixes_constants act.deck)
      (act.fixes d) hN (act.field_pow d _) tail
  have restrict {k : FinitePadicSubfield p} (hk : k₁.1 ≤ k.1) {σ} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k₁ σ :=
    ⟨h.1, fun c hc => h.2 c (hk hc)⟩
  constructor
  · obtain ⟨k, E, _, _, C, U, L, -, -, hk, groups, lattice, map, -⟩ :=
      package F τ T t 0 Fin.elim0 descent act.transcendental (·.elim0)
    obtain ⟨-, -, -, -, simple, -⟩ := act.count_part descent
      (fun σ h => restrict hk ((groups σ).1.1 h)) count lattice map
      (fun γ h => (groups _).2.2 (inertial h)) hd apart irreducible bounded dvd_rfl faithful hV hg
    exact simple
  intro F' _ _ τ' T' t' r Ψ descent' ht' ne deck equivariant matrices
  choose s' A above fixes rational acts spans using matrices
  choose a' m hm correspondence ha' using rational
  have := (finite.insert 1).fintype
  obtain ⟨size, ⟨index⟩⟩ := Finite.exists_equiv_fin (↥(insert 1 S) × Fin r × Fin r)
  obtain ⟨k, E, _, _, C, U, L, U', L', hk, groups, lattice, map, lattice', sees, keeps, serreTate⟩ :=
    package F' τ' T' t' size ((fun i => a' i.1.1 i.2.1 i.2.2) ∘ index.symm) descent' ht'
      fun _ => correspondence _ _ _
  have deep (σ) (h : σ ∈ C.H) := restrict hk ((groups σ).1.1 h)
  replace inertial (γ) (h : γ ∈ S) : π γ ∈ C.I := (groups _).2.2 (inertial h)
  have part (M) := act.count_part descent deep count lattice map inertial hd apart irreducible
    bounded (M := M)
  have full (M) (hM : M ∣ N) (hM' : ¬ M ∣ N / p) : IsEvenFull L (cyclotomicPart (ms T (s d)) M) := by
    obtain ⟨g, hg⟩ := exists_restrict_cyclotomicPart (act.onTate T) (act.tate_commute T) M
    obtain ⟨le, dimension, full, -⟩ := part M hM hM' rfl hg
    exact ⟨le, dimension ▸ (Divisors.even_totient Fact.out odd hN tail.dvd hM hM').mul_left n, full⟩
  obtain ⟨le, -, -, maximal, -, maps⟩ := part N dvd_rfl faithful hV hg
  refine (maps.exists_mem lattice'.1 lattice'.2.1 ne deck
    (fun ψ hψ i => act.separates_image descent deep sees maximal (LinearMap.proj i ∘ₗ ψ)
      fun γ h h' v => equivariant ψ hψ γ h h' v i)
    (fun γ h => ⟨_, fun ψ hψ => equivariant ψ hψ γ (deep _ h.1) h.2, lattice'.2.2.1 _ h.1⟩)
    fun γ hγ => ⟨ms T' (s' γ), A γ, (injective_iff_map_eq_zero _).2 (eq_zero_of_matrix_push_eq_zero T' _),
      fun i j => .of_zsmul (hm γ i j) ?_, acts γ, spans γ, ?_⟩).imp
    fun ψ ⟨hψ, ne, components⟩ => ⟨hψ, ne, fun i => ?_⟩
  · have := keeps (index (⟨γ, hγ⟩, i, j))
    rw [comp_apply, index.symm_apply_apply] at this
    rwa [← ha']
  · rw [IsCurveAction.pullback_inv]
    exact lattice'.2.2.2 _ (hγ.elim (fun h => by simp [h]) (inertial γ)) _ (above γ) (fixes γ)
  · obtain ⟨φ, hφ, rational⟩ := components i
    simpa only [hφ] using act.exists_correspondence descent odd hN tail.dvd lattice hk serreTate
      full hV le hg φ (fun γ h h' v => by rw [hφ, hφ, equivariant ψ hψ γ h h']) rational

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
