import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic

namespace ArtinSoluble.Bundle

open Matrix Lines MatRep Module

variable {p : ℕ} [Fact p.Prime] {ι ν A R : Type} [Fintype ν] [DecidableEq ν] [CommRing A] [CommRing R] [Algebra A R]
  {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {E : ImagQuad p} {S T Z : Set (Place p)} {Q : ι → Marked p}
  {ℓ e : ι → ν → R} {q : Marked p} {h h' : K.toSubgroup → ν → R}

theorem coe_φ (hq : q.IsDeep K) : (inK K q.φ : 𝔾 p) = q.φ := by rw [inK_of_mem hq.isFrob.1]
theorem coe_τ (hq : q.IsDeep K) : (inK K q.τ : 𝔾 p) = q.τ := by rw [inK_of_mem (K := K.toSubgroup) hq.isTau.1.2]

theorem φ_smul (hq : q.IsDeep K) : inK K q.φ • q.w = q.w := by
  rw [Subgroup.smul_def, coe_φ hq]; exact Place.mem_D.1 hq.isFrob.mem_D

theorem τ_smul (hq : q.IsDeep K) : inK K q.τ • q.w = q.w := by
  rw [Subgroup.smul_def, coe_τ hq]; exact Place.mem_D.1 (q.w.I_le_D hq.isTau.1.1)

theorem τ_mem (hq : q.IsDeep K) (hS : q.w ∉ S) : inK K q.τ ∈ inertiaOff K S :=
  ⟨q.w, hS, by rw [coe_τ hq]; exact hq.isTau.1.1⟩

theorem τ_mul_φ (hq : q.IsDeep K) : inK K q.τ * inK K q.φ = inK K q.φ * inK K q.τ :=
  Subtype.ext (hq.deep.commute ⟨Place.mem_D.2 (τ_smul hq), (inK K q.τ).2⟩ ⟨Place.mem_D.2 (φ_smul hq), (inK K q.φ).2⟩)

theorem tate_φ (hq : q.IsDeep K) : ρ.tate A (inK K q.φ) = (ρ (inK K q.φ)⁻¹)ᵀ := by
  rw [tate_apply, epsChar_eq_one (mem_epsKer.1 (hq.deep.2 ⟨Place.mem_D.2 (φ_smul hq), (inK K q.φ).2⟩))]; simp

theorem vecMul_tate (hq : q.IsDeep K) {e : ν → R} (he : ρ (inK K q.φ) *ᵥ e = e) : e ᵥ* ρ.tate A (inK K q.φ) = e := by
  rw [tate_φ hq, vecMul_transpose]
  conv_lhs => rw [← he, mulVec_mulVec, ← map_mul]
  simp

theorem tate_mulVec (hq : q.IsDeep K) {l : ν → R} (he : l ᵥ* ρ (inK K q.φ) = l) : ρ.tate A (inK K q.φ) *ᵥ l = l := by
  rw [tate_φ hq, mulVec_transpose]
  conv_lhs => rw [← he, vecMul_vecMul, ← map_mul]
  simp

theorem rel (hq : q.IsDeep K) (hh : h ∈ ρ.cocycles A T) :
    h (inK K q.τ) + ρ (inK K q.τ) *ᵥ h (inK K q.φ) = h (inK K q.φ) + ρ (inK K q.φ) *ᵥ h (inK K q.τ) :=
  ((IsContCocycle.mul hh _ _).symm.trans (congrArg h (τ_mul_φ hq))).trans (IsContCocycle.mul hh _ _)

omit [Fact p.Prime] in
theorem mem_range_iff : h ∈ LinearMap.range (cobd ρ.lin) ↔ ∃ x, ∀ g, h g = ρ g *ᵥ x - x :=
  exists_congr fun _ => eq_comm.trans funext_iff

omit [Fact p.Prime] in
theorem isPrimeSet_iUnion [Finite ι] (K : Subgroup (𝔾 p)) (v : ι → Place p) : IsPrimeSet K (⋃ i, (v i).prime K) where
  stable g hg w hw := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
    exact Set.mem_iUnion.2 ⟨i, ((v i).isPrimeSet_prime K).stable g hg w hi⟩
  finite := by
    rw [Set.image_iUnion]; exact Set.finite_iUnion fun i => ((v i).isPrimeSet_prime K).finite

omit [Fact p.Prime] in
theorem mem_primes (K : Subgroup (𝔾 p)) (Q : ι → Marked p) (i : ι) : (Q i).w ∈ primes K Q :=
  Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩

omit [Fact p.Prime] in
theorem isReps_iUnion {K : Subgroup (𝔾 p)} {v : ι → Place p} (hv : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j) :
    IsReps K (⋃ i, (v i).prime K) v :=
  ⟨fun i => Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩, fun _ hw => Set.mem_iUnion.1 hw, hv⟩

theorem not_mem_of_primes (hQ : IsNew K S Q) (hS : IsStable K S) {v : Place p} (hv : v ∈ primes K Q) : v ∉ S := by
  obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hv
  rw [hS.smul_mem_iff hg]; exact hQ.not_mem i

omit [Fact p.Prime] in
theorem level [Finite ι] (hS : IsLevel K S) (Q : ι → Marked p) : IsLevel K (S ∪ primes K Q) :=
  hS.union (isPrimeSet_iUnion _ _)

theorem inj_sum {σ : Type} {v : σ → Place p} (hQ : IsNew K S Q) (hS : IsStable K S) (hv : ∀ j, v j ∈ S)
    (hinj : ∀ i j, ∀ g ∈ K.toSubgroup, g • v i = v j → i = j) (i j : σ ⊕ ι) (g : 𝔾 p) (hg : g ∈ K.toSubgroup)
    (e : g • Sum.elim v (fun i => (Q i).w) i = Sum.elim v (fun i => (Q i).w) j) : i = j := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
  · rw [hinj i j g hg e]
  · exact (hQ.not_mem j (e ▸ hS g hg _ (hv i))).elim
  · exact (hQ.not_mem i ((hS.smul_mem_iff hg).1 (e ▸ hv j))).elim
  · rw [hQ.inj i j g hg e]

omit [Fact p.Prime] in
theorem trivialOn_of_reps {v : ι → Place p} (hv : IsReps K Z v) (hh : h ∈ ρ.cocycles A T)
    (H : ∀ i, ∃ x, ∀ g : K.toSubgroup, g • v i = v i → h g = ρ g *ᵥ x - x) : h ∈ trivialOn ρ.lin Z := by
  intro z hz
  obtain ⟨i, g, hg, rfl⟩ := hv.surj z hz
  obtain ⟨x, hx⟩ := H i
  exact ⟨_, IsContCocycle.trivial_smul hh hx ⟨g, hg⟩⟩

theorem ρ_τ (hL : ρ.Lined A E S Z Q ℓ) (i : ι) : ρ (inK K (Q i).τ) = 1 :=
  hL.rep.unr _ (τ_mem (hL.new.deep i) (hL.new.not_mem i))

theorem ℓ_φ (hL : ρ.Lined A E S Z Q ℓ) (i : ι) : ℓ i ᵥ* ρ (inK K (Q i).φ) = ℓ i := by
  simpa using (hL.line i).vecMul_φ

theorem eq_smul_of_fixed {φ : Matrix ν ν R} {l e v : ν → R} (hl : IsLineMat 1 φ l 0 0) (he : l ⬝ᵥ e = 1 ∧ φ *ᵥ e = e)
    (hv : φ *ᵥ v = v) : v = (l ⬝ᵥ v) • e :=
  hl.isBlock.fixed_ext (by simpa using hv) (by simp [he.2]) (by simp [he.1])

theorem fixed_τ (hL : ρ.Lined A E S Z Q ℓ) (hh : h ∈ ρ.cocycles A T) (i : ι) :
    ρ (inK K (Q i).φ) *ᵥ h (inK K (Q i).τ) = h (inK K (Q i).τ) := by
  have := rel (hL.new.deep i) hh
  rw [ρ_τ hL, one_mulVec, add_comm] at this
  exact (add_left_cancel this).symm

theorem τ_eq_zero (hL : ρ.Lined A E S Z Q ℓ) (hh : h ∈ ρ.cocycles A T) {i : ι} (hs : ℓ i ⬝ᵥ h (inK K (Q i).τ) = 0) :
    h (inK K (Q i).τ) = 0 := (hL.line i).isBlock.ker_inj _ hs (fixed_τ hL hh i)

theorem lined_tate [IsLocalRing A] (hL : ρ.Lined A E S Z Q ℓ) (he : ∀ i, ℓ i ⬝ᵥ e i = 1 ∧ ρ (inK K (Q i).φ) *ᵥ e i = e i) :
    (ρ.tate A).Lined A E.star S (S \ Z) Q e where
  bal := ⟨by simpa using hL.bal.le, hL.bal.level, (hL.bal.level.toIsPrimeSet.diff hL.bal.stable).stable,
    fun v hv => by
      rw [E.star_Pbar_eq_P] at hv
      exact ⟨hL.bal.level.pPlaces_subset (E.P_subset hv), fun a => (hL.bal.upper a).2 hv⟩,
    fun v hv => ⟨hv.1, fun a => hv.2 (hL.bal.lower (E.star_P ▸ a))⟩⟩
  rep := hL.rep.tate hL.bal.level.pPlaces_subset
  new := hL.new
  odd := hL.odd
  line i := by
    rw [tate_φ (hL.new.deep i)]
    exact (hL.line i).dual (by rw [← map_mul]; simp) (he i).1 (he i).2

variable [IsNoetherianRing A]

theorem eq_on_D (hq : q.IsDeep K) (hh : h ∈ ρ.cocycles A T) (hh' : h' ∈ ρ.cocycles A S)
    (hτ : h (inK K q.τ) = h' (inK K q.τ)) (hφ : h (inK K q.φ) = h' (inK K q.φ)) (g : K.toSubgroup) (hg : g • q.w = q.w) :
    h g = h' g := by
  rw [inK_of_mem (K := K.toSubgroup) hq.isTau.1.2] at hτ
  rw [inK_of_mem hq.isFrob.1] at hφ
  exact IsContCocycle.eq_on_D hh hh' hq.toIsOver hτ hφ hg

theorem mem_localInv_of (hρ : ρ.IsRep A S) (hq : q.IsDeep K) {x : ν → R} (hτ : ρ (inK K q.τ) *ᵥ x = x)
    (hφ : ρ (inK K q.φ) *ᵥ x = x) : x ∈ localInv ρ.lin q.w := fun g hg =>
  sub_eq_zero.1 (eq_on_D (S := S) hq (hρ.cobd x) (Submodule.zero_mem _) (sub_eq_zero.2 hτ) (sub_eq_zero.2 hφ) g hg)

theorem mem_cocycles_of_s (hL : ρ.Lined A E S Z Q ℓ) (hh : h ∈ ρ.cocycles A (S ∪ primes K Q))
    (hs : ∀ i, ℓ i ⬝ᵥ h (inK K (Q i).τ) = 0) : h ∈ ρ.cocycles A S := by
  have a : IsContCocycle A ρ.lin _ h := hh
  refine ⟨a.mul, a.cont, ?_⟩
  rintro x ⟨w, hw, hx⟩
  by_cases hQ : w ∈ primes K Q
  swap
  · exact a.unr x ⟨w, fun b => b.elim hw hQ, hx⟩
  obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hQ
  have hq := hL.new.deep i
  lift g to K.toSubgroup using hg
  have hI : ((g⁻¹ * x * g : K.toSubgroup) : 𝔾 p) ∈ (Q i).w.I := Place.mem_I_smul.1 hx
  obtain ⟨y, hy, e⟩ := hq.isTau.I_le hq.moving (isClosed_map_subtype (H := a.zeros) a.cont.isClosed_zero)
    ⟨_, τ_eq_zero hL hh (hs i), coe_τ hq⟩ ⟨hI, (g⁻¹ * x * g).2⟩
  obtain rfl : y = g⁻¹ * x * g := Subtype.ext e
  have := a.conj g (x := g⁻¹ * x * g) fun v => by
    rw [lin_apply, hL.rep.unr _ ⟨_, hL.new.not_mem i, hI⟩, one_mulVec]
  rw [show h (g⁻¹ * x * g) = 0 from hy, map_zero] at this
  simpa [mul_assoc] using this

theorem trivialOn_primes_iff (hL : ρ.Lined A E S Z Q ℓ) (hh : h ∈ ρ.cocycles A T) :
    h ∈ trivialOn ρ.lin (primes K Q) ↔ sf K Q ℓ h = 0 := by
  constructor
  · intro H
    ext (i | i) <;> obtain ⟨x, hx⟩ := H _ (mem_primes K Q i)
    · simp [hx _ (τ_smul (hL.new.deep i)), ρ_τ hL]
    · simp [hx _ (φ_smul (hL.new.deep i)), dotProduct_mulVec, ℓ_φ hL]
  · refine fun H => trivialOn_of_reps (isReps_iUnion hL.new.inj) hh fun i => ?_
    obtain ⟨x, -, hx⟩ := (hL.line i).isBlock.ker_surj (h (inK K.toSubgroup (Q i).φ)) (congrFun H (.inr i))
    exact ⟨x, eq_on_D (hL.new.deep i) hh (hL.rep.cobd x) (by simp [τ_eq_zero hL hh (congrFun H (.inl i)), ρ_τ hL]) hx.symm⟩

theorem localInv_line (hL : ρ.Lined A E S Z Q ℓ) (i : ι) {e : ν → R} (he : ℓ i ⬝ᵥ e = 1 ∧ ρ (inK K (Q i).φ) *ᵥ e = e) :
    localInv ρ.lin (Q i).w = R ∙ e :=
  le_antisymm (fun _ hv => Submodule.mem_span_singleton.2
    ⟨_, (eq_smul_of_fixed (hL.line i) he (hv _ (φ_smul (hL.new.deep i)))).symm⟩)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_localInv_of hL.rep (hL.new.deep i) (by simp [ρ_τ hL]) he.2))

variable (A ρ) in
noncomputable def pair (q : Marked p) (h h' : K.toSubgroup → ν → R) : R :=
  h (inK K q.τ) ⬝ᵥ ρ.tate A (inK K q.τ) *ᵥ h' (inK K q.φ) - h (inK K q.φ) ⬝ᵥ ρ.tate A (inK K q.φ) *ᵥ h' (inK K q.τ)

omit [IsNoetherianRing A] in
theorem pair_line [IsLocalRing A] (hL : ρ.Lined A E S Z Q ℓ) (he : ∀ i, ℓ i ⬝ᵥ e i = 1 ∧ ρ (inK K (Q i).φ) *ᵥ e i = e i)
    (hh : h ∈ ρ.cocycles A T) (hh' : h' ∈ (ρ.tate A).cocycles A T) (i : ι) :
    pair A ρ (Q i) h h' = sf K Q ℓ h (.inl i) * sf K Q e h' (.inr i) - sf K Q ℓ h (.inr i) * sf K Q e h' (.inl i) := by
  have hL' := lined_tate hL he
  rw [pair, ρ_τ hL', one_mulVec, fixed_τ hL' hh', eq_smul_of_fixed (hL.line i) (he i) (fixed_τ hL hh i),
    eq_smul_of_fixed (hL'.line i) ⟨(dotProduct_comm _ _).trans (he i).1, tate_mulVec (hL.new.deep i) (ℓ_φ hL i)⟩
      (fixed_τ hL' hh' i)]
  simp [dotProduct_comm _ (ℓ i), mul_comm]

end ArtinSoluble.Bundle
