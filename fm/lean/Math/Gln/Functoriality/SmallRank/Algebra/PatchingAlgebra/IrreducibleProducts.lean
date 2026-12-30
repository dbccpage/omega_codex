import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.Arithmetic
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 MvPowerSeries

namespace PolarisedDeformation.ca2
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem van_prime {A : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt A)} (h : IsGeometricallyIrreducibleSet A Z) :
    (van A Z).IsPrime ∧ (l : A.R) ∉ van A Z := by
  obtain ⟨z, hz⟩ := h.1
  refine ⟨⟨fun e => (maximalIdeal.isMaximal _).ne_top (eq_top_mono (ca2.van_le h.1) e), fun {a b} e => ?_⟩,
    fun e => l_ne (by simpa using mem_van.1 e z hz)⟩
  simpa [mem_van, bar_tmul] using h.2 (1 ⊗ₜ a) (1 ⊗ₜ b) (by simpa [mem_van, bar_tmul] using e)
theorem ps_pt (fd : FiniteDimensional ℚ_[l] E) (σ : Type) [Finite σ] {s : (mvPowerSeriesCompleteLocal fd σ).R}
    (h : s ≠ 0) : ∃ a : Pt (mvPowerSeriesCompleteLocal fd σ), a s ≠ 0 := by
  have : IsDomain (MvPowerSeries σ (OE E)) := NoZeroDivisors.to_isDomain _
  obtain ⟨a, -, ha⟩ := dens_a fd (mvPowerSeriesCompleteLocal fd σ) ⊥ (Ideal.isPrime_bot (α := MvPowerSeries σ (OE E)))
    (fun e => l_ne (l := l) (by
      have : (l : MvPowerSeries σ (OE E)) = 0 := e
      simpa using congrArg (fun s : MvPowerSeries σ (OE E) => (constantCoeff s : OE E).1) this)) s h
  exact ⟨a, ha⟩
theorem ps_dim (σ : Type) [Finite σ] :
    (Nat.card σ + 1 : ℕ) ≤ ringKrullDim (MvPowerSeries σ (OE E)) := by
  have h := ringKrullDim_succ_le_of_surjective (residue (OE E)) residue_surjective (r := l)
    (mem_nonZeroDivisors_of_ne_zero fun e => l_ne (l := l) (by simpa using congrArg Subtype.val e))
    ((residue_eq_zero_iff _).2 (mem_lam.2 norm_natCast_coefficientRing_lt_one))
  rw [ringKrullDim_eq_zero_of_field, zero_add] at h
  refine le_trans ?_ Ultrapatching.le_dim_ps
  rw [Nat.cast_add, add_comm]
  exact add_le_add h (le_of_eq rfl)
theorem ps_irr (fd : FiniteDimensional ℚ_[l] E) (σ : Type) [Finite σ] :
    IsGeometricallyIrreducibleSet (mvPowerSeriesCompleteLocal fd σ) Set.univ := by
  have := dom_ps fd σ
  refine ⟨(ps_pt fd σ one_ne_zero).imp fun _ _ => trivial, fun c d h => ?_⟩
  have : c * d = 0 := by
    by_contra e
    obtain ⟨x, -, hx⟩ := (dens l E (mvPowerSeriesCompleteLocal fd σ) fd).2 ⊥
      (Ideal.isPrime_bot (α := Ql l ⊗[OE E] MvPowerSeries σ (OE E))) _ e
    exact hx (by rw [map_mul, h x trivial])
  exact (mul_eq_zero (M₀ := Ql l ⊗[OE E] MvPowerSeries σ (OE E)).1 this).imp
    (fun e => by simp [show c = 0 from e]) fun e => by simp [show d = 0 from e]

section
variable {ι : Type} [Fintype ι] {Rv : ι → CompleteNoetherianLocalAlgebra E} {R : CompleteNoetherianLocalAlgebra E} {f : ∀ v, (Rv v).R →ₐ[OE E] R.R}
theorem maximalIdeal_le_and_existsUnique_point (fd : FiniteDimensional ℚ_[l] E) {x} (h : IsCop Rv 0 R f x) :
    maximalIdeal R.R ≤ loI f (fun _ => maximalIdeal _) ⊔ lam R ∧
    ∀ y : ∀ v, Pt (Rv v), ∃! z : Pt R, ∀ v, z.comp (f v) = y v := by
  obtain ⟨h1, h2⟩ := (C.cop l E ι Rv 0 fd).2 R f x h
  exact ⟨by simpa using h1.le, fun y => by simpa using h2 y Fin.elim0 (by simp)⟩
theorem move (fd : FiniteDimensional ℚ_[l] E) {x} (h : IsCop Rv 0 R f x) (a : Pt R) (v : ι)
    (c : Ql l ⊗[OE E] R.R) : ∃ c', bar (a.comp (f v)) c' = bar a c ∧ ∀ y, ∃ z : Pt R,
      z.comp (f v) = y ∧ (∀ w ≠ v, z.comp (f w) = a.comp (f w)) ∧ bar z c = bar y c' := by
  classical
  obtain ⟨c', hc⟩ := sepReg (maximalIdeal_le_and_existsUnique_point fd h).1 a v c
  refine ⟨c', (hc a fun _ _ => rfl).symm, fun y => ?_⟩
  obtain ⟨z, hz, -⟩ := (maximalIdeal_le_and_existsUnique_point fd h).2 (Function.update (fun w => a.comp (f w)) v y)
  have h1 : ∀ w ≠ v, z.comp (f w) = a.comp (f w) := fun w e => by rw [hz, Function.update_of_ne e]
  have h2 : z.comp (f v) = y := by rw [hz, Function.update_self]
  exact ⟨z, h2, h1, h2 ▸ hc z h1⟩
theorem prod_dense (fd : FiniteDimensional ℚ_[l] E) {x} (h : IsCop Rv 0 R f x)
    (W : ∀ v, Set (Pt (Rv v))) (hW : ∀ v c (y : Pt (Rv v)), bar y c ≠ 0 → ∃ y' ∈ W v, bar y' c ≠ 0)
    (c : Ql l ⊗[OE E] R.R) (a : Pt R) (ha : bar a c ≠ 0) :
    ∃ z : Pt R, (∀ v, z.comp (f v) ∈ W v) ∧ bar z c ≠ 0 := by
  classical
  suffices ∀ s : Finset ι, ∃ z : Pt R, (∀ v ∈ s, z.comp (f v) ∈ W v) ∧ bar z c ≠ 0 from
    (this Finset.univ).imp fun z hz => ⟨fun v => hz.1 v (Finset.mem_univ v), hz.2⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨a, by simp, ha⟩
  | insert v s _ ih =>
    obtain ⟨z, h1, h2⟩ := ih
    obtain ⟨c', h3, h4⟩ := move fd h z v c
    obtain ⟨y, h5, h6⟩ := hW v c' _ (h3 ▸ h2)
    obtain ⟨z', rfl, h7, h8⟩ := h4 y
    refine ⟨z', fun w hw => ?_, h8 ▸ h6⟩
    by_cases e : w = v
    · exact e ▸ h5
    · exact h7 w e ▸ h1 w ((Finset.mem_insert.1 hw).resolve_left e)
theorem prod_irr (fd : FiniteDimensional ℚ_[l] E) {x} (h : IsCop Rv 0 R f x)
    {Z : ∀ v, Set (Pt (Rv v))} (hZ : ∀ v, IsGeometricallyIrreducibleSet (Rv v) (Z v)) :
    IsGeometricallyIrreducibleSet R {z | ∀ v, z.comp (f v) ∈ Z v} := by
  classical
  refine ⟨?_, fun c d hcd => ?_⟩
  · obtain ⟨z, hz, -⟩ := (maximalIdeal_le_and_existsUnique_point fd h).2 fun v => (hZ v).1.some
    exact ⟨z, fun v => hz v ▸ (hZ v).1.some_mem⟩
  by_contra! hc
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hc
  have : ∀ s : Finset ι, ∃ a b : Pt R, (∀ v, a.comp (f v) ∈ Z v ∧ b.comp (f v) ∈ Z v) ∧
      bar a c ≠ 0 ∧ bar b d ≠ 0 ∧ ∀ v ∈ s, a.comp (f v) = b.comp (f v) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨a, b, fun v => ⟨ha v, hb v⟩, ha', hb', by simp⟩
    | insert v s _ ih =>
      obtain ⟨a, b, h1, h2, h3, h4⟩ := ih
      obtain ⟨c', h5, h6⟩ := move fd h a v c
      obtain ⟨d', h7, h8⟩ := move fd h b v d
      obtain ⟨y, hy, e⟩ : ∃ y ∈ Z v, bar y c' * bar y d' ≠ 0 := by
        by_contra! e
        exact ((hZ v).2 c' d' e).elim (fun e => h2 (h5 ▸ e _ (h1 v).1))
          fun e => h3 (h7 ▸ e _ (h1 v).2)
      obtain ⟨a', a1, a2, a3⟩ := h6 y
      obtain ⟨b', b1, b2, b3⟩ := h8 y
      refine ⟨a', b', fun w => ?_, a3 ▸ left_ne_zero_of_mul e, b3 ▸ right_ne_zero_of_mul e,
        fun w hw => ?_⟩ <;> by_cases e : w = v
      · subst e
        rw [a1, b1]
        exact ⟨hy, hy⟩
      · rw [a2 w e, b2 w e]
        exact h1 w
      · rw [e, a1, b1]
      · rw [a2 w e, b2 w e, h4 w ((Finset.mem_insert.1 hw).resolve_left e)]
  obtain ⟨a, b, h1, h2, h3, h4⟩ := this Finset.univ
  obtain rfl : a = b := ((maximalIdeal_le_and_existsUnique_point fd h).2 _).unique (fun v => h4 v (Finset.mem_univ v)) fun _ => rfl
  exact mul_ne_zero h2 h3 (hcd a fun v => (h1 v).1)
end

theorem ps_dense (fd : FiniteDimensional ℚ_[l] E) {A : CompleteNoetherianLocalAlgebra E} (Z : Set (Pt A)) {e : ℕ}
    (φ : PS E e →ₐ[OE E] A.R ⧸ van A Z) (hφ : Function.Injective φ)
    (c : Ql l ⊗[OE E] (mvPowerSeriesCompleteLocal fd (Fin e)).R) (hc : c ≠ 0) :
    ∃ y : (A.R ⧸ van A Z) →ₐ[OE E] Ql l, y.comp (Ideal.Quotient.mkₐ _ _) ∈ Z ∧
      bar (y.comp φ) c ≠ 0 := by
  by_contra! H
  have := dom_ps fd (Fin e)
  obtain ⟨k, hk⟩ := exists_isIntegral_prime_pow_mul (mvPowerSeriesCompleteLocal fd (Fin e)) c
  have hu : IsUnit (l : Ql l ⊗[OE E] PS E e) := by
    simpa using (IsUnit.mk0 _ (l_ne (l := l))).map (algebraMap _ (Ql l ⊗[OE E] PS E e))
  let q : Ideal (Ql l ⊗[OE E] PS E e) := ⨅ (y : (A.R ⧸ van A Z) →ₐ[OE E] Ql l)
    (_ : y.comp (Ideal.Quotient.mkₐ _ _) ∈ Z), RingHom.ker (bar (y.comp φ))
  have h1 : c ∈ q := Ideal.mem_iInf.2 fun y => Ideal.mem_iInf.2 (H y)
  obtain ⟨t, ht, h0⟩ := (Submodule.ne_bot_iff _).1 (Ideal.comap_ne_bot_of_integral_mem (I := q)
    (R := PS E e) (mul_ne_zero (hu.pow k).ne_zero hc) (q.mul_mem_left _ h1) hk)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ t)
  refine h0 (hφ (by
    rw [← hr, map_zero]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_van.2 fun z hz => ?_)
    let y := Ideal.Quotient.liftₐ (van A Z) z fun a ha => mem_van.1 ha z hz
    have h2 : bar (y.comp φ) (1 ⊗ₜ t) = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ht y)
      (by rwa [Ideal.Quotient.liftₐ_comp])
    rwa [bar_tmul, one_mul, AlgHom.comp_apply, ← hr] at h2))

theorem prod_dim (N : C.Norm) (fd : FiniteDimensional ℚ_[l] E) {ι : Type} [Fintype ι]
    {Rv : ι → CompleteNoetherianLocalAlgebra E} {R : CompleteNoetherianLocalAlgebra E} {f : ∀ v, (Rv v).R →ₐ[OE E] R.R} {x} (h : IsCop Rv 0 R f x)
    {Z : ∀ v, Set (Pt (Rv v))} (hZ : ∀ v, IsGeometricallyIrreducibleSet (Rv v) (Z v)) (d : ι → ℕ)
    (hd : ∀ v, (d v + 1 : ℕ) ≤ quotientKrullDim (Rv v) (van _ (Z v))) :
    (∑ v, d v + 1 : ℕ) ≤ quotientKrullDim R (van R {z | ∀ v, z.comp (f v) ∈ Z v}) := by
  choose e φ h1 h2 h3 _ using fun v => N l E _ _ fd (ca2.van_prime (hZ v)).1 (ca2.van_prime (hZ v)).2
  let A := quotientCompleteLocal R _ (ca2.van_le (prod_irr fd h hZ).1)
  let π : R.R →ₐ[OE E] A.R := Ideal.Quotient.mkₐ (OE E) _
  let g : ∀ v, ((Rv v).R ⧸ van _ (Z v)) →ₐ[OE E] A.R := fun v =>
    Ideal.Quotient.liftₐ _ (π.comp (f v)) fun a ha => Ideal.Quotient.eq_zero_iff_mem.2
      (mem_van.2 fun z hz => mem_van.1 ha _ (hz v))
  let S := mvPowerSeriesCompleteLocal fd (Σ v, Fin (e v))
  let T := fun v => mvPowerSeriesCompleteLocal fd (Fin (e v))
  obtain ⟨Φ, hΦ⟩ := ca2.ps_ex A (fun p : Σ v, Fin (e v) => g p.1 (φ p.1 (X p.2))) fun p =>
    map_max (R := T p.1) ((g p.1).comp (φ p.1)) (X_mem fd _)
  choose j hj using fun v => ca2.ps_ex S (fun i : Fin (e v) => X ⟨v, i⟩) fun i => X_mem fd _
  have hc : ∀ v, AlgHom.comp Φ (j v) = (g v).comp (φ v) := fun v => ps_ext fd fun i =>
    (congrArg Φ (hj v i)).trans (hΦ _)
  have cop : IsCop T 0 S j Fin.elim0 := ⟨by simp, fun B fB _ _ => by
    obtain ⟨ψ, hψ⟩ := ca2.ps_ex B (fun p : Σ v, Fin (e v) => fB p.1 (X p.2)) fun p =>
      map_max _ (X_mem fd _)
    exact ⟨ψ, ⟨fun v => ps_ext fd fun i => (congrArg ψ (hj v i)).trans (hψ _), by simp⟩,
      fun ψ' h => ps_ext fd fun p => ((congrArg ψ' (hj p.1 p.2)).symm.trans
        (AlgHom.congr_fun (h.1 p.1) _)).trans (hψ p).symm⟩⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun (s : S.R) hs => by
    by_contra h0
    obtain ⟨a, ha⟩ := ps_pt fd _ h0
    obtain ⟨a', h4, h5⟩ := prod_dense fd cop (fun v => {y | ∃ y' : (_ ⧸ van _ (Z v)) →ₐ[OE E] Ql l,
      y'.comp (Ideal.Quotient.mkₐ _ _) ∈ Z v ∧ y'.comp (φ v) = y}) (fun v c y hy => by
        obtain ⟨y', h4, h5⟩ := ps_dense fd (Z v) (φ v) (h1 v) c fun e => hy (by rw [e, map_zero])
        exact ⟨_, ⟨y', h4, rfl⟩, h5⟩) (1 ⊗ₜ s) a (by rwa [bar_tmul a, one_mul])
    choose y h6 h7 using h4
    obtain ⟨z, hz, -⟩ := (maximalIdeal_le_and_existsUnique_point fd h).2 fun v => (y v).comp (Ideal.Quotient.mkₐ _ _)
    let z' : Pt A := Ideal.Quotient.liftₐ _ z fun a ha => mem_van.1 ha z fun v => hz v ▸ h6 v
    have : a' = z'.comp Φ := ((maximalIdeal_le_and_existsUnique_point fd cop).2 _).unique (fun v => (h7 v).symm) fun v => by
      refine (congrArg z'.comp (hc v)).trans (congrArg (AlgHom.comp · (φ v))
        (Ideal.Quotient.algHom_ext _ (hz v) : z'.comp (g v) = y v))
    rw [bar_tmul, one_mul, this] at h5
    exact h5 ((congrArg z' hs).trans (map_zero _))
  have fin := fin_hom (A := S) Φ fun q hq h4 => (quot_max R _ _).le.trans
    (Ideal.map_le_iff_le_comap.2 ((maximalIdeal_le_and_existsUnique_point fd h).1.trans (sup_le (iSup_le fun v =>
      Ideal.map_le_iff_le_comap.2 fun a ha => by
        obtain ⟨p, hp, h5⟩ := (h2 v).to_isIntegral (Ideal.Quotient.mk _ a)
        refine nilp (S := PS E (e v)) ((g v).toRingHom.comp (φ v)) hq (fun s hs => ?_)
          (map_max (π.comp (f v)) ha) hp ?_
        · exact (AlgHom.congr_fun (hc v) s ▸
            h4 (Ideal.mem_map_of_mem _ (map_max (R := T v) (j v) hs)) : (g v).comp (φ v) s ∈ q)
        · have := congrArg (g v).toRingHom h5
          rw [Polynomial.hom_eval₂, map_zero] at this
          exact this.symm ▸ q.zero_mem)
      (Ideal.map_le_iff_le_comap.1 ((lam_map π).le.trans
        ((lam_map (A := S) Φ).ge.trans ((Ideal.map_mono lam_le).trans h4)))))))
  let : Algebra S.R A.R := Φ.toRingHom.toAlgebra
  have : Module.Finite S.R A.R := fin
  refine le_trans ?_ ((ps_dim _).trans (Ultrapatching.dim_le_of_integral (S := S.R) (B := A.R) inj))
  have : ∀ v, d v ≤ e v := fun v => by
    have : d v + 1 ≤ e v + 1 := by exact_mod_cast (hd v).trans_eq (h3 v)
    omega
  have := Finset.sum_le_sum (s := Finset.univ) fun v _ => this v
  exact Nat.cast_le.2 (by simpa using this)
end PolarisedDeformation.ca2

open PolarisedDeformation.ca2 in
theorem PolarisedDeformation.C.copIrr : PolarisedDeformation.C.CopIrr := fun l _ E ι _ Rv g R f x Z fd h hZ => by
  obtain ⟨f₀, h₀⟩ := ca2.ps_ex R x h.mem
  let Rv' : Option ι → CompleteNoetherianLocalAlgebra E := fun o => o.rec (mvPowerSeriesCompleteLocal fd (Fin g)) Rv
  let F := fun A : CompleteNoetherianLocalAlgebra E => A.R →ₐ[OE E] R.R
  let P := fun (A : CompleteNoetherianLocalAlgebra E) (f : F A) (z : Pt R) => (z.comp f : Pt A)
  let f' : ∀ o, F (Rv' o) := fun o => o.rec f₀ f
  let Z' : ∀ o, Set (Pt (Rv' o)) := fun o => o.rec Set.univ Z
  have h' : IsCop Rv' 0 R f' Fin.elim0 := ⟨by simp, fun B fB _ _ => by
    obtain ⟨ψ, ⟨h1, h2⟩, h3⟩ := h.up B (fun v => fB (some v)) (fun i => fB none (X i))
      fun i => map_max _ (X_mem fd i)
    exact ⟨ψ, ⟨fun o => o.rec (ps_ext fd fun i => (congrArg ψ (h₀ i)).trans (h2 i)) h1, by simp⟩,
      fun ψ' h => h3 ψ' ⟨fun v => h.1 (some v), fun i => (congrArg ψ' (h₀ i)).symm.trans
        (AlgHom.congr_fun (h.1 none) _)⟩⟩⟩
  have hZ' : ∀ o, IsGeometricallyIrreducibleSet (Rv' o) (Z' o) := fun o => o.rec (ps_irr fd _) hZ
  have e : {z : Pt R | ∀ v, z.comp (f v) ∈ Z v} = {z | ∀ o, P _ (f' o) z ∈ Z' o} :=
    Set.ext fun z => ⟨fun h o => o.rec trivial h, fun h v => h (some v)⟩
  rw [e]
  refine ⟨prod_irr fd h' hZ', fun d hd => ?_⟩
  have := prod_dim PolarisedDeformation.C.norm fd h' hZ' (fun o => o.elim g d) fun o => o.rec (by
    have : van (mvPowerSeriesCompleteLocal fd (Fin g)) Set.univ = ⊥ := eq_bot_iff.2 fun s hs => by_contra fun h0 =>
      (ps_pt fd _ h0).elim fun a ha => ha (mem_van.1 hs a trivial)
    change _ ≤ quotientKrullDim _ (van (mvPowerSeriesCompleteLocal fd (Fin g)) Set.univ)
    rw [this, quotientKrullDim, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)]
    exact le_trans (by simp) (ps_dim (E := E) (Fin g))) hd
  simpa [Fintype.sum_option] using this
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1

namespace PolarisedDeformation.ca2
def IsCompletelyIntegrallyClosed (R : Type) [CommRing R] : Prop :=
  ∀ a b h : R, b ≠ 0 → h ≠ 0 → (∀ n, b ^ n ∣ h * a ^ n) → b ∣ a
section
open PowerSeries
variable {R : Type} [CommRing R] [IsDomain R]
theorem IsCompletelyIntegrallyClosed.closed (H : IsCompletelyIntegrallyClosed R) : IsIntegrallyClosed R :=
  (isIntegrallyClosed_iff (FractionRing R)).2 fun {x} hx => by
    obtain ⟨r, hr, h⟩ := hx.isAlmostIntegral
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have h0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hb
    obtain ⟨c, rfl⟩ := H a b r (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hr) fun n => by
      obtain ⟨y, hy⟩ := h n
      refine ⟨y, IsFractionRing.injective R (FractionRing R) ?_⟩
      rw [map_mul, map_mul, hy, map_pow, map_pow, Algebra.smul_def, div_pow]
      field_simp
    exact ⟨c, by rw [map_mul]; field_simp⟩
omit [IsDomain R] in
theorem IsCompletelyIntegrallyClosed.equiv {S : Type} [CommRing S] (e : S ≃+* R) (H : IsCompletelyIntegrallyClosed R) : IsCompletelyIntegrallyClosed S := fun a b h hb hh h1 =>
  (map_dvd_iff e).1 (H _ _ (e h) (by simpa using hb) (by simpa using hh) fun n => by
    simpa using map_dvd e (h1 n))
omit [IsDomain R] in
theorem X_dec {φ : R⟦X⟧} (h : φ ≠ 0) : ∃ k φ', φ = X ^ k * φ' ∧ constantCoeff φ' ≠ 0 :=
  ⟨_, _, X_pow_order_mul_divXPowOrder.symm, constantCoeff_divXPowOrder_eq_zero_iff.not.2 h⟩
theorem X_cancel {g w : R⟦X⟧} (hg : constantCoeff g ≠ 0) {k n : ℕ} (h : g ^ n ∣ X ^ k * w) :
    g ^ n ∣ w := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, rfl⟩ := X_prime.pow_dvd_of_dvd_mul_left k (b := u) (a := g ^ n)
    (by simp [X_dvd_iff, hg]) ⟨w, hu.symm⟩
  exact ⟨v, mul_left_cancel₀ (pow_ne_zero k X_ne_zero) (by rw [hu]; ring)⟩
theorem IsCompletelyIntegrallyClosed.ps (H : IsCompletelyIntegrallyClosed R) : IsCompletelyIntegrallyClosed R⟦X⟧ := fun f g h hg hh h1 => by
  obtain ⟨j, g, rfl, hg'⟩ := X_dec hg
  replace hg := hg'
  clear hg'
  induction j generalizing f with
  | succ j ih =>
    obtain ⟨f, rfl⟩ : X ∣ f := by
      by_contra e
      refine hh (PowerSeries.ext fun n => X_pow_dvd_iff.1 (X_prime.pow_dvd_of_dvd_mul_right (n + 1)
        (fun e' => e (X_prime.dvd_of_dvd_pow e')) (Dvd.dvd.trans ?_ (h1 (n + 1)))) n n.lt_succ_self)
      exact pow_dvd_pow_of_dvd ⟨X ^ j * g, by ring⟩ _
    rw [pow_succ', mul_assoc]
    refine mul_dvd_mul_left _ (ih f
      fun n => (mul_dvd_mul_iff_left (pow_ne_zero n X_ne_zero)).1 ?_)
    convert h1 n using 1 <;> ring
  | zero =>
    obtain ⟨k, h, rfl, hh'⟩ := X_dec hh
    replace hh := hh'
    clear hh'
    simp only [pow_zero, one_mul, mul_assoc] at h1 ⊢
    replace h1 := fun n => X_cancel hg (h1 n)
    have step : ∀ f : {f // ∀ n, g ^ n ∣ h * f ^ n}, ∃ (c : R) (f' : {f // ∀ n, g ^ n ∣ h * f ^ n}),
        f.1 = C c * g + X * f'.1 := fun ⟨f, hf⟩ => by
      obtain ⟨c, hc⟩ := H (constantCoeff f) _ _ hg hh fun n => by
        simpa using map_dvd constantCoeff (hf n)
      obtain ⟨f', e⟩ : X ∣ f - C c * g := X_dvd_iff.2 (by simp [hc, mul_comm])
      refine ⟨c, ⟨f', fun n => X_cancel (k := n) hg ?_⟩, by rw [← e]; ring⟩
      rw [mul_left_comm, ← mul_pow, ← e, sub_eq_add_neg, add_pow, Finset.mul_sum]
      refine Finset.dvd_sum fun i hi => ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
      obtain ⟨u, hu⟩ := hf i
      exact ⟨u * (-C c) ^ m * (i + m).choose i, by
        rw [← mul_assoc, ← mul_assoc, hu, Nat.add_sub_cancel_left, ← neg_mul, mul_pow]; ring⟩
    choose c s hs using step
    have key : ∀ n f, coeff n f.1 = coeff n (g * mk fun i => c (s^[i] f)) := fun n => by
      induction n with
      | zero => intro f; rw [hs f]; simp [mul_comm]
      | succ n ih =>
        intro f
        rw [hs f, eq_X_mul_shift_add_const (mk _), mul_add, mul_left_comm, map_add, map_add,
          coeff_succ_X_mul, coeff_succ_X_mul, ih, add_comm]
        simp [mul_comm]
    exact ⟨_, PowerSeries.ext fun n => key n ⟨f, h1⟩⟩
end
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem isCompletelyIntegrallyClosed_powerSeries (n : ℕ) : IsCompletelyIntegrallyClosed (PS E n) := by
  induction n with
  | zero =>
    refine IsCompletelyIntegrallyClosed.equiv (MvPowerSeries.isEmptyEquiv (Fin 0) _).toRingEquiv fun a b h hb hh h1 => ?_
    have h0 : (b : Ql l) ≠ 0 := fun e => hb (Subtype.ext e)
    refine dvd_of_norm h0 (not_lt.1 fun e => ?_)
    have ha := (norm_nonneg _).trans_lt e
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (norm_pos_iff.2 fun e : (h : Ql l) = 0 => hh (Subtype.ext e)) ((div_lt_one ha).2 e)
    rw [div_pow, div_lt_iff₀ (pow_pos ha n)] at hn
    exact hn.not_ge (by simpa using norm_of_dvd (h1 n))
  | succ n ih =>
    have : IsDomain (PS E n) := NoZeroDivisors.to_isDomain _
    exact ih.ps.equiv (MvPowerSeries.finSuccEquiv _ n).toRingEquiv

open MvPowerSeries in
theorem ps_ht (fd : FiniteDimensional ℚ_[l] E) (e : ℕ) (y : PS E e →ₐ[OE E] Ql l) :
    (e : ℕ∞) ≤ (RingHom.ker y).height := by
  classical
  let S := mvPowerSeriesCompleteLocal fd (Fin e)
  let T := fun _ : Fin e => mvPowerSeriesCompleteLocal fd Unit
  choose j hj using fun v : Fin e => ca2.ps_ex S (fun _ : Unit => X v) fun _ => X_mem fd _
  have cop : IsCop T 0 S j Fin.elim0 := ⟨by simp, fun B fB _ _ => by
    obtain ⟨ψ, hψ⟩ := ca2.ps_ex B (fun v => fB v (X ())) fun p => map_max _ (X_mem fd _)
    exact ⟨ψ, ⟨fun v => ps_ext fd fun i => (congrArg ψ (hj v i)).trans (hψ _), by simp⟩,
      fun ψ' h => ps_ext fd fun p => ((congrArg ψ' (hj p ())).symm.trans
        (AlgHom.congr_fun (h.1 p) _)).trans (hψ p).symm⟩⟩
  let yv : ∀ v, Pt (T v) := fun v => AlgHom.comp (y : Pt S) (j v)
  let Z : ℕ → ∀ v, Set (Pt (T v)) := fun k v => if v.val < k then {yv v} else Set.univ
  let P := fun k => van S {z | ∀ v, z.comp (j v) ∈ Z k v}
  have hP : ∀ k, (P k).IsPrime := fun k => (ca2.van_prime (prod_irr fd cop fun v => by
    simp only [Z]
    split_ifs
    exacts [⟨Set.singleton_nonempty _, by simp⟩, ps_irr fd _])).1
  have key : ∀ k ≤ e, (k : ℕ∞) ≤ (P k).height := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hP k
      have := hP (k + 1)
      refine le_trans (by push_cast; gcongr; exact ih (by omega))
        (Ideal.height_add_one_le_of_lt_of_isPrime (I := P k) (lt_of_le_not_ge
          (fun r hr => mem_van.2 fun z hz => mem_van.1 hr z fun v => ?_) fun h => ?_))
      · have := hz v
        simp only [Z] at this ⊢
        split_ifs with h
        exacts [by rwa [if_pos (by omega)] at this, trivial]
      let v : Fin e := ⟨k, hk⟩
      obtain ⟨p, hp, h1⟩ := integral_of_norm (E := E) (pt_le (T v) (yv v) (X ()))
      have h2 : yv v (p : PowerSeries (OE E)) = 0 := by
        let yp : PowerSeries (OE E) →ₐ[OE E] Ql l := yv v
        have H : yp.comp (Polynomial.coeToPowerSeries.algHom (OE E)) =
            Polynomial.aeval (yv v (X ())) := Polynomial.algHom_ext (by
          rw [AlgHom.comp_apply, Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X,
            Algebra.algebraMap_self, PowerSeries.map_id, Polynomial.aeval_X]; rfl)
        have : (Polynomial.coeToPowerSeries.algHom (OE E) p : PowerSeries (OE E)) = p := by
          rw [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id]
          rfl
        exact (congrArg yp this.symm).trans ((AlgHom.congr_fun H p).trans h1)
      obtain ⟨a, ha⟩ := ps_pt fd Unit (s := (p : PowerSeries (OE E)))
        (Polynomial.coe_eq_zero_iff.not.2 hp.ne_zero)
      obtain ⟨z, hz, -⟩ := (maximalIdeal_le_and_existsUnique_point fd cop).2 (Function.update yv v a)
      have := mem_van.1 (h (mem_van.2 fun z hz => by
        have := hz v
        simp only [Z, v, k.lt_succ_self, if_true] at this
        exact (AlgHom.congr_fun this _).trans h2 : j v (p : PowerSeries (OE E)) ∈ P (k + 1))) z
        fun w => by
          have : Function.update yv v a w ∈ Z k w := by
            simp only [Z]
            split_ifs with h
            exacts [Function.update_of_ne (fun e => by simp [e, v] at h) _ _, trivial]
          exact (hz w).symm ▸ this
      exact ha ((AlgHom.congr_fun ((hz v).trans (Function.update_self ..)) _).symm.trans this)
  exact (key e le_rfl).trans (Ideal.height_mono fun r hr => mem_van.1 hr y fun v => by
    simp only [Z, v.2, if_true]; rfl)
end PolarisedDeformation.ca2
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 Polynomial

namespace PolarisedDeformation.ca2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : Pt A}

theorem sep_poly {β : Ql l} (p : (OE E)[X]) (h0 : p ≠ 0) (h : aeval β p = 0) :
    ∃ q : (OE E)[X], aeval β q = 0 ∧ aeval β q.derivative ≠ 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases e : aeval β p.derivative = 0
    · have h1 : p.natDegree ≠ 0 := fun e => h0 (by
        rw [eq_C_of_natDegree_eq_zero e] at h ⊢
        rw [show p.coeff 0 = 0 from Subtype.ext (by simpa using h), map_zero])
      exact ih _ (hn ▸ natDegree_derivative_lt h1) _ (fun e => h1 (derivative_eq_zero.1 e)) e rfl
    · exact ⟨p, h, e⟩
theorem tan_zero {D : A.R →ₗ[OE E] Ql l} (hD : D ∈ Tan A I y) (h : ∀ b, y b = 0 → D b = 0) :
    D = 0 := LinearMap.ext fun a => by
  have h1 : D 1 = 0 := by simpa using hD.1 1 1
  have h2 : ∀ q : (OE E)[X], D (aeval a q) = aeval (y a) q.derivative * D a := fun q => by
    induction q using Polynomial.induction_on with
    | C o => simp [Algebra.algebraMap_eq_smul_one, h1]
    | add p q hp hq => simp only [map_add, hp, hq, add_mul]
    | monomial n o ih =>
      rw [pow_succ, ← mul_assoc, map_mul, hD.1, ih, derivative_mul (f := C o * X ^ n),
        ← aeval_algHom_apply]
      simp only [aeval_X, map_add, map_mul (aeval (y a)), derivative_X, map_one]
      ring
  obtain ⟨p, hp, h3⟩ := integral_of_norm (E := E) (pt_le A y a)
  obtain ⟨q, h4, h5⟩ := sep_poly p hp.ne_zero h3
  exact (mul_eq_zero.1 ((h2 q).symm.trans (h _ (by rwa [← aeval_algHom_apply])))).resolve_left h5
theorem tan_le (hy : y ∈ V A I) {n : ℕ} (a : Fin n → A.R) (ha : ∀ i, y (a i) = 0)
    (h : ∀ b, y b = 0 → ∃ s, y s ≠ 0 ∧ s * b ∈ Ideal.span (Set.range a) ⊔ I) :
    Module.Finite (Ql l) (Tan A I y) ∧ Module.finrank (Ql l) (Tan A I y) ≤ n := by
  let ev : Tan A I y →ₗ[Ql l] Fin n → Ql l := ⟨⟨fun D i => D.1 (a i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective ev := LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun D e' =>
    (Submodule.mem_bot _).2 (Subtype.ext (tan_zero D.2 fun b hb => by
      obtain ⟨D, hD⟩ := D
      have e : ∀ i, D (a i) = 0 := fun i => congrFun (LinearMap.mem_ker.1 e') i
      let K : Ideal A.R :=
        { carrier := {b | y b = 0 ∧ D b = 0}
          add_mem' := fun h h' => by simp [h.1, h.2, h'.1, h'.2]
          zero_mem' := by simp
          smul_mem' := fun c x h => by simp [hD.1, h.1, h.2] }
      obtain ⟨s, h1, h2⟩ := h b hb
      have := ((sup_le (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ⟨ha i, e i⟩))
        fun x hx => ⟨hy hx, hD.2 x hx⟩ : _ ≤ K) h2).2
      simpa [hD.1, hb, h1] using this)))
  exact ⟨.of_injective ev inj, by simpa using LinearMap.finrank_le_finrank_of_injective inj⟩
theorem tan_fin (hy : y ∈ V A I) : Module.Finite (Ql l) (Tan A I y) := by
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (RingHom.ker y).fg_of_isNoetherianRing
  exact (tan_le hy a (fun i => ha.le (Submodule.subset_span ⟨i, rfl⟩)) fun b hb =>
    ⟨1, by simp, Ideal.mem_sup_left (by rw [one_mul]; exact ha.ge hb)⟩).1

theorem ptField (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (y : Pt A) :
    ∃ F : Subalgebra (OE E) (Ql l), F.FG ∧ IsField F ∧ ∀ a, y a ∈ F := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 (show Module.Finite (OE E) y.range.toSubmodule from
    fin_pt fd A y)
  let F := Algebra.adjoin (OE E) (↑(insert (l : Ql l)⁻¹ s) : Set (Ql l))
  have hl : IsUnit (l : F) := .of_mul_eq_one ⟨_, Algebra.subset_adjoin (Finset.mem_insert_self _ _)⟩
    (Subtype.ext (by simpa using mul_inv_cancel₀ (l_ne (l := l))))
  refine ⟨F, ⟨_, rfl⟩, ⟨exists_pair_ne _, mul_comm, fun {x} hx => ?_⟩, fun a =>
    Algebra.span_le_adjoin _ _ (Submodule.span_mono (by simp) (hs.ge ⟨a, rfl⟩))⟩
  have h0 : (x : Ql l) ≠ 0 := fun e => hx (Subtype.ext e)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 h0)) (norm_l (l := l))
  have h1 : IsIntegral (OE E) ((l : F) ^ k * x) :=
    (isIntegral_algHom_iff F.val Subtype.val_injective).1 (integral_of_norm (by
      simpa using (le_div_iff₀ (norm_pos_iff.2 h0)).1 (by simpa using hk.le)))
  obtain ⟨o, h2, h3⟩ := h1.isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (hl.pow k).ne_zero hx))
  have h4 : (o : Ql l) ≠ 0 := fun e => h2 (Subtype.ext e)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h4) (norm_l (l := l))
  have h5 := map_dvd (algebraMap _ F) (dvd_of_norm (b := (l : OE E) ^ N) h4 (by simpa using hN.le))
  rw [map_pow, map_natCast] at h5
  exact (isUnit_of_dvd_unit (((dvd_mul_left _ _).trans h3).trans h5) (hl.pow N)).exists_right_inv

theorem ht_aux {F C Ω V κ : Type} [CommRing F] (hF : IsField F) [CommRing C] [IsNoetherianRing C] [Algebra F C] [Field Ω]
    [AddCommGroup V] [Module Ω V] [Module.Finite Ω V] (ε : C →ₐ[F] F) (t : κ → C)
    (ht : ∀ b, ε (t b) = 0) (h : ∀ c, c - algebraMap _ _ (ε c) ∈ Submodule.span F (Set.range t))
    (ev : κ → Module.Dual Ω V) (H : ∀ f : C →ₗ[F] F, f 1 = 0 →
      (∀ a b, f (a * b) = ε a * f b + ε b * f a) → ∃ v, ∀ b, ev b v = 0 ↔ f (t b) = 0) :
    (RingHom.ker ε).height ≤ Module.finrank Ω V := by
  classical
  have := hF.isDomain
  obtain ⟨g, h1, h2, h3⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (Set.range ev)
  choose b hb using h1
  let J := Ideal.span (Set.range (t ∘ b))
  let N := RingHom.ker ε
  have hJ : J ≤ N := Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ht _)
  let W := Submodule.span F {(1 : C)} ⊔ (J ⊔ N • N).restrictScalars F
  have h4 : ∀ k, t k ∈ W := fun k => by
    by_contra e
    letI := hF.toField
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem e
    have f3 : f 1 = 0 := f2 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    obtain ⟨v, hv⟩ := H f f3 fun a b => by
      have : f ((a - algebraMap _ _ (ε a)) * (b - algebraMap _ _ (ε b))) = 0 :=
        f2 (Submodule.mem_sup_right (Submodule.mem_sup_right (S := J)
          (Submodule.smul_mem_smul (by simp [N]) (by simp [N]))))
      simp only [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, map_sub, smul_mul_assoc,
        mul_smul_comm, map_smul, mul_one, one_mul, f3, smul_eq_mul] at this
      linear_combination this
    have : Submodule.span Ω (Set.range g) ≤ LinearMap.ker (Module.Dual.eval Ω V v) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
        rw [← hb]
        exact (hv _).2 (f2 (Submodule.mem_sup_right
          (Submodule.mem_sup_left (S := J) (Ideal.subset_span ⟨i, rfl⟩)))))
    exact f1 ((hv k).1 (this (h2.ge (Submodule.subset_span ⟨k, rfl⟩))))
  obtain ⟨u, u1, u2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := N) (N := J)
    N.fg_of_isNoetherianRing le_rfl fun c hc => by
      have := Submodule.span_le.2 (Set.range_subset_iff.2 h4) (h c)
      rw [show ε c = 0 from hc, map_zero, sub_zero] at this
      obtain ⟨_, h5, d, hd, rfl⟩ := Submodule.mem_sup.1 this
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h5
      have h6 : ε d = 0 := (sup_le hJ Submodule.smul_le_right : J ⊔ N • N ≤ N) hd
      obtain rfl : a = 0 := by simpa [N, h6] using hc
      rw [zero_smul, zero_add]; exact hd
  have hN := RingHom.ker_isPrime ε
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range (t ∘ b))
    ⟨⟨hN, hJ⟩, fun q hq e c hc => (hq.1.mem_or_mem (hq.2
      (u2 (Submodule.smul_mem_pointwise_smul c u N hc)))).resolve_left fun hu =>
        hN.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem (e hu) u1))⟩).trans ?_
  rw [← Set.image_univ]
  refine Nat.cast_le.2 ((Set.ncard_image_le Set.finite_univ).trans ?_)
  simpa using Submodule.finrank_le (Submodule.span Ω (Set.range ev))
end PolarisedDeformation.ca2
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1

namespace PolarisedDeformation.ca2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : Pt A}
attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem ht_tan (fd : FiniteDimensional ℚ_[l] E) (hy : y ∈ V A I) {P : Ideal A.R} (hP : P.IsPrime)
    (hIP : I ≤ P) (hyP : y ∈ V A P) :
    (RingHom.ker (Ideal.Quotient.liftₐ P y fun a ha => hyP ha)).height ≤
      Module.finrank (Ql l) (Tan A I y) := by
  have := noethO fd
  have := tan_fin hy
  obtain ⟨F, hFg, hF, hyF⟩ := ptField fd A y
  let B := A.R ⧸ P
  let yb : B →ₐ[OE E] Ql l := Ideal.Quotient.liftₐ P y fun a ha => hyP ha
  let y' : B →ₐ[OE E] F := yb.codRestrict F fun b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hyF a
  let C := B ⊗[OE E] F
  have : Algebra.FiniteType (OE E) F := ⟨(Subalgebra.fg_top F).2 hFg⟩
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing B C
  have : Module.Flat (OE E) F := flat_of fun x h => (mul_eq_zero.1 h).resolve_left
    fun e => l_ne (l := l) (by simpa using congrArg Subtype.val e)
  let ε0 : C →ₐ[OE E] F := Algebra.TensorProduct.productMap y' (AlgHom.id _ _)
  have hc : ∀ f : F, ε0 (algebraMap F C f) = f := fun f => by
    change ε0 (1 ⊗ₜ f) = f
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]; rfl
  let ε : C →ₐ[F] F := { ε0 with commutes' := hc }
  have hε : ∀ b, ε (algebraMap B C b) = y' b := fun b => by
    change ε0 (b ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  let x : A.R → C := fun a => algebraMap B C (Ideal.Quotient.mk P a)
  let t : A.R → C := fun a => x a - algebraMap F C (y' (Ideal.Quotient.mk P a))
  have hO : ∀ o : OE E, algebraMap B C (algebraMap (OE E) B o) =
      algebraMap F C (algebraMap (OE E) F o) := fun o => by
    change (algebraMap (OE E) B o) ⊗ₜ[OE E] (1 : F) = (1 : B) ⊗ₜ[OE E] (algebraMap (OE E) F o)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hx : ∀ a b, x (a * b) = x a * x b := fun a b => by
    change algebraMap B C (Ideal.Quotient.mk P (a * b)) = _
    rw [map_mul, map_mul]
  have key := ht_aux hF (Ω := Ql l) (V := Tan A I y) ε t (fun a => by simp [t, x, hε])
    (fun c => by
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simpa [add_sub_add_comm] using add_mem hc hd
      | tmul b f =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        have : Ideal.Quotient.mk P a ⊗ₜ[OE E] f - algebraMap F C (ε (Ideal.Quotient.mk P a ⊗ₜ f)) =
            f • t a := by
          change _ - algebraMap F C (ε0 (_ ⊗ₜ f)) = f • ((Ideal.Quotient.mk P a) ⊗ₜ (1 : F) -
            (1 : B) ⊗ₜ (y' (Ideal.Quotient.mk P a)))
          rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, Algebra.smul_def, mul_sub,
            Algebra.TensorProduct.right_algebraMap_apply, Algebra.TensorProduct.right_algebraMap_apply,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one, one_mul, mul_comm f]
        rw [this]
        exact Submodule.smul_mem _ f (Submodule.subset_span (Set.mem_range_self a)))
    (fun a => (⟨⟨fun D => D.1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Module.Dual (Ql l) (Tan A I y)))
    fun f f1 hf => by
      let D : A.R →ₗ[OE E] Ql l := ⟨⟨fun a => (f (x a) : Ql l), fun a b => by simp [x]⟩,
        fun o a => by
          have : x (o • a) = algebraMap F C (algebraMap (OE E) F o) * x a := by
            change algebraMap B C (Ideal.Quotient.mk P (o • a)) = _
            rw [Algebra.smul_def, map_mul, map_mul, Ideal.Quotient.mk_algebraMap, hO]
          change (f (x (o • a)) : Ql l) = o • (f (x a) : Ql l)
          rw [this, ← Algebra.smul_def, map_smul, smul_eq_mul, Subalgebra.coe_mul,
            Subalgebra.coe_algebraMap, ← Algebra.smul_def]⟩
      refine ⟨⟨D, fun a b => ?_, fun a ha => ?_⟩, fun a => ?_⟩
      · change (f (x (a * b)) : Ql l) = _
        rw [hx, hf, hε, hε, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]
        rfl
      · change (f (x a) : Ql l) = 0
        simp [x, Ideal.Quotient.eq_zero_iff_mem.2 (hIP ha)]
      · have hf0 : ∀ c, f (algebraMap F C c) = 0 := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, f1, smul_zero]
        change (f (x a) : Ql l) = 0 ↔ f (t a) = 0
        simp only [t, map_sub, hf0, sub_zero, ZeroMemClass.coe_eq_zero]
  have hk : (RingHom.ker ε).comap (algebraMap B C) = RingHom.ker yb := Ideal.ext fun b => by
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hε]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have := RingHom.ker_isPrime ε
  have := RingHom.ker_isPrime yb
  have : (RingHom.ker ε).LiesOver (RingHom.ker yb) := ⟨hk.symm⟩
  have := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (RingHom.ker yb) (RingHom.ker ε)
  exact (le_self_add.trans this.ge).trans key
end PolarisedDeformation.ca2
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 MvPolynomial

namespace PolarisedDeformation.ca2

theorem ps_of_lifts {E R : Type} [Field E] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra E R] (x : R →ₐ[E] E) (hL : LiftingRingComputation.Lifts E R) {n : ℕ} {r : Fin n → R}
    (hr : maximalIdeal R = Ideal.span (Set.range r))
    (hi : ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0) :
    ∃ F : R →ₐ[E] MvPowerSeries (Fin n) E, Function.Injective F ∧
      ∀ i, F (r i) = MvPowerSeries.X i := by
  let e := fun N => AlgEquiv.ofBijective (Ideal.quotientMapₐ _ _ (LiftingRingComputation.pow_le_comap (E := E) hr N))
    ⟨Ideal.quotientMap_injective' (H := LiftingRingComputation.pow_le_comap (E := E) hr N)
      (LiftingRingComputation.comap_pow' x hL hr hi N), LiftingRingComputation.psi_surj x hr N⟩
  have he : ∀ {a b : ℕ} (h : a ≤ b) (q : LiftingRingComputation.TruncatedPolynomialRing E n b),
      Ideal.Quotient.factorₐ E (Ideal.pow_le_pow_right h) (e b q) =
        e a (Ideal.Quotient.factorₐ E (Ideal.pow_le_pow_right h) q) := fun h q => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  let F : R →ₐ[E] AdicCompletion (idealOfVars (Fin n) E) (MvPolynomial (Fin n) E) :=
    AdicCompletion.liftAlgHom _ (fun N => (e N).symm.toAlgHom.comp (Ideal.Quotient.mkₐ E _))
      fun {a b} h => AlgHom.ext fun y => (e a).injective (by
        rw [AlgHom.comp_apply, ← he h]
        simp)
  have hF : ∀ N y, AdicCompletion.evalₐ _ N (F y) = (e N).symm (Ideal.Quotient.mk _ y) :=
    fun N y => AdicCompletion.evalₐ_liftAlgHom _ _ _ N y
  let ι := ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) E).symm.restrictScalars E).toAlgHom
  have inj : Function.Injective F := (injective_iff_map_eq_zero F).2 fun y hy =>
    haus_eq (I := maximalIdeal R) fun N => by
    have := hF N y
    rw [hy, map_zero, eq_comm, map_eq_zero_iff _ (e N).symm.injective] at this
    simpa using Ideal.Quotient.eq_zero_iff_mem.1 this
  refine ⟨ι.comp F, fun a b h => inj ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) E).symm.injective h), fun i => ?_⟩
  · refine (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) E).injective ?_
    change MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) E
      ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) E).symm (F (r i))) = _
    rw [AlgEquiv.apply_symm_apply, MvPowerSeries.toAdicCompletionAlgEquiv_apply,
      ← MvPolynomial.coe_X, MvPowerSeries.toAdicCompletion_coe]
    refine AdicCompletion.ext_evalₐ fun N => ?_
    rw [hF, AlgEquiv.symm_apply_eq]
    exact (congrArg (Ideal.Quotient.mk _) (aeval_X r i)).symm

theorem ps_dim_le {E R : Type} [Field E] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra E R] {n : ℕ} {r : Fin n → R} (hr : maximalIdeal R = Ideal.span (Set.range r))
    (F : R →ₐ[E] MvPowerSeries (Fin n) E) (hF : ∀ i, F (r i) = MvPowerSeries.X i) :
    (n : WithBot ℕ∞) ≤ ringKrullDim R := by
  let T := MvPowerSeries (Fin n) E
  let := F.toRingHom.toAlgebra
  have hX : maximalIdeal T = Ideal.span (Set.range MvPowerSeries.X) := by
    rw [Ultrapatching.maximalIdeal_eq, maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, Ultrapatching.ker_constantCoeff]
  have h1 : maximalIdeal R ≤ (maximalIdeal T).comap (algebraMap R T) := by
    rw [hr, Ideal.span_le, Set.range_subset_iff]
    intro i
    change F (r i) ∈ maximalIdeal T
    rw [hF, hX]
    exact Ideal.subset_span ⟨i, rfl⟩
  have : (maximalIdeal T).LiesOver (maximalIdeal R) := ⟨((maximalIdeal.isMaximal R).eq_of_le
    (Ideal.comap_ne_top _ (maximalIdeal.isMaximal T).ne_top) h1)⟩
  have h2 : (maximalIdeal R).map (algebraMap R T) = maximalIdeal T := le_antisymm
    (Ideal.map_le_iff_le_comap.2 h1) (by
      rw [hX, Ideal.span_le, Set.range_subset_iff]
      intro i
      rw [← hF]
      exact Ideal.mem_map_of_mem _ (hr.ge (Ideal.subset_span ⟨i, rfl⟩)))
  have h3 := Ideal.height_le_height_add_of_liesOver (maximalIdeal R) (maximalIdeal T)
  rw [h2, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h3
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have h4 := ImprimitiveImage.dim_ps E n
  rw [ringKrullDim_eq_zero_of_field, zero_add, ← maximalIdeal_height_eq_ringKrullDim] at h4
  exact (h4.symm.le.trans (WithBot.coe_le_coe.2 h3) :)
end PolarisedDeformation.ca2
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1

namespace PolarisedDeformation.ca2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : Pt A}

theorem succ_le_quotientKrullDim_of_chain (n : ℕ) (p : Fin (n + 1) → Ideal A.R) (hp : ∀ i, (p i).IsPrime)
    (mono : StrictMono p) (top : p (Fin.last n) < maximalIdeal A.R) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim A (p 0) := by
  induction n with
  | zero =>
    have : quotientKrullDim A (maximalIdeal A.R) = 0 := by
      exact ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (maximalIdeal.isMaximal A.R))
    simpa [this] using kd_add_one_le_of_prime_lt (hp 0) top
  | succ n ih =>
    have h1 := ih (fun i => p i.succ) (fun i => hp _) (mono.comp (Fin.strictMono_succ)) top
    have h2 := kd_add_one_le_of_prime_lt (hp 0) (mono (Fin.succ_pos 0))
    refine le_trans ?_ h2
    rw [Nat.cast_succ (n + 1)]
    exact add_le_add h1 le_rfl

theorem clause2 (N : C.Norm) (fd : FiniteDimensional ℚ_[l] E) (hy : y ∈ V A I) (e : ℕ)
    (he : Module.finrank (Ql l) (Tan A I y) ≤ e) (P : Ideal A.R) (hP : P.IsPrime) (hIP : I ≤ P)
    (hyP : y ∈ V A P) : quotientKrullDim A P ≤ (e + 1 : ℕ) ∧ quotientKrullDim A (P ⊔ lam A) ≤ e := by
  have hl : (l : A.R) ∉ P := fun h => l_ne (l := l) (by simpa using hyP h)
  obtain ⟨e', φ, h1, h2, h3, h4⟩ := N l E A P fd hP hl
  suffices e' ≤ e by
    rw [h3, h4]
    exact ⟨by exact_mod_cast (by omega : e' + 1 ≤ e + 1), by exact_mod_cast this⟩
  have := noethO fd
  let B := A.R ⧸ P
  have : IsDomain B := Ideal.Quotient.isDomain P
  have : IsDomain (PS E e') := NoZeroDivisors.to_isDomain _
  let := (φ : PS E e' →+* B).toAlgebra
  have : FaithfulSMul (PS E e') B := (faithfulSMul_iff_algebraMap_injective _ _).2 h1
  have : Module.Finite (PS E e') B := h2
  have : IsIntegrallyClosed (PS E e') := (isCompletelyIntegrallyClosed_powerSeries e').closed
  let yb : B →ₐ[OE E] Ql l := Ideal.Quotient.liftₐ P y fun a ha => hyP ha
  have := RingHom.ker_isPrime yb
  let s := (RingHom.ker yb).comap (algebraMap (PS E e') B)
  have : s.IsPrime := Ideal.comap_isPrime _ _
  have : (RingHom.ker yb).LiesOver s := ⟨rfl⟩
  have h5 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown s (RingHom.ker yb)
  have h6 : (e' : ℕ∞) ≤ s.height := ps_ht fd e' (yb.comp φ)
  have h7 := ht_tan fd hy hP hIP hyP
  have : (e' : ℕ∞) ≤ e := ((h6.trans (le_self_add.trans h5.ge)).trans h7).trans (by exact_mod_cast he)
  exact_mod_cast this

theorem clause4 {e : ℕ} (h : ∀ P ∈ I.minimalPrimes, quotientKrullDim A (P ⊔ lam A) ≤ e) : quotientKrullDim A (I ⊔ lam A) ≤ e := by
  by_cases hI : I ⊔ lam A = ⊤
  · rw [hI, kd_top_eq_bot]; exact bot_le
  obtain ⟨n, hn⟩ := exists_nat_eq_kd_of_ne_top hI
  obtain ⟨Q, hQ, h1, h2⟩ := ex_prime hn.ge
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans h1)
  exact hn.le.trans (h2.trans ((quotientKrullDim_antitone (sup_le hPQ (le_sup_right.trans h1))).trans (h P hP)))
end PolarisedDeformation.ca2
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1

namespace PolarisedDeformation.ca2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : Pt A}

theorem finrank_tangent_succ_le_quotientKrullDim (hyI : y ∈ V A I) (hE : ∀ a, y a ∈ E) (hs : FSmooth E (A.R ⧸ I)) {P : Ideal A.R}
    (hP : P ∈ I.minimalPrimes) (hyP : y ∈ V A P) :
    ((Module.finrank (Ql l) (Tan A I y) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim A P := by
  let Bq := A.R ⧸ I
  let x : Bq →ₐ[OE E] Ql l := Ideal.Quotient.liftₐ I y fun a ha => hyI ha
  have hx : ∀ b, x b ∈ E := fun b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hE a
  let := (oe E).toAlgebra
  have := frac E
  have := RingHom.ker_isPrime x
  let S := Localization.AtPrime (RingHom.ker x)
  let M := (RingHom.ker x).primeCompl
  have hu : ∀ o : nonZeroDivisors (OE E), IsUnit (algebraMap (OE E) S o) := fun o => by
    rw [IsScalarTower.algebraMap_apply (OE E) Bq S]
    refine IsLocalization.map_units S (⟨_, fun h => nonZeroDivisors.coe_ne_zero o ?_⟩ : M)
    exact Subtype.ext ((x.commutes o).symm.trans h)
  let : Algebra E S := (IsLocalization.lift hu).toAlgebra
  have hE' : ∀ o : OE E, algebraMap E S (oe E o) = algebraMap Bq S (algebraMap _ _ o) := fun o =>
    IsLocalization.lift_eq hu o
  have ext : ∀ (B : Type) [CommRing B] [Algebra E B] (f : Bq →+* B),
      (∀ o : OE E, f (algebraMap _ Bq o) = algebraMap E B (oe E o)) →
      (∀ y : M, IsUnit (f y)) →
      ∃ F : S →ₐ[E] B, ∀ a, F (algebraMap Bq S a) = f a := fun B _ _ f h1 h2 =>
    ⟨⟨IsLocalization.lift h2, fun z => RingHom.congr_fun (IsLocalization.ringHom_ext
      (nonZeroDivisors (OE E)) (j := (IsLocalization.lift h2).comp (algebraMap E S))
      (k := algebraMap E B) (RingHom.ext fun o => (congrArg (IsLocalization.lift h2) (hE' o)).trans
        ((IsLocalization.lift_eq h2 _).trans (h1 o)))) z⟩, IsLocalization.lift_eq h2⟩
  obtain ⟨X, -⟩ := ext E ((x : Bq →+* Ql l).codRestrict E hx) (fun o => Subtype.ext (x.commutes o))
    fun y => IsUnit.mk0 _ fun h => y.2 (congrArg Subtype.val h)
  have hL : LiftingRingComputation.Lifts E S := fun B C _ _ _ _ hB hC φ hφ f => by
    obtain ⟨f', h1, h2⟩ := hs B C hB hC φ hφ ((f : S →+* C).comp (algebraMap Bq S)) fun o =>
      (congrArg f (hE' o).symm).trans (f.commutes _)
    have := hB.2.1
    have := hC.2.1
    have := IsLocalHom.of_surjective (φ : B →+* C) hφ
    obtain ⟨F, hF⟩ := ext B f' h1 fun y => (isUnit_map_iff (φ : B →+* C) _).1 (by
      rw [← RingHom.comp_apply, h2]
      exact (IsLocalization.map_units S y).map f)
    refine ⟨F, AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext M
      (RingHom.ext fun a => ?_))⟩
    exact (congrArg φ (hF a)).trans (RingHom.congr_fun h2 a)
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  obtain ⟨n, r, hr, hi⟩ := LiftingRingComputation.exists_gens X (maximalIdeal S).fg_of_isNoetherianRing
  obtain ⟨F, hFi, hF⟩ := ps_of_lifts X hL hr hi
  have : IsDomain (MvPowerSeries (Fin n) E) := NoZeroDivisors.to_isDomain _
  have hD : IsDomain S := hFi.isDomain F
  have hdim := ps_dim_le hr F hF
  have hmax : ∀ b : Bq, algebraMap Bq S b ∈ maximalIdeal S ↔ x b = 0 := fun b =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker x) b).trans RingHom.mem_ker
  have htan : Module.finrank (Ql l) (Tan A I y) ≤ n := by
    choose as hs using fun i => IsLocalization.mk'_surjective (S := S) M (r i)
    let a := fun i => (as i).1
    let s := fun i => (as i).2
    replace hs : ∀ i, IsLocalization.mk' S (a i) (s i) = r i := hs
    choose a' ha' using fun i => Ideal.Quotient.mk_surjective (I := I) (a i)
    have hm : ∀ i, r i ∈ maximalIdeal S := fun i => hr ▸ Ideal.subset_span ⟨i, rfl⟩
    refine (tan_le hyI a' (fun i => ?_) fun b hb => ?_).2
    · have h1 := hm i
      rw [← hs i] at h1
      have h2 := (IsLocalization.AtPrime.mk'_mem_maximal_iff S (RingHom.ker x) (a i) (s i)).1 h1
      rw [← ha' i] at h2
      exact h2
    · have h1 : algebraMap Bq S (Ideal.Quotient.mk I b) ∈
          (Ideal.span (Set.range a)).map (algebraMap Bq S) := by
        have h3 : algebraMap Bq S (Ideal.Quotient.mk I b) ∈ maximalIdeal S := (hmax _).2 hb
        rw [hr] at h3
        refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_) h3
        rw [← hs i, IsLocalization.mk'_eq_mul_mk'_one]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
      obtain ⟨⟨c, t⟩, hc⟩ := (IsLocalization.mem_map_algebraMap_iff M S).1 h1
      rw [← map_mul] at hc
      obtain ⟨u, hu'⟩ := (IsLocalization.eq_iff_exists M S).1 hc
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := I) ((u : Bq) * t)
      refine ⟨w, fun h => ?_, ?_⟩
      · have h4 : x (u * t) = 0 := by rw [← hw]; exact h
        rw [map_mul] at h4
        exact (mul_eq_zero.1 h4).elim u.2 t.2
      · have h4 : Ideal.Quotient.mk I (w * b) ∈ (Ideal.span (Set.range a')).map (Ideal.Quotient.mk I) := by
          rw [map_mul, hw, Ideal.map_span, ← Set.range_comp, show (Ideal.Quotient.mk I) ∘ a' = a from
            funext ha', show (u : Bq) * t * Ideal.Quotient.mk I b = u * (Ideal.Quotient.mk I b * t) by
              ring, hu']
          exact Ideal.mul_mem_left _ _ c.2
        have := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
          (Ideal.span (Set.range a'))
        rw [Ideal.mk_ker] at this
        exact this.le h4
  let φ : A.R →+* S := (algebraMap Bq S).comp (Ideal.Quotient.mk I)
  have hQ := RingHom.ker_isPrime φ
  have hIQ : I ≤ RingHom.ker φ := fun a ha => by
    simp [φ, Ideal.Quotient.eq_zero_iff_mem.2 ha]
  have hQP : RingHom.ker φ ≤ P := fun a ha => by
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M S _).1 ha
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := I) m.1
    have h1 : w * a ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul, hw]; exact hm)
    exact (hP.1.1.mem_or_mem (hP.1.2 h1)).resolve_left fun h => m.2 (by
      rw [← hw]; exact hyP h)
  have hPQ : P ≤ RingHom.ker φ := hP.2 ⟨hQ, hIQ⟩ hQP
  obtain ⟨c, hc⟩ := Order.le_krullDim_iff.1 (hdim : (n : WithBot ℕ∞) ≤ Order.krullDim _)
  have inj : Function.Injective fun q : PrimeSpectrum S => q.asIdeal.comap φ := fun q q' h => by
    refine PrimeSpectrum.ext ?_
    have h1 := congrArg (Ideal.map φ) h
    simp only [φ, ← Ideal.map_map, ← Ideal.comap_comap, Ideal.map_comap_of_surjective _
      Ideal.Quotient.mk_surjective, IsLocalization.map_under M S] at h1
    exact h1
  let p : Fin (n + 1) → Ideal A.R := fun i => (c (Fin.cast (by rw [hc]) i)).asIdeal.comap φ
  have hp : StrictMono p := fun i j h => by
    have h' : c (Fin.cast (by rw [hc]) i) < c (Fin.cast (by rw [hc]) j) := c.strictMono h
    exact lt_of_le_of_ne (Ideal.comap_mono h'.le) fun e => h'.ne (inj e)
  have h1 := succ_le_quotientKrullDim_of_chain n p (fun i => Ideal.comap_isPrime _ _) hp (lt_of_le_of_lt
    (b := RingHom.ker y) (fun a ha => by
      have := le_maximalIdeal (c (Fin.cast (by rw [hc]) (Fin.last n))).2.ne_top ha
      exact RingHom.mem_ker.2 ((hmax _).1 this)) (lt_of_le_of_ne
      (le_maximalIdeal (RingHom.ker_ne_top y)) fun e => l_ne (l := l) (by
        have : (l : A.R) ∈ RingHom.ker y := e ▸ l_mem A
        simpa using this)))
  refine le_trans ?_ (h1.trans (quotientKrullDim_antitone (hPQ.trans (Ideal.comap_mono bot_le))))
  exact_mod_cast Nat.add_le_add_right htan 1
end PolarisedDeformation.ca2

open PolarisedDeformation.ca2 in
theorem PolarisedDeformation.C.tanDim : PolarisedDeformation.C.TanDim := fun l _ E A I y e fd hy =>
  ⟨tan_fin hy, fun he P hP hIP hyP => clause2 PolarisedDeformation.C.norm fd hy e he P hP hIP hyP,
    fun hE hs he P hP hyP => le_trans (by exact_mod_cast Nat.add_le_add_right he 1)
      (finrank_tangent_succ_le_quotientKrullDim hy hE hs hP hyP), fun _ h => clause4 h⟩
end
