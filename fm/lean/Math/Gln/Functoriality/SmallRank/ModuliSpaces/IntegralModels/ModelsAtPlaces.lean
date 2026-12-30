import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitaryShimuraModels.ModelsAtPlaces
open UnitarySimilitudeShimura UnitarySimilitudeShimura.B1

theorem nat_notmem {k : Fld} [NumberField k] {w : Pl k} {p m : ℕ} (hp : p.Prime) (hpw : (p : 𝓞 k) ∈ w.asIdeal)
    (h : ¬ p ∣ m) : (m : 𝓞 k) ∉ w.asIdeal := by
  intro hm
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  have e' : (a : 𝓞 k) * (p : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 k) e
    push_cast at this
    exact this
  refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← e']
  exact add_mem (Ideal.mul_mem_left _ _ hpw) (Ideal.mul_mem_left _ _ hm)

theorem prime_eq {k : Fld} [NumberField k] {w : Pl k} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) (hqw : (q : 𝓞 k) ∈ w.asIdeal) : p = q := by
  by_contra hne
  exact nat_notmem hp hpw (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)) hqw

variable (c : UnitaryAlgebraSetting)

theorem admissible_of_good {w : Pl c.k} (l : Loc c.D w) {i : Lev c.D} (h : l.Good i) : i.Ok (sW w) := by
  refine ⟨?_, ?_, GenericFibreUniqueness.localRing_unit w l.dis_notMem⟩
  · simpa using GenericFibreUniqueness.localRing_unit w (nat_notmem l.prime l.p_mem h.1)
  · simpa using GenericFibreUniqueness.localRing_unit w (nat_notmem l.prime l.p_mem h.2.1)

theorem sm_level_of_shimuraTowerIdentification {T : UnitarySimilitudeShimura.Tower c.C c.I} (lk : ShimuraTowerIdentification₂ c T) (i : Lev c.D) : T.sm (c.b.K i) :=
  (lk.sm _).2 ⟨i, 1, by ext x; simp [mem_conjSubgroup₂]⟩

theorem model_at (hMC : ModelConj) {T : UnitarySimilitudeShimura.Tower c.C c.I} (lk : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {i : Lev c.D}
    {ψ₀ : Spl c.B c.D.N w} (M₀ : Model T c.E₀ (c.b.K i) ψ₀) (hg : GoodAt c.E₀ (c.b.K i) ψ₀) (h : UnitarySimilitudeGroupType c.B c.C) :
    ∃ ψ₁ : Spl c.B c.D.N w, (∀ δ, cw ψ₁ (h * δ * h⁻¹) = cw ψ₀ δ) ∧ GoodAt c.E₀ (cj h (c.b.K i)) ψ₁ ∧
      ∃ M₁ : Model T c.E₀ (cj h (c.b.K i)) ψ₁, M₀.Aff → M₁.Aff := by
  obtain ⟨ψ₁, h₁⟩ := exists_spl ψ₀ h
  obtain ⟨g, M₁⟩ := hMC c.k c.E₀ c.B c.D.N c.C c.I T (c.b.K i) w ψ₀ ψ₁ h M₀ (sm_level_of_shimuraTowerIdentification c lk i) h₁
  exact ⟨ψ₁, h₁, g hg, M₁⟩

theorem core (hBD : PELDatumDictionary) (hMo : ModelEx) (hMC : ModelConj) (hAf : AffEx) (hMW : InfinitelyManySplitPlaces)
    (hSh : ShEx) (T : UnitarySimilitudeShimura.Tower c.C c.I) (lk : ShimuraTowerIdentification₂ c T) :
    (∀ (w : Pl c.k) (ψ : Spl c.B c.D.N w) (K₁ : Subgroup (UnitarySimilitudeGroupType c.B c.C)), SplitE c.E₀ w → Far c.S w →
      IsOpen (K₁ : Set (UnitarySimilitudeGroupType c.B c.C)) → IsCompact (K₁ : Set (UnitarySimilitudeGroupType c.B c.C)) → GoodAt c.E₀ K₁ ψ →
      ∃ K ≤ K₁, T.sm K ∧ GoodAt c.E₀ K ψ ∧ Nonempty (Model T c.E₀ K ψ)) ∧
    ∀ K, T.sm K → (∃ R : Finset (Pl c.k), ∀ w ∉ R, ∀ ψ : Spl c.B c.D.N w, SplitE c.E₀ w → GoodAt c.E₀ K ψ →
        Nonempty (Model T c.E₀ K ψ)) ∧
      ∀ R : Finset (Pl c.k), ∃ w ∉ R, ∃ ψ : Spl c.B c.D.N w, SplitE c.E₀ w ∧ GoodAt c.E₀ K ψ ∧
        ∃ M : Model T c.E₀ K ψ, M.Aff := by
  have top : IsTopologicalGroup (UnitarySimilitudeGroupType c.B c.C) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.tg
  obtain ⟨-, -, -, d4, d5⟩ := hBD c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base
  have mod : ∀ (w : Pl c.k) (ψ₀ : Spl c.B c.D.N w) (l : Loc c.D w) (i : Lev c.D), c.b.IsLoc l ψ₀ → SplitE c.E₀ w →
      Far c.S w → l.Good i → Nonempty (Model T c.E₀ (c.b.K i) ψ₀) := by
    intro w ψ₀ l i hl hs hf hi
    obtain ⟨S⟩ := (hSh c.k c.D i (LocalizedIntegers w) (sW w) (GenericFibreUniqueness.injective_toLocalRing w) (admissible_of_good c l hi)).1
    obtain ⟨M, -⟩ := hMo c T lk w l ψ₀ i S hl hs hf hi
    exact ⟨M⟩
  refine ⟨fun w ψ K₁ hs hf ho hc hg => ?_, fun K hK => ?_⟩
  · obtain ⟨l, ψ₀, hl⟩ := c.loc w hs ⟨ψ⟩
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := d5 w l ψ₀ hl hs
    obtain ⟨h, hA, hcw⟩ := e7 ψ
    obtain ⟨i, hi, hle⟩ := e6 _ (isOpen_conjSubgroup₂ h⁻¹ ho) (good_conj hA hcw hg)
    obtain ⟨M₀⟩ := mod w ψ₀ l i hl hs hf hi
    obtain ⟨gd, M', -⟩ := hMC c.k c.E₀ c.B c.D.N c.C c.I T (c.b.K i) w ψ₀ ψ h M₀ (sm_level_of_shimuraTowerIdentification c lk i) hcw
    refine ⟨cj h (c.b.K i), fun x hx => ?_, (lk.sm _).2 ⟨i, h, rfl⟩, gd (e5 i hi), ⟨M'⟩⟩
    rw [mem_conjSubgroup₂] at hx
    have := hle hx
    rw [mem_conjSubgroup₂, inv_inv] at this
    simpa [mul_assoc] using this
  · obtain ⟨i, h, rfl⟩ := (lk.sm K).1 hK
    obtain ⟨s, hs⟩ := c.dat.ne
    obtain ⟨dv, hdv⟩ := c.div s hs
    obtain ⟨R₁, hR₁⟩ := d4 i (c.b.eG.symm h)
    have hl0 : ((dv.l : ℕ) : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 dv.prime.ne_zero
    have far : ∀ w : Pl c.k, ((dv.l : ℕ) : 𝓞 c.k) ∉ w.asIdeal → Far c.S w := fun w hw =>
      ⟨s, hs, fun p hp hpw hps => hw (prime_eq hp dv.prime hps hdv ▸ hpw)⟩
    let Fd : Finset (Pl c.k) := (AffineOrdinaryLocusAux.finite_places hl0).toFinset
    have hFd : ∀ w : Pl c.k, w ∉ Fd → ((dv.l : ℕ) : 𝓞 c.k) ∉ w.asIdeal := fun w hw => by simpa [Fd] using hw
    refine ⟨⟨R₁ ∪ Fd, fun w hw ψ hsp hgood => ?_⟩, fun R => ?_⟩
    · simp only [Finset.mem_union, not_or] at hw
      obtain ⟨l, ψ₀, hl⟩ := c.loc w hsp ⟨ψ⟩
      have hi := (hR₁ w hw.1 l ψ₀ hl).1
      obtain ⟨-, -, -, -, e5, -, e7⟩ := d5 w l ψ₀ hl hsp
      obtain ⟨M₀⟩ := mod w ψ₀ l i hl hsp (far w (hFd w hw.2)) hi
      obtain ⟨ψ₁, h₁, gd₁, M₁, -⟩ := model_at c hMC lk M₀ (e5 i hi) h
      obtain ⟨h₂, -, hcw₂⟩ := e7 ψ
      have hg : ∀ δ, cw ψ₁ δ = cw ψ ((h₂ * h⁻¹) * δ * (h₂ * h⁻¹)⁻¹) := fun δ => by
        have e : δ = h * (h⁻¹ * δ * h) * h⁻¹ := by group
        have e' : (h₂ * h⁻¹) * δ * (h₂ * h⁻¹)⁻¹ = h₂ * (h⁻¹ * δ * h) * h₂⁻¹ := by group
        rw [e', hcw₂, ← h₁, ← e]
      have hw' := UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hsp
      obtain ⟨a, inc, -⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.splitW (C := c.C) w ψ hw'
      obtain ⟨e, he, hce⟩ := good_move c.one_lt ψ ψ₁ a inc _ (h₂ * h⁻¹) hg hgood gd₁
      obtain ⟨-, M', -⟩ := hMC c.k c.E₀ c.B c.D.N c.C c.I T _ w ψ₁ ψ e M₁ hK hce
      rw [conjSubgroup_eq_self he] at M'
      exact ⟨M'⟩
    · obtain ⟨Ra, hRa⟩ := hAf c i
      obtain ⟨w, hw, p, hp, hpw, hsp, hq, hv⟩ := hMW c.k c.E₀ c.base (R ∪ R₁ ∪ Fd ∪ c.S ∪ Ra)
      simp only [Finset.mem_union, not_or] at hw
      obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
      obtain ⟨ψ⟩ := c.dat.split w w4
      obtain ⟨l, ψ₀, hl⟩ := c.loc w hsp ⟨ψ⟩
      have hi := (hR₁ w w2 l ψ₀ hl).1
      obtain rfl : p = l.p := prime_eq hp l.prime hpw l.p_mem
      obtain ⟨-, -, -, -, e5, -, -⟩ := d5 w l ψ₀ hl hsp
      obtain ⟨S, hSo⟩ := hRa w w5 l hq hv
      obtain ⟨M₀, hAff⟩ := hMo c T lk w l ψ₀ i S hl hsp (far w (hFd w w3)) hi
      obtain ⟨ψ₁, -, gd₁, M₁, hA⟩ := model_at c hMC lk M₀ (e5 i hi) h
      exact ⟨w, w1, ψ₁, hsp, gd₁, M₁, hA (hAff hSo)⟩
end UnitaryShimuraModels.ModelsAtPlaces
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitaryShimuraModels

theorem shVar_of (hUN : UnitarySimilitudeShimura.AbelianUniformisation) (hBr : DivisionAlgebraDatumExists) (hBD : PELDatumDictionary) (hTw : TowerEx) (hMo : ModelEx)
    (hMC : ModelConj) (hAf : AffEx) (hMW : InfinitelyManySplitPlaces) (hSh : ShEx) : UnitarySimilitudeShimura.ShVar := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S base _ odd one dat
  let φ₀ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨D, b, rfl, hloc, hdiv⟩ := hBr k E₀ B N C S φ₀ base one dat
  obtain ⟨ψ, h1, h2⟩ := dat.definite (φ₀.comp (algebraMap k Qb))
  let I : UnitarySimilitudeShimura.Inf k B D.N := ⟨φ₀, ψ, ⟨h1, h2⟩⟩
  obtain ⟨sg, hsg, u1, u2⟩ := hUN
  let c : UnitaryAlgebraSetting := { k := k, E₀ := E₀, B := B, C := C, S := S, D := D, I := I, b := b, base := base, one_lt := one,
                                     odd := odd, dat := dat, loc := hloc, div := hdiv, sg := sg, hsg := hsg, un1 := u1, un2 := u2 }
  obtain ⟨T, ⟨lk⟩⟩ := hTw c
  exact ⟨I, T, ModelsAtPlaces.core c hBD hMo hMC hAf hMW hSh T lk⟩
end UnitaryShimuraModels
end
end
