import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.SimilitudeGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.LocalQuadraticNorms
theorem sq_case {k : Type} [Field k] [CharZero k] {a b r : k} (h : r ^ 2 = a) (r0 : r ≠ 0) :
    ∃ x y : k, x ^ 2 - a * y ^ 2 = b :=
  ⟨(b + 1) / 2, (b - 1) / (2 * r), by subst h; field_simp; ring⟩
section gal
variable {K E : Type} [Field K] [Field E] [CharZero K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
  {a : K} {ρ : E} (hρ : ρ ^ 2 = algebraMap K E a) (ρ0 : ρ ≠ 0) (h1 : ∀ σ : Gal(E/K), σ ρ = ρ ∨ σ ρ = -ρ)
  (h2 : ∀ σ : Gal(E/K), σ ρ = ρ → σ = 1)
include hρ ρ0 h1 h2
theorem fix {z : E} (h : ∀ σ : Gal(E/K), σ z = z) : ∃ c, z = algebraMap K E c := by
  have := (IsGalois.mem_bot_iff_fixed z).2 h
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 this
  exact ⟨c, hc.symm⟩
theorem triv (h : ∀ σ : Gal(E/K), σ = 1) : IsSquare a := by
  obtain ⟨c, hc⟩ := fix hρ ρ0 h1 h2 (z := ρ) fun σ => by rw [h σ]; rfl
  refine ⟨c, (algebraMap K E).injective ?_⟩
  rw [map_mul, ← hc, ← hρ, sq]
theorem nm (b : K) : (∃ z : E, Algebra.norm K z = b) ↔ ∃ p q : K, p ^ 2 - a * q ^ 2 = b := by
  have inj := (algebraMap K E).injective
  have : CharZero E := charZero_of_injective_algebraMap inj
  by_cases h : ∀ σ : Gal(E/K), σ = 1
  · have e : ∀ z : E, algebraMap K E (Algebra.norm K z) = z := fun z => by
      rw [Algebra.norm_eq_prod_automorphisms]
      rw [Fintype.prod_eq_single 1 fun σ hσ => absurd (h σ) hσ]; rfl
    obtain ⟨c, hc⟩ := triv hρ ρ0 h1 h2 h
    have c0 : c ≠ 0 := by rintro rfl; apply ρ0; simpa [hc] using hρ
    refine ⟨fun _ => sq_case (by rw [hc, sq]) c0, fun _ => ⟨algebraMap K E b, inj (e _)⟩⟩
  push Not at h
  obtain ⟨σ, hσ⟩ := h
  have sρ : σ ρ = -ρ := (h1 σ).resolve_left fun e => hσ (h2 σ e)
  have σσ : σ * σ = 1 := h2 _ (by rw [AlgEquiv.mul_apply, sρ, map_neg, sρ, neg_neg])
  have all : ∀ τ : Gal(E/K), τ = 1 ∨ τ = σ := fun τ => (h1 τ).imp (h2 τ) fun e => by
    have := h2 (σ * τ) (by rw [AlgEquiv.mul_apply, e, map_neg, sρ, neg_neg])
    exact (inv_eq_of_mul_eq_one_right this).symm.trans (inv_eq_of_mul_eq_one_right σσ)
  have N : ∀ z : E, algebraMap K E (Algebra.norm K z) = z * σ z := fun z => by
    rw [Algebra.norm_eq_prod_automorphisms, Fintype.prod_eq_mul 1 σ (Ne.symm hσ) fun τ hτ =>
      ((all τ).elim (fun e => absurd e hτ.1) fun e => absurd e hτ.2)]; rfl
  have fx : ∀ z : E, σ z = z → ∃ c, z = algebraMap K E c := fun z hz => fix hρ ρ0 h1 h2 fun τ =>
    (all τ).elim (fun e => by rw [e]; rfl) fun e => by rw [e, hz]
  have σσz : ∀ z, σ (σ z) = z := fun z => by rw [← AlgEquiv.mul_apply, σσ, AlgEquiv.one_apply]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨p, hp⟩ := fx ((z + σ z) / 2) (by rw [map_div₀, map_add, σσz, map_ofNat, add_comm])
    obtain ⟨q, hq⟩ := fx ((z - σ z) / (2 * ρ)) (by
      rw [map_div₀, map_sub, σσz, map_mul, map_ofNat, sρ]; field_simp; ring)
    refine ⟨p, q, inj ?_⟩
    rw [map_sub, map_mul, map_pow, map_pow, ← hp, ← hq, ← hρ, ← hz, N]
    field_simp; ring
  · rintro ⟨p, q, e⟩
    refine ⟨algebraMap K E p + algebraMap K E q * ρ, inj ?_⟩
    rw [N, map_add, map_mul, sρ, AlgEquiv.commutes, AlgEquiv.commutes, ← e, map_sub, map_mul, map_pow, map_pow,
      ← hρ]; ring
end gal

section pt
variable {x y : Pt}
theorem local_norm_eq_of_isExt (h : x.IsLocalExtension y) {f : x.K →+* y.K} (hf : x.IsExt y f) (z : y.K) :
    x.nm y z = (letI := f.toAlgebra; Algebra.norm x.K z) := by
  have e : (⟨f, hf⟩ : ∃ f, x.IsExt y f).choose = f := (ext x y h).unique (Classical.choose_spec _) hf
  unfold Pt.nm
  rw [dif_pos ⟨f, hf⟩, e]
theorem loc (h : x.IsLocalExtension y) (hn : ∀ g ∈ x.D, ∀ g' ∈ y.D, g * g' * g⁻¹ ∈ y.D) {r : Qb} (hr : r ∈ y.k) (r0 : r ≠ 0)
    (a : x.k) (ha : r ^ 2 = a) (hD : ∀ g ∈ x.D, g ∈ y.D ↔ g r = r) :
    (∀ b : x.Kˣ, b ∈ x.LocalNormGroup y ↔ ∃ p q : x.K, p ^ 2 - algebraMap x.k x.K a * q ^ 2 = b) ∧
    ((∀ g ∈ x.D, g r = r) → IsSquare (algebraMap x.k x.K a)) := by
  obtain ⟨f, hf, -⟩ := ext x y h
  let _ := f.toAlgebra
  have := fin_ext h.1 hf
  have : CharZero x.K := algebraRat.charZero _
  have : CharZero y.K := algebraRat.charZero _
  obtain ⟨gal, R, Rs, Rk, -, Rp⟩ := ClassFieldsTheory.locGal x y h hn f hf
  let ρ := algebraMap y.k y.K ⟨r, hr⟩
  have ρ0 : ρ ≠ 0 := fun e => r0 (congrArg Subtype.val ((map_eq_zero _).1 e))
  have hρ : ρ ^ 2 = algebraMap x.K y.K (algebraMap x.k x.K a) := by
    change _ = f _
    rw [hf.2 a ⟨a, h.1 a.2⟩ rfl, ← map_pow]
    exact congrArg _ (Subtype.ext ha)
  have gr : ∀ g ∈ x.D, g r = r ∨ g r = -r := fun g hg => by
    have : g (r ^ 2) = r ^ 2 := by rw [ha]; exact mem_Gal.1 (loc_le hg) _ a.2
    rw [map_pow] at this
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  have act : ∀ g : x.D, R g ρ = ρ ∧ (g : G) r = r ∨ R g ρ = -ρ ∧ (g : G) r = -r := fun g =>
    (gr g g.2).imp (fun e => ⟨Rp g _ ⟨r, hr⟩ e.symm, e⟩) fun e => ⟨by
      rw [Rp g ⟨r, hr⟩ ⟨-r, neg_mem hr⟩ e.symm]; exact map_neg (algebraMap y.k y.K) (⟨r, hr⟩ : y.k), e⟩
  have h1 : ∀ σ : Gal(y.K/x.K), σ ρ = ρ ∨ σ ρ = -ρ := fun σ => by
    obtain ⟨g, rfl⟩ := Rs σ
    exact (act g).imp And.left And.left
  have h2 : ∀ σ : Gal(y.K/x.K), σ ρ = ρ → σ = 1 := fun σ e => by
    obtain ⟨g, rfl⟩ := Rs σ
    rcases act g with ⟨-, t⟩ | ⟨t, -⟩
    · exact (Rk g).2 ((hD g g.2).2 t)
    · exact absurd (by linear_combination t - e : (2 : y.K) * ρ = 0) (mul_ne_zero two_ne_zero ρ0)
  refine ⟨fun b => ?_, fun H => triv hρ ρ0 h1 h2 fun σ => ?_⟩
  · rw [← nm hρ ρ0 h1 h2]
    constructor
    · rintro ⟨z, e⟩; exact ⟨z, ((local_norm_eq_of_isExt h hf _).symm.trans e.symm)⟩
    · rintro ⟨z, e⟩
      have z0 : z ≠ 0 := by rintro rfl; rw [Algebra.norm_zero] at e; exact b.ne_zero e.symm
      exact ⟨Units.mk0 z z0, e.symm.trans (local_norm_eq_of_isExt h hf _).symm⟩
  · obtain ⟨g, rfl⟩ := Rs σ
    exact (Rk g).2 ((hD g g.2).2 (H g g.2))
end pt
end HilbertGaloisRepresentation.LocalQuadraticNorms
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.S
open ClassFieldsTheory hiding Pl
namespace HilbertGaloisRepresentation.LocalQuadraticNorms
variable {k : Fld} [NumberField k]
def chi (r : Qb) (hr : ∀ g ∈ Gal k, g r = r ∨ g r = -r) (r0 : r ≠ 0) : Gal k →* ℤˣ where
  toFun g := if (g : G) r = r then 1 else -1
  map_one' := by simp
  map_mul' g g' := by
    have ne : -r ≠ r := fun e => r0 (by linear_combination -e / 2)
    have h1 := hr g g.2
    have h2 := hr g' g'.2
    simp only [Subgroup.coe_mul, AlgEquiv.mul_apply]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, map_neg, ne]
theorem chi_one {r : Qb} {hr r0} (g : Gal k) : chi (k := k) r hr r0 g = 1 ↔ (g : G) r = r := by
  simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with e <;> simp [e]
theorem glob (a : k) (v₀ : Pl k) (hv : ¬ IsSquare (algebraMap k (FinitePlaceCompletion v₀) a))
    (ha : ∀ w : {w : InfinitePlace k // w.IsReal}, InfinitePlace.embedding_of_isReal w.2 a < 0)
    (T : Finset {w : InfinitePlace k // w.IsReal}) (hT : Odd T.card) : ∃ t : kˣ,
    (∀ v, v ≠ v₀ → ∃ p q : FinitePlaceCompletion v, p ^ 2 - algebraMap k _ a * q ^ 2 = algebraMap k _ (t : k)) ∧
    (¬ ∃ p q : FinitePlaceCompletion v₀, p ^ 2 - algebraMap k _ a * q ^ 2 = algebraMap k _ (t : k)) ∧
    ∀ w, 0 < InfinitePlace.embedding_of_isReal w.2 (t : k) * if w ∈ T then -1 else 1 := by
  have a0 : a ≠ 0 := by rintro rfl; exact hv ⟨0, by simp⟩
  obtain ⟨r, hr2⟩ := IsAlgClosed.exists_pow_nat_eq ((a : Qb)) two_pos
  have r0 : r ≠ 0 := by rintro rfl; exact a0 (Subtype.ext (by simpa using hr2.symm))
  have pm : ∀ g ∈ Gal k, (g : G) r = r ∨ g r = -r := fun g hg => by
    have : g (r ^ 2) = r ^ 2 := by rw [hr2]; exact mem_Gal.1 hg _ a.2
    rw [map_pow] at this
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  let L : Fld := k ⊔ IntermediateField.adjoin ℚ {r}
  have hL : ∀ g : G, g ∈ Gal L ↔ g ∈ Gal k ∧ g r = r := fun g => by
    rw [Gal_sup, Subgroup.mem_inf, mem_Gal_adjoin]
  have rL : r ∈ L := le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ r)
  have fd : FiniteDimensional ℚ L := by
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {r}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)
    infer_instance
  let χ := chi (k := k) r pm r0
  have hχ : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal L := fun g => (chi_one g).trans (by rw [hL]; exact ⟨fun e => ⟨g.2, e⟩, And.right⟩)
  have hab : AbG k L := ⟨le_sup_left, fd, fun a ha b hb => by
    have := (hχ (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal k)⁻¹ * (⟨b, hb⟩ : Gal k)⁻¹)).1 (by
      simp only [map_mul, map_inv]; rw [mul_comm (χ ⟨a, ha⟩)]; group)
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv] at this⟩
  obtain ⟨ω, h1, h2, -⟩ := recip' k L hab _ χ hχ
  have Y := hy firstInequality_holds heckeFunctionalEquation_holds₃
  have lg := fun v => Y.lg (ptV k v) (up (ptV k v) hab) (up_le hab) hab _ χ ω hχ h1
  have hUD : ∀ v g, g ∈ (up (ptV k v) hab).D ↔ g ∈ (ptV k v).D ⊓ Gal L := fun v g =>
    SetLike.ext_iff.1 (up_D (x := ptV k v) hab) g
  have lc := fun v => loc (x := ptV k v) (y := up (ptV k v) hab) (up_le hab) (fun g hg g' hg' => by
      rw [hUD, Subgroup.mem_inf] at hg' ⊢
      refine ⟨mul_mem (mul_mem hg hg'.1) (inv_mem hg), (hχ ⟨_, loc_le (mul_mem (mul_mem hg hg'.1) (inv_mem hg))⟩).1 ?_⟩
      have e : χ ⟨g * g' * g⁻¹, loc_le (mul_mem (mul_mem hg hg'.1) (inv_mem hg))⟩ =
        χ ⟨g, loc_le hg⟩ * χ ⟨g', loc_le hg'.1⟩ * χ ⟨g, loc_le hg⟩⁻¹ := by
        rw [← map_mul, ← map_mul]; rfl
      rw [e, (hχ ⟨g', loc_le hg'.1⟩).2 hg'.2, mul_one]; exact (map_mul χ _ _).symm.trans ((congrArg χ (mul_inv_cancel _)).trans (map_one χ))) rL r0 a hr2 fun g hg => by
    rw [hUD, Subgroup.mem_inf, hL]; exact ⟨fun h => h.2.2, fun h => ⟨hg, loc_le hg, h⟩⟩
  have cj : ∀ w : {w : InfinitePlace k // w.IsReal}, ∀ c, IsConjAt k w.1 c → c r ≠ r := fun w c ⟨φ, hφ, hc⟩ e => by
    have h3 := hc r
    rw [e] at h3
    have hre : ComplexEmbedding.IsReal (φ.comp (algebraMap k Qb)) := InfinitePlace.isReal_mk_iff.1 (hφ ▸ w.2)
    have h4 : φ (a : Qb) = (InfinitePlace.embedding_of_isReal w.2 a : ℂ) := by
      rw [InfinitePlace.embedding_of_isReal_apply, ← hφ, InfinitePlace.embedding_mk_eq_of_isReal hre]; rfl
    have h5 : (φ r) ^ 2 = φ a := by rw [← map_pow, hr2]
    have im0 : (φ r).im = 0 := by
      have := congrArg Complex.im h3; rw [Complex.conj_im] at this; linarith
    have := congrArg Complex.re h5
    rw [h4, sq, Complex.mul_re, im0, Complex.ofReal_re] at this
    nlinarith [ha w, sq_nonneg (φ r).re]
  have hrr : ∀ w, ω (atR w (-1)) = -1 := fun w => by
    obtain ⟨c, hc⟩ := UnitaryTraceComparison.CMClassFieldTheory.ex_conjAt w.1
    rw [Y.rg k L hab _ χ ω hχ h1 w ⟨c, WeilDeligneTheory.B.conj_mem w.2 hc⟩ hc]
    exact (Int.units_eq_one_or _).resolve_left ((chi_one _).not.2 (cj w c hc))
  obtain ⟨g, hg, hgr⟩ : ∃ g ∈ (ptV k v₀).D, g r ≠ r := by
    by_contra! H; exact hv ((lc v₀).2 H)
  obtain ⟨b₀, hb₀⟩ : ∃ b : (FinitePlaceCompletion v₀)ˣ, ω (atI v₀ b) = -1 := ((lg v₀).2 (-1)).2 ⟨⟨g, loc_le hg⟩, hg,
    (Int.units_eq_one_or _).resolve_left ((chi_one _).not.2 hgr)⟩
  let F : IdeleGroup₄ k := ((fun w => if w ∈ T then -1 else 1, 1), 1)
  have hF : ω F = -1 := by
    rw [UnitaryTraceComparison.CMClassFieldTheory.omega_eq_neg_one_pow_card_mul_finite_part h1.1 hrr F T (fun w => by by_cases h : w ∈ T <;> simp [F, h]),
      show ((1, F.2) : IdeleGroup₄ k) = 1 from rfl, map_one, mul_one, hT.neg_one_pow]
  have hX : atI v₀ b₀ * F ∈ IdeleNormGroup k L := h2 ▸ (by rw [MonoidHom.mem_ker, map_mul, hb₀, hF]; rfl)
  obtain ⟨t, n, hn, e⟩ := ((Y.ng k L fd ⟨hab.1, fun g hg h hh => by
    have := mul_mem (hab.2.2 g hg h (Gal_anti hab.1 hh)) hh
    rwa [inv_mul_cancel_right] at this⟩).2 _).1 hX
  have hn1 : ∀ v, ω (atI v (evI v n)) = 1 := fun v => ((lg v).1 _).2 (hn.1 v _ _ _ _ (up_le hab) rfl)
  have ev : ∀ v, evI v (atI v₀ b₀ * F) = evI v (principalIdele₄ k t) * evI v n := fun v => by rw [e, map_mul]
  have eF : ∀ v, evI v F = 1 := fun v => Units.ext rfl
  have nm0 : ∀ v (b : (FinitePlaceCompletion v)ˣ), (∃ p q : FinitePlaceCompletion v, p ^ 2 - algebraMap k _ a * q ^ 2 = (b : FinitePlaceCompletion v)) ↔ ω (atI v b) = 1 :=
    fun v b => ((lc v).1 b).symm.trans ((lg v).1 b).symm
  have nm : ∀ v, (∃ p q : FinitePlaceCompletion v, p ^ 2 - algebraMap k _ a * q ^ 2 = algebraMap k _ (t : k)) ↔
      ω (atI v (evI v (principalIdele₄ k t))) = 1 := fun v => nm0 v (evI v (principalIdele₄ k t))
  refine ⟨t, fun v hv => (nm v).2 ?_, fun h => ?_, fun w => ?_⟩
  · have := ev v
    rw [map_mul, (isLocalIdeleAtFinitePlace_localIdele v₀ b₀).ne hv, eF, one_mul] at this
    rw [eq_inv_of_mul_eq_one_left this.symm, map_inv (atI v), map_inv ω, hn1, inv_one]
  · have := ev v₀
    rw [map_mul, (isLocalIdeleAtFinitePlace_localIdele v₀ b₀).self, eF] at this
    replace this : b₀ = _ := (mul_one b₀).symm.trans this
    have h' := (nm v₀).1 h
    rw [eq_mul_inv_of_mul_eq this.symm, map_mul, map_inv (atI v₀), map_mul ω, map_inv ω, hn1, hb₀] at h'
    exact absurd h' (by decide)
  · have := congrArg (fun z : IdeleGroup₄ k => (z.1.1 w : ℝ)) e
    have n0 : 0 < (n.1.1 w : ℝ) := hn.2 w _ (UnitaryTraceComparison.CMClassFieldTheory.ex_conjAt w.1).choose_spec fun m =>
      cj w _ (UnitaryTraceComparison.CMClassFieldTheory.ex_conjAt w.1).choose_spec ((hL _).1 m).2
    simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, (isLocalIdeleAtFinitePlace_localIdele v₀ b₀).1] at this
    change (1 : ℝ) * (if w ∈ T then (-1 : ℝˣ) else 1 : ℝˣ) = InfinitePlace.embedding_of_isReal w.2 (t : k) * _ at this
    by_cases hw : w ∈ T <;> simp [hw] at this ⊢ <;> nlinarith
end HilbertGaloisRepresentation.LocalQuadraticNorms
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.LocalQuadraticNorms
section ani
variable {K : Type} [Field K] [CharZero K] {a b : K} (ha : ¬ IsSquare a) (hb : ¬ ∃ p q : K, p ^ 2 - a * q ^ 2 = b)
include ha
theorem n0 {p q : K} (h : p ^ 2 - a * q ^ 2 = 0) : p = 0 ∧ q = 0 := by
  by_cases q0 : q = 0
  · subst q0; exact ⟨by simpa using h, rfl⟩
  · exact absurd ⟨p / q, by field_simp; linear_combination -h⟩ ha
include hb
theorem quaternion_norm_form_anisotropic (x : Fin 4 → K) (h : x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 = 0) : x = 0 := by
  by_cases N : x 2 ^ 2 - a * x 3 ^ 2 = 0
  · obtain ⟨h2, h3⟩ := n0 ha N
    obtain ⟨h0, h1⟩ := n0 ha (a := a) (p := x 0) (q := x 1) (by rw [h2, h3] at h; linear_combination h)
    ext i; fin_cases i <;> assumption
  · refine absurd ⟨(x 0 * x 2 - a * x 1 * x 3) / (x 2 ^ 2 - a * x 3 ^ 2),
      (x 0 * x 3 - x 1 * x 2) / (x 2 ^ 2 - a * x 3 ^ 2), ?_⟩ hb
    field_simp
    linear_combination (x 2 ^ 2 - a * x 3 ^ 2) * h
end ani
variable {k : Type} [Field k] [NumberField k] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)}
theorem integ {a b p q : FinitePlaceCompletion v} (h : p ^ 2 - a * q ^ 2 = b) (ha : Valued.v a = 1) (hb : Valued.v b = 1)
    (h2 : Valued.v (2 : FinitePlaceCompletion v) = 1) : ∃ p' q' : FinitePlaceCompletion v, p' ^ 2 - a * q' ^ 2 = b ∧ Valued.v p' ≤ 1 ∧ Valued.v q' ≤ 1 := by
  have hq : ∀ p' q' : FinitePlaceCompletion v, p' ^ 2 - a * q' ^ 2 = b → Valued.v p' ≤ 1 → Valued.v q' ≤ 1 := fun p' q' e hp => by
    have : Valued.v (a * q' ^ 2) ≤ 1 := by
      rw [show a * q' ^ 2 = p' ^ 2 - b by linear_combination -e]
      exact (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hp _) hb.le)
    rw [map_mul, ha, one_mul, map_pow] at this
    exact (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 this
  by_cases hp : Valued.v p ≤ 1
  · exact ⟨p, q, h, hp, hq p q h hp⟩
  push Not at hp
  have v1 : Valued.v (b + 1) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hb.le (map_one _).le)
  have vD : Valued.v (b + 1 + 2 * p) = Valued.v p := by
    rw [Valuation.map_add_eq_of_lt_right, map_mul, h2, one_mul]
    rw [map_mul, h2, one_mul]; exact v1.trans_lt hp
  have D0 : b + 1 + 2 * p ≠ 0 := fun e => by rw [e, map_zero] at vD; exact (zero_le.trans_lt hp).ne vD
  have e : (-(p * (b + 1) + 2 * b) / (b + 1 + 2 * p)) ^ 2 - a * (q * (1 - b) / (b + 1 + 2 * p)) ^ 2 = b := by
    rw [div_pow, div_pow, mul_div_assoc', div_sub_div_same, div_eq_iff (pow_ne_zero 2 D0)]
    linear_combination (1 - b) ^ 2 * h
  have hp' : Valued.v (-(p * (b + 1) + 2 * b) / (b + 1 + 2 * p)) ≤ 1 := by
    rw [map_div₀, vD, Valuation.map_neg, div_le_one₀ (zero_le.trans_lt hp)]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' v1
    · rw [map_mul, h2, one_mul, hb]; exact hp.le
  exact ⟨_, _, e, hp', hq _ _ e hp'⟩
theorem nsq {a : FinitePlaceCompletion v} (h : Valued.v a = exp (-1)) : ¬ IsSquare a := fun ⟨c, hc⟩ => by
  have c0 : c ≠ 0 := by rintro rfl; simp at hc; rw [hc, map_zero] at h; exact exp_ne_zero h.symm
  obtain ⟨n, hn⟩ : ∃ n, Valued.v c = exp n := ⟨_, (exp_log ((map_ne_zero _).2 c0)).symm⟩
  rw [hc, map_mul, hn, ← exp_add] at h
  have e := congrArg log h
  rw [log_exp, log_exp] at e
  omega
theorem three {ι : Type} [Fintype ι] (f : ι → ℕ) (h : ∀ i, 1 ≤ f i) {s c : ι} (hsc : s ≠ c)
    (hs : ∑ i, f i = 2) : f s = 1 ∧ f c = 1 ∧ ∀ w, w = s ∨ w = c := by
  have l := Finset.add_le_sum (s := Finset.univ) (f := f) (fun i _ => Nat.zero_le _) (Finset.mem_univ s)
    (Finset.mem_univ c) hsc
  refine ⟨by linarith [h s, h c], by linarith [h s, h c], fun w => ?_⟩
  by_contra! hw
  have := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ {s, c, w})
  rw [Finset.sum_insert (by simp [hsc, hw.1.symm]), Finset.sum_pair (Ne.symm hw.2)] at this
  linarith [h w, h s, h c]
end HilbertGaloisRepresentation.LocalQuadraticNorms
open scoped NumberField Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WithZero Filter
open HilbertGaloisRepresentation.A (CMQuaternionData)
open UnitarySimilitudeShimura (SplitE)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
namespace HilbertGaloisRepresentation.LocalQuadraticNorms
variable (d : CMQuaternionData)
theorem star_F (a : d.F) : star (algebraMap d.F d.K a) = algebraMap d.F d.K a :=
  (IsCMField.complexConj_eq_self_iff d.K _).2 ((mem_maximalRealSubfield_iff _).2 fun φ =>
    RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap d.F d.K))) a)
theorem hi (x : d.K) : star x = x ↔ ∃ a : d.F, algebraMap d.F d.K a = x := by
  have : Algebra.IsQuadraticExtension d.F d.K := ⟨d.two⟩
  refine ⟨fun h => ?_, fun ⟨a, e⟩ => e ▸ star_F d a⟩
  have m : x ∈ maximalRealSubfield d.K := (IsCMField.complexConj_eq_self_iff d.K x).1 h
  exact ⟨(NumberField.CMExtension.equivMaximalRealSubfield d.F d.K).symm ⟨x, m⟩,
    NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply d.F d.K ⟨x, m⟩⟩
theorem st : UnitaryTraceComparison.CMClassFieldTheory.IsCMFieldIdentification d.K (algebraMap d.F d.K) (algebraMap d.K Qb) :=
  ⟨fun _ => rfl, fun z => ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ x.2⟩, hi d⟩
theorem surj {A B : Type} [Field A] [Field B] [Algebra A B] (h : Module.finrank A B = 1) :
    Function.Surjective (algebraMap A B) := fun y => by
  have : y ∈ (⊥ : Subalgebra A B) := by rw [Subalgebra.bot_eq_top_of_finrank_eq_one h]; trivial
  exact Algebra.mem_bot.1 this
variable {d}
theorem lies_over_conj_place {v : Pl d.F} {u : Pl d.K} (h : PlaceLiesOverAlong₂ (algebraMap d.F d.K) v u) : PlaceLiesOverAlong₂ (algebraMap d.F d.K) v (conjPlace d.K u) := by
  ext a
  change IsCMField.ringOfIntegersComplexConj d.K (RingOfIntegers.mapRingHom _ a) ∈ u.asIdeal ↔ a ∈ v.asIdeal
  rw [← h, Ideal.mem_comap]
  exact iff_of_eq (congrArg _ (RingOfIntegers.ext (star_F d (a : d.F))))
theorem places_over_split_place {v : Pl d.F} {s : Pl d.K} (ho : PlaceLiesOverAlong₂ (algebraMap d.F d.K) v s) (hs : s ≠ conjPlace d.K s) :
    (∀ u, PlaceLiesOverAlong₂ (algebraMap d.F d.K) v u → (u = s ∨ u = conjPlace d.K s) ∧
      ∃ f : FinitePlaceCompletion v →+* FinitePlaceCompletion u, Ex (algebraMap d.F d.K) f ∧ Function.Surjective f) := by
  let c := algebraMap d.F d.K
  let _ := fun w : PlacesOverHom c v => (exT w).toAlgebra
  have := fun w : PlacesOverHom c v => (isContinuousExtension_placesOverHom w).fin
  let s' : PlacesOverHom c v := ⟨s, mem_placesOverHom.2 ho⟩
  let c' : PlacesOverHom c v := ⟨conjPlace d.K s, mem_placesOverHom.2 (lies_over_conj_place ho)⟩
  obtain ⟨t1, t2, t3⟩ := three (fun w : PlacesOverHom c v => Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w.1))
    (fun w => Module.finrank_pos) (s := s') (c := c') (fun e => hs (congrArg Subtype.val e))
    ((finrank_sum (c := c) v).trans d.two)
  intro u hu
  let w : PlacesOverHom c v := ⟨u, mem_placesOverHom.2 hu⟩
  have f1 : Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w.1) = 1 := (t3 w).elim (fun e => e ▸ t1) fun e => e ▸ t2
  exact ⟨(t3 w).imp (congrArg Subtype.val) (congrArg Subtype.val), exT w, isContinuousExtension_placesOverHom w, surj f1⟩
end HilbertGaloisRepresentation.LocalQuadraticNorms
open scoped NumberField Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WithZero Filter
open HilbertGaloisRepresentation.A (CMQuaternionData)
open UnitarySimilitudeShimura (SplitE)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
namespace HilbertGaloisRepresentation.LocalQuadraticNorms
variable {d : CMQuaternionData}
theorem even_K : Even (Fintype.card (InfinitePlace d.K)) := by
  by_contra h
  refine UnitaryTraceComparison.CMClassFieldTheory.par_a d.unr (-1 : d.K) (by simp) (by simp) (fun u _ => ?_) Finset.univ
    (by simpa using Nat.not_even_iff_odd.1 h) fun φ => by simp
  rw [Valuation.map_neg, map_one]
  simp
theorem ex_a {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ a : k,
    (∀ w : {w : InfinitePlace k // w.IsReal}, InfinitePlace.embedding_of_isReal w.2 a < 0) ∧
    v.valuation k a = exp (-1) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have π0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact exp_ne_zero hπ.symm
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ w : {w : InfinitePlace k // w.IsReal}, |InfinitePlace.embedding_of_isReal w.2 π|⁻¹)
  refine ⟨π - N * π ^ 2, fun w => ?_, ?_⟩
  · set p := InfinitePlace.embedding_of_isReal w.2 π with hp
    have p0 : p ≠ 0 := (map_ne_zero _).2 π0
    have l : |p|⁻¹ < N := (Finset.single_le_sum (f := fun w : {w : InfinitePlace k // w.IsReal} =>
      |InfinitePlace.embedding_of_isReal w.2 π|⁻¹) (fun _ _ => by positivity) (Finset.mem_univ w)).trans_lt hN
    have a0 : 0 < |p| := abs_pos.2 p0
    have l' : 1 < N * |p| := (inv_lt_iff_one_lt_mul₀ a0).1 l
    rw [map_sub, map_mul, map_pow, map_natCast, ← hp, ← sq_abs p]
    nlinarith [le_abs_self p]
  · rw [Valuation.map_sub_eq_of_lt_left, hπ]
    rw [hπ, map_mul, map_pow, hπ]
    have n1 : v.valuation k (N : k) ≤ 1 := by
      simpa using v.valuation_le_one (N : 𝓞 k)
    refine (mul_le_of_le_one_left' n1).trans_lt ?_
    rw [← WithZero.exp_nsmul]
    exact exp_lt_exp.2 (by simp)
theorem quaternionParametersExist_holds : QuaternionParametersExist := fun d s φ₀ hs => by
  let c := algebraMap d.F d.K
  have sc : s ≠ conjPlace d.K s := fun e => by
    obtain ⟨x, h1, -, h2⟩ := hs
    exact h2 (e ▸ h1)
  let v₀ := und c s
  have ho : PlaceLiesOverAlong₂ c v₀ s := liesOver_placeBelow₂ c s
  have P := places_over_split_place ho sc
  obtain ⟨a, an, av⟩ := ex_a v₀
  have sa : ¬ IsSquare (algebraMap d.F (FinitePlaceCompletion v₀) a) := nsq ((val_alg _ _).trans av)
  obtain ⟨ρ, hρ⟩ := (st d).rho
  have nz : Nonempty {w : InfinitePlace d.F // w.IsReal} := ⟨ρ (.mk φ₀)⟩
  let T : Finset {w : InfinitePlace d.F // w.IsReal} := Finset.univ.erase (ρ (.mk φ₀))
  have hT : Odd T.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Fintype.card_congr ρ]
    exact Nat.Even.sub_odd Fintype.card_pos even_K odd_one
  obtain ⟨t, h1, h2, h3⟩ := glob a v₀ sa an T hT
  have : CharZero (FinitePlaceCompletion v₀) := algebraRat.charZero _
  have re : ∀ (φ : d.K →+* ℂ) (x : d.F), reF d φ x = InfinitePlace.embedding_of_isReal (ρ (.mk φ)).2 x := hρ
  have a0 : a ≠ 0 := by rintro rfl; exact sa ⟨0, by simp⟩
  refine ⟨a, t, fun φ => by rw [re]; exact an _, ?_, fun φ hφ => ?_, fun u hu x hx => ?_, ?_⟩
  · rw [re]
    have := h3 (ρ (.mk φ₀))
    rwa [if_neg (Finset.notMem_erase _ _), mul_one] at this
  · rw [re]
    have := h3 (ρ (.mk φ))
    rw [if_pos (Finset.mem_erase.2 ⟨fun e => hφ (ρ.injective e), Finset.mem_univ _⟩)] at this
    linarith
  · have ou : PlaceLiesOverAlong₂ c v₀ u := hu.elim (fun e => e ▸ ho) fun e => e ▸ lies_over_conj_place ho
    obtain ⟨-, f, hf, fs⟩ := P u ou
    choose y hy using fun i => fs (x i)
    have fe : ∀ z : d.F, fu d u z = f (algebraMap d.F (FinitePlaceCompletion v₀) z) := fun z => (hf.2 z).symm
    have y0 : y = 0 := by
      refine LocalQuadraticNorms.quaternion_norm_form_anisotropic sa h2 y ((map_eq_zero f).1 ?_)
      rw [fe, fe, fe, map_mul (algebraMap d.F (FinitePlaceCompletion v₀)), map_mul f] at hx
      simpa only [map_add, map_sub, map_mul, map_pow, hy] using hx
    funext i
    rw [← hy i, y0]; exact map_zero f
  · have sol : ∀ v : Pl d.F, ∃ p q : FinitePlaceCompletion v, v ≠ v₀ → p ^ 2 - algebraMap d.F _ a * q ^ 2 = algebraMap d.F _ (t : d.F) ∧
        (Valued.v (algebraMap d.F (FinitePlaceCompletion v) a) = 1 → Valued.v (algebraMap d.F (FinitePlaceCompletion v) (t : d.F)) = 1 →
          Valued.v (2 : FinitePlaceCompletion v) = 1 → Valued.v p ≤ 1 ∧ Valued.v q ≤ 1) := fun v => by
      by_cases hv : v = v₀
      · exact ⟨0, 0, fun e => absurd hv e⟩
      obtain ⟨p, q, e⟩ := h1 v hv
      by_cases g : Valued.v (algebraMap d.F (FinitePlaceCompletion v) a) = 1 ∧ Valued.v (algebraMap d.F (FinitePlaceCompletion v) (t : d.F)) = 1 ∧
          Valued.v (2 : FinitePlaceCompletion v) = 1
      · obtain ⟨p', q', e', i1, i2⟩ := integ e g.1 g.2.1 g.2.2
        exact ⟨p', q', fun _ => ⟨e', fun _ _ _ => ⟨i1, i2⟩⟩⟩
      · exact ⟨p, q, fun _ => ⟨e, fun x y z => absurd ⟨x, y, z⟩ g⟩⟩
    choose p q hpq using sol
    have ev : ∀ᶠ v : Pl d.F in cofinite, v ≠ v₀ ∧ Valued.v (algebraMap d.F (FinitePlaceCompletion v) a) = 1 ∧
        Valued.v (algebraMap d.F (FinitePlaceCompletion v) (t : d.F)) = 1 ∧ Valued.v (2 : FinitePlaceCompletion v) = 1 :=
      ((eventually_cofinite_ne v₀).and ((val_one_ae a0).and ((val_one_ae t.ne_zero).and
        (val_one_ae (two_ne_zero (α := d.F)))))).mono fun v h => ⟨h.1, (val_alg _ _).trans h.2.1,
          (val_alg _ _).trans h.2.2.1, by
            rw [← map_ofNat (algebraMap d.F (FinitePlaceCompletion v)) 2]; exact (val_alg _ _).trans h.2.2.2⟩
    refine ⟨mkAd p (eventually_cofinite.1 (ev.mono fun v h => ((hpq v h.1).2 h.2.1 h.2.2.1 h.2.2.2).1)),
      mkAd q (eventually_cofinite.1 (ev.mono fun v h => ((hpq v h.1).2 h.2.1 h.2.2.1 h.2.2.2).2)), fun u g1 g2 => ?_⟩
    have hne : und c u ≠ v₀ := fun e => by
      rcases (P u (e ▸ liesOver_placeBelow₂ c u)).1 with h | h
      exacts [g1 h, g2 h]
    have e' := congrArg (UnitaryTraceComparison.CMClassFieldTheory.fu (E := d.F) u) (hpq _ hne).1
    simp only [map_sub, map_mul, map_pow] at e'
    rw [(UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u).2, (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u).2] at e'
    exact e'
end HilbertGaloisRepresentation.LocalQuadraticNorms
theorem HilbertGaloisRepresentation.exists_quaternion_parameters : HilbertGaloisRepresentation.QuaternionParametersExist := HilbertGaloisRepresentation.LocalQuadraticNorms.quaternionParametersExist_holds

end
end
