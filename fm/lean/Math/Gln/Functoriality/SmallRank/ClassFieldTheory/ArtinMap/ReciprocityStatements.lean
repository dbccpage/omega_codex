import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TameCharacter
section
open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace WeilDeligneTheory

def LocRec : Prop := ∀ x : Pt, ∃! φ, IsPhiL x φ
def LocEx : Prop := ∀ (x : Pt) (U : Subgroup x.Kˣ),
  (∃ y, x.Ab y ∧ (U : Set x.Kˣ) = x.LocalNormGroup y) ↔ IsOpen (U : Set x.Kˣ) ∧ U.FiniteIndex
def LocNorm : Prop := ∀ x y : Pt, x.IsLocalExtension y → ∀ (b : y.Kˣ) (a : x.Kˣ) (g : y.D) (g' : x.D),
  (g' : G) = g → (a : x.K) = x.nm y b → localArtinMap₂ y b = toAb g → localArtinMap₂ x a = toAb g'
def GlobRec : Prop := ∀ (k : Fld) [NumberField k], (∃! φ, IsPhiG k φ) ∧ (∀ u, globalArtinMap₂ k (principalIdele₄ k u) = 1) ∧
  ∀ L, AbG k L → (∀ a (g : Gal k), globalArtinMap₂ k a = toAb g →
      ((g : G) ∈ Gal L ↔ ∃ u, ∃ b ∈ NmI k L, a = principalIdele₄ k u * b)) ∧
    ∀ g : Gal k, ∃ a, ∃ g' : Gal k, globalArtinMap₂ k a = toAb g' ∧ (g' : G)⁻¹ * g ∈ Gal L
def GlobEx : Prop := ∀ (k : Fld) [NumberField k] (U : Subgroup (IdeleGroup₄ k)), IsOpen (U : Set (IdeleGroup₄ k)) →
  U.FiniteIndex → (principalIdele₄ k).range ≤ U →
  ∃ L, AbG k L ∧ ∀ a, a ∈ U ↔ ∃ u, ∃ b ∈ NmI k L, a = principalIdele₄ k u * b
def Cheb : Prop := ∀ (k L : Fld) [NumberField k], FiniteDimensional ℚ L → GalOver k L →
  ∀ C : Set (Gal k ⧸ (Gal L).subgroupOf (Gal k)),
    (∀ g h : Gal k, (g : Gal k ⧸ _) ∈ C → ((h * g * h⁻¹ : Gal k) : Gal k ⧸ _) ∈ C) →
    NumberField.Set.HasDirichletDensity {v : HeightOneSpectrum (𝓞 k) |
      ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → LocalInertiaGroup k P ≤ Gal L ∧
        ∀ φ : Gal k, IsFrob k P φ → (φ : Gal k ⧸ _) ∈ C}
      ((C.ncard : ℝ) / Nat.card (Gal k ⧸ (Gal L).subgroupOf (Gal k)))
def DeligneEpsilonExistsUnique₂ : Prop := (∃ e, IsEps e) ∧ ∀ e e', IsEps e → IsEps e' → ∀ x ψ dx n θ, GoodPsi x ψ →
  dx.IsAddHaarMeasure → IsCh x.k x.P n θ → e x ψ dx θ = e' x ψ dx θ
def Del511 : Prop := ∀ (R : Rest) (K : SymmetricPowerDeduction.TotallyRealSubfield) (n : ℕ) (ρ : Gal K.K →* Mat n ℂ) (N : Fld),
  FiniteDimensional ℚ N → (∀ g : Gal K.K, (g : G) ∈ Gal N → ρ g = 1) →
  SymmetricPowerDeduction.AutomorphicData.HasMeromorphicFunctionalEq (W := world R) (artinLocalParameters K (ch ρ))
def SolvableExtPrescribedCompletions : Prop := ∀ (F A : Fld) [NumberField F], FiniteDimensional ℚ A → GalOver F A →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (S' : Finset (InfinitePlace F))
    (P : HeightOneSpectrum (𝓞 F) → Ideal Zb) (M : HeightOneSpectrum (𝓞 F) → Fld)
    (b : InfinitePlace F → Prop),
    (∀ v ∈ S, (P v).IsMaximal ∧ (P v).under (𝓞 F) = v.asIdeal ∧ F ≤ M v ∧ FiniteDimensional ℚ (M v) ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc F (P v), ∀ h ∈ AutomorphyLiftingStatement.loc (M v) (P v), g * h * g⁻¹ ∈ AutomorphyLiftingStatement.loc (M v) (P v)) →
    ∃ E : Fld, SolStep F E ∧ LinearlyDisjointFromGalois F E A ∧ (∀ v ∈ S, AutomorphyLiftingStatement.loc E (P v) = AutomorphyLiftingStatement.loc (M v) (P v)) ∧
      ∀ v ∈ S', v.IsReal → ∀ c, IsConjAt F v c → (c ∈ Gal E ↔ b v)

structure CFT : Prop where
  lr : LocRec
  le : LocEx
  ln : LocNorm
  gr : GlobRec
  ge : GlobEx
end WeilDeligneTheory
end
end
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison
namespace WeilDeligneTheory
variable {k k' : Fld} {P : Ideal Zb} {φ g : G} {n : ℤ}

lemma localInertiaGroup_le_loc : LocalInertiaGroup k P ≤ AutomorphyLiftingStatement.loc k P := inf_le_inf_right _ (Ine_le_Dec P)
lemma mem_inertia_of_mem_localInertiaGroup (h : g ∈ LocalInertiaGroup k P) : g ∈ Ine P := h.1
lemma mem_gal_of_mem_localInertiaGroup (h : g ∈ LocalInertiaGroup k P) : g ∈ Gal k := h.2
lemma loc_Dec (h : g ∈ AutomorphyLiftingStatement.loc k P) : g ∈ Dec P := h.1
lemma loc_Gal (h : g ∈ AutomorphyLiftingStatement.loc k P) : g ∈ Gal k := h.2
lemma conj_Ine (hg : g ∈ Dec P) {s : G} (hs : s ∈ Ine P) : g⁻¹ * s * g ∈ Ine P :=
  mem_Ine_smul.1 (by rw [mem_Dec.1 hg]; exact hs)
lemma conj_mem_localInertiaGroup (hg : g ∈ AutomorphyLiftingStatement.loc k P) {s : G} (hs : s ∈ LocalInertiaGroup k P) : g⁻¹ * s * g ∈ LocalInertiaGroup k P :=
  ⟨conj_Ine hg.1 hs.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hg.2) hs.2) hg.2⟩
lemma conj_II' (hg : g ∈ AutomorphyLiftingStatement.loc k P) {s : G} (hs : s ∈ LocalInertiaGroup k P) : g * s * g⁻¹ ∈ LocalInertiaGroup k P := by
  simpa using conj_mem_localInertiaGroup (inv_mem hg) hs

lemma exists_pow_sub_self_eq_one {m : ℕ} (hm : 1 < m) : ∃ z : Zb, z ^ m - z = 1 := by
  have hd : (Polynomial.X ^ m - (Polynomial.X + 1) : Polynomial ℤ).Monic :=
    Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow m) (by
      rw [Polynomial.degree_X_pow, ← Polynomial.C_1, Polynomial.degree_X_add_C]; exact_mod_cast hm)
  have hd' : (Polynomial.X ^ m - (Polynomial.X + 1) : Polynomial Qb).degree ≠ 0 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by
      rw [Polynomial.degree_X_pow, ← Polynomial.C_1, Polynomial.degree_X_add_C]; exact_mod_cast hm),
      Polynomial.degree_X_pow]
    exact_mod_cast (by omega : m ≠ 0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd'
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_one] at hz
  refine ⟨⟨z, _, hd, by simpa using hz⟩, NumberField.RingOfIntegers.ext ?_⟩
  change z ^ m - z = 1
  linear_combination hz

variable [FiniteDimensional ℚ k] [hP : P.IsMaximal]

lemma fin_res (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) [P.IsMaximal] :
    Finite (𝓞 k ⧸ P.under (𝓞 k)) :=
  haveI := nf k
  Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
lemma one_lt_residueCard₁₃ (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) [P.IsMaximal] : 1 < qq k P := by
  have := fin_res k P
  have : Nontrivial (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.Quotient.nontrivial_iff.2 (under_max k P).ne_top
  exact Finite.one_lt_card
lemma frob_loc (h : IsFrob k P φ) : φ ∈ AutomorphyLiftingStatement.loc k P := haveI := nf k; ⟨frob_Dec h, h.1⟩
lemma ex_frob (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) [P.IsMaximal] : ∃ φ, IsFrob k P φ :=
  haveI := nf k; exists_frob k P

lemma isDeg_iff (h : IsFrob k P φ) : IsDeg k P g n ↔ (φ ^ n)⁻¹ * g ∈ LocalInertiaGroup k P := by
  have hl := frob_loc h
  have key : ∀ a b : ℕ, (∀ x : Zb, (g • x) ^ qq k P ^ b - x ^ qq k P ^ a ∈ P) ↔
      (φ ^ ((a : ℤ) - b))⁻¹ * g ∈ Ine P := fun a b => by
    have e : (φ ^ ((a : ℤ) - b))⁻¹ * g = (φ ^ a)⁻¹ * (φ ^ b * g) := by
      rw [← zpow_natCast, ← zpow_natCast]; group
    rw [e, mem_Ine]
    refine forall_congr' fun x => ?_
    rw [← smul_mem_iff_of_Dec (pow_mem (loc_Dec hl) a) (_ • x - x), smul_sub, mul_smul, smul_inv_smul, mul_smul,
      ← Ideal.Quotient.eq, ← Ideal.Quotient.eq, frob_pow h, frob_pow h, map_pow, map_pow]
    rfl
  constructor
  · rintro ⟨hg, a, b, rfl, e⟩
    exact ⟨(key a b).1 e, (Gal k).mul_mem (inv_mem (zpow_mem h.1 _)) hg⟩
  · intro hg
    refine ⟨by simpa using mul_mem (zpow_mem h.1 n) (mem_gal_of_mem_localInertiaGroup hg), n.toNat, (-n).toNat, by omega, ?_⟩
    rw [key, show ((n.toNat : ℤ) - (-n).toNat) = n by omega]; exact hg.1

lemma frob_iff : IsFrob k P g ↔ IsDeg k P g 1 := by
  refine ⟨fun h => (isDeg_iff h).2 (by simp), fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := ex_frob k P
  refine ⟨h.1, fun x => ?_⟩
  have := (smul_mem_iff_of_Dec (frob_loc hφ).1 _).2 (((isDeg_iff hφ).1 h).1 x)
  rw [zpow_one, smul_sub, mul_smul, smul_inv_smul] at this
  simpa using P.add_mem this (hφ.2 x)

lemma eq_zero_of_frobenius_pow_mem_inertia₂ (h : IsFrob k P φ) (hn : φ ^ n ∈ Ine P) : n = 0 := by
  have : ∀ m : ℕ, φ ^ m ∈ Ine P → m = 0 := fun m hm => by
    by_contra h0
    obtain ⟨z, hz⟩ := exists_pow_sub_self_eq_one (Nat.one_lt_pow h0 (one_lt_residueCard₁₃ k P))
    have h1 := frob_pow h m z
    rw [Ideal.Quotient.eq.2 (hm z), ← map_pow, eq_comm, Ideal.Quotient.eq] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (hz ▸ h1))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast this m (by simpa using hn)
  · simpa using this m (by simpa using hn)

lemma IsDeg.mul {h : G} {m : ℤ} (a : IsDeg k P g n) (b : IsDeg k P h m) : IsDeg k P (g * h) (n + m) := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  rw [isDeg_iff hφ] at a b ⊢
  have := mul_mem (conj_mem_localInertiaGroup (zpow_mem (frob_loc hφ) m) a) b
  convert this using 1; group
lemma IsDeg.inv (a : IsDeg k P g n) : IsDeg k P g⁻¹ (-n) := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  rw [isDeg_iff hφ] at a ⊢
  have := conj_II' (zpow_mem (frob_loc hφ) n) (inv_mem a)
  convert this using 1; group
lemma isDeg_zero : IsDeg k P g 0 ↔ g ∈ LocalInertiaGroup k P := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  simp [isDeg_iff hφ]
lemma IsDeg.uniq {m : ℤ} (a : IsDeg k P g n) (b : IsDeg k P g m) : n = m := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  rw [isDeg_iff hφ] at a b
  have := eq_zero_of_frobenius_pow_mem_inertia₂ (n := m - n) hφ (by
    convert mem_inertia_of_mem_localInertiaGroup (mul_mem a (inv_mem b)) using 1; group)
  omega
lemma IsDeg.deg_eq (a : IsDeg k P g n) : deg k P g = n :=
  (Classical.epsilon_spec (p := IsDeg k P g) ⟨n, a⟩).uniq a
lemma mem_weilGroup_iff_exists_isDeg : g ∈ WW k P ↔ ∃ n, IsDeg k P g n := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact ⟨1, frob_iff.1 hx⟩
    | one => exact ⟨0, isDeg_zero.2 (one_mem _)⟩
    | mul x y _ _ a b => exact ⟨_, a.choose_spec.mul b.choose_spec⟩
    | inv x _ a => exact ⟨_, a.choose_spec.inv⟩
  · rintro ⟨n, h⟩
    obtain ⟨φ, hφ⟩ := ex_frob k P
    have h1 : φ ∈ WW k P := Subgroup.subset_closure hφ
    have h2 : φ * ((φ ^ n)⁻¹ * g) ∈ WW k P := Subgroup.subset_closure (frob_iff.2 (by
      rw [isDeg_iff hφ] at h ⊢; simpa using h))
    have := mul_mem (zpow_mem h1 (n - 1)) h2
    convert this using 1; group
lemma isDeg_deg (h : g ∈ WW k P) : IsDeg k P g (deg k P g) := by
  obtain ⟨n, h⟩ := mem_weilGroup_iff_exists_isDeg.1 h; rw [h.deg_eq]; exact h
lemma localInertiaGroup_le_weilGroup : LocalInertiaGroup k P ≤ WW k P := fun _ h => mem_weilGroup_iff_exists_isDeg.2 ⟨0, isDeg_zero.2 h⟩
lemma weilGroup_le_loc : WW k P ≤ AutomorphyLiftingStatement.loc k P := (Subgroup.closure_le _).2 fun _ h => frob_loc h
lemma deg_mul {h : G} (a : g ∈ WW k P) (b : h ∈ WW k P) : deg k P (g * h) = deg k P g + deg k P h :=
  ((isDeg_deg a).mul (isDeg_deg b)).deg_eq
lemma deg_eq_zero_of_mem_localInertiaGroup (h : g ∈ LocalInertiaGroup k P) : deg k P g = 0 := (isDeg_zero.2 h).deg_eq
lemma deg_frob (h : IsFrob k P g) : deg k P g = 1 := (frob_iff.1 h).deg_eq
omit [FiniteDimensional ℚ k] hP in
lemma mem_weilGroup_of_isFrob (h : IsFrob k P g) : g ∈ WW k P := Subgroup.subset_closure h
lemma deg_eq_zero (h : g ∈ WW k P) : deg k P g = 0 ↔ g ∈ LocalInertiaGroup k P :=
  ⟨fun e => isDeg_zero.1 (e ▸ isDeg_deg h), deg_eq_zero_of_mem_localInertiaGroup⟩
lemma deg_eq_one (h : g ∈ WW k P) : deg k P g = 1 ↔ IsFrob k P g :=
  ⟨fun e => frob_iff.2 (e ▸ isDeg_deg h), deg_frob⟩
lemma deg_inv (h : g ∈ WW k P) : deg k P g⁻¹ = -deg k P g := (isDeg_deg h).inv.deg_eq
noncomputable def weilDegreeHom₇ (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) [P.IsMaximal] :
    WW k P →* Multiplicative ℤ :=
  MonoidHom.mk' (fun w => .ofAdd (deg k P w)) fun a b => congrArg _ (deg_mul a.2 b.2)
lemma deg_zpow (h : g ∈ WW k P) (n : ℤ) : deg k P (g ^ n) = n * deg k P g := by
  have := congrArg Multiplicative.toAdd (map_zpow (weilDegreeHom₇ k P) ⟨g, h⟩ n)
  simpa [weilDegreeHom₇] using this
lemma frob_dec (h : IsFrob k P φ) (hg : g ∈ WW k P) : (φ ^ deg k P g)⁻¹ * g ∈ LocalInertiaGroup k P :=
  (isDeg_iff h).1 (isDeg_deg hg)
lemma frob_Phi (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) [P.IsMaximal] :
    IsFrob k P (Phi k P)⁻¹ := by
  rw [Phi, inv_inv]; exact Classical.epsilon_spec (ex_frob k P)
lemma exists_mem_weilGroup_inv_mul_mem_gal (N : Fld) [FiniteDimensional ℚ N] (hg : g ∈ AutomorphyLiftingStatement.loc k P) :
    ∃ w ∈ WW k P, w⁻¹ * g ∈ Gal N := by
  have := nf k
  obtain ⟨φ, hφ⟩ := ex_frob k P
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc (k ⊔ N) le_sup_left hφ hg.2 hg.1
  exact ⟨φ ^ j * i, mul_mem (pow_mem (mem_weilGroup_of_isFrob hφ) j) (localInertiaGroup_le_weilGroup hi), by
    rw [inv_mul_cancel_left]; exact Gal_sup_le_right hn⟩
omit [FiniteDimensional ℚ k] hP in
lemma isDeg_smul {s : G} (hs : s ∈ Gal k) : IsDeg k (s • P) g n ↔ IsDeg k P (s⁻¹ * g * s) n := by
  have e : qq k (s • P) = qq k P := by rw [qq, qq, Same.under (k := k) (P := P) ⟨s, hs, rfl⟩]
  refine and_congr ⟨fun h => mul_mem (mul_mem (inv_mem hs) h) hs, fun h => by
    simpa [mul_assoc] using mul_mem (mul_mem hs h) (inv_mem hs)⟩
    (exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_)
  simp only [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul]
  exact ⟨fun h x => by simpa using h (s • x), fun h x => by simpa using h (s⁻¹ • x)⟩
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace WeilDeligneTheory
lemma SolStep.galOver {F E : Fld} (h : SolStep F E) : GalOver F E := by
  obtain ⟨h1, -, hn, -⟩ := h
  exact ⟨h1, fun g hg x hx => hn.conj_mem ⟨x, Gal_anti h1 hx⟩ hx ⟨g, hg⟩⟩
lemma GalOver.conj_iff {F E : Fld} (h : GalOver F E) {g x : G} (hg : g ∈ Gal F) :
    g⁻¹ * x * g ∈ Gal E ↔ x ∈ Gal E :=
  ⟨fun a => by simpa [mul_assoc] using h.2 g hg _ a, fun a => by simpa using h.2 _ (inv_mem hg) _ a⟩

theorem a21 (h : SolvableExtPrescribedCompletions) : CharactersWithLocalConditions.ExtensionWithPrescribedCompletions := by
  intro F _ hF S M hM
  choose P hP ho using exists_over F
  obtain ⟨E, h1, -, h2, h3⟩ := h F F inferInstance
    ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩ S Finset.univ P M (fun _ => True)
    fun v hv => ⟨hP v, ho v, (hM v hv).2.1, (hM v hv).1, fun g hg x hx =>
      ⟨(CharactersWithLocalConditions.Dec _).mul_mem ((CharactersWithLocalConditions.Dec _).mul_mem hg.1 hx.1) ((CharactersWithLocalConditions.Dec _).inv_mem hg.1), (hM v hv).2.2 g hg.2 x hx.2⟩⟩
  refine ⟨E, h1, ⟨fun v => ?_⟩, fun v hv P' hP' ho' => ?_⟩
  · rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    obtain ⟨φ, hφ⟩ := exists_ext E v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have h4 := (h3 _ (Finset.mem_univ _) (hF.isReal _) c ⟨φ, rfl, hc⟩).2 trivial
    ext x
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ, ← hc, mem_Gal.1 h4 x x.2]
  · have := hP v
    obtain ⟨g, hg, rfl⟩ := trans_primes F (P v) P' ((ho v).trans ho'.symm)
    ext x
    rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_Dec_smul, ← GalOver.conj_iff (SolStep.galOver h1) hg,
      ← GalOver.conj_iff (hM v hv).2 hg]
    exact SetLike.ext_iff.1 (h2 v hv) _
end WeilDeligneTheory
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem Finset
noncomputable section
namespace WeilDeligneTheory.R
section
variable {K : Type} [Field K] [NumberField K]
lemma eq_of_sum_mul_log_units_eq_zero_via_dirichlet (a : InfinitePlace K → ℝ) (h : ∀ u : (𝓞 K)ˣ, ∑ w, a w * (mult w * Real.log (w u)) = 0) (w) :
    a w = a w₀ := by
  by_cases hw : w = w₀
  · rw [hw]
  let f : logSpace K →ₗ[ℝ] ℝ := ∑ x : {w : InfinitePlace K // w ≠ w₀}, (a x - a w₀) • LinearMap.proj x
  have hf : ∀ x, f x = ∑ y : {w : InfinitePlace K // w ≠ w₀}, (a y - a w₀) * x y := fun x => by
    simp [f]
  have : Submodule.span ℝ (Units.unitLattice K : Set (logSpace K)) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨u, -, rfl⟩
    have h1 := h u.toMul
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at h1
    have h2 := sum_logEmbedding_component u.toMul
    change f _ = 0
    rw [hf]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    change ∑ y : {w : InfinitePlace K // w ≠ w₀}, a y * (mult y.1 * Real.log (y.1 u.toMul)) -
      a w₀ * ∑ y, Units.logEmbedding K (Additive.ofMul u.toMul) y = 0
    rw [h2]; linarith
  rw [unitLattice_span_eq_top] at this
  have h3 : f (Pi.single ⟨w, hw⟩ 1) = 0 := this trivial
  rw [hf, sum_eq_single ⟨w, hw⟩ (fun b _ hb => by simp [hb]) (by simp)] at h3
  simpa [sub_eq_zero] using h3
open ComplexEmbedding in
lemma dirichlet_card_mul_add_conjugate_eq_two_mul_sum (N : (K →+* ℂ) → ℤ) (h : ∀ u : (𝓞 K)ˣ, ∏ σ, σ u ^ N σ = 1) (σ : K →+* ℂ) :
    Fintype.card (K →+* ℂ) * (N σ + N (conjugate σ)) = 2 * ∑ τ, N τ := by
  let c : (K →+* ℂ) ≃ (K →+* ℂ) := (involutive_conjugate K).toPerm
  let a : InfinitePlace K → ℤ := fun w => N w.embedding + N (conjugate w.embedding)
  have ha : ∀ τ, a (mk τ) = N τ + N (conjugate τ) := fun τ => by
    rcases embedding_mk_eq τ with e | e <;> simp only [a, e]
    rw [involutive_conjugate K τ, add_comm]
  have key : ∀ w, (a w : ℝ) = a w₀ := eq_of_sum_mul_log_units_eq_zero_via_dirichlet (fun w => a w) fun u => by
    have h0 : ∀ τ : K →+* ℂ, τ u ≠ 0 := fun τ => (map_ne_zero τ).2 (Units.coe_ne_zero u)
    have h1 : ∑ τ, (N τ : ℝ) * Real.log (mk τ u) = 0 := by
      have := congrArg (fun z => Real.log ‖z‖) (h u)
      simp only [norm_prod, norm_zpow, norm_one, Real.log_one] at this
      rw [Real.log_prod fun τ _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (h0 τ))] at this
      simpa [Real.log_zpow] using this
    have h2 : ∑ τ, (N (conjugate τ) : ℝ) * Real.log (mk τ u) = 0 := by
      rw [← h1, ← c.sum_comp]
      refine sum_congr rfl fun τ _ => ?_
      change (N (conjugate (conjugate τ)) : ℝ) * Real.log (mk (conjugate τ) u) = _
      rw [involutive_conjugate K τ, mk_conjugate_eq]
    have h3 : ∑ τ, (a (mk τ) : ℝ) * Real.log (mk τ u) = 0 := by
      simp only [ha, Int.cast_add, add_mul, sum_add_distrib, h1, h2, add_zero]
    rw [← h3, ← sum_fiberwise univ mk]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_congr rfl (g := fun _ => (a w : ℝ) * Real.log (w u)) fun τ hτ => by rw [(mem_filter.1 hτ).2],
      sum_const, card_filter_mk_eq, nsmul_eq_mul]
    ring
  have k2 : ∀ τ, N τ + N (conjugate τ) = N σ + N (conjugate σ) := fun τ => by
    rw [← ha, ← ha]; exact_mod_cast (key _).trans (key _).symm
  have := sum_congr (s₁ := univ) rfl fun τ _ => k2 τ
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  rw [← this, two_mul]
  congr 1
  exact c.sum_comp N
lemma cm_of (c : K ≃ₐ[ℚ] K) (h : ∀ (φ : K →+* ℂ) x, φ (c x) = starRingEnd ℂ (φ x)) (h1 : c ≠ 1) :
    IsCMField K := by
  have hσ : ∀ φ : K →+* ℂ, ComplexEmbedding.IsConj φ c := fun φ => RingHom.ext fun x => (h φ x).symm
  have : IsTotallyComplex K := ⟨fun w => not_isReal_iff_isComplex.1 fun hw =>
    (ComplexEmbedding.isConj_ne_one_iff (hσ w.embedding)).1 h1 (isReal_iff.1 hw)⟩
  let φ : K →+* ℂ := Classical.choice inferInstance
  let L := IntermediateField.fixedField (Subgroup.zpowers c)
  have : IsTotallyReal L := ⟨fun w => by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := K)
    dsimp only
    rw [← mk_embedding W, comap_mk, isReal_mk_iff]
    ext x
    have := h W.embedding x
    rw [show c x = x from x.2 ⟨c, Subgroup.mem_zpowers c⟩] at this
    exact this.symm⟩
  have : Algebra.IsQuadraticExtension L K := ⟨by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
      ComplexEmbedding.orderOf_isConj_two_of_ne_one (hσ φ) h1]⟩
  exact IsCMField.ofCMExtension L K
def emb (K : Type) [Field K] [NumberField K] {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (j : Qb →+* E) : (K →+* Qb) ≃ (K →+* E) :=
  Equiv.ofBijective (fun σ => j.comp σ) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun _ _ h => RingHom.ext fun x => j.injective (DFunLike.congr_fun h x), by
      rw [Embeddings.card, Embeddings.card]⟩)
lemma finrank_mul_add_conj_eq_two_mul_sum (N : (K →+* Qb) → ℤ) (h : ∀ u : (𝓞 K)ˣ, ∏ σ, σ u ^ N σ = 1) (φ : Qb →+* ℂ) (c : G)
    (hc : ∀ x, φ (c x) = starRingEnd ℂ (φ x)) (σ : K →+* Qb) :
    Module.finrank ℚ K * (N σ + N ((c : Qb →+* Qb).comp σ)) = 2 * ∑ τ, N τ := by
  have := dirichlet_card_mul_add_conjugate_eq_two_mul_sum (N ∘ (emb K φ).symm) (fun u => by
    rw [← (emb K φ).prod_comp, ← map_one φ, ← h u, map_prod]
    simp [emb]) (emb K φ σ)
  rw [show ComplexEmbedding.conjugate (emb K φ σ) = emb K φ ((c : Qb →+* Qb).comp σ) from
    RingHom.ext fun x => (hc _).symm, Embeddings.card] at this
  simp only [Function.comp, Equiv.symm_apply_apply] at this
  rw [this, (emb K φ).symm.sum_comp N]
end
lemma ext_emb {T E : Type} [Field T] [Field E] [IsAlgClosed E] [CharZero E] (i : T →+* Qb) (τ : T →+* E) :
    ∃ j : Qb →+* E, ∀ a, j (i a) = τ a := by
  let _ := i.toAlgebra
  let _ := τ.toAlgebra
  have : CharZero T := τ.charZero
  have : Algebra.IsAlgebraic T Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) T
  let φ : Qb →ₐ[T] E := IsAlgClosed.lift
  exact ⟨φ, φ.commutes⟩
lemma ext_G {T : Type} [Field T] (i τ : T →+* Qb) : ∃ g : G, ∀ a, g (i a) = τ a := by
  obtain ⟨j, hj⟩ := ext_emb i τ
  exact ⟨AlgEquiv.ofBijective j.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _), hj⟩
def IsComplexConjugation₆ (c : G) : Prop := ∃ φ : Qb →+* ℂ, ∀ x, φ (c x) = starRingEnd ℂ (φ x)
lemma IsComplexConjugation₆.conj {c : G} (h : IsComplexConjugation₆ c) (s : G) : IsComplexConjugation₆ (s * c * s⁻¹) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ.comp (s⁻¹ : G), fun x => by simpa using h (s⁻¹ x)⟩
lemma IsComplexConjugation₆.sq {c : G} (h : IsComplexConjugation₆ c) : c * c = 1 := by
  obtain ⟨φ, h⟩ := h
  ext z; exact φ.injective (by simp [h])
lemma eq_apply_one_of_add_conj_eq_weight {k : Fld} [FiniteDimensional ℚ k] (hk : ∀ (T : Subfield k) [CharZero T], ¬ IsCMField T)
    (f : G → ℤ) (w : ℤ) (h1 : ∀ s, ∀ g ∈ Gal k, f (s * g) = f s) (h2 : ∀ s c, IsComplexConjugation₆ c → f s + f (c * s) = w)
    (s : G) : f s = f 1 := by
  let K : Subgroup G :=
    { carrier := {g | ∀ s, f (s * g) = f s}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb s => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha s => by rw [← ha (s * a⁻¹)]; simp }
  have hK : Gal k ≤ K := fun g hg s => h1 s g hg
  have cc : ∀ c c', IsComplexConjugation₆ c → IsComplexConjugation₆ c' → c * c' ∈ K := fun c c' a b s => by
    have e1 := h2 s _ (b.conj s)
    have e2 := h2 (s * (c * c')) _ (a.conj s)
    rw [show s * c * s⁻¹ * (s * (c * c')) = s * (c * c) * c' by group, a.sq, mul_one] at e2
    rw [inv_mul_cancel_right] at e1
    omega
  let L : Fld := IntermediateField.fixedField K
  have hL : ∀ x, x ∈ L ↔ ∀ g ∈ K, g x = x := fun x => IntermediateField.mem_fixedField_iff _ _
  have Lk : L ≤ k := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup k]; exact IntermediateField.fixedField_le hK
  have LK : Gal L = K := InfiniteGalois.fixingSubgroup_fixedField
    ⟨K, Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono hK (isOpen_Gal k))⟩
  have ce : ∀ c c', IsComplexConjugation₆ c → IsComplexConjugation₆ c' → ∀ x ∈ L, c x = c' x := fun c c' a b x hx => by
    have := congrArg c ((hL x).1 hx _ (cc c c' a b))
    rw [← this, ← AlgEquiv.mul_apply, ← mul_assoc, a.sq, one_mul]
  obtain ⟨c, hc⟩ := exists_conj (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom
  have hc : IsComplexConjugation₆ c := ⟨_, hc⟩
  have cL : ∀ x ∈ L, c x ∈ L := fun x hx => (hL _).2 fun g hg => by
    have := congrArg g (ce c _ hc (hc.conj g⁻¹) x hx)
    rw [this]; simp [(hL x).1 hx g hg]
  let T : Subfield k := L.toSubfield.comap (algebraMap k Qb)
  have : NumberField k := nf k
  have : NumberField T := NumberField.of_subfield T
  have c2 : ∀ x, c (c x) = x := fun x => by rw [← AlgEquiv.mul_apply, hc.sq]; rfl
  let i : T →+* Qb := (algebraMap k Qb).comp T.subtype
  let c0 : T → T := fun x => ⟨⟨c (i x), Lk (cL _ x.2)⟩, cL _ x.2⟩
  let c1 : T ≃+* T :=
    { toFun := c0, invFun := c0
      left_inv := fun x => Subtype.ext (Subtype.ext (c2 _))
      right_inv := fun x => Subtype.ext (Subtype.ext (c2 _))
      map_mul' := fun x y => Subtype.ext (Subtype.ext (map_mul c (i x) (i y)))
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add c (i x) (i y))) }
  have cK : c ∈ K := by
    rw [← LK, mem_Gal]
    by_contra! hn
    obtain ⟨x, hx, hn⟩ := hn
    refine hk T (cm_of c1.toRatAlgEquiv (fun φ y => ?_) fun e => hn ?_)
    · obtain ⟨j, hj⟩ := ext_emb i φ
      obtain ⟨c', hc'⟩ := exists_conj j
      rw [← hj, ← hj, ← hc', ← ce c c' hc ⟨j, hc'⟩ (i y) y.2]; rfl
    · exact congrArg i (DFunLike.congr_fun e (⟨⟨x, Lk hx⟩, hx⟩ : T))
  have key : ∀ s, 2 * f s = w := fun s => by
    have := h2 s _ (hc.conj s)
    rw [inv_mul_cancel_right, cK s] at this
    omega
  have := key s; have := key 1; omega
theorem weil_lemma {k : Fld} [NumberField k] (hk : ∀ (T : Subfield k) [CharZero T], ¬ IsCMField T)
    {E : Type} [Field E] [CharZero E] [IsAlgClosed E] (N : (k →+* E) → ℤ)
    (h : ∀ u : (𝓞 k)ˣ, ∏ σ, σ u ^ N σ = 1) : ∃ a, ∀ σ, N σ = a := by
  let j : Qb →+* E := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := E)).toRingHom
  let N' := N ∘ emb k j
  have h' : ∀ u : (𝓞 k)ˣ, ∏ σ, σ u ^ N' σ = 1 := fun u => j.injective (by
    rw [map_one, ← h u, ← (emb k j).prod_comp, map_prod]; simp [emb, N'])
  let f : G → ℤ := fun g => Module.finrank ℚ k * N' ((g : Qb →+* Qb).comp (algebraMap k Qb))
  have := eq_apply_one_of_add_conj_eq_weight hk f (2 * ∑ τ, N' τ) (fun s g hg => by
    simp only [f]; congr 2; ext x; simp [mem_Gal.1 hg x x.2]) fun s c ⟨φ, hc⟩ => by
      rw [← finrank_mul_add_conj_eq_two_mul_sum N' h' φ c hc ((s : Qb →+* Qb).comp (algebraMap k Qb)), mul_add]; rfl
  refine ⟨N' (((1 : G) : Qb →+* Qb).comp (algebraMap k Qb)), fun σ => ?_⟩
  obtain ⟨σ, rfl⟩ := (emb k j).surjective σ
  obtain ⟨g, hg⟩ := ext_G (algebraMap k Qb) σ
  have e := mul_left_cancel₀ (by exact_mod_cast Module.finrank_pos.ne') (this g)
  rw [← e]
  exact congrArg N' (RingHom.ext fun x => (hg x).symm)
end WeilDeligneTheory.R
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology NumberField.Set
noncomputable section
namespace WeilDeligneTheory
section den
variable {K : Type} [Field K] [NumberField K]
def wtN (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
lemma primeWeight_nonneg₃ (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ wtN s v := by unfold wtN; positivity
lemma primeIdealZetaSum_eq_tsum_indicator₂ (A : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    primeIdealZetaSum A s = ∑' v, A.indicator (wtN s) v := tsum_subtype A (wtN s)
lemma primeIdealZetaSum_univ₂ (s : ℝ) : primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s =
    ∑' v : HeightOneSpectrum (𝓞 K), wtN s v := by
  rw [primeIdealZetaSum_eq_tsum_indicator₂]; simp
lemma ev_sum {A : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : HasDirichletDensity A δ) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (1 : ℝ), Summable (wtN (K := K) s) ∧ 0 < ∑' v : HeightOneSpectrum (𝓞 K), wtN s v := by
  filter_upwards [h.eventually (lt_mem_nhds hδ)] with s hs
  rw [primeIdealZetaSum_univ₂] at hs
  have h0 : ∑' v : HeightOneSpectrum (𝓞 K), wtN s v ≠ 0 := fun e => by simp [e] at hs
  exact ⟨by_contra fun n => h0 (tsum_eq_zero_of_not_summable n),
    lt_of_le_of_ne (tsum_nonneg (primeWeight_nonneg₃ s)) h0.symm⟩
lemma den_univ {A : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : HasDirichletDensity A δ) (hδ : 0 < δ) :
    HasDirichletDensity (Set.univ : Set (HeightOneSpectrum (𝓞 K))) 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ev_sum h hδ] with s hs
  rw [primeIdealZetaSum_univ₂, div_self hs.2.ne']
lemma den_compl {A : Set (HeightOneSpectrum (𝓞 K))} (h : HasDirichletDensity A 1) :
    HasDirichletDensity Aᶜ 0 := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [ev_sum h one_pos] with s hs
  rw [primeIdealZetaSum_univ₂, primeIdealZetaSum_eq_tsum_indicator₂, primeIdealZetaSum_eq_tsum_indicator₂, eq_div_iff hs.2.ne', sub_mul, div_mul_cancel₀ _ hs.2.ne', one_mul,
    ← hs.1.tsum_sub (hs.1.indicator _)]
  congr 1; funext v; by_cases hv : v ∈ A <;> simp [hv]
lemma den_zero_of_le {A B C : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : HasDirichletDensity A δ)
    (hδ : 0 < δ) (hB : HasDirichletDensity B 0) (hC : HasDirichletDensity C 0) :
    HasDirichletDensity (B ∪ C) 0 := by
  have := hB.add hC
  rw [add_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun s => div_nonneg (primeIdealZetaSum_nonneg _ _)
    (primeIdealZetaSum_nonneg _ _)) ?_ this
  filter_upwards [ev_sum h hδ] with s hs
  rw [← add_div, primeIdealZetaSum_univ₂, primeIdealZetaSum_eq_tsum_indicator₂, primeIdealZetaSum_eq_tsum_indicator₂, primeIdealZetaSum_eq_tsum_indicator₂, ← (hs.1.indicator _).tsum_add (hs.1.indicator _)]
  refine div_le_div_of_nonneg_right ((hs.1.indicator _).tsum_le_tsum (fun v => ?_)
    ((hs.1.indicator _).add (hs.1.indicator _))) hs.2.le
  have := primeWeight_nonneg₃ s v
  by_cases h1 : v ∈ B <;> by_cases h2 : v ∈ C <;> simp [h1, h2, this]
lemma not_sub {A B : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : HasDirichletDensity A δ)
    (hδ : 0 < δ) (hB : HasDirichletDensity B 0) : ¬ A ⊆ B := fun hs => by
  refine hδ.not_ge (le_of_tendsto_of_tendsto h hB ?_)
  filter_upwards [ev_sum h hδ] with s hs'
  refine div_le_div_of_nonneg_right ?_ (primeIdealZetaSum_nonneg _ _)
  rw [primeIdealZetaSum_eq_tsum_indicator₂, primeIdealZetaSum_eq_tsum_indicator₂]
  exact (hs'.1.indicator _).tsum_le_tsum (fun v => Set.indicator_le_indicator_of_subset hs
    (primeWeight_nonneg₃ s) v) (hs'.1.indicator _)
lemma den_fin {U F : Set (HeightOneSpectrum (𝓞 K))} (h : HasDirichletDensity U 1) {v₀} (hv : v₀ ∉ U)
    (hF : F.Finite) : HasDirichletDensity F 0 := by
  have h1 := (den_compl h).const_mul ((F.ncard : ℝ) * (Ideal.absNorm v₀.asIdeal : ℝ) ^ (2 : ℝ))
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun s => div_nonneg (primeIdealZetaSum_nonneg _ _)
    (primeIdealZetaSum_nonneg _ _)) ?_ h1
  filter_upwards [ev_sum h one_pos, Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs h2
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((primeIdealZetaSum_le_card_of_finite hF
    (by linarith [h2.1])).trans ?_) (primeIdealZetaSum_nonneg _ _)
  rw [mul_assoc]
  refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
  have h3 : wtN s v₀ ≤ primeIdealZetaSum Uᶜ s := by
    rw [primeIdealZetaSum_eq_tsum_indicator₂]
    have := (hs.1.indicator Uᶜ).le_tsum v₀ fun v _ => Set.indicator_nonneg (fun a _ => primeWeight_nonneg₃ s a) v
    simpa [hv] using this
  have h4 : (1 : ℝ) ≤ Ideal.absNorm v₀.asIdeal := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by simp [Ideal.absNorm_eq_zero_iff, v₀.ne_bot])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [wtN, ← Real.rpow_add (by linarith)]
  exact Real.one_le_rpow h4 (by linarith [h2.2])
lemma den_equiv {K' : Type} [Field K'] [NumberField K'] (e : 𝓞 K ≃+* 𝓞 K') (L : Set ℕ) {δ : ℝ}
    (h : HasDirichletDensity {v : HeightOneSpectrum (𝓞 K') | Ideal.absNorm v.asIdeal ∈ L} δ) :
    HasDirichletDensity {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ∈ L} δ := by
  have hn : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm (HeightOneSpectrum.equivOfRingEquiv e v).asIdeal =
      Ideal.absNorm v.asIdeal := fun v => by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    refine (Nat.card_congr (Ideal.quotientEquiv _ _ e ?_).toEquiv).symm
    exact (Ideal.map_comap_of_equiv e).symm
  unfold HasDirichletDensity at h ⊢
  simp only [primeIdealZetaSum_eq_tsum_indicator₂] at h ⊢
  refine h.congr fun s => ?_
  rw [← (HeightOneSpectrum.equivOfRingEquiv e).tsum_eq, ← (HeightOneSpectrum.equivOfRingEquiv e).tsum_eq]
  simp only [Set.indicator, wtN, hn, Set.mem_ofPred_eq, Set.mem_univ]
end den

lemma IsFrob.conj {k : Fld} {P : Ideal Zb} {φ h : G} (hφ : IsFrob k P φ) (hh : h ∈ Gal k) :
    IsFrob k (h • P) (h * φ * h⁻¹) := by
  refine ⟨mul_mem (mul_mem hh hφ.1) (inv_mem hh), fun x => ?_⟩
  rw [← Same.under ⟨h, hh, rfl⟩, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, mul_smul, smul_pow'] using hφ.2 (h⁻¹ • x)

lemma smul_max {P : Ideal Zb} (hP : P.IsMaximal) (g : G) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

lemma fin_quot {k L : Fld} [FiniteDimensional ℚ L] :
    Finite (Gal k ⧸ (Gal L).subgroupOf (Gal k)) :=
  Subgroup.quotient_finite_of_isOpen _ ((isOpen_Gal L).preimage continuous_subtype_val)

lemma cheb_fin (h : Cheb) (k : Fld) [NumberField k] {F : Set (HeightOneSpectrum (𝓞 k))}
    (hF : F.Finite) : HasDirichletDensity F 0 := by
  obtain ⟨n, hn⟩ := ram_bound (N := k) inferInstance
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 3)
  obtain ⟨P, hP, hpP⟩ := Ideal.exists_le_maximal (Ideal.span {(p : Zb)}) (by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have : IsUnit (p : ℤ) := by
      have := (isUnit_map_iff (algebraMap ℤ Zb) (p : ℤ)).1 (by simpa using hu)
      exact this
    exact (Nat.prime_iff_prime_int.1 hpp).not_isUnit this)
  have hpP' : (p : Zb) ∈ P := hpP (Ideal.mem_span_singleton_self _)
  obtain ⟨θ, h1, -, ⟨g, hg, hne⟩, -⟩ := tameExists P p 2 hP hpp Nat.prime_two (by omega) hpP'
  have hg1 : g ≠ 1 := by
    rintro rfl
    have := h1 1 hg 1 hg
    simp at this; exact hne this
  obtain ⟨y, hy⟩ : ∃ y, g y ≠ y := by
    by_contra hc; push Not at hc; exact hg1 (AlgEquiv.ext hc)
  have := fd_adjoin y
  obtain ⟨L, hL, hle, hN⟩ := exists_normal (k ⊔ IntermediateField.adjoin ℚ {y})
  have := fin_quot (k := k) (L := L)
  have hd := h k L hL ⟨le_sup_left.trans hle, fun g _ => hN g⟩ Set.univ (by simp)
  rw [Set.ncard_univ, div_self (by exact_mod_cast Nat.card_pos.ne')] at hd
  refine den_fin hd (v₀ := placeUnderMaximalIdeal₃ k P) (fun hv => hy ?_) hF
  exact mem_Gal_adjoin.1 (Gal_anti (le_sup_right.trans hle)
    ((hv P hP rfl).1 ⟨hg, hn p hpp (by omega) P hP hpP' hg⟩))

lemma cheb_main (h : Cheb) (k N : Fld) [NumberField k] (hN : FiniteDimensional ℚ N) (hG : GalOver k N)
    {g : G} (hg : g ∈ Gal k) {Z : Set (HeightOneSpectrum (𝓞 k))} (hZ : HasDirichletDensity Z 0) :
    ∃ v ∉ Z, ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 k) = v.asIdeal ∧
      Ine P ⊓ Gal k ≤ Gal N ∧ ∃ φ, IsFrob k P φ ∧ φ⁻¹ * g ∈ Gal N := by
  have := fin_quot (k := k) (L := N)
  let C : Set (Gal k ⧸ (Gal N).subgroupOf (Gal k)) :=
    {q | ∃ a : Gal k, q = ((a * ⟨g, hg⟩ * a⁻¹ : Gal k) : Gal k ⧸ _)}
  have hd := h k N hN hG C (by
    rintro x b ⟨a, e⟩
    refine ⟨b * a, ?_⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e ⊢
    have := hG.2 b b.2 _ e
    convert this using 1
    simp [mul_assoc])
  have hpos : 0 < C.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨_, 1, rfl⟩
  obtain ⟨v, hv, hvZ⟩ := Set.not_subset.1 (not_sub hd
    (div_pos (by exact_mod_cast hpos) (by exact_mod_cast Nat.card_pos)) hZ)
  obtain ⟨P, hP, ho⟩ := exists_over k v
  obtain ⟨φ, hφ⟩ := exists_frob k P
  obtain ⟨a, e⟩ := (hv P hP ho).2 ⟨φ, hφ.1⟩ hφ
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e
  have hP' : ((a : G)⁻¹ • P).IsMaximal := smul_max hP _
  have ho' : ((a : G)⁻¹ • P).under (𝓞 k) = v.asIdeal := by
    rw [← Same.under ⟨_, inv_mem a.2, rfl⟩, ho]
  refine ⟨v, hvZ, _, hP', ho', (hv _ hP' ho').1, _, IsFrob.conj hφ (inv_mem a.2), ?_⟩
  have := hG.2 _ (inv_mem a.2) _ e
  convert this using 1
  simp [mul_assoc]

theorem chebotarev (h : Cheb) : CharactersWithLocalConditions.Chebotarev := by
  intro k N hN hG g hg B hB
  have : FiniteDimensional ℚ k := Module.Finite.of_injective
    (IntermediateField.inclusion hG.1).toLinearMap (IntermediateField.inclusion_injective hG.1)
  have := nf k
  obtain ⟨S, hS⟩ := exists_places k B hB
  obtain ⟨v, hv, P, hP, ho, h1, h2⟩ := cheb_main h k N hN hG hg (cheb_fin h k S.finite_toSet)
  refine ⟨P, hP, fun p hp hpP => hv ((hS v).2 ⟨p, hp, ?_⟩), h1, h2⟩
  rw [← ho]; exact (nat_mem_under k P p).2 hpP

theorem chebDen (h : Cheb) : AutomorphyLiftingStatement.ChebDen := by
  intro N hN hG g L L' hL hL' B
  have := nf ⊥
  let e : 𝓞 (⊥ : Fld) ≃+* 𝓞 ℚ := RingOfIntegers.mapRingEquiv (IntermediateField.botEquiv ℚ Qb).toRingEquiv
  have h1 := den_equiv e L hL
  have h2 := den_equiv e L' hL'
  obtain ⟨S, hS⟩ := exists_places ⊥ (B.filter Nat.Prime) fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨v, hv, P, hP, ho, -, h3⟩ := cheb_main h ⊥ N hN hG (Gal_bot g) (den_zero_of_le h1 one_pos
    (den_zero_of_le h1 one_pos (den_compl h1) (den_compl h2)) (cheb_fin h ⊥ S.finite_toSet))
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  have hv' : Ideal.absNorm v.asIdeal = p := by
    rw [← ho, Ideal.absNorm_apply, Submodule.cardQuot_apply, card_bot hp hP hpP]
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not, hv'] at hv
  refine ⟨p, hp, hv.1.1, hv.1.2, fun hB => hv.2 ((hS v).2 ⟨p, Finset.mem_filter.2 ⟨hB, hp⟩, ?_⟩),
    P, hP, hpP, h3⟩
  rw [← ho]; exact (nat_mem_under _ P p).2 hpP
end WeilDeligneTheory
end
end
