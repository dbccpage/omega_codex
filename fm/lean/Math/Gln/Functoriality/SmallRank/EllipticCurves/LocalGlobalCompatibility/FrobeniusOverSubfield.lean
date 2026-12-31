import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Places
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.AuxiliaryField
import Gln.Functoriality.SmallRank.NumberFields.SolubleExtensions.TotallyRealLocalConditions
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.FrobeniusOverSubfield

theorem frob_up {k F : Fld} [NumberField k] [NumberField F] (kF : k ≤ F) {P : Ideal Zb} (hP : P.IsMaximal) {g : G}
    (hg : IsFrob k P g) {m : ℕ} (hm : (m : Zb) ∉ P) (loc : loc F P ≤ Gal (cyc m))
    (gF : g ^ orderOf ((GaloisComparison.qq k P : ℕ) : ZMod m) ∈ Gal F) :
    IsFrob F P (g ^ orderOf ((GaloisComparison.qq k P : ℕ) : ZMod m)) ∧
      GaloisComparison.qq F P = GaloisComparison.qq k P ^ orderOf ((GaloisComparison.qq k P : ℕ) : ZMod m) := by
  have := hP
  set f := orderOf ((GaloisComparison.qq k P : ℕ) : ZMod m) with hf
  have Q2 : 2 ≤ GaloisComparison.qq k P := GaloisComparison.two_le_residueCard₄ inferInstance hP
  obtain ⟨j, j0, hj⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ kF P
  have h1 : GaloisComparison.qq F P ≡ 1 [MOD m] := PolarisedDeformation.mk2.qq_modEq_one_of_loc_le_gal_cyc hP hm loc
  have h2 : ((GaloisComparison.qq k P : ℕ) : ZMod m) ^ j = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    rw [hj] at this
    simpa using this
  have f0 : 0 < f := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨j, j0, h2⟩)
  have fj : f ∣ j := orderOf_dvd_of_pow_eq_one h2
  have hle : GaloisComparison.qq F P ≤ GaloisComparison.qq k P ^ f :=
    PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem gF (fun x => PolarisedDeformation.ke.frob_pow hg f x) (Nat.one_lt_pow f0.ne' (by omega))
  rw [hj] at hle
  have jf : j ≤ f := (Nat.pow_le_pow_iff_right (by omega)).1 hle
  have e : j = f := le_antisymm jf (Nat.le_of_dvd j0 fj)
  rw [e] at hj
  exact ⟨⟨gF, fun x => by show _ - x ^ GaloisComparison.qq F P ∈ P; rw [hj]; exact PolarisedDeformation.ke.frob_pow hg f x⟩, hj⟩

theorem two_primes {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s) {P : Ideal Zb} (hP : P.IsMaximal)
    (a : (r : Zb) ∈ P) (b : (s : Zb) ∈ P) : False := by
  obtain ⟨u, v, h⟩ := Nat.Coprime.isCoprime ((Nat.coprime_primes hr hs).2 ne)
  have h' := congrArg (Int.cast : ℤ → Zb) h
  push_cast at h'
  have : (1 : Zb) ∈ P := h' ▸ P.add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)

theorem orderOf_pos_of_coprime {Q m : ℕ} (m0 : 0 < m) (cop : Q.Coprime m) : 0 < orderOf ((Q : ℕ) : ZMod m) := by
  have h := Nat.ModEq.pow_totient cop
  refine orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m.totient, Nat.totient_pos.2 m0, ?_⟩)
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  simpa using this

end ModularityOverCMFields.FrobeniusOverSubfield

namespace ModularityOverCMFields.FrobeniusOverSubfield
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces
variable {l : ℕ} [Fact l.Prime] {F : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W} {ρ : Rep 2 ℤ_[l]}

theorem tg0 (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hC : T.GoodReductionCrystalline) (hDU : T.DualReductionDictionary) (o : IsEllipticCurveOver F W) (t : Tate F W e ρ)
    {U : Set (Ideal Zb)} (hg : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → ∃ a, GoodAt F W P a)
    (hU : ∀ P ∈ U, (l : Zb) ∉ P) (hb : EllipticTateModule.HasBigImageWithConjugation F ρ) (img : ImA F (AutomorphyLiftingStatement.red (du ρ)) ∨ ImB F (AutomorphyLiftingStatement.red (du ρ)))
    (gn : Gen F (AutomorphyLiftingStatement.red (du ρ))) : Tg₀ F U (du ρ) := by
  obtain ⟨hom, rep, -, -⟩ := ((hX F W o).2.2.2.2 l).2 e ρ t
  have irr : Irr (Gal F) (gen (du ρ)) := TensorProductLifting.irr_gen fun V hV =>
    hb.1.1 V fun h hh => hV h hh.1
  refine ⟨rep, fun g hg' => ?_, fun P hP hU₁ hl' => ?_, fun P hP hl' => ?_, img, gn⟩
  · have h1 : eps l g = cO l (ez l g : ℤ_[l]) := rfl
    have h2 := hD l F W e ρ o t g hg'
    rw [det_gen_dual, h1, ← map_mul]
    show cO l ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) * _) = 1
    rw [← h2, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  · obtain ⟨a, ga⟩ := hg P hP hU₁
    intro g hg'
    exact ((hDU l ⊤ ρ).1 g).2.2.1 ((hT l F W e ρ P a o t hP ga hl').1 g hg')
  · have hU₁ : P ∉ U := fun h => hU P h hl'
    obtain ⟨a, ga⟩ := hg P hP hU₁
    exact (hC l F W e ρ P a o t irr hP ga hl').2

end ModularityOverCMFields.FrobeniusOverSubfield
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces ModularityOverCMFields.LastExtensionPlaces
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FrobeniusOverSubfield

theorem gal_cyc_dvd {a b : ℕ} (h : a ∣ b) : Gal (cyc b) ≤ Gal (cyc a) := fun x hx =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 hx z (by obtain ⟨c, rfl⟩ := h; rw [pow_mul, hz, one_pow])

theorem off_U {S : Finset ℕ} {P : Ideal Zb} {q : ℕ} (hq : q.Prime) (qS : q ∉ S) (hP : P.IsMaximal) (h : ¬ Off S P) :
    (q : Zb) ∉ P := fun m => h fun _p hp pp mp => two_primes pp hq (fun e => qS (e ▸ hp)) hP mp m

theorem inv_U {S : Finset ℕ} {P : Ideal Zb} (h : P.IsMaximal ∧ ¬ Off S P) (g : G) : (g • P).IsMaximal ∧ ¬ Off S (g • P) :=
  ⟨max_smul h.1 g, fun o => h.2 (by simpa [smul_smul] using off_smul (g := g⁻¹) o)⟩

end ModularityOverCMFields.FrobeniusOverSubfield
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.AuxiliaryFieldExistence
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces ModularityOverCMFields.FrobeniusOverSubfield

theorem nat_smul_mem {P : Ideal Zb} (g : G) {p : ℕ} (pp : p.Prime) (h : (p : Zb) ∈ P) : (p : Zb) ∈ g • P := by
  by_contra c
  have o : Off {p} (g • P) := fun r hr _ m => by rw [Finset.mem_singleton.1 hr] at m; exact c m
  have := ModularityOverCMFields.LastExtensionPlaces.off_smul (g := g⁻¹) o
  rw [smul_smul, inv_mul_cancel, one_smul] at this
  exact this p (Finset.mem_singleton_self _) pp h

theorem off_new {S B₀ : Finset ℕ} {d p : ℕ} {P : Ideal Zb} (hP : P.IsMaximal) (o : Off S P) (pp : p.Prime)
    (pB : p ∈ B₀) (hp : (p : Zb) ∈ P) : Off (S ∪ (4 * d).primeFactors.filter (· ∉ insert 2 B₀)) P := by
  intro r hr rp rP
  rcases Finset.mem_union.1 hr with h | h
  · exact o r h rp rP
  · have h' := (Finset.mem_filter.1 h).2
    by_cases e : r = p
    · subst e; exact h' (Finset.mem_insert_of_mem pB)
    · exact two_primes rp pp e hP rP hp

theorem unr_off {d : ℕ} {δ : Qb} {E₀ : Fld} (d0 : 0 < d) (hδ : δ ^ 2 = -(d : Qb))
    (hE : E₀ = IntermediateField.adjoin ℚ {δ}) (s2 : SplC 2 E₀) {B₀ S : Finset ℕ}
    (sp : ∀ p ∈ B₀, p.Prime → SplC p E₀) {P : Ideal Zb} (hP : P.IsMaximal)
    (o : Off (S ∪ (4 * d).primeFactors.filter (· ∉ insert 2 B₀)) P) : Ine P ≤ Gal E₀ := by
  by_cases h : ∃ p ∈ insert 2 B₀, p.Prime ∧ (p : Zb) ∈ P
  · obtain ⟨p, hp, pp, hpP⟩ := h
    have s : SplC p E₀ := by
      rcases Finset.mem_insert.1 hp with e | e
      · exact e ▸ s2
      · exact sp p e pp
    exact fun x hx => s P hP hpP (Ine_le_Dec P hx)
  · rw [hE]
    refine inertia_le_gal_adjoin_sqrt_neg d0 hδ hP fun p hp pp hpP => ?_
    by_cases c : p ∈ insert 2 B₀
    · exact h ⟨p, c, pp, hpP⟩
    · exact o p (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, c⟩)) pp hpP

theorem cover (ch : TotallyRealModularity.ChebotarevDegreeOne₂) {K Y : Fld} (fK : FiniteDimensional ℚ K) (fY : FiniteDimensional ℚ Y)
    (B : Finset ℕ) : ∃ Zc : Finset (Ideal Zb), (∀ P ∈ Zc, P.IsMaximal ∧ Off B P) ∧
      ∀ g ∈ Gal K, ∃ P ∈ Zc, ∃ φ ∈ loc K P, φ⁻¹ * g ∈ Gal Y := by
  let N : Fld := K ⊔ Y
  have fN : FiniteDimensional ℚ N := fd_sup fK fY
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  have : Fintype (G ⧸ Gal N) := Fintype.ofFinite _
  have key : ∀ c : G ⧸ Gal N, ∃ P : Ideal Zb, (∃ g ∈ Gal K, (g : G ⧸ Gal N) = c) → P.IsMaximal ∧ Off B P ∧
      ∀ g ∈ Gal K, (g : G ⧸ Gal N) = c → ∃ φ ∈ loc K P, φ⁻¹ * g ∈ Gal Y := by
    intro c
    by_cases h : ∃ g ∈ Gal K, (g : G ⧸ Gal N) = c
    · obtain ⟨g₀, h₀, rfl⟩ := h
      obtain ⟨P, hP, o, -, -, φ, hφ, hg⟩ := ch K N le_sup_left fN g₀ h₀ B
      refine ⟨P, fun _ => ⟨hP, o, fun g _ hg' => ⟨φ, WeilDeligneTheory.frob_loc hφ, ?_⟩⟩⟩
      have e : g⁻¹ * g₀ ∈ Gal N := QuotientGroup.eq.1 hg'
      have : φ⁻¹ * g = (φ⁻¹ * g₀) * (g⁻¹ * g₀)⁻¹ := by group
      rw [this]
      exact Gal_anti le_sup_right (mul_mem hg (inv_mem e))
    · exact ⟨⊥, fun h' => absurd h' h⟩
  choose P hP using key
  refine ⟨(Finset.univ.filter fun c => ∃ g ∈ Gal K, (g : G ⧸ Gal N) = c).image P, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
    have := hP c (Finset.mem_filter.1 hc).2
    exact ⟨this.1, this.2.1⟩
  · intro g hg
    have hc : ∃ g' ∈ Gal K, (g' : G ⧸ Gal N) = (g : G ⧸ Gal N) := ⟨g, hg, rfl⟩
    exact ⟨P g, Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩,
      (hP g hc).2.2 g hg rfl⟩

end ModularityOverCMFields.AuxiliaryFieldExistence
end
end
