import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleFieldChebotarev
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DeterminantOnDisc
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.ResidualPotentialModularity
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField WeierstrassCurve MoretBaillyTheory MoretBaillyTheory.WeierstrassNormalFormTorsion MoretBaillyTheory.TorsionBasisGaloisMatrices
open EllipticTateModule TotallyRealModularity.PotentialModularityFields₂ TotallyRealModularity.SolubleFieldChebotarev
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem)
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary
namespace AuxiliaryCurveSolubleStep
theorem nm2 {P : Ideal Zb} (hP : P.IsMaximal) {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : a ≠ b) (m : (a : Zb) ∈ P) :
    (b : Zb) ∉ P := fun m' => by
  obtain ⟨x, y, e⟩ : IsCoprime (a : Zb) b := Nat.Coprime.cast ((Nat.coprime_primes ha hb).2 h)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ m) (P.mul_mem_left _ m')))
theorem go (F : Fld) : GalOver F F := ⟨le_rfl, fun _ hg _ hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
theorem cl {F K : Fld} (h : F ≤ K) (fK : FiniteDimensional ℚ K) : ∃ L : Fld, FiniteDimensional ℚ L ∧ GalOver F L ∧ K ≤ L ∧
    (TR K → TR L) ∧ ∀ q, IsRelativelyUnramifiedAt q F K → IsRelativelyUnramifiedAt q F L := by
  obtain ⟨N, fN, le, nm, -⟩ := exists_normal' fK
  obtain ⟨L, fL, e⟩ := fld_of_sub (nc F K) fN fun g hg => mem_normalCore_gal_iff.2 fun x _ => Gal_anti le (by simpa using nm x⁻¹ g hg)
  have h1 : K ≤ L := le_of_gal (e ▸ fun g hg => by simpa using mem_normalCore_gal_iff.1 hg 1 (one_mem _))
  refine ⟨L, fL, ⟨h.trans h1, fun g hg a ha => ?_⟩, h1, fun tK => PolarisedDeformation.hf.tr_of fL fun c hc => ?_, fun q u P hP hl g hg => ?_⟩ <;>
    rw [e] at * <;> refine mem_normalCore_gal_iff.2 fun x hx => ?_
  · simpa [mul_assoc] using mem_normalCore_gal_iff.1 ha (g⁻¹ * x) (mul_mem (inv_mem hg) hx)
  · simpa using PolarisedDeformation.hf.tr_conj tK (cc_conj hc x⁻¹)
  · exact u (x⁻¹ • P) (max_smul hP _) ((nat_smul_mem _ _).2 hl)
      ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hg.1), (Gal F).mul_mem ((Gal F).mul_mem (inv_mem hx) hg.2) hx⟩
theorem torsionField_relativelyUnramified {k : Fld} {W : WeierstrassCurve Qb} (o : IsEllipticCurveOver k W) {l q : ℕ} (hl : l.Prime) (hq : q.Prime) (h : q ≠ l)
    (g : HoldsAtPlacesOver q fun P => ∃ a, GoodAt k W P a) : IsRelativelyUnramifiedAt q k (tf k W l) := fun P hP m x hx => by
  have := Fact.mk hl
  obtain ⟨⟨e, ρ, T⟩, T2⟩ := (L.existenceProperty k W o).2.2.2.2 l
  obtain ⟨a, g⟩ := g P hP m
  have := ((T2 e ρ T).2.2.1 1 x hx.2).2 (by simp [(L.tateModuleGoodReduction₂ l k W e ρ P a o T hP g (nm2 hP hq hl h m)).1 x hx])
  rwa [pow_one] at this
theorem kf {l : ℕ} {F : Fld} {r : Rep 2 (ZMod l)} (z : IsOpenKernelHom (Gal F) r) (fF : FiniteDimensional ℚ F) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g, g ∈ Gal N ↔ g ∈ Gal F ∧ r g = 1 := by
  obtain ⟨h, N, fN, k⟩ := z
  obtain ⟨L, fL, e⟩ := fld_of_sub ⟨⟨⟨{g | g ∈ Gal F ∧ r g = 1}, fun a b => ⟨mul_mem a.1 b.1, by
      rw [h _ a.1 _ b.1, a.2, b.2, mul_one]⟩⟩, one_mem _, hom_one h⟩, fun {x} a => ⟨inv_mem a.1, by
      simpa [a.2, hom_one h] using (h _ a.1 _ (inv_mem a.1)).symm⟩⟩ (AutomorphyLiftingStatement.fd_sup fF fN)
    fun g hg => ⟨(mem_Gal_sup.1 hg).1, k g (mem_Gal_sup.1 hg)⟩
  exact ⟨L, fL, fun g => by rw [e]; rfl⟩
theorem aux {l p : ℕ} (hl : l.Prime) (l5 : 5 < l) (hp : p.Prime) : ∃ (m : ℕ) (B : WeierstrassCurve Qb), m.Prime ∧ m ≠ 2 ∧
    p ≠ m ∧ l ≠ m ∧ B.a₁ = 0 ∧ B.a₃ = 0 ∧ ∀ k : Fld, FiniteDimensional ℚ k → IsEllipticCurveOver k B ∧
      HoldsAtPlacesOver l (fun P => ∃ a, GoodAt k B P a) ∧ HoldsAtPlacesOver p fun P => ∃ a, GoodAt k B P a := by
  by_cases p2 : p = 2
  · have g : ∀ (k : Fld) (P : Ideal Zb), P.IsMaximal → ((3 : ℕ) : Zb) ∉ P → ∃ a, GoodAt k ⟨0, 0, 0, 0, 1 / 4⟩ P a := by
      intro k P hP h3
      obtain ⟨O, h⟩ := TeichmullerQuadraticTwisting.exO hP
      have v : O.valuation ((3 : ℕ) : Zb) = 1 :=
        le_antisymm ((O.valuation_le_one_iff _).2 (h _).1) (not_lt.1 fun c => h3 ((h _).2.2 c))
      refine ⟨_, O, ⟨1, 0, 0, 1 / 2⟩, _, h, ⟨k.one_mem, k.zero_mem, k.zero_mem, by simp⟩, ⟨TeichmullerQuadraticTwisting.rdO O, ?_, rfl⟩, rfl⟩
      rw [show (⟨1, 0, 0, 1 / 2⟩ : VariableChange Qb) • (⟨0, 0, 0, 0, 1 / 4⟩ : WeierstrassCurve Qb) = ⟨0, 0, 1, 0, 0⟩ by
        ext <;> norm_num [variableChange_def]]
      refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
      rw [show (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve Qb).Δ = -(((3 : ℕ) : Zb) : Qb) ^ 3 by
        rw [show (((3 : ℕ) : Zb) : Qb) = 3 from map_natCast (algebraMap Zb Qb) 3]; norm_num [Δ, b₂, b₄, b₆, b₈], Valuation.map_neg, map_pow, v, one_pow]
    exact ⟨3, ⟨0, 0, 0, 0, 1 / 4⟩, Nat.prime_three, by omega, by omega, by omega, rfl, rfl, fun k f =>
      ⟨⟨f, by simp, by simp, by simp, by simp, by simp, by norm_num [Δ, b₂, b₄, b₆, b₈]⟩,
        fun P hP m => g k P hP (nm2 hP hl Nat.prime_three (by omega) m),
        fun P hP m => g k P hP (nm2 hP hp Nat.prime_three (by omega) m)⟩⟩
  · refine ⟨if p = 3 then 5 else 3, E₁, by split_ifs <;> norm_num, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, rfl, rfl, fun k f => ⟨⟨f, ?_, ?_, ?_, ?_, ?_, by simp [TeichmullerQuadraticTwisting.E_D]⟩,
        fun P hP m => TeichmullerQuadraticTwisting.good k hP (by simpa using nm2 hP hl Nat.prime_two (by omega) m),
        fun P hP m => TeichmullerQuadraticTwisting.good k hP (by simpa using nm2 hP hp Nat.prime_two p2 m)⟩⟩ <;> simp [E₁]
variable {l : ℕ} [Fact l.Prime] {F : Fld} {E : WeierstrassCurve Qb} {β : (Fin 2 → ZMod l) →+ Pt E} {r : Rep 2 (ZMod l)}
theorem rep (hE : IsEllipticCurveOver F E) (hβ : IsTorsionBasis₂ E l β) : ∃ R : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) R ∧
    (∀ g ∈ Gal F, (R g).val.det = um l (ez l g)) ∧ (∀ g ∈ Gal F, Eqv E β 1 g (R g).val) ∧ ∀ g ∈ Gal (tf F E l), R g = 1 := by
  obtain ⟨hadd, -, -, htf, htl⟩ := L.existenceProperty F E hE
  obtain ⟨⟨e, ρ, hT⟩, hT2⟩ := htl l
  obtain ⟨R, h, d, q⟩ := basis_rep MoretBaillyTheory.torsionBasisReduction_holds hE hadd hT (hT2 e ρ hT).1 hβ
  obtain ⟨f, -, t⟩ := htf l (Fact.out : l.Prime).ne_zero
  have k : ∀ g ∈ Gal (tf F E l), R g = 1 := fun g hg => Units.ext (eqv_unique hβ.1 (q g ((t g).1 hg).1) fun m => by
    simpa [act] using (((t g).1 hg).2 (β m) (by rw [← map_nsmul]; simp [← Nat.cast_smul_eq_nsmul (ZMod l)])).symm)
  exact ⟨R, ⟨h, _, f, fun g hg => k g hg.2⟩, fun g hg => by rw [d, det_reduction_eq_toZMod_det, L.tateDeterminantCyclotomic_holds l F E e ρ hE hT g hg]; rfl, q, k⟩
theorem bas (l : ℕ) [Fact l.Prime] (hE : IsEllipticCurveOver F E) : ∃ β, IsTorsionBasis₂ E l β := by
  obtain ⟨⟨e, ρ, hT⟩, -⟩ := (L.existenceProperty F E hE).2.2.2.2 l
  exact (tate_basis hT (L.existenceProperty F E hE).1).imp fun _ h => h.1
theorem triv (hE : IsEllipticCurveOver F E) {H : Subgroup G} (h : H ≤ Gal (tf F E l)) (k : ∀ g ∈ H, r g = 1) : SEq E β H r :=
  ⟨1, Matrix.det_one, fun g hg m => by
    simpa [act, k g hg] using (((((L.existenceProperty F E hE).2.2.2.1 l (Fact.out : l.Prime).ne_zero).2.2 g).1 (h hg)).2 (β m)
      (by rw [← map_nsmul]; simp [← Nat.cast_smul_eq_nsmul (ZMod l)])).symm⟩
theorem conj (hE : IsEllipticCurveOver F E) (hβ : IsTorsionBasis₂ E l β) (h : IsHom (Gal F) r) (d : ∀ g ∈ Gal F, (r g).val.det = um l (ez l g))
    {P : Ideal Zb} {x : G} (hx : x ∈ Gal F) (s : SEq E β (loc F P) r) : SEq E β (loc F (x • P)) r := by
  obtain ⟨R, -, dR, q, -⟩ := rep hE hβ
  obtain ⟨g, dg, s⟩ := s
  have mu := (L.existenceProperty F E hE).2.1
  refine ⟨(R x).val * g * (r x)⁻¹.val, ?_, fun τ ht m => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, dg, dR x hx, ← d x hx, mul_one, ← Matrix.det_mul]; simp
  have m1 : x⁻¹ * τ * x ∈ Gal F := mul_mem (mul_mem (inv_mem hx) ht.2) hx
  have a := s (x⁻¹ * τ * x) ⟨mem_Dec_smul.1 ht.1, m1⟩ ((r x)⁻¹.val *ᵥ m)
  have b : (r x)⁻¹ * r τ = r (x⁻¹ * τ * x) * (r x)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h _ ht.2 _ hx, inv_mul_eq_iff_eq_mul, ← h _ hx _ m1]; congr 1; group
  have q' : ∀ v, β ((R x).val *ᵥ v) = act E x (β v) := fun v => by simpa [act] using q x hx v
  have c : (r x)⁻¹.val *ᵥ ((r τ).val *ᵥ m) = (r (x⁻¹ * τ * x)).val *ᵥ ((r x)⁻¹.val *ᵥ m) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, b, Units.val_mul]
  simp only [← Matrix.mulVec_mulVec, q', c, a]
  exact (mu _ hx _ m1 _).symm.trans ((congrArg (act E · _) (by group)).trans (mu _ ht.2 _ hx _))
end AuxiliaryCurveSolubleStep
open AuxiliaryCurveSolubleStep
theorem auxiliaryFieldExistsTwoPrimes_holds : AuxiliaryFieldExistsTwoPrimes := by
  intro l p F N N' hl hp lp tF uF fN fN' uN gN rN
  have : NumberField F := { to_finiteDimensional := tF.1 }
  have := tF.2
  obtain ⟨M, fM, le, nm, u⟩ := exists_normal' (AutomorphyLiftingStatement.fd_sup tF.1 fN)
  choose R hR ho using WeilDeligneTheory.exists_over F
  have fin : {v : Pl F | v.asIdeal ∣ Ideal.span {((l * p : ℕ) : 𝓞 F)}}.Finite := Ideal.finite_factors (by
    simpa using ⟨hl.ne_zero, hp.ne_zero⟩)
  let Y : Pl F → Fld := fun v => if (l : 𝓞 F) ∈ v.asIdeal then M else N'
  have gY : ∀ v, GalOver F (Y v) := fun v => by
    simp only [Y]; split_ifs; exacts [nm.over (le_sup_left.trans le), gN]
  have fY : ∀ v, FiniteDimensional ℚ (Y v) := fun v =>
    iteInduction (motive := fun K : Fld => FiniteDimensional ℚ K) (fun _ => fM) fun _ => fN'
  obtain ⟨E, sE, -, lE, rE⟩ := WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂ F F inferInstance (go F) fin.toFinset Finset.univ R Y
    (fun _ => True) fun v _ => ⟨hR v, ho v, (gY v).1, fY v, fun g hg h hh =>
      ⟨(Dec _).mul_mem ((Dec _).mul_mem hg.1 hh.1) ((Dec _).inv_mem hg.1), (gY v).2 g hg.2 h hh.2⟩⟩
  have gE : GalOver F E := WeilDeligneTheory.SolStep.galOver sE
  have key : ∀ (P : Ideal Zb) hP, ((l * p : ℕ) : Zb) ∈ P → loc E P = loc (Y (pl F P hP)) P := fun P hP hl => by
    have := hR (pl F P hP)
    obtain ⟨x, hx, e⟩ := CharactersWithLocalConditions.trans_primes F (R (pl F P hP)) P (ho _)
    have a := lE (pl F P hP) (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 ((nat_mem_under F P _).2 hl)))
    have t : ∀ {K K' : Fld}, GalOver F K → GalOver F K' → loc K (R (pl F P hP)) = loc K' (R (pl F P hP)) →
        loc K P ≤ loc K' P := fun {K K'} b b' a g hg => by
      have : x⁻¹ * g * x ∈ loc K (R (pl F P hP)) :=
        ⟨mem_Dec_smul.1 (e ▸ hg.1), by simpa using b.2 x⁻¹ (inv_mem hx) g hg.2⟩
      rw [a] at this
      exact ⟨hg.1, by simpa [mul_assoc] using b'.2 x hx _ this.2⟩
    exact le_antisymm (t gE (gY _) a) (t (gY _) gE a.symm)
  have kl : HoldsAtPlacesOver l fun P => loc E P = loc M P := fun P hP h =>
    (key P hP (by push_cast; exact P.mul_mem_right _ h)).trans (congrArg (loc · P) (if_pos ((nat_mem_under F P l).2 h)))
  have kp : HoldsAtPlacesOver p fun P => loc E P = loc N' P := fun P hP h => (key P hP (by push_cast; exact P.mul_mem_left _ h)).trans
    (congrArg (loc · P) (if_neg fun c => nm2 hP hp hl lp.symm h ((nat_mem_under F P l).1 c)))
  exact ⟨E, sE, PolarisedDeformation.hf.tr_of sE.2.1 fun c ⟨φ, hc⟩ => (rE _ (Finset.mem_univ _) (IsTotallyReal.isReal _) c ⟨φ, rfl, hc⟩).2 trivial,
    fun P hP h g hg => ((kl P hP h).ge ⟨Ine_le_Dec P hg, u l (unram_sup uF uN) P hP h hg⟩).2,
    fun P hP h g hg => ((kp P hP h).ge ⟨Ine_le_Dec P hg.1, rN P hP h hg⟩).2,
    fun P hP h g hg => Gal_anti (le_sup_right.trans le) ((kl P hP h).le hg).2, fun P hP h g hg => ((kp P hP h).le hg).2⟩
end TotallyRealModularity.AbelianSurfaceAuxiliary
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField WeierstrassCurve MoretBaillyTheory MoretBaillyTheory.WeierstrassNormalFormTorsion MoretBaillyTheory.TorsionBasisGaloisMatrices
open EllipticTateModule TotallyRealModularity.PotentialModularityFields₂ TotallyRealModularity.SolubleFieldChebotarev TotallyRealModularity.AbelianSurfaceAuxiliary.AuxiliaryCurveSolubleStep
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary
theorem curveP : CurveP := by
  refine ⟨5, fun l _ p F r l5 hp lp tF uF z d ⟨N', fN', uN', pp⟩ ur => ?_⟩
  have hl : l.Prime := Fact.out
  obtain ⟨N, fN, uN, hG⟩ := P.glob l l5.le
  obtain ⟨m, B, hm, m2, pm, lm, b1, b3, hB⟩ := aux hl l5 hp
  have := Fact.mk hm
  obtain ⟨F₁, s1, t1, u1, r1, l1, -⟩ := auxiliaryFieldExistsTwoPrimes_holds l p F _ F hl hp lp tF uF (AutomorphyLiftingStatement.fd_sup fN fN') tF.1 (unram_sup uN uN') (go F)
    fun _ _ _ => inf_le_right
  have a1 := Gal_anti s1.1
  obtain ⟨oB, gl, gp⟩ := hB F₁ t1.1
  have fz : ∀ {n : ℕ} {k K : Fld} {r : Rep 2 (ZMod n)}, k ≤ K → IsOpenKernelHom (Gal k) r → IsOpenKernelHom (Gal K) r := fun h ⟨a, N, b, c⟩ =>
    ⟨fun x hx y hy => a x (Gal_anti h hx) y (Gal_anti h hy), N, b, fun g hg => c g ⟨Gal_anti h hg.1, hg.2⟩⟩
  have z1 := fz s1.1 z
  obtain ⟨S, s, sn, -, sc, se⟩ := exists_prime_orbit_representatives t1.1 ∅ hl
  obtain ⟨E, β, oE, e1, e3, hβ, hE⟩ := hG F₁ r S t1 u1 sn se fun P hP => by
    obtain ⟨a, b⟩ := (s P hP).resolve_left (by simp)
    exact ⟨a, .inl ⟨b, (l1 P a b).trans Gal_sup_le_left,
      pp P a b F₁ s1.1 t1.1 (u1 P a b) ((l1 P a b).trans Gal_sup_le_right)⟩⟩
  have hE' : HoldsAtPlacesOver l fun P => (∃ a, GoodAt F₁ E P a) ∧ SEq E β (loc F₁ P) r := fun P a b => by
    obtain ⟨x, hx, Q, hQ, rfl⟩ := sc P a b
    obtain ⟨⟨c, g⟩, q⟩ := hE Q hQ
    exact ⟨⟨c, ((L.goodReductionBasics₂ F₁ E oE).2 Q c ((s Q hQ).resolve_left (by simp)).1 g).2.1 x hx⟩,
      conj oE hβ z1.1 (fun g hg => d g (a1 hg)) hx q⟩
  have ft : ∀ {W} {n : ℕ}, IsEllipticCurveOver F₁ W → n.Prime → FiniteDimensional ℚ (tf F₁ W n) := fun o h =>
    ((L.existenceProperty F₁ _ o).2.2.2.1 _ h.ne_zero).1
  obtain ⟨K, fK, hK⟩ := kf z1 t1.1
  obtain ⟨Z, fZ, gZ, lZ, -, rZ⟩ := cl (F := F₁) (K := K ⊔ (tf F₁ B l ⊔ tf F₁ B m))
    (le_sup_of_le_right (le_sup_of_le_left le_sup_left)) (AutomorphyLiftingStatement.fd_sup fK (AutomorphyLiftingStatement.fd_sup (ft oB hl) (ft oB hm)))
  obtain ⟨F₂, s2, t2, u2, r2, l2, p2⟩ := auxiliaryFieldExistsTwoPrimes_holds l p F₁ _ Z hl hp lp t1 u1 (AutomorphyLiftingStatement.fd_sup (ft oE hm) (ft oB hm)) fZ
    (fun P a b g hg => mem_Gal_sup.2 ⟨torsionField_relativelyUnramified oE hm hl lm (fun P a b => (hE' P a b).1) P a b ⟨hg, u1 P a b hg⟩,
      torsionField_relativelyUnramified oB hm hl lm gl P a b ⟨hg, u1 P a b hg⟩⟩) gZ
    (rZ p fun P a b g hg => mem_Gal_sup.2 ⟨(hK g).2 ⟨hg.2, ur P a b g ⟨hg.1, a1 hg.2⟩⟩,
      mem_Gal_sup.2 ⟨torsionField_relativelyUnramified oB hl hp lp.symm gp P a b hg, torsionField_relativelyUnramified oB hm hp pm gp P a b hg⟩⟩)
  have a2 := Gal_anti s2.1
  obtain ⟨β', hβ'⟩ := bas m oE
  obtain ⟨γ, hγ⟩ := bas m oB
  obtain ⟨R, zR, dR, qR, -⟩ := rep oE hβ
  obtain ⟨R', zR', dR', qR', -⟩ := rep oE hβ'
  obtain ⟨r', z', d', -, k'⟩ := rep oB hγ
  obtain ⟨S₀, s0, -, -, c0, -⟩ := exists_prime_orbit_representatives t2.1 ∅ hp
  obtain ⟨T, s, sn, c1, c2, -⟩ := exists_prime_orbit_representatives t2.1 S₀ hl
  have up : ∀ {k K : Fld} {W P}, IsEllipticCurveOver k W → k ≤ K → TR K → P.IsMaximal → (∃ a, GoodAt k W P a) → ∃ a, GoodAt K W P a :=
    fun o h t a ⟨c, g⟩ => (((L.goodReductionBasics₂ _ _ o).2 _ c a g).2.2.2 _ h t.1).1
  obtain ⟨F', A, g', t', oA, hA, ⟨α, hα, qα⟩, -⟩ := MoretBaillyTheory.yq l m F₂ E r r' β β' T (fun P => if (l : Zb) ∈ P then E else B)
    hl hm (by omega) m2 lm t2 (definedOver_of_le₃ oE s2.1 t2.1) e1 e3 (fz s2.1 z1) (fz s2.1 z') hβ hβ'
    (fun g hg M h => by rw [eqv_unique hβ.1 h (qR g (a2 hg)), dR g (a2 hg), d g (a1 (a2 hg))]; rfl)
    (fun g hg M h => by rw [eqv_unique hβ'.1 h (qR' g (a2 hg)), dR' g (a2 hg), d' g (a2 hg)])
    (fun c h hc => ⟨conj_equiv_at_complexConjugation (by omega) zR.1 z1.1 dR (fun g hg => d g (a1 hg)) (a2 h) hc (qR c (a2 h)),
      conj_equiv_at_complexConjugation m2 zR'.1 z'.1 dR' d' (a2 h) hc (qR' c (a2 h))⟩) sn fun P hP => by
      rcases s P hP with h | ⟨a, b⟩
      · obtain ⟨a, b⟩ := (s0 P h).resolve_left (by simp)
        have w := fun g hg => mem_Gal_sup.1 (Gal_anti lZ (p2 P a b (x := g) hg))
        rw [if_neg (nm2 a hp hl lp.symm b)]
        exact ⟨a, definedOver_of_le₃ oB s2.1 t2.1, b1, b3, up oB s2.1 t2 a (gp P a b), .inr ⟨fun _ _ => AuxiliaryCurveSolubleStep.triv oB
          (fun g hg => (mem_Gal_sup.1 (w g hg).2).1) fun g hg => ((hK g).1 (w g hg).1).2, fun _ _ => AuxiliaryCurveSolubleStep.triv oB
          (fun g hg => (mem_Gal_sup.1 (w g hg).2).2) fun g hg => k' g (mem_Gal_sup.1 (w g hg).2).2⟩⟩
      · obtain ⟨c, g, h1, h2⟩ := hE' P a b
        rw [if_pos b]
        exact ⟨a, definedOver_of_le₃ oE s2.1 t2.1, e1, e3, up oE s2.1 t2 a c, .inl ⟨rfl, ⟨g, h1, fun x hx => h2 x ⟨hx.1, a2 hx.2⟩⟩,
          AuxiliaryCurveSolubleStep.triv oE ((l2 P a b).trans Gal_sup_le_left) fun g hg => k' g (mem_Gal_sup.1 (l2 P a b hg)).2⟩⟩
  have Al : HoldsAtPlacesOver l fun P => loc F₂ P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a := fun P a b => by
    obtain ⟨x, hx, Q, hQ, rfl⟩ := c2 P a b
    exact hA Q hQ x hx
  have Ap : HoldsAtPlacesOver p fun P => loc F₂ P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a := fun P a b => by
    obtain ⟨x, hx, Q, hQ, rfl⟩ := c0 P a b
    obtain ⟨y, hy, Q', hQ', rfl⟩ := c1 Q hQ
    exact smul_smul x y Q' ▸ hA Q' hQ' _ (mul_mem hx hy)
  obtain ⟨k, fk, gk, lk, tk, rk⟩ := cl (s1.1.trans (s2.1.trans g'.1)) t'.1
  have ok := definedOver_of_le₃ oA lk fk
  exact ⟨k, A, gk, tk t', fun P a b g hg => rk l (fun P a b g hg => (Al P a b).1 ⟨Ine_le_Dec P hg.1, u2 P a b hg.1⟩) P a b
      ⟨hg, uF P a b hg⟩, rk p fun P a b g hg => (Ap P a b).1 ⟨Ine_le_Dec P hg.1, r2 P a b ⟨hg.1, r1 P a b hg⟩⟩, ok,
    torIso_of MoretBaillyTheory.torsionBasisReduction_holds ok (L.existenceProperty k A ok).1 ⟨α, hα, fun g hg => qα g (Gal_anti lk hg)⟩,
    fun P a b => up oA lk (tk t') a (Al P a b).2, fun P a b => up oA lk (tk t') a (Ap P a b).2⟩
end TotallyRealModularity.AbelianSurfaceAuxiliary
end
end
