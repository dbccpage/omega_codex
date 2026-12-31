import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualSystem
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem
variable {l : ℕ} [Fact l.Prime]

theorem tr_ne {K : Type} [Field K] (h : GL (Fin 2) K) (ho : (h ^ 2).val.trace ^ 2 ≠ 4 * (h ^ 2).val.det) :
    h.val.trace ≠ 0 := fun t0 => ho (by
  rw [Units.val_pow_eq_pow_val, ps_tr, Matrix.det_pow, t0]
  simp only [ps]
  ring)

theorem card_img {k : Fld} {r : G → GL (Fin 2) (ZMod l)} (h : IsHom (Gal k) r) {H : Subgroup G} (hH : H ≤ Gal k) :
    Nat.card (r '' (H : Set G)) ∣ Nat.card (img h) := by
  let J : Subgroup (GL (Fin 2) (ZMod l)) :=
    { carrier := r '' (H : Set G)
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, h a (hH ha) b (hH hb)⟩
      one_mem' := ⟨1, one_mem _, r_one h⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, eq_inv_of_mul_eq_one_left (by
          rw [← h _ (hH (inv_mem ha)) _ (hH ha), inv_mul_cancel, r_one h])⟩ }
  have hJ : J ≤ img h := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, hH ha, rfl⟩
  exact Subgroup.card_dvd_of_le hJ

variable {u : ℕ} {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}

theorem md_eq_one_of_mem_inertia (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) {P : Ideal Zb} (hP : P.IsMaximal) (ho : Off B P) (hl : (l : Zb) ∉ P)
    {g : G} (hg : g ∈ Ine P ⊓ Gal k) : md ρ g = 1 := by
  show Matrix.GeneralLinearGroup.map _ _ = 1
  rw [(mb.frob P hP ho hl).1 g hg, map_one]

theorem exK (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) (hfd : FiniteDimensional ℚ k) (hmd : IsHom (Gal k) (md ρ))
    {H₀ : Subgroup (GL (Fin 2) (ZMod l))} (h2 : H₀.relIndex (img hmd) = 2)
    (hle : H₀ ≤ img hmd) (htr : ∀ h ∈ img hmd, h ∉ H₀ → h.val.trace = 0)
    (hin : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ x ∈ Ine P, md ρ x ∈ H₀) :
    ∃ K : Fld, IsQuadraticExtensionFld k K ∧ k.relfinrank K = 2 ∧ (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) ∧
      ∀ g ∈ Gal k, g ∉ Gal K → (md ρ g).val.trace = 0 := by
  have hinv : ∀ g ∈ Gal k, md ρ g⁻¹ = (md ρ g)⁻¹ := fun g hg => eq_inv_of_mul_eq_one_left (by
    rw [← hmd _ (inv_mem hg) _ hg, inv_mul_cancel, r_one hmd])
  let S : Subgroup G :=
    { carrier := {g | g ∈ Gal k ∧ md ρ g ∈ H₀}
      mul_mem' := fun {x y} a b => ⟨mul_mem a.1 b.1, by rw [hmd x a.1 y b.1]; exact mul_mem a.2 b.2⟩
      one_mem' := ⟨one_mem _, by rw [r_one hmd]; exact one_mem _⟩
      inv_mem' := fun {x} a => ⟨inv_mem a.1, by rw [hinv x a.1]; exact inv_mem a.2⟩ }
  obtain ⟨N, hN, hr⟩ := exists_finite_md_eq_one₂ (hom_of mb.rep) (cont_of mb.rep)
  have fd2 : FiniteDimensional ℚ (N ⊔ k : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨K, hK, e⟩ := fld_of_sub (N := N ⊔ k) S fd2 fun g hg => by
    have g1 : g ∈ Gal k := Gal_anti le_sup_right hg
    refine ⟨g1, ?_⟩
    rw [hr g ⟨g1, Gal_anti le_sup_left hg⟩]; exact one_mem _
  have hk : k ≤ K := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (e.le hg).1 x hx
  have hmem : ∀ g, g ∈ Gal K ↔ g ∈ Gal k ∧ md ρ g ∈ H₀ := fun g => by rw [e]; rfl
  have hi : ∀ g ∈ Gal k, md ρ g ∈ img hmd := fun g hg => ⟨g, hg, rfl⟩
  have h2' : (H₀.subgroupOf (img hmd)).index = 2 := h2
  have two : ∀ g ∈ Gal k, ∀ y ∈ Gal k, g ∉ Gal K → y ∉ Gal K → g * y ∈ Gal K := fun g hg y hy a b => by
    have a' : md ρ g ∉ H₀ := fun c => a ((hmem g).2 ⟨hg, c⟩)
    have b' : md ρ y ∉ H₀ := fun c => b ((hmem y).2 ⟨hy, c⟩)
    have := (Subgroup.mul_mem_iff_of_index_two h2' (a := ⟨_, hi g hg⟩) (b := ⟨_, hi y hy⟩)).2
      (by simp only [Subgroup.mem_subgroupOf]; exact iff_of_false a' b')
    rw [Subgroup.mem_subgroupOf] at this
    refine (hmem _).2 ⟨mul_mem hg hy, ?_⟩
    rw [hmd g hg y hy]
    exact this
  have ne : ∃ s ∈ Gal k, s ∉ Gal K := by
    obtain ⟨⟨_, g, hg, rfl⟩, hx⟩ := Subgroup.index_eq_two_iff.1 h2'
    have := hx 1
    simp only [one_mul, one_mem] at this
    rcases this with ⟨-, c⟩ | ⟨-, c⟩
    · exact absurd trivial c
    · exact ⟨g, hg, fun d => c (Subgroup.mem_subgroupOf.2 ((hmem g).1 d).2)⟩
  have qd : IsQuadraticExtensionFld k K := ⟨hk, hK, two, ne⟩
  refine ⟨K, qd, ?_, fun P hP ho g hg => ?_, fun g hg h => htr _ (hi g hg) fun c => h ((hmem g).2 ⟨hg, c⟩)⟩
  · have := hK
    have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
    rw [(relfinrank_eq hk).1]
    exact StableLatticeIwasawa.relIndex_gal_eq_two qd
  · refine (hmem g).2 ⟨hg.2, ?_⟩
    by_cases hl : (l : Zb) ∈ P
    · exact hin P hP hl g hg.1
    · rw [md_eq_one_of_mem_inertia mb hP ho hl hg]; exact one_mem _

theorem false_of_dihedral_trace_zero (hI : EllipticTateModule.T.AbelianInertiaImages) {K : Fld} (hfd : FiniteDimensional ℚ k) (hM : FiniteDimensional ℚ M)
    (ha : ∀ P, IsIntegral ℤ (a P)) (hK : FiniteDimensional ℚ K)
    (hD : ¬ ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc k P ≤ Gal K → a P = 0) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]), b < l → CrystallineSystemMemberOddWeight u k M a B lam ρ →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → (md ρ g).val.trace = 0) → False := by
  have : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := hM }
  simp only [not_forall] at hD
  obtain ⟨P, hP, ho, hnl, a0⟩ := hD
  obtain ⟨b, hb⟩ := nat_bound hP
  obtain ⟨b', hb'⟩ := avoid0 (fun σ : M →+* ℂ => σ (a P)) (fun σ => (map_ne_zero σ).2 a0)
    fun σ => (ha P).map σ.toIntAlgHom
  refine ⟨b + b', fun l _ lam ρ hl mb hu had => ?_⟩
  have hlP := hb l Fact.out (by omega)
  obtain ⟨g, hg, hgK⟩ := SetLike.not_le_iff_exists.1 hnl
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P hfd hP
  obtain ⟨-, h4⟩ := hI.2.2.2 k K P φ hfd hK hP hφ
  obtain ⟨m, i, h, hi, hh, rfl⟩ := h4 g hg
  have hφK : φ ∉ Gal K := fun hc =>
    hgK (mul_mem (mul_mem (pow_mem hc m) (hu P hP ho hi)) hh)
  have hK' : φ⁻¹ ∉ Gal K := fun c => hφK (by simpa using inv_mem c)
  have t := had _ (inv_mem hφ.1) hK'
  rw [trace_md] at t
  obtain ⟨j⟩ := ex_j l
  exact hb' l (by omega) j _ (j.comp lam) (congrArg j ((mb.frob P hP ho hlP).2 φ hφ)) t

theorem bigImageParallelWeight_of_dickson (hD : DicksonTrichotomy) (hIn : CrystallineInertiaParallelWeight) : BigImageParallelWeight := by
  intro u k M N a B b u0 hTR hM hN hint hpure hnD hex
  have hI := EllipticTateModule.ine
  have hfd := hTR.1
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  obtain ⟨h, h0, hprin⟩ := principal' k hfd
  let W : ℕ := 4 * ∏ p ∈ B.filter Nat.Prime, p
  have W0 : 0 < W := Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos)
  have hW : ∀ p ∈ B, p.Prime → 4 * p ∣ W := fun p hp pp =>
    mul_dvd_mul_left 4 (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, pp⟩))
  have fdW := DworkFamily.M.MonodromyTraceIdentity.fd_cyc W0
  obtain ⟨c, hc⟩ := (EllipticTateModule.sel (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)).1 ((N ⊔ (k ⊔ M)) ⊔ cyc W) B
    (fd_sup (fd_sup hN (fd_sup hfd hM)) fdW)
  have spl : ∀ l, SplC l ((N ⊔ (k ⊔ M)) ⊔ cyc W) → SplC l N ∧ SplC l k ∧ SplC l M ∧ SplC l (cyc W) := fun l s =>
    ⟨fun P a b => (s P a b).trans (Gal_anti (le_sup_left.trans le_sup_left)),
      fun P a b => (s P a b).trans (Gal_anti ((le_sup_left.trans le_sup_right).trans le_sup_left)),
      fun P a b => (s P a b).trans (Gal_anti ((le_sup_right.trans le_sup_right).trans le_sup_left)),
      fun P a b => (s P a b).trans (Gal_anti le_sup_right)⟩
  obtain ⟨n, n0, hMB⟩ := bound k hfd B (c + 1)
  have hm0 : 0 < 2 * n * h := by positivity
  obtain ⟨C, hC⟩ := hIn u (max (2 * n * h) 5) u0
  have hOrd := fun (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]) (hl : C < l) (s : SplC l k)
      (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) (P : Ideal Zb) (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) =>
    hC l k P ρ hl hfd hP hlP (s P hP hlP) ⟨fun x hx y hy => mb.rep.1 x hx.2 y hy.2, mb.rep.2.mono fun x hx => hx.2⟩
      (mb.cr P hP hlP).1 (mb.cr P hP hlP).2
  obtain ⟨P₀, hP₀, off₀, hne₀⟩ : ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧
      ps (a P) ((normOfPlaceUnder k P ^ u : ℕ) : M) (2 * n * h) ^ 2 ≠ 4 * ((normOfPlaceUnder k P ^ u : ℕ) : M) ^ (2 * n * h) := by
    obtain ⟨l, hl, hlb, hsp, -⟩ := hc (b + C)
    have fl : Fact l.Prime := ⟨hl⟩
    obtain ⟨s1, s2, s3, -⟩ := spl l hsp
    obtain ⟨lam⟩ := ex_lam hM s3
    obtain ⟨ρ, mb⟩ := hex l lam (by omega) s1
    obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over hl
    obtain ⟨⟨g, hg, ho, -⟩, -⟩ := hOrd l fl lam ρ (by omega) s2 mb P hP hlP
    exact ex_P hfd mb ((Ine_le_Dec P).trans (s2 P hP hlP) hg) (ho _ hm0 (le_max_left _ _))
  obtain ⟨π, hspan⟩ := hprin (P₀.under (𝓞 k)) (by
    have := (WeilDeligneTheory.ptP k inferInstance P₀ hP₀).ov
    exact this ▸ (WeilDeligneTheory.ptP k inferInstance P₀ hP₀).v.ne_bot)
  obtain ⟨ba, hba⟩ := ResidualImagePowerSums.avoid k M hTR hM π (2 * n * u) (normOfPlaceUnder k P₀ ^ u) (2 * n * h) (a P₀) (hint _)
    (fun σ α e => by
      have := hpure P₀ hP₀ off₀ σ α (by push_cast at e; exact e)
      rw [this, Nat.cast_pow, show ((normOfPlaceUnder k P₀ : ℝ)) ^ u = (√(normOfPlaceUnder k P₀) ^ u) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)], Real.sqrt_sq (by positivity)]) hne₀
  obtain ⟨NK, hNK, hher⟩ := WeilDeligneTheory.hermite k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, IsQuadraticExtensionFld k K →
      ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]), b' < l → CrystallineSystemMemberOddWeight u k M a B lam ρ →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → (md ρ g).val.trace = 0) → False := fun K => by
    by_cases h : IsQuadraticExtensionFld k K
    · obtain ⟨b', hb'⟩ := false_of_dihedral_trace_zero (u := u) hI hfd hM hint h.fd fun x => hnD ⟨K, h, B, x⟩
      exact ⟨b', fun _ => hb'⟩
    · exact ⟨0, fun a1 => (h a1).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  obtain ⟨b0, hb0⟩ := nat_bound hP₀
  obtain ⟨l, hl, hlb, hsp, hcl⟩ := hc (b + C + 7 + ba + bm + b0 + W)
  have fl : Fact l.Prime := ⟨hl⟩
  obtain ⟨hspN, hspk, s3, s4⟩ := spl l hsp
  obtain ⟨lam⟩ := ex_lam hM s3
  refine ⟨l, fl, lam, by omega, hspN, fun ρ mb s hs => ?_⟩
  have hWl : W ∣ l - 1 := dvd_sub_one_of_splC_cyc s4 W0 fun d => by
    have := Nat.le_of_dvd W0 d
    omega
  have hc2 : ∀ p ∈ B, p.Prime → ¬ p ^ (c + 1) ∣ l ^ 2 - 1 := fun p hp pp =>
    not_dvd2 pp hl.one_lt ((hW p hp pp).trans hWl) (hcl p hp pp)
  have hmd := isHom_md (hom_of mb.rep)
  obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over hl
  have hO := hOrd l fl lam ρ (by omega) hspk mb
  obtain ⟨⟨g₀, hg₀, ho₀, -⟩, -⟩ := hO P hP hlP
  have hIk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k := fun P x y =>
    (Ine_le_Dec P).trans (hspk P x y)
  rcases hD l (zmodCastToCharField l) (img hmd) (by omega)
    ⟨md ρ g₀, ⟨g₀, hIk P hP hlP hg₀, rfl⟩, fun i i0 i5 => ho₀ i i0 (i5.trans (le_max_right _ _))⟩ with hi | hX | dd
  · obtain ⟨g, hg, e⟩ := hi s hs
    exact ⟨g, hg, e⟩
  · exfalso
    obtain ⟨X, hX⟩ := hX
    have st : ∀ g ∈ Gal k, (cj X (md ρ g)).val 1 0 = 0 := fun g hg => hX _ ⟨g, hg, rfl⟩
    exact noB hI EllipticTateModule.rec mb hfd hspk rfl hP₀ off₀ (hb0 l hl (by omega)) hspan (hba l (by omega) lam) hMB hc2 X st
      fun P hP hlP g hg => (hO P hP hlP).2 X (fun x hx => by rw [red_zR_eq_map_jz]; exact st x hx.2) g hg
  · exfalso
    obtain ⟨hnl, H₀, hle, h2, htr, hin2⟩ := dd
    have hin : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ x ∈ Ine P, md ρ x ∈ H₀ := fun P hP hlP x hx => by
      obtain ⟨⟨g₁, hg₁, ho, hpw⟩, -⟩ := hO P hP hlP
      have t := tr_ne _ (ho 2 two_pos ((by norm_num : 2 ≤ 5).trans (le_max_right _ _)))
      have gH := hin2 _ ⟨g₁, hIk P hP hlP hg₁, rfl⟩ t
      obtain ⟨j, e⟩ := hpw (fun d => hnl (d.trans (card_img hmd (hIk P hP hlP)))) x hx
      rw [e]
      exact pow_mem gH j
    obtain ⟨K, qK, k2, hun, had⟩ := exK mb hfd hmd h2 hle htr hin
    have hKN : K ≤ NK := hher K qK.fd qK.le k2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K qK l lam ρ (by omega) mb hun had
end TotallyRealModularity.ResidualCompatibleSystem
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence TotallyRealModularity.G
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem
variable {l : ℕ} [Fact l.Prime]

theorem lift_gl {K L : Type} [Field K] [Field L] (f : K →+* L) (X : GL (Fin 2) L)
    (h : ∀ i j, X.val i j ∈ f.range) : ∃ x : GL (Fin 2) K, Matrix.GeneralLinearGroup.map f x = X := by
  choose A hA using h
  let M : Matrix (Fin 2) (Fin 2) K := A
  have e : M.map f = X.val := by ext i j; exact hA i j
  have d : M.det ≠ 0 := fun h0 => by
    have := RingHom.map_det f M
    have e2 : (f.mapMatrix M).det = X.val.det := by
      rw [show f.mapMatrix M = X.val from e]
    rw [h0, map_zero, e2] at this
    exact (Matrix.GeneralLinearGroup.det X).ne_zero (by simpa using this.symm)
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M d, Units.ext e⟩

theorem bot_range {x : kl l} (h : x ∈ (⊥ : Subfield (kl l))) : x ∈ (zmodCastToCharField l).range :=
  (bot_le : (⊥ : Subfield (kl l)) ≤ (zmodCastToCharField l).fieldRange) h

theorem jz_mem_primeField (z : ZMod l) : zmodCastToCharField l z ∈ (⊥ : Subfield (kl l)) := by
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact natCast_mem _ _

def jq (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ql l := (algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom

theorem jq_injective : Function.Injective (jq l) := fun a b e =>
  Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective e)

theorem ext_eq (r : G → GL (Fin 2) ℤ_[l]) (g : G) : FontaineMazurStatements.ext r g = Matrix.GeneralLinearGroup.map (jq l) (r g) := rfl

theorem gen_ext (r : G → GL (Fin 2) ℤ_[l]) : gen (repOverIntegralClosure r) = FontaineMazurStatements.ext r :=
  funext fun g => Units.ext (Matrix.ext fun i j => rfl)

theorem adjoin_eta_dense_ext (r : G → GL (Fin 2) ℤ_[l]) : AutomorphyLifting.LiftingStatements.gen (repOverIntegralClosure r) = FontaineMazurStatements.ext r :=
  funext fun g => Units.ext (Matrix.ext fun i j => rfl)

theorem ext_tr (r : G → GL (Fin 2) ℤ_[l]) (g : G) : (FontaineMazurStatements.ext r g).val.trace = jq l (r g).val.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl

theorem ext_det (r : G → GL (Fin 2) ℤ_[l]) (g : G) : (FontaineMazurStatements.ext r g).val.det = jq l (r g).val.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]; rfl

theorem generalLinearGroup_map_jq_injective : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) (jq l)) := fun a b e =>
  Units.ext (Matrix.ext fun i j => jq_injective (by
    have : (Matrix.GeneralLinearGroup.map (n := Fin 2) (jq l) a).val i j =
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (jq l) b).val i j := by rw [e]
    exact this))

theorem map_det' {A C : Type} [CommRing A] [CommRing C] (f : A →+* C) (x : GL (Fin 2) A) :
    (Matrix.GeneralLinearGroup.map f x).val.det = f x.val.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]; rfl

def IsSystemMemberAtPrime (u : ℕ) (F M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l]) (r : G → GL (Fin 2) ℤ_[l]) : Prop :=
  DworkFamily.St.IsRep F (FontaineMazurStatements.ext r) ∧ (∀ g ∈ DworkFamily.St.Gal F, (FontaineMazurStatements.ext r g).val.det * DworkFamily.St.eps l g ^ u = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → (l : Zb) ∉ P → (∀ g ∈ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal F, r g = 1) ∧
      ∀ s, DworkFamily.St.IsFrob F P s → (FontaineMazurStatements.ext r s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P))) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r '' (DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal F : Subgroup DworkFamily.St.AbsGaloisRat)).Finite) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, DworkFamily.St.Ind j P →
      DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) ∧
      DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) ∧
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) 1 {0, (u : ℤ)}

variable {u : ℕ} {F M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {r : G → GL (Fin 2) ℤ_[l]}

theorem rep_of (h : IsSystemMemberAtPrime u F M a B lam r) : IsRep (Gal F) (repOverIntegralClosure r) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · have e : r (x * y) = r x * r y := generalLinearGroup_map_jq_injective (by rw [map_mul]; exact h.1.1 x hx y hy)
    show Matrix.GeneralLinearGroup.map _ _ = _
    rw [e, map_mul]; rfl
  · rw [gen_ext]; exact h.1.2

theorem crystallineSystemMemberOddWeight_of_Sy (h : IsSystemMemberAtPrime u F M a B lam r) (fd : FiniteDimensional ℚ F) : CrystallineSystemMemberOddWeight u F M a B lam r := by
  refine ⟨rep_of h, fun g hg => jq_injective ?_, fun P hP off hl => ⟨(h.2.2.1 P hP off hl).1, fun φ hφ =>
    (algebraMap ℚ_[l] (Ql l)).injective ((ext_tr r _).symm.trans ((h.2.2.1 P hP off hl).2 φ hφ))⟩, fun P hP hl => ?_⟩
  · rw [map_mul, map_pow, map_one, ← ext_det]; exact h.2.1 g hg
  · have hloc : PadicHodge.Loc l F P (repOverIntegralClosure r) := ⟨fd, hP, hl, fun x hx y hy => (rep_of h).1 x hx.2 y hy.2,
      (rep_of h).2.mono fun x hx => hx.2⟩
    have e : ∀ j, PadicHodge.localPullbackRep j (repOverIntegralClosure r) = DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r) := fun j => funext fun γ => congrFun (gen_ext r) _
    refine ⟨⟨hloc, fun j hj => ?_⟩, hloc, fun j hj => ?_⟩
    · rw [e]; exact (h.2.2.2.2 P hP hl j hj).1
    · rw [e]; exact (h.2.2.2.2 P hP hl j hj).2

theorem geom_of (hu : Odd u) [NumberField F] [IsTotallyReal F] (h : IsSystemMemberAtPrime u F M a B lam r) : FontaineMazurStatements.IsGeometricParallelWeight u F (repOverIntegralClosure r) := by
  have fdF : FiniteDimensional ℚ F := inferInstance
  have trF : TR F := ⟨fdF, inferInstance⟩
  refine ⟨by rw [adjoin_eta_dense_ext]; exact h.1, ⟨insert l B, fun P hP off g hg => ?_⟩, fun c hc => ?_,
    ⟨1, one_pos, fun g hg => ?_⟩, fun P hP hl => ?_, fun P hP hl =>
      ⟨⟨F, le_rfl, fdF, fun j hj => ?_⟩, fun j hj => ?_⟩⟩
  · have o1 : Off B P := fun p hp pp => off p (Finset.mem_insert_of_mem hp) pp
    have o2 : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) Fact.out
    show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [(h.2.2.1 P hP o1 o2).1 g hg, map_one]
  · have hm : c ∈ Gal F := EllipticTateModule.ComplexConjugationCMFields.complexConjugation_mem_gal_of_totallyReal trF hc
    have d := h.2.1 c hm
    have e : DworkFamily.St.eps l c = -1 := AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc
    rw [e, hu.neg_one_pow] at d
    rw [adjoin_eta_dense_ext]
    linear_combination -d
  · rw [adjoin_eta_dense_ext, pow_one]; exact h.2.1 g hg
  · have := (h.2.2.2.1 P hP hl).image (Matrix.GeneralLinearGroup.map (zO l))
    rwa [Set.image_image] at this
  · rw [adjoin_eta_dense_ext]; exact (h.2.2.2.2 P hP hl j hj).1
  · rw [adjoin_eta_dense_ext]; exact (h.2.2.2.2 P hP hl j hj).2

theorem large_of (h : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal F, md r g = s) :
    FontaineMazurStatements.HasLargeImageOverPrimeField F (AutomorphyLifting.LiftingStatements.red (repOverIntegralClosure r)) := by
  have rd : ∀ g, AutomorphyLifting.LiftingStatements.red (repOverIntegralClosure r) g = Matrix.GeneralLinearGroup.map (zmodCastToCharField l) (md r g) := red_zR_eq_map_jz r
  refine ⟨1, fun g _ i j => ?_, fun s hs hb => ?_⟩
  · rw [inv_one, one_mul, mul_one, rd]; exact jz_mem_primeField _
  · obtain ⟨x, hx⟩ := lift_gl (zmodCastToCharField l) s fun i j => bot_range (hb i j)
    have dx : x.val.det = 1 := (zmodCastToCharField l).injective (by rw [← map_det', hx, hs, map_one])
    obtain ⟨g, hg, e⟩ := h x dx
    exact ⟨g, hg, by rw [inv_one, one_mul, mul_one, rd, e, hx]⟩

theorem sysOf (hF : FontaineMazurStatements.FontaineMazurParallelWeight) (BU : BigImageParallelWeight) : FontaineMazurStatements.CompatibleSystemModularityParallel := by
  intro u F M N _ _ _ _ a B b hu hint hpure hnot hsys σ
  have fdF : FiniteDimensional ℚ F := inferInstance
  have trF : TR F := ⟨fdF, inferInstance⟩
  have sys : ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ r, IsSystemMemberAtPrime u F M a B lam r :=
    fun l _ lam hl sp => hsys l lam hl sp
  obtain ⟨l, fl, lam, hb, sN, full⟩ := BU u F M N a B (max (max b 7) u) hu.pos trF inferInstance inferInstance hint hpure
    (fun ⟨K, q, B', h⟩ => hnot ⟨K, q.le, by
      have := q.fd
      exact (relfinrank_eq q.le).1.trans (StableLatticeIwasawa.relIndex_gal_eq_two q), B', h⟩) fun l _ lam hl sp => by
      obtain ⟨r, h⟩ := sys l lam (by omega) sp
      exact ⟨r, crystallineSystemMemberOddWeight_of_Sy h fdF⟩
  have h7 : 7 < l := by omega
  have hbl : b < l := by omega
  have hul : u < l := by omega
  obtain ⟨r, sy⟩ := sys l lam hbl sN
  have mb := crystallineSystemMemberOddWeight_of_Sy sy fdF
  have fu := full r mb
  have hlu : ¬ l ∣ u := fun d => by
    have := Nat.le_of_dvd hu.pos d
    omega
  obtain ⟨ι₀⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨θ, hθ⟩ := AutomorphicRepresentationsGL.aut_ext (ι₀.toRingHom.comp ((algebraMap ℚ_[l] (Ql l)).comp lam)) σ
  obtain ⟨φ, cusp, inf, B', hB'⟩ := hF l u F (ι₀.trans θ) (repOverIntegralClosure r) h7.le hu hlu (geom_of hu sy) (large_of fu)
  refine ⟨φ, cusp, inf, insert l (B' ∪ B), fun P v hP off hv => ?_⟩
  have oB' : Off B' P := fun p hp pp => off p (by simp [hp]) pp
  have oB : Off B P := fun p hp pp => off p (by simp [hp]) pp
  have hl : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) fl.out
  obtain ⟨A, sat, hcp⟩ := hB' P v hP oB' hv
  obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.1 sat.1
  refine ⟨α, β, sat, ?_⟩
  obtain ⟨s, hs⟩ := EllipticTateModule.ine.2.2.1 F P fdF hP
  have c := hcp s hs
  have et : (AutomorphyLifting.LiftingStatements.gen (repOverIntegralClosure r) s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P)) := by
    rw [adjoin_eta_dense_ext]; exact (sy.2.2.1 P hP oB hl).2 s hs
  have ed : (AutomorphyLifting.LiftingStatements.gen (repOverIntegralClosure r) s⁻¹).val.det = ((normOfPlaceUnder F P ^ u : ℕ) : Ql l) := by
    rw [adjoin_eta_dense_ext, ext_det, det_frob fdF mb hP hl hs, map_natCast]
  have qe : RamanujanSelberg.q v = (normOfPlaceUnder F P : ℝ) := by
    show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) = _
    rw [hv]; rfl
  have q0 : ((normOfPlaceUnder F P : ℕ) : ℂ) ≠ 0 := by
    have : Ideal.absNorm v.asIdeal ≠ 0 := fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    rw [hv] at this
    exact Nat.cast_ne_zero.2 this
  have hs2 : ((Real.sqrt (RamanujanSelberg.q v) : ℝ) : ℂ) ^ 2 = (normOfPlaceUnder F P : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by rw [qe]; positivity), qe]; simp
  rw [Matrix.charpoly_fin_two, et, ed] at c
  generalize ((Real.sqrt (RamanujanSelberg.q v) : ℝ) : ℂ) = w at c hs2 ⊢
  have ea : (ι₀.trans θ).toRingHom (algebraMap ℚ_[l] (Ql l) (lam (a P))) = σ (a P) := hθ (a P)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, ea, map_natCast] at c
  have e0 := congrArg (Polynomial.eval 0) c
  have e1 := congrArg (Polynomial.eval 1) c
  simp at e0 e1
  have Q2 : (w ^ u) ^ 2 = (normOfPlaceUnder F P : ℂ) ^ u := by rw [← pow_mul, mul_comm, pow_mul, hs2]
  have Q0 : (w ^ u) ^ 2 ≠ 0 := by rw [Q2]; exact pow_ne_zero _ q0
  refine ⟨mul_left_cancel₀ Q0 ?_, ?_⟩
  · linear_combination -e0 - Q2
  · linear_combination e1 - e0
end TotallyRealModularity.ResidualCompatibleSystem

namespace TotallyRealModularity.G
theorem bigUOf : BigUOf := ResidualCompatibleSystem.bigImageParallelWeight_of_dickson
theorem sysOf : SysOf := ResidualCompatibleSystem.sysOf
end TotallyRealModularity.G
end
end
