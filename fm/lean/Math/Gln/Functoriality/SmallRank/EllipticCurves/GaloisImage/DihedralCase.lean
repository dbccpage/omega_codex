import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralCaseInduction
variable {l : ℕ} [Fact l.Prime] {F M : Fld} {W : WeierstrassCurve Qb}

lemma quadraticExtensionNormal_of_relfinrank (hF : FiniteDimensional ℚ F) (h : F ≤ M) (h2 : F.relfinrank M = 2) : IsQuadraticExtensionFld F M := by
  have fd : FiniteDimensional ℚ M := by
    have h1 := IntermediateField.finrank_bot_mul_relfinrank h
    refine Module.finite_of_finrank_pos ?_
    have : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [h2] at h1
    rw [← h1]
    omega
  have e : ((Gal M).subgroupOf (Gal F)).index = 2 := by
    rw [← Subgroup.relIndex, ← (relfinrank_eq h).1, h2]
  refine ⟨h, fd, fun g hg k hk hg' hk' => ?_, ?_⟩
  · have := (Subgroup.mul_mem_iff_of_index_two e (a := ⟨g, hg⟩) (b := ⟨k, hk⟩)).2
      (by simp [Subgroup.mem_subgroupOf, hg', hk'])
    simpa [Subgroup.mem_subgroupOf] using this
  · by_contra c
    push_neg at c
    have : (Gal M).subgroupOf (Gal F) = ⊤ := by
      ext x; simpa [Subgroup.mem_subgroupOf] using c x x.2
    rw [this, Subgroup.index_top] at e
    omega

lemma QuadraticExtensionNormal.nrm (hQ : IsQuadraticExtensionFld F M) {a b : G} (ha : a ∈ Gal F) (hb : b ∈ Gal M) : a * b * a⁻¹ ∈ Gal M := by
  by_cases h : a ∈ Gal M
  · exact mul_mem (mul_mem h hb) (inv_mem h)
  have hb' := Gal_anti hQ.le hb
  exact hQ.two _ (mul_mem ha hb') _ (inv_mem ha)
    (fun c => h (by simpa using mul_mem c (inv_mem hb))) (fun c => h (by simpa using inv_mem c))

lemma dvd_zero_of {x : ℤ_[l]} (h : ∀ n : ℕ, (l : ℤ_[l]) ^ n ∣ x) : x = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨c, rfl⟩ := h n
  have : PadicInt.toZModPow n ((l : ℤ_[l]) ^ n) = 0 := by
    simp only [map_pow, map_natCast]
    exact_mod_cast ZMod.natCast_self (l ^ n)
  simp [this]

section tr
variable (hCh : Chebotarev) (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hI : T.AbelianInertiaImages) (hO : IsEllipticCurveOver F W) (hQ : IsQuadraticExtensionFld F M)
  {B : Finset ℕ} (hD : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc F P ≤ Gal M → GoodAt F W P 0)
include hCh hX hT hI hO hQ hD

lemma tr0 {e} {ρ : Rep 2 ℤ_[l]} (hρ : Tate F W e ρ) {g : G} (hg : g ∈ Gal F) (hg' : g ∉ Gal M) :
    (ρ g).val.trace = 0 := by
  classical
  have := hO.fd
  have := hQ.fd
  obtain ⟨-, -, -, ht, hl⟩ := hX F W hO
  obtain ⟨hom, -, hdiv, -⟩ := (hl l).2 e ρ hρ
  refine dvd_zero_of fun n => ?_
  have hn : l ^ n ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  obtain ⟨fT, gT, mT⟩ := ht (l ^ n) hn
  have hN : GalOver F (M ⊔ tf F W (l ^ n)) := ⟨hQ.le.trans le_sup_left, fun a ha b hb => by
    rw [Gal_sup] at hb ⊢
    exact ⟨QuadraticExtensionNormal.nrm hQ ha hb.1, gT.2 a ha b hb.2⟩⟩
  obtain ⟨P, hP, hB, -, φ, hφ, hφg⟩ := hCh F _ inferInstance hN g hg
    (insert l (B.filter Nat.Prime)) (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | h
      · exact Fact.out
      · exact (Finset.mem_filter.1 h).2)
  rw [Gal_sup] at hφg
  have hφM : φ ∉ Gal M := fun c => hg' (by simpa using mul_mem c hφg.1)
  have hG := hD P hP (fun p hp hp' => hB p (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hp, hp'⟩)))
    fun c => hφM (c (hI.2.2.2 F F P φ hO.fd hO.fd hP hφ).1)
  have h0 := ((hT l F W e ρ P 0 hO hρ hP hG (hB l (Finset.mem_insert_self _ _))).2 φ hφ).1
  have hφF := hφ.1
  have hδ : φ⁻¹ * g ∈ Gal F := mul_mem (inv_mem hφF) hg
  have hd := (hdiv n _ hδ).1 (by simpa using hφg.2)
  have key : (ρ g).val = (ρ φ).val + (ρ φ).val * ((ρ (φ⁻¹ * g)).val - 1) := by
    rw [mul_sub, mul_one, add_sub_cancel, ← Units.val_mul, ← hom _ hφF _ hδ]; simp
  rw [key, Matrix.trace_add, h0]
  simp only [Int.cast_zero, zero_add, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_add (Dvd.dvd.mul_left (hd _ _) _) (Dvd.dvd.mul_left (hd _ _) _))
    (dvd_add (Dvd.dvd.mul_left (hd _ _) _) (Dvd.dvd.mul_left (hd _ _) _))

lemma mem_gal_of_mem_inertia_of_notMem {P : Ideal Zb} {a : ℤ} (hP : P.IsMaximal) (hG : GoodAt F W P a) {g : G}
    (hg : g ∈ Ine P ⊓ Gal F) (hl : (l : Zb) ∉ P) : g ∈ Gal M := by
  by_contra c
  obtain ⟨e, ρ, hρ⟩ := ((hX F W hO).2.2.2.2 l).1
  have h1 := (hT l F W e ρ P a hO hρ hP hG hl).1 g hg
  have h2 := tr0 hCh hX hT hI hO hQ hD hρ hg.2 c
  rw [h1] at h2
  simp at h2

lemma inertia_inf_gal_le_of_goodAt {P : Ideal Zb} {a : ℤ} (hP : P.IsMaximal) (hG : GoodAt F W P a) :
    Ine P ⊓ Gal F ≤ Gal M := by
  intro g hg
  by_cases h2 : ((2 : ℕ) : Zb) ∈ P
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine mem_gal_of_mem_inertia_of_notMem (l := 3) hCh hX hT hI hO hQ hD hP hG hg fun c => ?_
    have := (int_mem Nat.prime_two hP h2 3).1 (by exact_mod_cast c)
    omega
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact mem_gal_of_mem_inertia_of_notMem (l := 2) hCh hX hT hI hO hQ hD hP hG hg h2
end tr

lemma exists_P (j : Qb →+* Ql l) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ LocalLiftingRing.Induces j P := by
  let P : Ideal Zb :=
    { carrier := {x | ‖j (x : Qb)‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add, AddMemClass.coe_add] at *
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, MulMemClass.coe_mul, norm_mul] at *
        exact (mul_le_of_le_one_left (norm_nonneg _) (LocalLiftingRing.B.norm_int j c)).trans_lt hx }
  have hl : (l : Zb) ∈ P := by
    show ‖j ((l : Zb) : Qb)‖ < 1
    simpa using LocalLiftingRing.B.norm_p (p := l)
  have hp : P.IsPrime := ⟨fun c => by
      have : (1 : Zb) ∈ P := c ▸ Submodule.mem_top
      have h1 : ‖j ((1 : Zb) : Qb)‖ < 1 := this
      simp at h1, fun {a b} h => by
      by_contra c
      push_neg at c
      have h' : ‖j ((a * b : Zb) : Qb)‖ < 1 := h
      have ha : ¬ ‖j (a : Qb)‖ < 1 := c.1
      have hb : ¬ ‖j (b : Qb)‖ < 1 := c.2
      have ea := le_antisymm (LocalLiftingRing.B.norm_int j a) (not_lt.1 ha)
      have eb := le_antisymm (LocalLiftingRing.B.norm_int j b) (not_lt.1 hb)
      simp [ea, eb] at h'⟩
  have hc : (P.comap (algebraMap ℤ Zb)).IsMaximal := by
    refine (Ideal.IsPrime.isMaximal inferInstance fun c => ?_)
    have : (l : ℤ) ∈ P.comap (algebraMap ℤ Zb) := by simpa [Ideal.mem_comap] using hl
    rw [c, Ideal.mem_bot] at this
    exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast this)
  exact ⟨P, CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P hc, hl, fun x => Iff.rfl⟩

lemma exists_tau (hM : SplC l M) {j : Qb →+* Ql l} {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hj : LocalLiftingRing.Induces j P) :
    ∃ τ : M →+* ℚ_[l], ∀ x : M, algebraMap ℚ_[l] (Ql l) (τ x) = j x := by
  have h : ∀ x : M, j x ∈ (⊥ : LocalLiftingRing.Cf l) := fun x => LocalLiftingRing.B.mem_large (k := ⊥) hj
    (fun a ha => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 ha
      simpa using IntermediateField.algebraMap_mem _ (q : ℚ_[l])) 
    fun g hg => mem_Gal.1 (hM P hP hl hg.1) x x.2
  let f : M →+* (⊥ : LocalLiftingRing.Cf l) := (j.comp M.val.toRingHom).codRestrict (⊥ : LocalLiftingRing.Cf l).toSubring h
  refine ⟨(IntermediateField.botEquiv ℚ_[l] (Ql l)).toRingEquiv.toRingHom.comp f, fun x => ?_⟩
  have := congrArg Subtype.val ((IntermediateField.botEquiv ℚ_[l] (Ql l)).symm_apply_apply (f x))
  rw [IntermediateField.botEquiv_symm] at this
  exact this
end EllipticTateModule.DihedralCaseInduction
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralCaseInduction
variable {l : ℕ} [Fact l.Prime] {F M : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W}
  {ρ : Rep 2 ℤ_[l]} {Z : GLz l} {H Γ : Subgroup G} {r : Rep 2 ℤ_[l]}

lemma ord_at (hT : T.OrdinaryUnramifiedQuotient) (h5 : T.FiveTorsionSplitOrdinary) (hO : IsEllipticCurveOver F W) (hρ : Tate F W e ρ) (hl : 5 < l)
    (hS : SplC l (tf F W 5)) {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) {a : ℤ}
    (hG : GoodAt F W P a) : ∃ X : GLz l, ∀ g ∈ Ine P ⊓ Gal F,
      (X * ρ g * X⁻¹).val 1 0 = 0 ∧ (X * ρ g * X⁻¹).val 1 1 = 1 := by
  obtain ⟨-, ha, -⟩ := h5 F W l P a hO Fact.out hl hS hP hlP hG
  obtain ⟨X, h1, h2, -⟩ := hT l F W e ρ P a hO hρ hP hG hlP ha
  exact ⟨X, fun g hg => ⟨h1 g (Subgroup.mem_inf.2 ⟨Ine_le_Dec P hg.1, hg.2⟩), h2 g hg⟩⟩

lemma two_inv (hl : 5 < l) : ∃ t : ℤ_[l], 2 * t = 1 := by
  have h : IsUnit (2 : ℤ_[l]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun c => ?_)
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := l) 2).1 (by exact_mod_cast c)
    have := Int.le_of_dvd (by norm_num) this
    omega
  obtain ⟨u, hu⟩ := h
  exact ⟨u⁻¹.val, by rw [← hu]; simp⟩

lemma exists_Z (hX : T.TateModuleExistence) (hD : T.TateDeterminantCyclotomic) (hT : T.OrdinaryUnramifiedQuotient) (h5 : T.FiveTorsionSplitOrdinary) (hI : T.AbelianInertiaImages) (hO : IsEllipticCurveOver F W)
    (hQ : IsQuadraticExtensionFld F M) (hρ : Tate F W e ρ) (hl : 5 < l) (hM : SplC l M) (hS : SplC l (tf F W 5))
    (hg : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt F W P a)
    (tr : ∀ g ∈ Gal F, g ∉ Gal M → (ρ g).val.trace = 0) :
    ∃ Z : GLz l, Dg (Gal M) (Gal F) ρ Z := by
  obtain ⟨P, hP, hlP, -⟩ := exists_P (l := l) (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql l).toRingHom
  obtain ⟨a, hG⟩ := hg P hP hlP
  obtain ⟨X, hXP⟩ := ord_at hT h5 hO hρ hl hS hP hlP hG
  obtain ⟨h, hhI, hh⟩ := hI.2.1 l P hP hlP (-1)
  have hhM : h ∈ Gal M := hM P hP hlP (Ine_le_Dec P hhI)
  have hhF := Gal_anti hQ.le hhM
  obtain ⟨h10, h11⟩ := hXP h ⟨hhI, hhF⟩
  have hdet := det_conjMatrix_rep X ρ h
  rw [hD l F W e ρ hO hρ h hhF, Matrix.det_fin_two, cj, h10, h11] at hdet
  have h00 : (X * ρ h * X⁻¹).val 0 0 = -1 := by
    have : ((cyclotomicCharacter Qb l h.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = -1 := by
      have := congrArg Units.val hh
      simpa [ez] using this
    rw [this] at hdet
    simpa using hdet
  obtain ⟨t, ht⟩ := two_inv hl
  obtain ⟨Y, hY⟩ := diag_of _ h10 h11 h00 ht
  obtain ⟨s, hs, hs'⟩ := hQ.ne
  obtain ⟨-, -, -, -, hl'⟩ := hX F W hO
  refine ⟨Y * X, diagonalisesMonomial_of_trace_eq_zero ((hl' l).2 e ρ hρ).1 (Gal_anti hQ.le) hs hs' tr hhM ?_⟩
  rw [← hY, cj]
  congr 1
  group

open Classical in
def th (Z : GLz l) (r : Rep 2 ℤ_[l]) (g : G) : ℤ_[l]ˣ :=
  if h : IsUnit (cj Z r g 0 0) then h.unit else 1

lemma Dg.isU (d : Dg H Γ r Z) {g : G} (hg : g ∈ H) : IsUnit (cj Z r g 0 0) := by
  have : IsUnit (r g).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (r g).isUnit
  rw [← d.det hg] at this
  exact isUnit_of_mul_isUnit_left this

lemma Dg.th_val (d : Dg H Γ r Z) {g : G} (hg : g ∈ H) : ((th Z r g : ℤ_[l]ˣ) : ℤ_[l]) = cj Z r g 0 0 := by
  simp [th, d.isU hg]

lemma Dg.th_hom (d : Dg H Γ r Z) : IsHom H (th Z r) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, d.th_val (mul_mem ha hb), d.th_val ha, d.th_val hb, d.conj_mul_apply_zero_zero ha hb])

lemma pow_dvd_cj_sub_one (Z : GLz l) {g : G} {n : ℕ} (h : ∀ i j, (l : ℤ_[l]) ^ n ∣ ((r g).val - 1) i j) :
    (l : ℤ_[l]) ^ n ∣ cj Z r g 0 0 - 1 := by
  choose Q hQ using h
  have e : (r g).val = 1 + ((l : ℤ_[l]) ^ n) • Matrix.of Q := by
    ext i j
    have := hQ i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination this
  have e' : cj Z r g = 1 + ((l : ℤ_[l]) ^ n) • (Z.val * Matrix.of Q * Z⁻¹.val) := by
    simp only [cj, Units.val_mul]
    rw [e, mul_add, add_mul, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [e']
  simp

theorem cm_of (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hO : IsEllipticCurveOver F W) (hQ : IsQuadraticExtensionFld F M)
    (hρ : Tate F W e ρ) (d : Dg (Gal M) (Gal F) ρ Z)
    (hord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ X : GLz l, ∀ g ∈ Ine P ⊓ Gal F,
      (X * ρ g * X⁻¹).val 1 0 = 0 ∧ (X * ρ g * X⁻¹).val 1 1 = 1)
    (hIne : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal M)
    (hB : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt F W P a) :
    IsCMTypeCharacter F M (th Z ρ) := by
  classical
  have hdet : ∀ g ∈ Gal M, cj Z ρ g 0 0 * cj Z ρ g 1 1 = (ez l g : ℤ_[l]) := fun g hg => by
    rw [d.det hg]; exact hD l F W e ρ hO hρ g (d.le hg)
  obtain ⟨-, -, -, ht, hl⟩ := hX F W hO
  obtain ⟨-, -, hdiv, -⟩ := (hl l).2 e ρ hρ
  refine ⟨⟨d.th_hom, fun n => ?_⟩, fun s hs hs' g hg => Units.ext ?_, fun P hP hlP => ?_, ?_⟩
  · have hn : l ^ n ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    obtain ⟨fT, -, -⟩ := ht (l ^ n) hn
    refine ⟨tf F W (l ^ n), fT, fun g hg => ?_⟩
    rw [d.th_val hg.1]
    exact pow_dvd_cj_sub_one Z ((hdiv n g (d.le hg.1)).1 hg.2)
  · rw [Units.val_mul, d.th_val hg, d.th_val (QuadraticExtensionNormal.nrm hQ hs hg), d.swap hs hs' hg, hdet g hg]
  · obtain ⟨X, hXP⟩ := hord P hP hlP
    have h1 : ∀ g ∈ Ine P, cj Z ρ g 0 0 = 1 ∨ cj Z ρ g 1 1 = 1 := fun g hg => by
      have hgM := hIne P hP hlP hg
      obtain ⟨a, b⟩ := hXP g ⟨hg, d.le hgM⟩
      have t1 := (trace_conjMatrix_rep X ρ g).trans (trace_conjMatrix_rep Z ρ g).symm
      have t2 := (det_conjMatrix_rep X ρ g).trans (det_conjMatrix_rep Z ρ g).symm
      have a' : cj X ρ g 1 0 = 0 := a
      have b' : cj X ρ g 1 1 = 1 := b
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, b'] at t1
      rw [Matrix.det_fin_two, Matrix.det_fin_two, a', b', d.in0 g hgM] at t2
      have : (cj Z ρ g 0 0 - 1) * (cj Z ρ g 1 1 - 1) = 0 := by linear_combination t1 - t2
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    have hM := hIne P hP hlP
    by_cases h2 : ∀ g ∈ Ine P, cj Z ρ g 1 1 = 1
    · refine Or.inl fun g hg => Units.ext ?_
      rw [d.th_val (hM hg), ← hdet g (hM hg), h2 g hg, mul_one]
    · refine Or.inr fun g hg => Units.ext ?_
      rw [d.th_val (hM hg), Units.val_one]
      by_contra c
      push_neg at h2
      obtain ⟨k, hk, hk'⟩ := h2
      have a1 := (h1 g hg).resolve_left c
      have a2 := (h1 k hk).resolve_right hk'
      rcases h1 _ (mul_mem hk hg) with h | h
      · rw [d.conj_mul_apply_zero_zero (hM hk) (hM hg), a2, one_mul] at h; exact c h
      · rw [d.conj_mul_apply_one_one (hM hk) (hM hg), a1, mul_one] at h; exact hk' h
  · obtain ⟨B, hB⟩ := hB
    refine ⟨insert l B, fun P hP hoff g hg => Units.ext ?_⟩
    have hlP := hoff l (Finset.mem_insert_self _ _) Fact.out
    obtain ⟨a, hG⟩ := hB P hP fun p hp => hoff p (Finset.mem_insert_of_mem hp)
    have h1 := (hT l F W e ρ P a hO hρ hP hG hlP).1 g ⟨hg.1, d.le hg.2⟩
    rw [d.th_val hg.2, conjMatrix_rep_eq_one Z h1]
    simp

lemma mon_of (d : Dg (Gal M) (Gal F) ρ Z) {s : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal M)
    (nrm : ∀ g ∈ Gal M, s * g * s⁻¹ ∈ Gal M) :
    Mon F M (fun g => um l (th Z ρ g)) (md ρ) := by
  let f := Matrix.GeneralLinearGroup.map (n := Fin 2) (PadicInt.toZMod (p := l))
  have e : ∀ g i j, (f Z * md ρ g * (f Z)⁻¹).val i j = PadicInt.toZMod (cj Z ρ g i j) := fun g i j => by
    have : f Z * md ρ g * (f Z)⁻¹ = f (Z * ρ g * Z⁻¹) := by simp [md, f, map_mul, map_inv]
    rw [this]; rfl
  refine ⟨f Z, s, hs, hs', fun g hg => ⟨fun hM => ?_, fun hM => ?_⟩⟩
  · have u : ∀ x ∈ Gal M, ((um l (th Z ρ x) : (ZMod l)ˣ) : ZMod l) = PadicInt.toZMod (cj Z ρ x 0 0) :=
      fun x hx => by rw [← d.th_val hx]; rfl
    ext i j
    fin_cases i <;> fin_cases j
    · simp [e, u g hM]
    · simp [e, d.in0 g hM]
    · simp [e, d.in1 g hM]
    · simp [e, u _ (nrm g hM), d.swap hs hs' hM]
  · exact ⟨by rw [e, d.out0 g hg hM, map_zero], by rw [e, d.out1 g hg hM, map_zero]⟩

end EllipticTateModule.DihedralCaseInduction
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralCaseInduction
variable {l : ℕ} [Fact l.Prime]

instance fin_emb (M : Type) [Field M] [NumberField M] (A : Type) [Field A] [CharZero A] :
    Finite (M →+* A) := Finite.of_equiv (M →ₐ[ℚ] A) (RingHom.equivRatAlgHom M A).symm

lemma unit_contra {M : Type} [Field M] [NumberField M] (a : ℚ_[l] →+* ℂ) (k : (M →+* ℚ_[l]) → ℕ)
    {τ₀ τ₁ : M →+* ℚ_[l]} (h0 : k τ₀ = 0) (h1 : k τ₁ ≠ 0)
    (hr : ComplexEmbedding.IsReal (a.comp τ₀))
    (h : ∀ u : (𝓞 M)ˣ, ∏ᶠ τ : M →+* ℚ_[l], τ ((u : 𝓞 M) : M) ^ k τ = 1) : False := by
  classical
  have := Fintype.ofFinite (M →+* ℚ_[l])
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit M
    (InfinitePlace.mk (a.comp τ₀))
  have hu0 : ((u : 𝓞 M) : M) ≠ 0 := by simp
  have hlt : ∀ τ : M →+* ℚ_[l], k τ ≠ 0 → ‖a (τ ((u : 𝓞 M) : M))‖ < 1 := fun τ hk => by
    have hne : InfinitePlace.mk (a.comp τ) ≠ InfinitePlace.mk (a.comp τ₀) := fun c => by
      have e : a.comp τ = a.comp τ₀ := by
        rcases InfinitePlace.mk_eq_iff.1 c with e | e
        · exact e
        · rw [← hr, ← e]; exact (star_star _).symm
      have : τ = τ₀ := RingHom.ext fun x => a.injective (congrArg (· x) e)
      exact hk (this ▸ h0)
    have := hu _ hne
    rw [Real.log_neg_iff (by simp)] at this
    simpa [InfinitePlace.apply] using this
  have e := congrArg (fun y => ‖a y‖) (h u)
  simp only [finprod_eq_prod_of_fintype, map_prod, map_pow, norm_prod, norm_pow, map_one, norm_one] at e
  have := Finset.prod_lt_prod₀ (s := Finset.univ) (f := fun τ : M →+* ℚ_[l] => ‖a (τ ((u : 𝓞 M) : M))‖ ^ k τ)
    (g := fun _ => (1 : ℝ)) (fun τ _ => pow_pos (norm_pos_iff.2 (by simp)) _)
    (fun τ _ => by
      by_cases hk : k τ = 0
      · simp [hk]
      · exact pow_le_one₀ (norm_nonneg _) (hlt τ hk).le)
    ⟨τ₁, Finset.mem_univ _, pow_lt_one₀ (norm_nonneg _) (hlt τ₁ h1) h1⟩
  simp only [Finset.prod_const_one] at this
  exact this.ne e

lemma bad_N (M : Fld) [NumberField M] (B : Finset ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ (P : Ideal Zb) (p : ℕ), P.IsMaximal →
    p ∈ B → p.Prime → (p : Zb) ∈ P → normOfPlaceUnder M P - 1 ∣ N := by
  classical
  refine ⟨(B.sup fun p => Ideal.absNorm (Ideal.span {(p : 𝓞 M)})).factorial, Nat.factorial_pos _,
    fun P p hP hB hp hpP => ?_⟩
  have hpr : (P.under (𝓞 M)).IsPrime := Ideal.IsPrime.under _ _ 
  have hle : Ideal.span {(p : 𝓞 M)} ≤ P.under (𝓞 M) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap]
    simpa using hpP
  have h0 : Ideal.span {(p : 𝓞 M)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have hq : normOfPlaceUnder M P = Ideal.absNorm (P.under (𝓞 M)) := by
    simp [normOfPlaceUnder, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  have hn0 : Ideal.absNorm (Ideal.span {(p : 𝓞 M)}) ≠ 0 := by
    simpa [Ideal.absNorm_eq_zero_iff] using h0
  have h1 : Ideal.absNorm (P.under (𝓞 M)) ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hpr.ne_top
  have h2 : Ideal.absNorm (P.under (𝓞 M)) ≠ 0 := fun c => hn0 (by rw [c] at hd; simpa using hd)
  have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
  rw [hq]
  exact Nat.dvd_factorial (by omega) ((Nat.sub_le _ _).trans (h3.trans
    (Finset.le_sup (f := fun p : ℕ => Ideal.absNorm (Ideal.span {(p : 𝓞 M)})) hB)))

def em (l : ℕ) [Fact l.Prime] (m : ℕ) : ℤ_[l]ˣ →* (ZMod (l ^ m))ˣ :=
  Units.map (PadicInt.toZModPow m).toMonoidHom

lemma em_one {m : ℕ} {u : ℤ_[l]ˣ} (h : (l : ℤ_[l]) ^ m ∣ (u : ℤ_[l]) - 1) : em l m u = 1 := by
  obtain ⟨c, hc⟩ := h
  have h0 : PadicInt.toZModPow m ((l : ℤ_[l]) ^ m) = 0 := by
    simp only [map_pow, map_natCast]
    exact_mod_cast ZMod.natCast_self (l ^ m)
  refine Units.ext ?_
  have := congrArg (PadicInt.toZModPow m) hc
  simp only [map_sub, map_one, map_mul, h0, zero_mul] at this
  simpa [em] using sub_eq_zero.1 this

lemma cut {m q p b : ℕ} (hp : p.Prime) (hl : p ≠ l) (x : (ZMod (l ^ m))ˣ)
    (h : x ^ (q * p ^ b) = 1) : x ^ (q * (l - 1)) = 1 := by
  have hl' : l.Prime := Fact.out
  have h1 : (x ^ (q * (l - 1))) ^ (p ^ b) = 1 := by
    rw [← pow_mul, show q * (l - 1) * p ^ b = q * p ^ b * (l - 1) by ring, pow_mul, h, one_pow]
  have h2 : (x ^ (q * (l - 1))) ^ (l ^ m) = 1 := by
    have ht : Nat.totient (l ^ m) ∣ (l - 1) * l ^ m := by
      rcases m with _ | m
      · simp
      · exact ⟨l, by rw [Nat.totient_prime_pow_succ hl']; ring⟩
    obtain ⟨c, hc⟩ := ht
    rw [← pow_mul, show q * (l - 1) * l ^ m = (l - 1) * l ^ m * q by ring, hc, pow_mul, pow_mul,
      ZMod.pow_totient, one_pow, one_pow]
  have := pow_gcd_eq_one.2 ⟨h1, h2⟩
  rwa [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hl').2 hl)), pow_one] at this

end EllipticTateModule.DihedralCaseInduction
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralCaseInduction
variable {l : ℕ} [Fact l.Prime]

theorem rec_unit (hR : T.CyclotomicPowerReciprocity) (hI : T.AbelianInertiaImages) {M : Fld} (hM : FiniteDimensional ℚ M) (hS : SplC l M)
    {θ : G → ℤ_[l]ˣ} (cz : IsContinuousPadicChar (Gal M) θ) (n : (M →+* ℚ_[l]) → ℕ)
    (hn : ∀ τ (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 M, x ∈ P.under (𝓞 M) ↔ ‖τ x‖ < 1) → ∀ g ∈ Ine P, θ g = ez l g ^ n τ)
    (hfin : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ u : (𝓞 M)ˣ, ∏ᶠ τ : M →+* ℚ_[l], τ ((u : 𝓞 M) : M) ^ (2 * N * n τ) = 1 := by
  classical
  have := nf M
  have := Fintype.ofFinite (M →+* ℚ_[l])
  obtain ⟨B, hB⟩ := hfin
  obtain ⟨N₀, hN₀, hq⟩ := bad_N M B
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  refine ⟨N₀ * (l - 1), Nat.mul_pos hN₀ (by omega), fun u => ?_⟩
  obtain ⟨P₀, hP₀, hl₀⟩ : ∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ (l : Zb) ∉ P₀ := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P2, h2, h2l, -⟩ := exists_P (l := 2) (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql 2).toRingHom
    obtain ⟨P3, h3, h3l, -⟩ := exists_P (l := 3) (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql 3).toRingHom
    by_cases hl : l = 2
    · refine ⟨P3, h3, fun c => ?_⟩
      have := (int_mem Nat.prime_three h3 h3l l).1 (by exact_mod_cast c)
      omega
    · refine ⟨P2, h2, fun c => hl ?_⟩
      have := (int_mem Nat.prime_two h2 h2l l).1 (by exact_mod_cast c)
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 (by exact_mod_cast this)).symm
  obtain ⟨φ, hφ⟩ := hI.2.2.1 M P₀ hM hP₀
  have hπ : Ideal.span {(u : 𝓞 M)} = P₀.under (𝓞 M) ^ 0 := by
    rw [pow_zero, Ideal.one_eq_top, Ideal.span_singleton_eq_top]; exact u.isUnit
  have key : ∀ m, ∃ w : (M →+* ℚ_[l]) → ℤ_[l]ˣ, (∀ τ, ((w τ : ℤ_[l]) : ℚ_[l]) = τ (u : 𝓞 M)) ∧
      ∏ᶠ τ, em l m (w τ) ^ (2 * ((N₀ * (l - 1) : ℕ) : ℤ) * (n τ : ℤ)) = 1 := fun m => by
    have fz : IsOpenKernelHom (Gal M) (fun g => em l m (θ g)) := ⟨fun a ha b hb => by simp [cz.1 a ha b hb], by
      obtain ⟨Nf, fN, hN⟩ := cz.2 m
      exact ⟨Nf, fN, fun g hg => em_one (hN g hg)⟩⟩
    obtain ⟨w, hw, e⟩ := hR l M (ZMod (l ^ m))ˣ (em l m) (fun g => em l m (θ g)) (fun τ => n τ)
      (N₀ * (l - 1)) 0 u P₀ φ hM hS fz
      (fun τ P hP hlP hτ g hg => by simp [hn τ P hP hlP hτ g hg])
      (fun P hP hlP g hg => by
        by_cases ho : Off B P
        · simp [hB P hP ho g hg]
        · simp only [Off, not_forall, not_not] at ho
          obtain ⟨p, hpB, hp, hpP⟩ := ho
          have hpl : p ≠ l := fun c => hlP (c ▸ hpP)
          have fz' : IsOpenKernelHom (loc M P) (fun g => em l m (θ g)) := ⟨fun a ha b hb => fz.1 a ha.2 b hb.2, by
            obtain ⟨Nf, fN, hN⟩ := fz.2
            exact ⟨Nf, fN, fun g hg => hN g ⟨hg.1.2, hg.2⟩⟩⟩
          obtain ⟨b, hb⟩ := hI.1 M _ _ p P hM hp hP hpP fz' g hg
          obtain ⟨c, hc⟩ := hq P p hP hpB hp hpP
          rw [hc, show (normOfPlaceUnder M P - 1) * c * (l - 1) = (normOfPlaceUnder M P - 1) * (l - 1) * c by ring, pow_mul,
            cut hp hpl _ hb, one_pow])
      hP₀ hl₀ hφ hπ
    refine ⟨w, hw, ?_⟩
    rw [← e]; simp
  obtain ⟨w, hw, -⟩ := key 0
  have hx : ∀ m, em l m (∏ τ, w τ ^ (2 * (N₀ * (l - 1)) * n τ)) = 1 := fun m => by
    obtain ⟨w', hw', e⟩ := key m
    have : w' = w := funext fun τ => Units.ext (PadicInt.ext (by rw [hw', hw]))
    rw [this, finprod_eq_prod_of_fintype] at e
    rw [map_prod, ← e]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_pow, ← zpow_natCast]
    push_cast; ring_nf
  have hx1 : ∏ τ, w τ ^ (2 * (N₀ * (l - 1)) * n τ) = 1 := Units.ext (PadicInt.ext_of_toZModPow.1 fun m => by
    have := congrArg Units.val (hx m)
    rw [Units.val_one, map_one]
    exact this)
  have e2 : ∀ y : ℤ_[l], (y : ℚ_[l]) = PadicInt.Coe.ringHom y := fun _ => rfl
  rw [finprod_eq_prod_of_fintype]
  calc _ = PadicInt.Coe.ringHom ((∏ τ, w τ ^ (2 * (N₀ * (l - 1)) * n τ) : ℤ_[l]ˣ) : ℤ_[l]) := by
        rw [Units.coe_prod, map_prod]
        refine Finset.prod_congr rfl fun τ _ => ?_
        rw [Units.val_pow_eq_pow_val, map_pow, ← e2, hw]
    _ = 1 := by rw [hx1]; simp

lemma conj_mem_inertia_of_smul {P Q : Ideal Zb} {g i : G} (hPQ : ∀ x : Zb, x ∈ Q ↔ g • x ∈ P) (hi : i ∈ Ine Q) :
    g * i * g⁻¹ ∈ Ine P := by
  rw [mem_Ine] at *
  intro x
  have := (hPQ _).1 (hi (g⁻¹ • x))
  simpa [smul_sub, mul_smul] using this

lemma hom_conj {A : Type} [CommGroup A] {H : Subgroup G} {r : G → A} (h : IsHom H r) {k x : G}
    (hk : k ∈ H) (hx : x ∈ H) : r (k * x * k⁻¹) = r x := by
  have h1 : r 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    simpa using this
  have h2 : r k * r k⁻¹ = 1 := by rw [← h _ hk _ (H.inv_mem hk), mul_inv_cancel, h1]
  rw [h _ (H.mul_mem hk hx) _ (H.inv_mem hk), h _ hk _ hx, mul_comm (r k), mul_assoc, h2, mul_one]

lemma isHom_ez : IsHom ⊤ (ez l) := fun a _ b _ => map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv

end EllipticTateModule.DihedralCaseInduction
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralCaseInduction
variable {l : ℕ} [Fact l.Prime]

theorem cplx (hR : T.CyclotomicPowerReciprocity) (hI : T.AbelianInertiaImages) {F M : Fld} (hQ : IsQuadraticExtensionFld F M) (hS : SplC l M)
    {θ : G → ℤ_[l]ˣ} (hθ : IsCMTypeCharacter F M θ) : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M := by
  classical
  rintro c ⟨φ, hφ⟩ hc
  have := hQ.fd
  have := nf M
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨s, hs, hs'⟩ := hQ.ne
  let j₀ : Qb →+* Ql l := ι.symm.toRingHom.comp φ
  let j₁ : Qb →+* Ql l := j₀.comp (s : Qb ≃ₐ[ℚ] Qb).toRingEquiv.toRingHom
  obtain ⟨P₀, h0, hl0, hj0⟩ := exists_P j₀
  obtain ⟨P₁, h1, hl1, hj1⟩ := exists_P j₁
  obtain ⟨τ₀, e0⟩ := exists_tau hS h0 hl0 hj0
  obtain ⟨τ₁, e1⟩ := exists_tau hS h1 hl1 hj1
  have ov : ∀ {j : Qb →+* Ql l} {P : Ideal Zb} {τ : M →+* ℚ_[l]}, LocalLiftingRing.Induces j P →
      (∀ x : M, algebraMap ℚ_[l] (Ql l) (τ x) = j x) → ∀ x : 𝓞 M, x ∈ P.under (𝓞 M) ↔ ‖τ x‖ < 1 := by
    intro j P τ hj e x
    rw [Ideal.under_def, Ideal.mem_comap, hj, ← norm_algebraMap' (Ql l) (τ x), e]
    rfl
  let D : (M →+* ℚ_[l]) → Prop := fun τ => ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧
    (∀ x : 𝓞 M, x ∈ P.under (𝓞 M) ↔ ‖τ x‖ < 1) ∧ ∀ g ∈ Ine P, θ g = ez l g
  let n : (M →+* ℚ_[l]) → ℕ := fun τ => if D τ then 1 else 0
  have inertiaMem : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal M :=
    fun P hP hl g hg => hS P hP hl (Ine_le_Dec P hg)
  have hn : ∀ τ (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 M, x ∈ P.under (𝓞 M) ↔ ‖τ x‖ < 1) → ∀ g ∈ Ine P, θ g = ez l g ^ n τ := by
    intro τ P hP hlP hτ g hg
    by_cases hD : D τ
    · simp only [n, if_pos hD, pow_one]
      obtain ⟨P', hP', hlP', hτ', hθ'⟩ := hD
      obtain ⟨k, hk, rfl⟩ := trans_primes M P' P (Ideal.ext fun x => (hτ' x).trans (hτ x).symm)
      have hi := conj_mem_inertia_of_smul (g := k⁻¹) (Q := k • P') (P := P') (fun x => by
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]) hg
      have := hθ' _ hi
      rwa [hom_conj hθ.cz.1 (inv_mem hk) (inertiaMem _ hP hlP hg),
        hom_conj (H := ⊤) isHom_ez trivial trivial] at this
    · simp only [n, if_neg hD, pow_zero]
      rcases hθ.ell P hP hlP with h | h
      · exact (hD ⟨P, hP, hlP, hτ, h⟩).elim
      · exact h g hg
  obtain ⟨N, hN, hU⟩ := rec_unit hR hI hQ.fd hS hθ.cz n hn hθ.fin
  obtain ⟨g, hg, hge⟩ := hI.2.1 l P₁ h1 hl1 (-1)
  have hgM := inertiaMem P₁ h1 hl1 hg
  have hsg : s * g * s⁻¹ ∈ Ine P₀ := conj_mem_inertia_of_smul (fun x => by rw [hj1, hj0]; rfl) hg
  have k := hθ.nrm s hs hs' g hgM
  rw [hn τ₁ P₁ h1 hl1 (ov hj1 e1) g hg, hn τ₀ P₀ h0 hl0 (ov hj0 e0) _ hsg,
    hom_conj (H := ⊤) isHom_ez trivial trivial, hge] at k
  have hne : (-1 : ℤ_[l]ˣ) ≠ 1 := fun c => by
    have := congrArg (fun y : ℤ_[l]ˣ => ((y : ℤ_[l]) : ℚ_[l])) c
    norm_num at this
  let a : ℚ_[l] →+* ℂ := ι.toRingHom.comp (algebraMap ℚ_[l] (Ql l))
  have fix : ∀ t : G, t ∈ Gal M → ∀ x : M, t x = x := fun t ht x => mem_Gal.1 ht x x.2
  have r0 : ComplexEmbedding.IsReal (a.comp τ₀) := RingHom.ext fun x => by
    have : a (τ₀ x) = φ x := by simp [a, e0, j₀]
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, this]
    rw [← Complex.star_def, ← hφ, fix c hc]
  have r1 : ComplexEmbedding.IsReal (a.comp τ₁) := RingHom.ext fun x => by
    have : a (τ₁ x) = φ (s x) := by simp [a, e1, j₁, j₀]
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, this]
    have hc' : s⁻¹ * c * s ∈ Gal M := by simpa using QuadraticExtensionNormal.nrm hQ (inv_mem hs) hc
    have e : (c * s) (x : Qb) = s x := by
      have e' : c * s = s * (s⁻¹ * c * s) := by group
      rw [e', AlgEquiv.mul_apply, fix _ hc' x]
    rw [← Complex.star_def, ← hφ, show c (s x) = s x from e]
  by_cases d0 : D τ₀ <;> by_cases d1 : D τ₁ <;> simp only [n, d0, d1, if_true, if_false, pow_one, pow_zero] at k
  · exact hne (by simpa using k.symm)
  · exact unit_contra a (fun τ => 2 * N * n τ) (τ₀ := τ₁) (τ₁ := τ₀) (by simp [n, d1])
      (by show 2 * N * n τ₀ ≠ 0; simp only [n, if_pos d0]; omega) r1 hU
  · exact unit_contra a (fun τ => 2 * N * n τ) (by simp [n, d0]) (by show 2 * N * n τ₁ ≠ 0; simp only [n, if_pos d1]; omega) r0 hU
  · exact hne (by simpa using k.symm)

end EllipticTateModule.DihedralCaseInduction
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
namespace EllipticTateModule

theorem dihedralTateInducedCM_of_ordinary_of_splitPrimes (hCh : Chebotarev) (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hO : T.OrdinaryUnramifiedQuotient)
    (h5 : T.FiveTorsionSplitOrdinary) (hR : T.CyclotomicPowerReciprocity) (hI : T.AbelianInertiaImages) (hS : T.SplitPrimesBoundedPPart) : T.DihedralTateInducedCM := by
  classical
  rintro F W - hW ⟨K, hK, h2, B, hBd⟩
  have hQ := DihedralCaseInduction.quadraticExtensionNormal_of_relfinrank hW.fd hK h2
  have := hQ.fd
  have := hW.fd
  obtain ⟨B₀, hB₀⟩ := (hB F W hW).1
  have f5 := ((hX F W hW).2.2.2.1 5 (by norm_num)).1
  have fN : FiniteDimensional ℚ (K ⊔ tf F W 5 : Fld) := inferInstance
  have spl : ∀ {l : ℕ}, SplC l (K ⊔ tf F W 5) → SplC l K ∧ SplC l (tf F W 5) := fun h =>
    ⟨fun P hP hl g hg => by
      have := h P hP hl hg
      rw [Gal_sup] at this
      exact this.1, fun P hP hl g hg => by
      have := h P hP hl hg
      rw [Gal_sup] at this
      exact this.2⟩
  have main : ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), max 5 (B₀.sup id) < l →
      SplC l (K ⊔ tf F W 5) → Tate F W e ρ → ∃ θ : G → ℤ_[l]ˣ, IsCMTypeCharacter F K θ ∧
        Mon F K (fun g => um l (θ g)) (md ρ) ∧ ∀ g ∈ Gal K, ρ g = 1 → θ g = 1 := by
    intro l _ e ρ hl hsp hρ
    obtain ⟨hSM, hS5⟩ := spl hsp
    have hl5 : 5 < l := lt_of_le_of_lt (le_max_left _ _) hl
    have hgood : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt F W P a :=
      fun P hP hlP => hB₀ P hP fun p hp hpr hpP => by
        have h1 := (int_mem Fact.out hP hlP p).1 (by exact_mod_cast hpP)
        have h3 := Nat.le_of_dvd hpr.pos (by exact_mod_cast h1)
        have h4 : p ≤ B₀.sup id := Finset.le_sup (f := id) hp
        have h5' := lt_of_le_of_lt (le_max_right _ _) hl
        omega
    obtain ⟨Z, d⟩ := DihedralCaseInduction.exists_Z hX hD hO h5 hI hW hQ hρ hl5 hSM hS5 hgood
      fun g hg hg' => DihedralCaseInduction.tr0 hCh hX hT hI hW hQ hBd hρ hg hg'
    obtain ⟨s, hs, hs'⟩ := hQ.ne
    refine ⟨DihedralCaseInduction.th Z ρ, DihedralCaseInduction.cm_of hX hT hD hW hQ hρ d (fun P hP hlP => ?_)
      (fun P hP hlP g hg => hSM P hP hlP (Ine_le_Dec P hg)) ⟨B₀, hB₀⟩,
      DihedralCaseInduction.mon_of d hs hs' fun g hg => DihedralCaseInduction.QuadraticExtensionNormal.nrm hQ hs hg,
      fun g hg h1 => Units.ext (by rw [d.th_val hg, DihedralCaseInduction.conjMatrix_rep_eq_one Z h1]; simp)⟩
    obtain ⟨a, hG⟩ := hgood P hP hlP
    exact DihedralCaseInduction.ord_at hO h5 hW hρ hl5 hS5 hP hlP hG
  refine ⟨K, hQ, ?_, fun P a hP hG => DihedralCaseInduction.inertia_inf_gal_le_of_goodAt hCh hX hT hI hW hQ hBd hP hG, _, _, fN, main⟩
  obtain ⟨c₀, hc₀⟩ := hS.1 (K ⊔ tf F W 5) ∅ fN
  obtain ⟨l, hl, hb, hsp, -⟩ := hc₀ (max 5 (B₀.sup id))
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨e, ρ, hρ⟩ := ((hX F W hW).2.2.2.2 l).1
  obtain ⟨θ, hθ, -⟩ := main l e ρ hb hsp hρ
  exact DihedralCaseInduction.cplx hR hI hQ (spl hsp).1 hθ

end EllipticTateModule
end
