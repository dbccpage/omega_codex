import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.UnramifiedParameters
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilGroupInducedCharacters
open LocalCorrespondence (WD)

theorem pow_mod {K : Type} [Monoid K] {q m : ℕ} {ζ : K} (hm : 0 < m) (h : ζ ^ q ^ m = ζ) (c : ℕ) :
    ζ ^ q ^ c = ζ ^ q ^ (c % m) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases lt_or_ge c m with hc | hc
    · rw [Nat.mod_eq_of_lt hc]
    · rw [Nat.mod_eq_sub_mod hc, ← ih (c - m) (by omega)]
      conv_lhs => rw [show c = m + (c - m) by omega, pow_add, pow_mul, h]

theorem tn {m : ℕ} (hm : 0 < m) (a : ℤ) : (((a % (m : ℤ)).toNat : ℕ) : ℤ) = a % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem toNat_emod_add_toNat_emod_mod {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    ((a % (m : ℤ)).toNat + (b % (m : ℤ)).toNat) % m = ((a + b) % (m : ℤ)).toNat := by
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_mod, Nat.cast_add, tn hm, tn hm, tn hm, ← Int.add_emod]

theorem act_W (x : LocalCorrespondence.LF) (w : x.W) (m : ℕ) (hm : 0 < m) (ζ : x.Kb) (hζ : ζ ^ x.q ^ m = ζ) :
    w.1.1 ζ = ζ ^ x.q ^ ((LocalCorrespondence.LF.deg w) % (m : ℤ)).toNat := by
  obtain ⟨w, hw⟩ := w
  simp only [LocalCorrespondence.LF.deg]
  induction hw using Subgroup.closure_induction generalizing ζ with
  | mem g hg =>
    rw [hg.2 ζ m hm hζ, hg.1, toAdd_ofAdd]
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
    · obtain rfl : m = 1 := by omega
      simpa using hζ
  | one => simp
  | mul g h _ _ ihg ihh =>
    rw [Prod.fst_mul, AlgEquiv.mul_apply, ihh ζ hζ, map_pow, ihg ζ hζ, ← pow_mul, ← pow_add,
      pow_mod hm hζ, Prod.snd_mul, toAdd_mul, toNat_emod_add_toNat_emod_mod hm]
  | inv g _ ih =>
    set η := g.1.symm ζ with hη
    have hη' : η ^ x.q ^ m = η := by rw [hη, ← map_pow, hζ]
    have h1 : ζ = η ^ x.q ^ ((Multiplicative.toAdd g.2) % (m : ℤ)).toNat := by
      rw [← ih η hη', hη, AlgEquiv.apply_symm_apply]
    rw [Prod.fst_inv, AlgEquiv.aut_inv, ← hη, Prod.snd_inv, toAdd_inv]
    conv_rhs => rw [h1, ← pow_mul, ← pow_add, pow_mod hm hη', toNat_emod_add_toNat_emod_mod hm, add_neg_cancel, Int.zero_emod]
    simp

theorem prim (x : LocalCorrespondence.LF) (N : ℕ) (hN : 0 < N) : ∃ ζ : x.Kb, IsPrimitiveRoot ζ N := by
  have : NeZero (N : x.Kb) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (Polynomial.degree_cyclotomic_pos N x.Kb hN).ne'
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).1 hz⟩

theorem deg_eq (x : LocalCorrespondence.LF) {f : ℕ} (hf : 0 < f) (a b : ℤ)
    (h : ∀ m, 0 < m → ∀ ζ : x.Kb, ζ ^ x.q ^ (f * m) = ζ →
      ζ ^ x.q ^ (a % ((f * m : ℕ) : ℤ)).toNat = ζ ^ x.q ^ (b % ((f * m : ℕ) : ℤ)).toNat) : a = b := by
  have hq : 2 ≤ x.q := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
    exact this
  set m := (a - b).natAbs + 2
  have hM : 2 ≤ f * m := le_trans (by omega) (Nat.le_mul_of_pos_left m hf)
  set M := f * m
  have hqM : x.q ^ (M - 1) < x.q ^ M - 1 := by
    have h1 : x.q ^ M = x.q ^ (M - 1) * x.q := by rw [← pow_succ]; congr 1; omega
    have h2 : 2 ≤ x.q ^ (M - 1) := le_trans hq (Nat.le_self_pow (by omega) _)
    have h3 : x.q ^ (M - 1) * 2 ≤ x.q ^ (M - 1) * x.q := Nat.mul_le_mul_left _ hq
    rw [h1]; omega
  obtain ⟨ζ, hζ⟩ := prim x (x.q ^ M - 1) (by omega)
  have hζM : ζ ^ x.q ^ M = ζ := by
    conv_lhs => rw [show x.q ^ M = (x.q ^ M - 1) + 1 by have := Nat.one_le_pow M x.q (by omega); omega,
      pow_succ, hζ.pow_eq_one, one_mul]
  have e := h m (by omega) ζ hζM
  have hlt : ∀ c : ℤ, x.q ^ (c % (M : ℤ)).toNat < x.q ^ M - 1 := fun c => by
    refine lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) ?_) hqM
    have := tn (m := M) (by omega) c
    have := Int.emod_lt_of_pos c (show (0 : ℤ) < M by omega)
    omega
  have e2 := hζ.pow_inj (hlt a) (hlt b) e
  have e3 := Nat.pow_right_injective hq e2
  have e4 : a % (M : ℤ) = b % (M : ℤ) := by rw [← tn (m := M) (by omega) a, ← tn (m := M) (by omega) b, e3]
  have e5 : (M : ℤ) ∣ a - b := Int.ModEq.dvd e4.symm |> fun h => by simpa using h
  have e6 : (a - b).natAbs < M := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left m hf)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e5 (by simpa using e6)
  omega

section ext
variable {x y : LocalCorrespondence.LF}

theorem q_two (x : LocalCorrespondence.LF) : 2 ≤ x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem deg_pos {e : LocalCorrespondence.Ext x y} (hu : ArtinGalois.AbelianUnramifiedComparison.Unram e) : 0 < e.deg := by
  by_contra h0
  have h1 : y.q = 1 := by rw [hu, show e.deg = 0 by omega, pow_zero]
  have := q_two y
  omega

theorem deg_im {e : LocalCorrespondence.Ext x y} (hu : ArtinGalois.AbelianUnramifiedComparison.Unram e) {w' : y.W} {w : x.W} (h : e.Im w' w) :
    LocalCorrespondence.LF.deg w = e.deg * LocalCorrespondence.LF.deg w' := by
  have hd := deg_pos hu
  refine deg_eq x hd _ _ fun m hm ζ hζ => ?_
  have hu' : y.q = x.q ^ e.deg := hu
  have hb : (e.b ζ) ^ y.q ^ m = e.b ζ := by
    rw [← map_pow, hu', ← pow_mul, hζ]
  have h1 := act_W y w' m hm (e.b ζ) hb
  rw [← h ζ, ← map_pow, hu', ← pow_mul] at h1
  have h2 := e.b.injective h1
  rw [← act_W x w (e.deg * m) (Nat.mul_pos hd hm) ζ hζ, h2]
  congr 2
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, tn hm, tn (Nat.mul_pos hd hm), Nat.cast_mul, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hd)]

theorem im_one (e : LocalCorrespondence.Ext x y) : e.Im 1 1 := fun z => by simp

theorem im_mul {e : LocalCorrespondence.Ext x y} {a' b' : y.W} {a b : x.W} (ha : e.Im a' a) (hb : e.Im b' b) :
    e.Im (a' * b') (a * b) := fun z => by
  simp only [Subgroup.coe_mul, Prod.fst_mul, AlgEquiv.mul_apply]
  rw [ha, hb]

def iota (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) : y.W →* x.W where
  toFun w' := (hL.2.1.2.1 x y e w').exists.choose
  map_one' := (hL.2.1.2.1 x y e 1).unique (hL.2.1.2.1 x y e 1).exists.choose_spec (im_one e)
  map_mul' a b := (hL.2.1.2.1 x y e (a * b)).unique (hL.2.1.2.1 x y e (a * b)).exists.choose_spec
    (im_mul (hL.2.1.2.1 x y e a).exists.choose_spec (hL.2.1.2.1 x y e b).exists.choose_spec)

theorem im_iota (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) (w' : y.W) : e.Im w' (iota hL e w') :=
  (hL.2.1.2.1 x y e w').exists.choose_spec

theorem iota_eq (hL : LocalCorrespondence.LLC) {e : LocalCorrespondence.Ext x y} {w' : y.W} {w : x.W} (h : e.Im w' w) : iota hL e w' = w :=
  (hL.2.1.2.1 x y e w').unique (im_iota hL e w') h

def weilDegreeHom₁₄ (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

def DegreeDivisibleSubgroup₂ (x : LocalCorrespondence.LF) (f : ℕ) : Subgroup x.W :=
  (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (f : ℤ))).comap (weilDegreeHom₁₄ x)

theorem mem_Wf {x : LocalCorrespondence.LF} {f : ℕ} {w : x.W} : w ∈ DegreeDivisibleSubgroup₂ x f ↔ (f : ℤ) ∣ LocalCorrespondence.LF.deg w := by
  rw [DegreeDivisibleSubgroup₂, Subgroup.mem_comap]
  change Multiplicative.toAdd (weilDegreeHom₁₄ x w) ∈ AddSubgroup.zmultiples (f : ℤ) ↔ _
  rw [Int.mem_zmultiples_iff]
  rfl

theorem weilDegreeHom_surjective (hL : LocalCorrespondence.LLC) (x : LocalCorrespondence.LF) : Function.Surjective (weilDegreeHom₁₄ x) := by
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 x).2.2
  intro t
  refine ⟨Φ ^ (-(Multiplicative.toAdd t)), ?_⟩
  rw [map_zpow]
  have : weilDegreeHom₁₄ x Φ = Multiplicative.ofAdd (-1) := by
    apply Multiplicative.toAdd.injective
    exact hΦ
  rw [this, ← ofAdd_zsmul, smul_neg, smul_eq_mul, mul_one, neg_neg, ofAdd_toAdd]

theorem index_Wf (hL : LocalCorrespondence.LLC) (x : LocalCorrespondence.LF) (f : ℕ) : (DegreeDivisibleSubgroup₂ x f).index = f := by
  rw [DegreeDivisibleSubgroup₂, Subgroup.index_comap_of_surjective _ (weilDegreeHom_surjective hL x), AddSubgroup.index_toSubgroup,
    Int.index_zmultiples, Int.natAbs_natCast]

theorem range_iota (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) : (iota hL e).range.index = e.deg := by
  obtain ⟨M, M', -, -, hdeg, -, hIm⟩ := LocalCorrespondence.Fin0.exAll WeilDeligneDictionary.Fin1.ovFact x y e
  have h : (iota hL e).range = (M'.pt.W.subgroupOf M.pt.W).comap M.θ.toMonoidHom := by
    ext w
    rw [MonoidHom.mem_range, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨w', rfl⟩
      rw [show ((M.θ.toMonoidHom (iota hL e w') : M.pt.W) : CharactersWithLocalConditions.G) = M'.θ w' from (hIm _ _).1 (im_iota hL e w')]
      exact (M'.θ w').2
    · intro hw
      refine ⟨M'.θ.symm ⟨_, hw⟩, iota_eq hL ((hIm _ _).2 ?_)⟩
      simp
  rw [h, Subgroup.index_comap_of_surjective _ M.θ.surjective, hdeg]
  rfl

theorem Wf_le (hL : LocalCorrespondence.LLC) {e : LocalCorrespondence.Ext x y} (hu : ArtinGalois.AbelianUnramifiedComparison.Unram e) : DegreeDivisibleSubgroup₂ x e.deg ≤ (iota hL e).range := by
  have h1 : (iota hL e).range ≤ DegreeDivisibleSubgroup₂ x e.deg := by
    rintro _ ⟨w', rfl⟩
    rw [mem_Wf, deg_im hu (im_iota hL e w')]
    exact Dvd.intro _ rfl
  have h2 := Subgroup.relIndex_mul_index h1
  rw [range_iota, index_Wf hL] at h2
  have hd := deg_pos hu
  have h3 : (iota hL e).range.relIndex (DegreeDivisibleSubgroup₂ x e.deg) = 1 := by
    have : (iota hL e).range.relIndex (DegreeDivisibleSubgroup₂ x e.deg) * e.deg = 1 * e.deg := by rw [h2, one_mul]
    exact Nat.eq_of_mul_eq_mul_right hd this
  exact Subgroup.relIndex_eq_one.1 h3

theorem res_ex (e : LocalCorrespondence.Ext x y) {n : ℕ} (V : WD x n) : ∃ R : WD y n, WD.IsRes e V R := by
  obtain ⟨M, M', hle, hb, -, -, -⟩ := LocalCorrespondence.Fin0.exAll WeilDeligneDictionary.Fin1.ovFact x y e
  have hov : LocalCorrespondence.ModelLiesOver e M M' 1 := ⟨hle.1, one_mem _, fun z => by simp [hb z]⟩
  have hov' := (WeilDeligneDictionary.Fin1.ovFact x y e M M' 1 hov).1
  have hdim : SymmetricPowerDeduction.Loc.parameterDim (AutomorphicRepresentationsGL.resP M.pt M'.pt 1 (M.par V)) = n := by
    refine Eq.trans ?_ (((WeilDeligneDictionary.flat x M).2 n).1 V).2.1
    simp only [SymmetricPowerDeduction.Loc.parameterDim, AutomorphicRepresentationsGL.resP, Multiset.map_bind, Multiset.sum_bind]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
    rw [← SolubleTowers.CvP.sum_dim_restriction_eq_dim hov' a.1]
    exact congrArg Multiset.sum (Multiset.map_map _ _ _)
  obtain ⟨R, hR⟩ := (WeilDeligneDictionary.pIso y M' n).2 _ hdim
  exact ⟨R, (WeilDeligneDictionary.Fin1.pRes x y e M M' 1 hov n V R).2 hR⟩

end ext
end ArtinGaloisProofs.WeilGroupInducedCharacters
