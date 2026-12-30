import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExactLiftsOfSums
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.QuadraticDescent
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl supp dm)
theorem residueCard_cpow_eq_of_char_eq {x : Pt} {z z' : ℂ} (h : ch (nu x z) = ch (nu x z')) :
    (SymplecticTransfer.qv x.v : ℂ) ^ (-z) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z') := by
  have e := charClass_injective h
  rw [← SupportCharacterSeparation.nu_unif, ← SupportCharacterSeparation.nu_unif, e]
theorem exps (hG : Glob) (hE : LocalExponentBounds) {K : Fld} [NumberField K] {A : Isob K} (uA : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl K)
    (hs : SphI A v) : ∃ Z : Multiset ℂ, isobaricSupport A v = Z.map (fun z => ch (nu (ptV K v) z)) ∧
      satI A v = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ ∀ z ∈ Z, |z.re| < 1 / 2 := by
  have H : ∀ π ∈ A, ∃ Z : Multiset ℂ, sat (π.f.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧
      supp (localComponentClass π.f v) = Z.map (fun z => ch (nu _ z)) ∧ ∀ z ∈ Z, |z.re| < 1 / 2 := fun π hπ =>
    UnitarityOfLifts.exists_satake_exponents_lt_half hG hE π.f π.2 (uA π hπ) v (hs π hπ)
  choose! Zf hZ using H
  refine ⟨A.bind Zf, ?_, ?_, ?_⟩
  · unfold isobaricSupport; rw [Multiset.map_bind]; exact Multiset.bind_congr fun π hπ => (hZ π hπ).2.1
  · unfold satI; rw [Multiset.map_bind]; exact Multiset.bind_congr fun π hπ => (hZ π hπ).1
  · intro z hz; obtain ⟨π, hπ, hz⟩ := Multiset.mem_bind.1 hz; exact (hZ π hπ).2.2 z hz
theorem unr_decomp {x : Pt} (Z : Multiset ℂ) (S : Multiset (Cl x)) (h : ∀ a ∈ S, ∃ z ∈ Z, a = ch (nu x z)) :
    ∃ Z' : Multiset ℂ, S = Z'.map (fun z => ch (nu x z)) ∧ ∀ z ∈ Z', z ∈ Z := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨z, hz, rfl⟩ := h a (Multiset.mem_cons_self a S)
    obtain ⟨Z', e, hZ'⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨z ::ₘ Z', by rw [Multiset.map_cons, e], fun y hy => ?_⟩
    rcases Multiset.mem_cons.1 hy with rfl | hy
    · exact hz
    · exact hZ' y hy
theorem map_q {x : Pt} (Y : Multiset ℂ) : ∀ Z : Multiset ℂ, Y.map (fun z => ch (nu x z)) = Z.map (fun z => ch (nu x z)) →
    Y.map (fun z => (SymplecticTransfer.qv x.v : ℂ) ^ (-z)) = Z.map (fun z => (SymplecticTransfer.qv x.v : ℂ) ^ (-z)) := by
  induction Y using Multiset.induction_on with
  | empty => intro Z h; rw [Multiset.map_zero] at h ⊢; rw [Multiset.map_eq_zero.1 h.symm]; simp
  | cons y Y ih =>
    intro Z h
    have hm : ch (nu x y) ∈ Z.map (fun z => ch (nu x z)) := h ▸ Multiset.mem_map_of_mem _ (Multiset.mem_cons_self y Y)
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 hm
    rw [← Multiset.cons_erase hz, Multiset.map_cons, Multiset.map_cons, e] at h
    rw [← Multiset.cons_erase hz, Multiset.map_cons, Multiset.map_cons, ih _ ((Multiset.cons_inj_right _).1 h), residueCard_cpow_eq_of_char_eq e]
theorem sph_of (hG : Glob) {K : Fld} [NumberField K] {A : Isob K} (w : AutomorphicTensorProduct.Pl K) (Z : Multiset ℂ)
    (hZ : ∀ z ∈ Z, |z.re| < 1 / 2) (hsupp : isobaricSupport A w = Z.map (fun z => ch (nu (ptV K w) z))) :
    SphI A w ∧ satI A w = Z.map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) := by
  have H : ∀ π ∈ A, ∃ Z' : Multiset ℂ, supp (localComponentClass π.f w) = Z'.map (fun z => ch (nu (ptV K w) z)) ∧ ∀ z ∈ Z', z ∈ Z :=
    fun π hπ => unr_decomp Z _ fun a ha => by
      have : a ∈ isobaricSupport A w := Multiset.mem_bind.2 ⟨π, hπ, ha⟩
      rw [hsupp] at this; obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 this; exact ⟨z, hz, e.symm⟩
  choose! Zf hZf using H
  have gz : ∀ π ∈ A, (π.f.loc w).Sph ∧ sat (π.f.loc w) = (Zf π).map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) := fun π hπ =>
    (hG K π.rk π.f w π.2).2.2.2.2.2.2.2.2.2.2.1 _ (hZf π hπ).1 fun z hz z' hz' => by
      have h1 := hZ z ((hZf π hπ).2 z hz); have h2 := hZ z' ((hZf π hπ).2 z' hz')
      rw [Complex.sub_re]; rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
  refine ⟨fun π hπ => (gz π hπ).1, ?_⟩
  have e1 : satI A w = (A.bind Zf).map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) := by
    unfold satI; rw [Multiset.map_bind]; exact Multiset.bind_congr fun π hπ => (gz π hπ).2
  have e2 : (A.bind Zf).map (fun z => ch (nu (ptV K w) z)) = Z.map (fun z => ch (nu (ptV K w) z)) := by
    rw [← hsupp, Multiset.map_bind]; unfold isobaricSupport; exact Multiset.bind_congr fun π hπ => ((hZf π hπ).1).symm
  rw [e1]; exact map_q (x := ptV K w) _ _ e2
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl supp dm)
theorem val_one {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} {u : (v.adicCompletion k)ˣ} (h : ‖(u : v.adicCompletion k)‖ = 1) :
    Valued.v (u : v.adicCompletion k) = 1 := by
  have a : ¬ ‖(u : v.adicCompletion k)‖ < 1 := by rw [h]; exact lt_irrefl _
  have b : ¬ ‖((u⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ < 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one]; exact lt_irrefl _
  rw [norm_lt_one_iff', not_lt] at a b
  rw [Units.val_inv_eq_inv_val, map_inv₀] at b
  refine le_antisymm ?_ a
  by_contra hc
  rw [not_le] at hc
  exact absurd b (not_le.2 (inv_lt_one_of_one_lt₀ hc))
theorem absValuePow_unramified {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) (t : ℂ) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (nu (ptV k v) t) := fun _ hu =>
  E.normQuasicharacter_eq_one_of_valued_eq_one t (val_one hu)
theorem unr_char {k : Fld} [NumberField k] {η : Hecke k} {v : AutomorphicTensorProduct.Pl k} (hU : η.Unr v) {d : ℕ} (hd0 : 0 < d)
    (hp : lch η v ^ d = 1) : ∃ t : ℂ, t.re = 0 ∧ lch η v = nu (ptV k v) t := by
  set ζ : ℂ := (lch η v (SymplecticTransfer.unif v) : ℂ) with hζdef
  have hζ : ζ ^ d = 1 := by
    have := DFunLike.congr_fun hp (SymplecticTransfer.unif v)
    erw [MonoidHom.pow_apply] at this
    have := congrArg Units.val this
    rwa [Units.val_pow_eq_pow_val] at this
  have hn : ‖ζ‖ = 1 := by
    have := congrArg (fun z : ℂ => ‖z‖) hζ
    simp only [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd0.ne').1 this
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hq : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have hlq : Real.log (SymplecticTransfer.qv v) ≠ 0 := (Real.log_pos hq).ne'
  have hlq' : Complex.log (SymplecticTransfer.qv v : ℂ) = (Real.log (SymplecticTransfer.qv v) : ℂ) := (Complex.ofReal_log (by linarith)).symm
  refine ⟨-(Complex.log ζ) / Complex.log (SymplecticTransfer.qv v : ℂ), ?_, ?_⟩
  · rw [hlq', Complex.div_ofReal_re, Complex.neg_re, Complex.log_re, hn, Real.log_one, neg_zero, zero_div]
  · refine LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext hU (absValuePow_unramified v _) (Units.ext ?_)
    show ζ = ((nu (ptV k v) _) (SymplecticTransfer.unif v) : ℂ)
    have nu1 : ((nu (ptV k v) (-Complex.log ζ / Complex.log (SymplecticTransfer.qv v : ℂ))) (SymplecticTransfer.unif v) : ℂ) =
        ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-(-Complex.log ζ / Complex.log (SymplecticTransfer.qv v : ℂ))) :=
      SupportCharacterSeparation.nu_unif (x := ptV k v) _
    rw [nu1]
    have hq0 : ((SymplecticTransfer.qv (ptV k v).v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith)), hlq']
    rw [show (↑(Real.log (SymplecticTransfer.qv v)) : ℂ) * -(-Complex.log ζ / ↑(Real.log (SymplecticTransfer.qv v))) = Complex.log ζ by
      have hlqc : ((Real.log (SymplecticTransfer.qv v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlq
      field_simp]
    exact (Complex.exp_log hζ0).symm
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl supp dm)
theorem pull_unr {x y : Pt} {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (Z : Multiset ℂ) :
    (Z.map fun z => ch (nu x z)).map (pull c.toRingHom) = Z.map fun z => ch (nu y z) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; rw [pull_character_class, nu_pull h]
theorem exists_exponents_of_unramifiedSupport {x : Pt} (S : Multiset (Cl x)) (h : UnrS S) : ∃ Z : Multiset ℂ, S = Z.map fun z => ch (nu x z) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a S ih =>
    obtain ⟨z, rfl⟩ := h a (Multiset.mem_cons_self a S)
    obtain ⟨Z, e⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    exact ⟨z ::ₘ Z, by rw [Multiset.map_cons, e]⟩
theorem unramifiedSupport_map_absValuePow {x : Pt} (Z : Multiset ℂ) : UnrS (Z.map fun z => ch (nu x z)) := fun a ha => by
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha; exact ⟨z, rfl⟩
theorem nu_pow' {x : Pt} (t : ℂ) (j : ℕ) : nu x t ^ j = nu x (j * t) := by
  induction j with
  | zero => erw [pow_zero]; simp only [Nat.cast_zero, zero_mul]; exact (nu_zero (x := x)).symm
  | succ j ih => erw [pow_succ, ih, ← nu_add]; congr 1; push_cast; ring
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable (hLN : WeakLiftNonSplitProperties) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
include hLN hPl C hd
theorem fwd {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (w0 : WBC C.le A A')
    (ex : IsExactAtSplitPlaces C.le A A') (w : AutomorphicTensorProduct.Pl k') (Z : Multiset ℂ)
    (hZ : isobaricSupport A (und C.le w) = Z.map fun z => ch (nu (ptV k (und C.le w)) z)) :
    isobaricSupport A' w = Z.map fun z => ch (nu (ptV k' w) z) := by
  by_cases hsp : SplitIn C.le (und C.le w)
  · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn hPl C hd rfl hsp
    have tp := splE_incl he (fd_split hPl C hd rfl hsp)
    rw [ex _ w e he, hZ]; exact pull_unr tp.symm Z
  · obtain ⟨w1, hw1⟩ := (not_splitIn_iff_placesOver_eq_singleton hPl C hd _).1 hsp
    have : w = w1 := Finset.mem_singleton.1 (hw1 ▸ mem_placesOver₆.2 rfl)
    subst this
    obtain ⟨X, hXc, hX1, hX2⟩ := ((hLN k k' d s σ η C hd _ w hw1).1 A A' uA uA' w0).1 fun a ha => by
      rw [hZ] at ha; obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha; exact dim_charClass (nu_cont z)
    have hX : X = Z.map (nu (ptV k (und C.le w))) :=
      Multiset.map_injective charClass_injective (by rw [← hX1, hZ, Multiset.map_map]; rfl)
    rw [hX2, hX, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; rw [characterCompNorm_nu rfl]
theorem bwd {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (w0 : WBC C.le A A')
    (ex : IsExactAtSplitPlaces C.le A A') (w : AutomorphicTensorProduct.Pl k') (hU : η.Unr (und C.le w)) (Z' : Multiset ℂ)
    (hZ' : isobaricSupport A' w = Z'.map fun z => ch (nu (ptV k' w) z)) :
    ∃ Zs : Multiset ℂ, isobaricSupport A (und C.le w) = Zs.map (fun z => ch (nu (ptV k (und C.le w)) z)) ∧
      ∀ z ∈ Zs, ∃ z' ∈ Z', z.re = z'.re := by
  by_cases hsp : SplitIn C.le (und C.le w)
  · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn hPl C hd rfl hsp
    have tp := splE_incl he (fd_split hPl C hd rfl hsp)
    refine ⟨Z', ?_, fun z hz => ⟨z, hz, rfl⟩⟩
    have e1 := congrArg (Multiset.map (pull e.toRingHom)) (ex _ w e he)
    rw [Multiset.map_map, hZ'] at e1
    rw [show isobaricSupport A (und C.le w) = (isobaricSupport A (und C.le w)).map (pull e.toRingHom ∘ pull e.symm.toRingHom) from by
      conv_lhs => rw [← Multiset.map_id' (isobaricSupport A (und C.le w))]
      exact Multiset.map_congr rfl fun a _ => (pull_symm' e a).symm, ← e1]
    exact pull_unr tp Z'
  · obtain ⟨w1, hw1⟩ := (not_splitIn_iff_placesOver_eq_singleton hPl C hd _).1 hsp
    have : w = w1 := Finset.mem_singleton.1 (hw1 ▸ mem_placesOver₆.2 rfl)
    subst this
    have L := (hLN k k' d s σ η C hd _ w hw1).1 A A' uA uA' w0
    have hPS : PS (isobaricSupport A (und C.le w)) := L.2.1 fun a' ha' => by
      rw [hZ'] at ha'; obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha'
      exact ⟨nu _ z, nu_cont z, by rw [characterCompNorm_nu rfl]⟩
    obtain ⟨X, hXc, hX1, hX2⟩ := L.1 hPS
    obtain ⟨t, ht0, ht⟩ := unr_char hU hd.pos (localCharacter_pow_degree_eq_one hPl C hd _)
    have H : ∀ χ ∈ X, ∃ z'' : ℂ, χ = nu (ptV k (und C.le w)) z'' ∧ ∃ z' ∈ Z', z''.re = z'.re := fun χ hχ => by
      have hm : ch (cN C.le w χ) ∈ isobaricSupport A' w := by rw [hX2]; exact Multiset.mem_map_of_mem _ hχ
      rw [hZ'] at hm
      obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 hm
      have e2 : cN C.le w (nu (ptV k (und C.le w)) z) = cN C.le w χ := by rw [characterCompNorm_nu rfl]; exact charClass_injective e
      obtain ⟨j, hj⟩ := (characterCompNorm_eq_iff hPl C hd rfl (nu_cont z) (hXc χ hχ)).1 e2
      refine ⟨z + j * t, by rw [hj, ht, nu_pow', nu_add], z, hz, ?_⟩
      simp [Complex.add_re, Complex.mul_re, ht0]
    choose! zf hzf using H
    refine ⟨X.map zf, ?_, fun z hz => ?_⟩
    · rw [hX1, Multiset.map_map]
      exact Multiset.map_congr rfl fun χ hχ => by simp only [Function.comp]; rw [← (hzf χ hχ).1]
    · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hz; exact (hzf χ hχ).2
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct TwistActionPoleCount
theorem locSph (hG : Glob) (hE : LocalExponentBounds) (hLN : WeakLiftNonSplitProperties) (hPl : AutomorphicTensorProduct.Places) : LocSph := by
  intro k k' _ _ d s σ η C hd _ _ _ _ A A' uA uA' w0 ex w
  refine ⟨fun hs => ?_, fun hU hs' => ?_, fun hu => ?_, fun hU hu' => ?_⟩
  · obtain ⟨Z, hZs, hZt, hZb⟩ := exps hG hE uA _ hs
    obtain ⟨sph, sat⟩ := sph_of hG w Z hZb (fwd hLN hPl C hd uA uA' w0 ex w Z hZs)
    refine ⟨sph, ?_⟩
    rw [sat, hZt, Multiset.map_map, qv_eq_qv_placeUnder_pow_residueDegree C.le w]
    exact Multiset.map_congr rfl fun z _ => UnitarityOfLifts.cpow_pow _ (by linarith [SymplecticTransfer.one_lt_residueCard₇ (und C.le w)]) _ z
  · obtain ⟨Z', hZs, -, hZb⟩ := exps hG hE uA' w hs'
    obtain ⟨Zs, e, hre⟩ := bwd hLN hPl C hd uA uA' w0 ex w hU Z' hZs
    exact (sph_of hG _ Zs (fun z hz => by obtain ⟨z', hz', h⟩ := hre z hz; rw [h]; exact hZb z' hz') e).1
  · obtain ⟨Z, hZ⟩ := exists_exponents_of_unramifiedSupport _ hu
    rw [fwd hLN hPl C hd uA uA' w0 ex w Z hZ]; exact unramifiedSupport_map_absValuePow Z
  · obtain ⟨Z', hZ'⟩ := exists_exponents_of_unramifiedSupport _ hu'
    obtain ⟨Zs, e, -⟩ := bwd hLN hPl C hd uA uA' w0 ex w hU Z' hZ'
    rw [e]; exact unramifiedSupport_map_absValuePow Zs
end BaseChangeAndInduction
end
end
section
open NumberField
namespace BaseChangeAndInduction
theorem cm_all'' (hAIc : AIc) (hBCc : BCc) (hF : CyclicLiftsFromCuspidalCase) (hP : P1) (hS : UnitaryIsobaricStrongMultiplicityOne) (hW : WeakLiftFormalProperties) (hG : Glob) (hE : LocalExponentBounds)
    (hLN : WeakLiftNonSplitProperties) (hPl : AutomorphicTensorProduct.Places) : BCw ∧ AIw ∧ Desc ∧ WeakLiftSplitExactness :=
  cm_all' hAIc hBCc (locSph hG hE hLN hPl) hF hP hS hW
end BaseChangeAndInduction
end
