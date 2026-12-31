import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.CuspFormsFromIsobaric
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
theorem unit_of_triv {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ} (hc : c ≠ 0) {π : Cusp K (Fin n)}
    (h : Triv c π) : π.Unitary := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨s, ?_, hs⟩
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 he
  have := congrArg Complex.re hm
  simp at this
  exact this.resolve_right hc
theorem exists_triv {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (h : π.Unitary) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ Triv (d * c) π := by
  obtain ⟨s, hs, he⟩ := h
  have hs' : s = (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs]
  have pi0 : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases lt_trichotomy s.im 0 with t | t | t
  · refine ⟨2 * Real.pi / (-s.im) / d, by have : 0 < -s.im := by linarith
                                          positivity, s, he, ?_⟩
    refine Complex.exp_eq_one_iff.2 ⟨-1, ?_⟩
    have h0 : (s.im : ℂ) ≠ 0 := by exact_mod_cast t.ne
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hs']
    push_cast
    simp only [Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, Complex.I_re, Complex.mul_im, mul_one, mul_zero, add_zero, zero_mul]
    field_simp
  · refine ⟨1, one_pos, s, he, ?_⟩
    have : s = 0 := by rw [hs', t]; simp
    simp [this]
  · refine ⟨2 * Real.pi / s.im / d, by positivity, s, he, ?_⟩
    refine Complex.exp_eq_one_iff.2 ⟨1, ?_⟩
    have h0 : (s.im : ℂ) ≠ 0 := by exact_mod_cast t.ne'
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hs']
    push_cast
    simp only [Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, Complex.I_re, Complex.mul_im, mul_one, mul_zero, add_zero, zero_mul]
    field_simp
theorem isUnlinkedParameter_of_norm_lt {n : ℕ} {q : ℝ} {α : Fin n → ℂ} (hq : 0 < q) (h : ∀ i j, ‖α i‖ < q * ‖α j‖) : IsUnlinkedParameter q α := fun i j e => by
  have := h i j
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le] at this
  exact lt_irrefl _ this
theorem cpow_ne {q : ℝ} (hq : 0 < q) (z : ℂ) : (q : ℂ) ^ z ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  simp [hq.ne']
section
open AutomorphicTensorProduct CharactersWithLocalConditions
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
theorem glob_ex (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (π : Cusp k (Fin n)) (u : π.Unitary) (v : AutomorphicTensorProduct.Pl k)
    (hs : (π.loc v).Sph) : ∃ α, HeckeM (π.loc v) α ∧ sat (π.loc v) = AutomorphicRepresentationsGL.ms α ∧ ∀ i j, ‖α i‖ < SymplecticTransfer.qv v * ‖α j‖ := by
  obtain ⟨⟨α, hα, hsat⟩, -⟩ := (hG k n π v hn).2.2.2.2.2.2.2.2.2.1 hs
  refine ⟨α, hα, hsat, fun i j => ?_⟩
  obtain ⟨b, -⟩ := (hE k n π v hn u).1 hs |>.imp id id
  have mem : ∀ i, α i ∈ sat (π.loc v) := fun i => by rw [hsat]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  obtain ⟨-, z, -, hz⟩ := hα
  have n0 : α j ≠ 0 := by rw [hz]; exact cpow_ne q0 _
  have b1 := (b _ (mem i)).1
  have b2 := (b _ (mem j)).2
  rw [norm_inv] at b2
  have p : 0 < ‖α j‖ := norm_pos_iff.2 n0
  have b3 : 1 < SymplecticTransfer.qv v * ‖α j‖ ^ 2 := by
    have : (‖α j‖⁻¹) ^ 2 * ‖α j‖ ^ 2 = 1 := by field_simp
    nlinarith [sq_nonneg ‖α j‖, pow_pos p 2]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have : ‖α i‖ ^ 2 < SymplecticTransfer.qv v * (SymplecticTransfer.qv v * ‖α j‖ ^ 2) := by nlinarith
  calc _ < _ := this
    _ = _ := by ring
theorem sat_eq (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (π : Cusp k (Fin n)) (u : π.Unitary) (v : AutomorphicTensorProduct.Pl k)
    {β : Fin n → ℂ} (hβ : HeckeM (π.loc v) β) (hU : IsUnlinkedParameter (SymplecticTransfer.qv v) β) : sat (π.loc v) = AutomorphicRepresentationsGL.ms β := by
  obtain ⟨α, hα, hs, hb⟩ := glob_ex hG hE hn π u v hβ.1
  obtain ⟨M, -, -, -, c4, -⟩ := iwahoriDoubleCosetTrace_of_smoothOperatorCalculus operatorDatum k v n (mv n v) hn (π.loc v) (hG k n π v hn).1
  have e1 := c4 α hα (isUnlinkedParameter_of_norm_lt (SymplecticTransfer.residueCard_pos₃ v) hb)
  have e2 := c4 β hβ hU
  have m : α ∈ (Finset.univ.val.map fun w : Equiv.Perm (Fin n) => β ∘ w) := by
    rw [← e2, e1]; exact Multiset.mem_map.2 ⟨1, Finset.mem_univ _, rfl⟩
  obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 m
  rw [hs]
  show Finset.univ.val.map (β ∘ w) = _
  rw [← Multiset.map_map]
  congr 1
  simpa using congrArg Finset.val (Finset.map_univ_equiv w)
end
end SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (cl supp dm)
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
theorem re_lt (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (π : Cusp k (Fin n)) (u : π.Unitary) (v : AutomorphicTensorProduct.Pl k) (hs : (π.loc v).Sph)
    {Z : Multiset ℂ} (hZ : sat (π.loc v) = Z.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) {z : ℂ} (hz : z ∈ Z) : |z.re| < 1 / 2 := by
  have b := ((hE k n π v hn u).1 hs).1 ((SymplecticTransfer.qv v : ℂ) ^ (-z)) (by rw [hZ]; exact Multiset.mem_map_of_mem _ hz)
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have key : ∀ x : ℝ, (SymplecticTransfer.qv v ^ x) ^ 2 < SymplecticTransfer.qv v → x < 1 / 2 := fun x h => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le] at h
    have := (Real.rpow_lt_rpow_left_iff q1).1 (by simpa using h : SymplecticTransfer.qv v ^ (x * ((2 : ℕ) : ℝ)) < SymplecticTransfer.qv v ^ (1 : ℝ))
    push_cast at this
    linarith
  have n1 : ‖(SymplecticTransfer.qv v : ℂ) ^ (-z)‖ = SymplecticTransfer.qv v ^ (-z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
  have n2 : ‖((SymplecticTransfer.qv v : ℂ) ^ (-z))⁻¹‖ = SymplecticTransfer.qv v ^ (z.re) := by
    rw [norm_inv, n1, Real.rpow_neg q0.le, inv_inv]
  have b2 := key _ (n1 ▸ b.1)
  have b3 := key _ (n2 ▸ b.2)
  exact abs_lt.2 ⟨by linarith, b3⟩
theorem satake_eq_of_split_place (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (τ : Cusp k (Fin n)) (P : Cusp k' (Fin n)) (uτ : τ.Unitary)
    {u : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (c : (ptV k u).K ≃+* (ptV k' w).K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (hs : (τ.loc u).Sph)
    (h : IsIsomorphicRep (τ.loc u) ⟨(P.loc w).Y, (P.loc w).π.comp (GeneralLinearGroup.map c.toRingHom)⟩) :
    sat (P.loc w) = sat (τ.loc u) := by
  have a : localComponentClass τ u = BaseChangeAndInduction.pull c.toRingHom (localComponentClass P w) := by rw [BaseChangeAndInduction.pull_cl]; exact BaseChangeAndInduction.cl_of_iso h
  have b : supp (localComponentClass P w) = (supp (localComponentClass τ u)).map (BaseChangeAndInduction.pull c.symm.toRingHom) := by
    rw [← BaseChangeAndInduction.supp_pull tp.symm (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hn), a, BaseChangeAndInduction.pull_symm]
  obtain ⟨-, Z, hZ, hZs⟩ := (hG k n τ u hn).2.2.2.2.2.2.2.2.2.1 hs
  have hP : supp (localComponentClass P w) = Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ z) := by
    rw [b, hZs, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    show BaseChangeAndInduction.pull c.symm.toRingHom (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ z)) = _
    rw [BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull tp.symm]
  have hre := fun z hz => re_lt hE hn τ uτ u hs hZ (z := z) hz
  obtain ⟨-, hsat⟩ := (hG k' n P w hn).2.2.2.2.2.2.2.2.2.2.1 Z hP fun z hz z' hz' => by
    have a1 := abs_lt.1 (hre z hz)
    have a2 := abs_lt.1 (hre z' hz')
    rw [Complex.sub_re]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have q : SymplecticTransfer.qv u = SymplecticTransfer.qv w := tp.q
  rw [hsat, hZ, q]
theorem loc_twist {τ τ' : Cusp k (Fin n)} {v : AutomorphicTensorProduct.Pl k} (η : AutomorphicRepresentationsGL.Hecke k) (j : ℕ) (hη : ∀ x, η.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x) = 1)
    (h : τ'.1 = τ.1.map (AutomorphicRepresentationsGL.mulFn fun g => (η.χ (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ j)) : IsIsomorphicRep (τ.loc v) (τ'.loc v) := by
  have L : τ'.IsLoc v (τ.loc v) := AutomorphicRepresentationsGL.Loc.isLoc_mul (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_spec τ v) h 1 continuous_const
    (fun g => pow_ne_zero _ (Units.ne_zero _)) (fun g x => by
      rw [AutomorphicRepresentationsGL.Loc.adelicDet_mul₂, map_mul, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, hη]; simp) (LinearEquiv.refl ℂ _) (fun g y => by simp)
  exact (LocalCoefficients.locF_holds k n τ' v).2.2.1 _ L
theorem in_iso {v : AutomorphicTensorProduct.Pl k} {t : SimpleSupercuspidalType v n} {ρ ρ' : Rp (GLv (Fin n) v)} (h : IsIsomorphicRep ρ ρ') {l : ℂ} (i : t.In ρ l) : t.In ρ' l := by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, y0, h1, h2⟩ := i
  exact ⟨e y, by simpa using y0, fun a ha => by rw [← he, h1 a ha, map_smul], by rw [← he, h2, map_smul]⟩
theorem simpleSupercuspidalType_param_unique (hn : 0 < n) {v : AutomorphicTensorProduct.Pl k} (t : SimpleSupercuspidalType v n) {ρ : Rp (GLv (Fin n) v)} (g : ρ.Good) {l : ℂ} (i : t.In ρ l) :
    l ≠ 0 ∧ (∀ l', t.In ρ l' → l' = l) ∧ ∀ ρ' : Rp (GLv (Fin n) v), ρ'.Good → t.In ρ' l → IsIsomorphicRep ρ ρ' := by
  obtain ⟨a, -, b, -, -, c⟩ := (((simpleSupercuspidal_types k v n (mv n v) hn).2 t).2.2 ρ g).2 l i
  exact ⟨a, b, c⟩
end SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
end
end
