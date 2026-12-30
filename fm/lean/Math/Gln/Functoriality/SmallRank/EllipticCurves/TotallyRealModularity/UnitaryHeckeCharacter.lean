import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.SteinbergCondition
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.NumberFields.Towers.InertCyclicStep
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
section
open NumberField Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Ch
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open PolarisedDeformation (c1 UnramifiedWithFrobeniusCharpoly Sph pt)
open PolarisedDeformation.quotientKrullDim
variable {l : ℕ} [Fact l.Prime] {M : Fld} [NumberField M]

theorem weight_zero_or_one_and_add_conj_eq_one {ι : Ql l ≃+* ℂ} {η : Hecke M} {a : (M →+* ℂ) → ℤ} {ν θ : G → (Ol l)ˣ} (hν : LocalCoefficients.IsRChar ι η a ν)
    (he : ∀ g ∈ Gal M, ν g = θ g) {w : (Qb →+* Ql l) → ℤ} (h1 : ∀ j, w j = 0 ∨ w j = 1)
    (h2 : ∀ j c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w j + w (j.comp (c : Qb →+* Qb)) = 1)
    (hd : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l M P (c1 θ) fun j => {w j}) (τ : M →+* ℂ) :
    (a τ = 0 ∨ a τ = 1) ∧ a τ + a (conjugation₂ τ) = 1 := by
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
  obtain ⟨c, hc⟩ := exists_conj φ
  let j : Qb →+* Ql l := ι.symm.toRingHom.comp φ
  have e1 : ι.toRingHom.comp (j.comp (algebraMap M Qb)) = τ := RingHom.ext fun x => by
    simpa [j] using hφ x
  have e2 : ι.toRingHom.comp ((j.comp (c : Qb →+* Qb)).comp (algebraMap M Qb)) = conjugation₂ τ := RingHom.ext fun x => by
    have := hc (algebraMap M Qb x)
    simpa [j, hφ x] using this
  have t1 := ht_eq hν he hd j
  have t2 := ht_eq hν he hd (j.comp (c : Qb →+* Qb))
  rw [e1] at t1
  rw [e2] at t2
  rw [t1, t2]
  exact ⟨h1 j, h2 j c ⟨φ, hc⟩⟩

theorem hf_unr {η : Hecke M} {v : AutomorphicTensorProduct.Pl M} (u : η.Unr v) : (hf η).Unr v := fun x hx => by
  have h2 := abs_unr (K := M) (1 / 2 : ℂ) v x hx
  exact (LocalCoefficients.Lift.mul_loc η (Hecke.abs M (1 / 2)) _ x).trans ((congrArg₂ (· * ·) (u x hx) h2).trans (mul_one 1))

theorem unr_off {ι : Ql l ≃+* ℂ} {θ : G → (Ol l)ˣ} {η : Hecke M} (hc : IsGaloisCharacterOfHecke ι η fun g => ((θ g : Ol l) : Ql l))
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h : ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) :
    η.Unr (AutomorphicRepresentationsGL.ptk M P hP).v := by
  intro u hu
  refine (PolarisedDeformation.kb.chQ_inertia_trivial_iff_units (AutomorphicRepresentationsGL.ptk M P hP) (η.loc _)).1 (fun g hg => ?_) u hu
  refine (galoisChar_eq_reciprocityChar_on_inertia hc hP hl hg).trans ?_
  simp [h g hg]

theorem frob_eta {ι : Ql l ≃+* ℂ} {θ : G → (Ol l)ˣ} {η : Hecke M} (hc : IsGaloisCharacterOfHecke ι η fun g => ((θ g : Ol l) : Ql l))
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (u : η.Unr (AutomorphicRepresentationsGL.ptk M P hP).v) {φ : G} (hφ : IsFrob M P φ) :
    ι ((θ φ⁻¹ : Ol l) : Ql l) = η.loc (AutomorphicRepresentationsGL.ptk M P hP).v (SymplecticTransfer.unif _) := by
  obtain ⟨p1, p2⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have mi := hc.1.1
  rw [← rc_phi hc hP hl u]
  congr 1
  have a : ((θ φ : Ol l) : Ql l) * ((θ (WeilDeligneTheory.Phi M P) : Ol l) : Ql l) = 1 :=
    (mi _ hφ.1 _ p1).symm.trans (reciprocityChar_eq_one_on_inertia hc hP hl u p2)
  have b : (1 : Ql l) = ((θ φ⁻¹ : Ol l) : Ql l) * ((θ φ : Ol l) : Ql l) := by
    have b := mi _ (inv_mem hφ.1) _ hφ.1
    rw [inv_mul_cancel] at b
    exact hc.1.2.1.symm.trans b
  calc _ = ((θ φ⁻¹ : Ol l) : Ql l) * (((θ φ : Ol l) : Ql l) * ((θ (WeilDeligneTheory.Phi M P) : Ol l) : Ql l)) := by rw [a, mul_one]
    _ = _ := by rw [← mul_assoc, ← b, one_mul]

theorem hf_unif (η : Hecke M) (P : Ideal Zb) (hP : P.IsMaximal) :
    ((√(GaloisComparison.qq M P) : ℝ) : ℂ) * ((hf η).loc (pt M P hP).v (SymplecticTransfer.unif _) : ℂ) = η.loc (pt M P hP).v (SymplecticTransfer.unif _) := by
  have q1 : ((GaloisComparison.qq M P : ℕ) : ℝ) = SymplecticTransfer.qv (pt M P hP).v := ClassFieldsTheory.H.residueCard_cast_eq (pt M P hP)
  have q0 : (0 : ℝ) < GaloisComparison.qq M P := q1 ▸ SymplecticTransfer.residueCard_pos₃ _
  rw [hf, LocalCoefficients.Lift.mul_loc, Units.val_mul, Hecke.loc_apply (Hecke.abs M (1 / 2))]
  have e : (((Hecke.abs M (1 / 2)).χ (localIdeleEmbedding₂ (pt M P hP).v (SymplecticTransfer.unif _)) : ℂˣ) : ℂ) =
      ((abI (localIdeleEmbedding₂ (pt M P hP).v (SymplecticTransfer.unif (pt M P hP).v)) : ℝ) : ℂ) ^ (1 / 2 : ℂ) := rfl
  rw [e, ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, ← q1]
  have s : (((GaloisComparison.qq M P : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((√(GaloisComparison.qq M P) : ℝ))⁻¹ : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_inv]
  have n : ((√(GaloisComparison.qq M P) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 q0).ne'
  rw [s, Complex.ofReal_inv]
  field_simp

theorem main : UnitaryHeckeCharacterExists := by
  intro l _ K M _ ι θ σ T D
  obtain ⟨w, h1, h2, hd⟩ := D.ht
  obtain ⟨η, a, ν, hc, hwt, hν, he⟩ := setup ι θ D.rep fun P hP hl => ⟨_, (hd P hP hl).2⟩
  have al := LocalCoefficients.alg_of_wt hwt
  have W := weight_zero_or_one_and_add_conj_eq_one hν he h1 h2 fun P hP hl => (hd P hP hl).2
  have un : ∀ P (hP : P.IsMaximal), η.Unr (AutomorphicRepresentationsGL.ptk M P hP).v := fun P hP => by
    by_cases hl : (l : Zb) ∈ P
    · exact unr_of_cris hν he hP hl (hd P hP hl).1
    · exact unr_off hc hP hl (D.unr P hP hl)
  refine ⟨(hf η).cusp, Hecke.unitary_of _ (hf_norm al fun τ => (W τ).2), fun v => ?_, fun P hP => ⟨?_, fun hl => ?_⟩⟩
  · have p := (hf η).complexParam_cusp_eq LocalCoefficients.locInf v (a (conjugation₂ v.1.embedding) - a v.1.embedding) 0 fun z => by
      rw [co_eq, ← hf_apply_iE al (fun τ => (W τ).2) v.1.embedding z, iE, embeddingCases_complex]
    rw [p]
    obtain ⟨h3, h4⟩ := W v.1.embedding
    rcases h3 with h3 | h3
    · left; rw [show a (conjugation₂ v.1.embedding) - a v.1.embedding = 1 by omega]
    · right; rw [show a (conjugation₂ v.1.embedding) - a v.1.embedding = -1 by omega]
  · exact ⟨hP, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc _ _)).2 (hf_unr (un P hP))⟩
  · refine ⟨fun g hg => c1_one θ (D.unr P hP hl g hg), fun φ hφ => ?_⟩
    rw [charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, c1_val, TotallyRealModularity.hp2, satake_heckeChar_eq_singleton _ (hf_unr (un P hP))]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [hf_unif]
    congr 2
    exact frob_eta hc hP hl (un P hP) hφ

end TotallyRealModularity.Ch
end
end
section
namespace TotallyRealModularity
theorem ch2 : UnitaryHeckeCharacterExists := Ch.main
end TotallyRealModularity
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
namespace UnitaryHeckeCharacter
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {M : Fld}
def th (θ : G → ℤ_[l]ˣ) (g : G) : (Ol l)ˣ := Units.map (zO l).toMonoidHom (θ g)⁻¹

lemma th_hom {H : Subgroup G} {θ : G → ℤ_[l]ˣ} (h : IsHom H θ) : IsHom H (th θ) := fun a ha b hb => by
  simp only [th, h a ha b hb, mul_inv, map_mul]

lemma th_cont {M : Fld} {θ : G → ℤ_[l]ˣ} (hc : IsContinuousPadicChar (Gal M) θ) :
    ContinuousOn (fun g => ((th θ g : Ol l) : Ql l)) (Gal M) := by
  intro b hb
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show ‖(l : ℤ_[l])‖ < 1 by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt))
  obtain ⟨N, fN, hN⟩ := hc.2 n
  have op : IsOpen {g : G | b⁻¹ * g ∈ Gal N} := (isOpen_Gal N).preimage (continuous_const.mul continuous_id)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds (by simp [one_mem])), self_mem_nhdsWithin] with g h1 h2
  obtain ⟨y, hy⟩ := hN _ ⟨(Gal M).mul_mem ((Gal M).inv_mem hb) h2, h1⟩
  have e := hc.1 b hb _ ((Gal M).mul_mem ((Gal M).inv_mem hb) h2)
  rw [mul_inv_cancel_left] at e
  have w : (((θ g)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) - ((θ b)⁻¹ : ℤ_[l]ˣ) =
      (l : ℤ_[l]) ^ n * (-((θ b)⁻¹ : ℤ_[l]ˣ) * ((θ (b⁻¹ * g))⁻¹ : ℤ_[l]ˣ) * y) := by
    rw [e, mul_inv]
    have u : (((θ (b⁻¹ * g))⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * (θ (b⁻¹ * g) : ℤ_[l]) = 1 := by simp
    push_cast
    linear_combination (-((θ b)⁻¹ : ℤ_[l]ˣ) * ((θ (b⁻¹ * g))⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * hy + ((θ b)⁻¹ : ℤ_[l]ˣ) * u
  have d : dist ((th θ g : Ol l) : Ql l) ((th θ b : Ol l) : Ql l) = ‖(((θ g)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) - ((θ b)⁻¹ : ℤ_[l]ˣ)‖ := by
    rw [dist_eq_norm]
    refine (congrArg norm (map_sub (algebraMap ℚ_[l] (Ql l)) _ _).symm |>.trans ?_)
    rw [norm_algebraMap']
    rfl
  rw [d, w, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans_lt hn

lemma galoisCharacter_map_mul (a b : G) : ez l (a * b) = ez l a * ez l b :=
  map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv

lemma sl (g : G) : g • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb g) l

lemma exI (j : Qb →+* Ql l) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ LocalLiftingRing.Induces j P := by
  obtain ⟨P₀, h0, h1⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨j₀, hj⟩ := TameTaylorWilesSystems.FontaineLaffailleLifts.ex_j (k := ⊥) (l := l) ⟨inferInstance, h0, h1⟩
  obtain ⟨g, e⟩ := PolarisedDeformation.th2.emb_conj j₀ j
  refine ⟨g⁻¹ • P₀, WeilDeligneTheory.max_smul _ h0, ?_, PolarisedDeformation.th2.induces_smul e hj⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, sl]
  exact h1


lemma character_crystalline_and_deRham {t b : G → (Ol l)ˣ} {P : Ideal Zb} {c : ℤ} (fd : FiniteDimensional ℚ M) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (r : IsRep (Gal M) (PolarisedDeformation.c1 t)) (he : ∀ g, eps l g ^ c * ((b g : Ol l) : Ql l) = 1)
    (hb : ∀ g ∈ Ine P ⊓ Gal M, t g = b g) :
    PadicHodge.D.cris 1 l M P (PolarisedDeformation.c1 t) ∧ PadicHodge.D.dR 1 l M P (PolarisedDeformation.c1 t) fun _ => {c} := by
  have a : LocalLiftingRing.At l M P := ⟨fd, hP, hl⟩
  have rt : IsRep (loc M P) (PolarisedDeformation.c1 t) := ⟨fun x hx y hy => r.1 x hx.2 y hy.2, r.2.mono fun _ h => h.2⟩
  obtain ⟨rb, cb, db⟩ := (PolarisedDeformation.K.sim l 1 1 M P _ _ a rt rt).2.2.2.2.2.1 c b he
  have i := PadicHodge.laws'.ine 1 l M P (fun _ => t) (fun _ => b) a rt rb (fun _ => hb) cb
  exact ⟨i.1, i.2 _ db⟩

lemma eps_th (g : G) : eps l g * ((th (ez l) g : Ol l) : Ql l) = 1 := by
  have e : zO l (ez l g) * (th (ez l) g : Ol l) = 1 := by
    show zO l _ * zO l _ = 1
    rw [← map_mul, Units.mul_inv, map_one]
  exact congrArg Subtype.val e


end UnitaryHeckeCharacter
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Pointwise Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
namespace UnitaryHeckeCharacter
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {M : Fld} {θ θ' : G → ℤ_[l]ˣ}

def A (θ θ' : G → ℤ_[l]ˣ) (P : Ideal Zb) : Prop := ∀ g ∈ Ine P, θ g = ez l g ∧ θ' g = 1
def Alt (θ θ' : G → ℤ_[l]ˣ) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
  A θ θ' P ∨ ∀ g ∈ Ine P, θ g = 1 ∧ θ' g = ez l g
def wj (θ θ' : G → ℤ_[l]ˣ) (j : Qb →+* Ql l) : ℤ := if ∃ P, LocalLiftingRing.Induces j P ∧ A θ θ' P then 1 else 0

lemma wj_eq_ite {j : Qb →+* Ql l} {P : Ideal Zb} (h : LocalLiftingRing.Induces j P) : wj θ θ' j = if A θ θ' P then 1 else 0 :=
  if_congr ⟨fun ⟨_, h', a⟩ => PolarisedDeformation.th2.induces_uniq h h' ▸ a, fun a => ⟨P, h, a⟩⟩ rfl rfl

lemma rp (hc : IsContinuousPadicChar (Gal M) θ) : IsRep (Gal M) (PolarisedDeformation.c1 (th θ)) := PolarisedDeformation.hf.c1_rep (th_hom hc.1) (th_cont hc)

lemma dRw (fd : FiniteDimensional ℚ M) (hc : IsContinuousPadicChar (Gal M) θ) {w : (Qb →+* Ql l) → ℤ}
    (h : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ((∀ g ∈ Ine P, θ g = ez l g) ∧ ∀ j, LocalLiftingRing.Induces j P → w j = 1) ∨
      ((∀ g ∈ Ine P, θ g = 1) ∧ ∀ j, LocalLiftingRing.Induces j P → w j = 0)) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l M P (PolarisedDeformation.c1 (th θ)) fun j => {w j} := by
  intro P hP hl
  rcases h P hP hl with ⟨a, w1⟩ | ⟨b, w0⟩
  · exact PolarisedDeformation.hf.deRham_congr_weights₂ (character_crystalline_and_deRham fd hP hl (rp hc) (b := th (ez l)) (c := 1) (fun g => by simpa using eps_th (l := l) g)
      fun g hg => by simp only [th, a g hg.1]).2 fun j hj => by rw [w1 j hj]
  · exact PolarisedDeformation.hf.deRham_congr_weights₂ (character_crystalline_and_deRham fd hP hl (rp hc) (b := 1) (c := 0) (fun g => by simp)
      fun g hg => by simp [th, b g hg.1]).2 fun j hj => by rw [w0 j hj]

lemma dR1 (fd : FiniteDimensional ℚ M) (hc : IsContinuousPadicChar (Gal M) θ) (hA : Alt θ θ') :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l M P (PolarisedDeformation.c1 (th θ)) fun j => {wj θ θ' j} :=
  dRw fd hc fun P hP hl => by
    by_cases a : A θ θ' P
    · exact Or.inl ⟨fun g hg => (a g hg).1, fun j hj => by rw [wj_eq_ite hj, if_pos a]⟩
    · exact Or.inr ⟨fun g hg => ((hA P hP hl).resolve_left a g hg).1, fun j hj => by rw [wj_eq_ite hj, if_neg a]⟩

lemma dR2 (fd : FiniteDimensional ℚ M) (hc : IsContinuousPadicChar (Gal M) θ') (hA : Alt θ θ') :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l M P (PolarisedDeformation.c1 (th θ')) fun j => {1 - wj θ θ' j} :=
  dRw fd hc fun P hP hl => by
    by_cases a : A θ θ' P
    · exact Or.inr ⟨fun g hg => (a g hg).2, fun j hj => by rw [wj_eq_ite hj, if_pos a]; rfl⟩
    · exact Or.inl ⟨fun g hg => ((hA P hP hl).resolve_left a g hg).2, fun j hj => by rw [wj_eq_ite hj, if_neg a]; rfl⟩

lemma hk [NumberField M] (ι : Ql l ≃+* ℂ) (hc : IsContinuousPadicChar (Gal M) θ)
    (hd : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ m, PadicHodge.deRhamWithHodgeTateWeights 1 l M P (PolarisedDeformation.c1 (th θ)) m) :
    ∃ (η : AutomorphicRepresentationsGL.Hecke M) (a : (M →+* ℂ) → ℤ), LocalCoefficients.Alg η a ∧ AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η (fun g => ((th θ g : Ol l) : Ql l)) ∧
      ∀ w : (Qb →+* Ql l) → ℤ, (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l M P (PolarisedDeformation.c1 (th θ)) fun j => {w j}) →
        ∀ j, a (ι.toRingHom.comp (j.comp (algebraMap M Qb))) = w j := by
  obtain ⟨η, a, ν, hc', hwt, hν, he⟩ := PolarisedDeformation.quotientKrullDim.setup ι (th θ) (rp hc) hd
  exact ⟨η, a, LocalCoefficients.alg_of_wt hwt, hc', fun w h j => PolarisedDeformation.quotientKrullDim.ht_eq hν he h j⟩

lemma tj (ι : Ql l ≃+* ℂ) [NumberField M] (τ : M →+* ℂ) :
    ∃ j : Qb →+* Ql l, ι.toRingHom.comp (j.comp (algebraMap M Qb)) = τ := by
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
  exact ⟨ι.symm.toRingHom.comp φ, RingHom.ext fun x => by simpa using hφ x⟩

end UnitaryHeckeCharacter
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Pointwise Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
namespace UnitaryHeckeCharacter
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {M : Fld} {θ θ' : G → ℤ_[l]ˣ}

lemma not_forall_inertia_character_eq_one [NumberField M] (ι : Ql l ≃+* ℂ) (hc : IsContinuousPadicChar (Gal M) θ) (hA : Alt θ θ') {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) : ¬ ∀ g ∈ Ine P, ez l g = 1 := by
  intro hz
  have h1 : ∀ g ∈ Ine P, θ g = ez l g ∧ θ g = 1 := fun g hg => by
    rcases hA P hP hl with a | b
    · exact ⟨(a g hg).1, (a g hg).1.trans (hz g hg)⟩
    · exact ⟨(b g hg).1.trans (hz g hg).symm, (b g hg).1⟩
  obtain ⟨η, a, -, -, H⟩ := hk ι hc fun P hP hl => ⟨_, dR1 inferInstance hc hA P hP hl⟩
  have v : ∀ c : ℤ, (c = 0 ∨ c = 1) → ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' →
      PadicHodge.deRhamWithHodgeTateWeights 1 l M P' (PolarisedDeformation.c1 (th θ)) fun j => {if LocalLiftingRing.Induces j P then c else wj θ θ' j} := fun c hc' =>
    dRw inferInstance hc fun P' hP' hl' => by
      by_cases e : P' = P
      · subst e
        rcases hc' with rfl | rfl
        · exact Or.inr ⟨fun g hg => (h1 g hg).2, fun j hj => if_pos hj⟩
        · exact Or.inl ⟨fun g hg => (h1 g hg).1, fun j hj => if_pos hj⟩
      · have ne : ∀ j : Qb →+* Ql l, LocalLiftingRing.Induces j P' → ¬ LocalLiftingRing.Induces j P := fun j hj hj' => e (PolarisedDeformation.th2.induces_uniq hj hj')
        by_cases a : A θ θ' P'
        · exact Or.inl ⟨fun g hg => (a g hg).1, fun j hj => by rw [if_neg (ne j hj), wj_eq_ite hj, if_pos a]⟩
        · exact Or.inr ⟨fun g hg => ((hA P' hP' hl').resolve_left a g hg).1,
            fun j hj => by rw [if_neg (ne j hj), wj_eq_ite hj, if_neg a]⟩
  obtain ⟨j, hj'⟩ := TameTaylorWilesSystems.FontaineLaffailleLifts.ex_j (k := ⊥) (l := l) ⟨inferInstance, hP, hl⟩
  have hj : LocalLiftingRing.Induces j P := hj'
  have e := (H _ (v 0 (Or.inl rfl)) j).symm.trans (H _ (v 1 (Or.inr rfl)) j)
  rw [if_pos hj, if_pos hj] at e
  exact absurd e (by norm_num)

lemma galoisCharacter_conj_invariant (s h : G) : ez l (s * h * s⁻¹) = ez l h := by
  rw [galoisCharacter_map_mul, galoisCharacter_map_mul, mul_comm (ez l s), mul_assoc, ← galoisCharacter_map_mul, mul_inv_cancel,
    show ez l (1 : G) = 1 from map_one (cyclotomicCharacter Qb l), mul_one]

lemma weight_choice_smul_iff_not (hA : Alt θ θ') (ez0 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ ∀ g ∈ Ine P, ez l g = 1)
    (hIL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal M) {s : G}
    (hs : ∀ g ∈ Gal M, θ' g = θ (s * g * s⁻¹)) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    A θ θ' (s⁻¹ • P) ↔ ¬ A θ θ' P := by
  have hQ : (s⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
  have lQ : (l : Zb) ∈ s⁻¹ • P := by rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, sl]; exact hl
  have c : ∀ h ∈ Ine (s⁻¹ • P), s * h * s⁻¹ ∈ Ine P ∧ θ' h = θ (s * h * s⁻¹) := fun h hh =>
    ⟨by simpa using mem_Ine_smul.1 hh, hs h (hIL _ hQ lQ hh)⟩
  constructor
  · intro aQ aP
    exact ez0 _ hQ lQ fun h hh => by rw [← galoisCharacter_conj_invariant s h, ← (aP _ (c h hh).1).1, ← (c h hh).2, (aQ h hh).2]
  · intro naP
    refine (hA _ hQ lQ).resolve_right fun bQ => ez0 _ hQ lQ fun h hh => ?_
    rw [← (bQ h hh).2, (c h hh).2, ((hA P hP hl).resolve_left naP _ (c h hh).1).1]

lemma weight_comp_conj_eq_one_sub (hA : Alt θ θ') (ez0 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ ∀ g ∈ Ine P, ez l g = 1)
    (hIL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal M) {s : G}
    (hs : ∀ g ∈ Gal M, θ' g = θ (s * g * s⁻¹)) (j : Qb →+* Ql l) :
    wj θ θ' (j.comp (s : Qb →+* Qb)) = 1 - wj θ θ' j := by
  obtain ⟨P, hP, hl, hj⟩ := exI j
  rw [wj_eq_ite (PolarisedDeformation.th2.induces_smul (g := s) (fun _ => rfl) hj), wj_eq_ite hj]
  have f := weight_choice_smul_iff_not hA ez0 hIL hs hP hl
  by_cases a : A θ θ' P <;> simp [a, f]

lemma swp (ι : Ql l ≃+* ℂ) {K L : Fld} [NumberField L] (hKL : K ≤ L) {a : (L →+* ℂ) → ℤ}
    (ha : ∀ j, a (ι.toRingHom.comp (j.comp (algebraMap L Qb))) = wj θ θ' j)
    (hf : ∀ s ∈ Gal K, s ∉ Gal L → ∀ j, wj θ θ' (j.comp (s : Qb →+* Qb)) = 1 - wj θ θ' j)
    (τ τ' : L →+* ℂ) (h : ∀ x : L, (x : Qb) ∈ K → τ x = τ' x) (ne : τ ≠ τ') : a τ' = 1 - a τ := by
  obtain ⟨j, rfl⟩ := tj ι τ
  obtain ⟨j', rfl⟩ := tj ι τ'
  obtain ⟨g, e⟩ := PolarisedDeformation.th2.emb_conj j j'
  have gK : g ∈ Gal K := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => j.injective <| (e x).trans <| by
    have := h ⟨x, hKL hx⟩ hx
    simpa using this.symm
  have gL : g ∉ Gal L := fun hg => ne <| RingHom.ext fun y => by
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y y.2
    simp [← e, this]
  have : j' = j.comp (g : Qb →+* Qb) := RingHom.ext fun x => (e x).symm
  subst this
  rw [ha, ha, hf g gK gL j]

end UnitaryHeckeCharacter
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Pointwise Classical Matrix
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
namespace UnitaryHeckeCharacter
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {l : ℕ} [Fact l.Prime] {L K : Fld} {θ θ' : G → ℤ_[l]ˣ}

lemma norm_sq_eq_of_discriminant_nonpos {x y : ℂ} {a q : ℝ} (h1 : x + y = a) (h2 : x * y = q) (h : a ^ 2 ≤ 4 * q) : ‖x‖ ^ 2 = q := by
  have hy : y = a - x := by linear_combination h1
  subst hy
  have e := congrArg Complex.re h2
  have e' := congrArg Complex.im h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at e e'
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases mul_eq_zero.1 (show x.im * (a - 2 * x.re) = 0 by linear_combination e') with h0 | h0
  · have s : (2 * x.re - a) ^ 2 = 0 := le_antisymm (by rw [h0] at e; nlinarith) (sq_nonneg _)
    have t : a - 2 * x.re = 0 := by linarith [(pow_eq_zero_iff two_ne_zero).1 s]
    linear_combination e - x.re * t
  · linear_combination e - x.re * h0

lemma add_conj_eq_one_of_norm_sq_eq [NumberField L] {η : AutomorphicRepresentationsGL.Hecke L} {a : (L →+* ℂ) → ℤ} (al : LocalCoefficients.Alg η a) {P : Ideal Zb} (hP : P.IsMaximal)
    (hn : ‖((η.loc (AutomorphicRepresentationsGL.ptk L P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ)‖ ^ 2 = (GaloisComparison.qq L P : ℝ)) (τ : L →+* ℂ) :
    a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = 1 := by
  obtain ⟨⟨r, hr⟩, -⟩ := (AutomorphicRepresentationsGL.heckeAbs L).2 η
  have q1 : ((GaloisComparison.qq L P : ℕ) : ℝ) = SymplecticTransfer.qv (AutomorphicRepresentationsGL.ptk L P hP).v := ClassFieldsTheory.H.residueCard_cast_eq (AutomorphicRepresentationsGL.ptk L P hP)
  have q2 : (1 : ℝ) < GaloisComparison.qq L P := by
    have : 2 ≤ GaloisComparison.qq L P := GaloisComparison.two_le_residueCard₄ inferInstance hP
    exact_mod_cast this
  have q0 : (0 : ℝ) < GaloisComparison.qq L P := by linarith
  have h3 := hr (AutomorphicRepresentationsGL.localIdeleEmbedding₂ _ (SymplecticTransfer.unif (AutomorphicRepresentationsGL.ptk L P hP).v))
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, ← q1, Real.inv_rpow q0.le, ← Real.rpow_neg q0.le] at h3
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, h3, ← Real.rpow_natCast, ← Real.rpow_mul q0.le] at hn
  have h4 := (Real.rpow_right_inj q0 q2.ne').1 (hn.trans (Real.rpow_one _).symm)
  have e : ((a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) : ℤ) : ℝ) = 1 := (LocalCoefficients.Gal.alg_abs η al hr τ).trans (by push_cast at h4; linarith)
  exact_mod_cast e

lemma fz [NumberField L] {ι : Ql l ≃+* ℂ} {η : AutomorphicRepresentationsGL.Hecke L} (hc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((th θ g : Ol l) : Ql l))
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hθ : IsHom (Gal L) θ) (un : ∀ g ∈ Ine P ⊓ Gal L, θ g = 1)
    {φ : G} (hφ : IsFrob L P φ) :
    ((η.loc (AutomorphicRepresentationsGL.ptk L P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = ι ((zO l (θ φ) : Ol l) : Ql l) := by
  have u := TotallyRealModularity.Ch.unr_off hc hP hl fun g hg => by simp [th, un g hg]
  rw [← TotallyRealModularity.Ch.frob_eta hc hP hl u hφ]
  have h1 : θ 1 = 1 := by simpa using hθ 1 (one_mem _) 1 (one_mem _)
  have h2 : θ φ⁻¹ = (θ φ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hθ _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel, h1])
  simp [th, h2]

lemma gal_antitone_of_le (h : K ≤ L) : Gal L ≤ Gal K := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

lemma exists_goodAt_prime {W : WeierstrassCurve Qb} (hB : EllipticTateModule.T.GoodReductionBasics) (hO : IsEllipticCurveOver L W) :
    ∃ (P : Ideal Zb) (a : ℤ), P.IsMaximal ∧ (l : Zb) ∉ P ∧ GoodAt L W P a := by
  obtain ⟨B, hB'⟩ := (hB L W hO).1
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (B.sup id + l + 1)
  obtain ⟨P, hP, hpP⟩ := exists_over hp
  have cop : ∀ q : ℕ, q.Prime → q ≠ p → (q : Zb) ∉ P := fun q hq ne hqP => by
    obtain ⟨u, v, e⟩ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hp).2 ne)
    refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have e2 := congrArg (Int.cast : ℤ → Zb) e
    push_cast at e2
    rw [← e2]
    exact P.add_mem (P.mul_mem_left _ hqP) (P.mul_mem_left _ hpP)
  obtain ⟨a, ha⟩ := hB' P hP fun q hq hq' => cop q hq' (by
    have : q ≤ B.sup id := Finset.le_sup (f := id) hq
    omega)
  exact ⟨P, a, hP, cop l Fact.out (by omega), ha⟩

lemma infinityType_add_conj_eq_one {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W} {ρ : Rep 2 ℤ_[l]} (hB : EllipticTateModule.T.GoodReductionBasics) (hT : EllipticTateModule.T.TateModuleGoodReduction)
    [NumberField L] {ι : Ql l ≃+* ℂ} (hO : IsEllipticCurveOver K W) (hTa : Tate K W e ρ) (hS : Spl K L ρ θ θ') {η : AutomorphicRepresentationsGL.Hecke L}
    {a : (L →+* ℂ) → ℤ} (al : LocalCoefficients.Alg η a) (hc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((th θ g : Ol l) : Ql l)) (τ : L →+* ℂ) :
    a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = 1 := by
  obtain ⟨hKL, fd, -, -, cz, cz', ⟨X, hX⟩, -, -⟩ := hS
  have oL : IsEllipticCurveOver L W := ⟨fd, hKL hO.a₁, hKL hO.a₂, hKL hO.a₃, hKL hO.a₄, hKL hO.a₆, hO.ne⟩
  have tL : Tate L W e ρ := ⟨hTa.1, fun g hg => hTa.2 g (gal_antitone_of_le hKL hg)⟩
  obtain ⟨P, b, hP, hl, gd⟩ := exists_goodAt_prime (l := l) hB oL
  obtain ⟨un, fr⟩ := hT l L W e ρ P b oL tL hP gd hl
  have un1 : ∀ g ∈ Ine P ⊓ Gal L, θ g = 1 := fun g hg => by
    have h := hX g hg.2
    rw [un g hg, mul_one, mul_inv_cancel] at h
    exact Units.ext (by simpa using (congrFun (congrFun h 0) 0).symm)
  haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob L P
  obtain ⟨t1, d1, -⟩ := fr φ hφ
  have h := hX φ hφ.1
  rw [Units.val_mul, Units.val_mul] at h
  have t2 : (θ φ : ℤ_[l]) + θ' φ = b := by
    have := congrArg Matrix.trace h
    rwa [Matrix.trace_units_conj, t1, Matrix.trace_fin_two_of, eq_comm] at this
  have d2 : (θ φ : ℤ_[l]) * θ' φ = normOfPlaceUnder L P := by
    have := congrArg Matrix.det h
    rw [Matrix.det_units_conj, d1, Matrix.det_fin_two_of] at this
    simpa using this.symm
  let R : ℤ_[l] →+* ℂ := ι.toRingHom.comp ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom)
  have b2 : (b : ℝ) ^ 2 ≤ 4 * (normOfPlaceUnder L P : ℝ) := by exact_mod_cast ((hB L W oL).2 P b hP gd).2.2.1
  have n := norm_sq_eq_of_discriminant_nonpos (x := R (θ φ)) (y := R (θ' φ)) (a := b) (q := normOfPlaceUnder L P) (by rw [← map_add, t2]; simp)
    (by rw [← map_mul, d2]; simp) b2
  exact add_conj_eq_one_of_norm_sq_eq al hP (by rw [fz hc hP hl cz.1 un1 hφ]; exact n) τ

end UnitaryHeckeCharacter
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
open UnitaryHeckeCharacter

theorem hcw (_hX : EllipticTateModule.T.TateModuleExistence) (hB : EllipticTateModule.T.GoodReductionBasics) (hT : EllipticTateModule.T.TateModuleGoodReduction) (_hD : EllipticTateModule.T.TateDeterminantCyclotomic) (_hO : EllipticTateModule.T.OrdinaryUnramifiedQuotient) : T.CMHeckeCharacterWeights := by
  intro l _ ι K L _ W e ρ θ θ' hO hTa hS
  obtain ⟨hKL, -, -, sp, cz, cz', -, cj, alt⟩ := id hS
  have hA : Alt θ θ' := alt
  obtain ⟨η, a, al, rc, H⟩ := hk ι cz fun P hP hl => ⟨_, dR1 inferInstance cz hA P hP hl⟩
  obtain ⟨η', a', al', rc', H'⟩ := hk ι cz' fun P hP hl => ⟨_, dR2 inferInstance cz' hA P hP hl⟩
  have wa := H _ (dR1 inferInstance cz hA)
  have wa' := H' _ (dR2 inferInstance cz' hA)
  have e' : a' = fun τ => 1 - a τ := funext fun τ => by
    obtain ⟨j, rfl⟩ := tj ι τ
    rw [wa, wa']
  subst e'
  have ez0 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ ∀ g ∈ Ine P, ez l g = 1 :=
    fun P hP hl => not_forall_inertia_character_eq_one ι cz hA hP hl
  have hIL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal L :=
    fun P hP hl => (Ine_le_Dec P).trans (sp P hP hl)
  refine ⟨η, η', a, al, al', fun τ => ?_, infinityType_add_conj_eq_one hB hT hO hTa hS al rc,
    swp ι hKL wa fun s hs hs' j => weight_comp_conj_eq_one_sub hA ez0 hIL (cj s hs hs') j, rc, rc'⟩
  obtain ⟨j, rfl⟩ := tj ι τ
  rw [wa]
  unfold wj
  split_ifs <;> simp

end EllipticTateModule.UnitaryHeckeCharacterCM

end
end
