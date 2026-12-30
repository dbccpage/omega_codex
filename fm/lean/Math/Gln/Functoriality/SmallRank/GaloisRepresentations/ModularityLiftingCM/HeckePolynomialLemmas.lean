import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.TransportStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ComplexParameterHeckeResidue

theorem inf_embedding_eq_complexParameter {k : Type} [Field k] [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (w : AutomorphicRepresentationsGL.CP k) :
    π.inf w.1.embedding = AutomorphicRepresentationsGL.pz (π.parC w) := by
  have e : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding _
  have h1 : ¬ (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [e]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have h2 : w.1.embedding = (InfinitePlace.mk w.1.embedding).embedding := by rw [e]
  unfold Cusp.inf
  rw [dif_neg h1, if_pos h2]
  congr 2
  exact Subtype.ext e

theorem one_of {x : ℤ × ℂ} (hr : x.2.re = 0) (h : x.2 + (x.1 : ℂ) / 2 ∈ ({1 / 2, -1 / 2} : Multiset ℂ)) :
    x.2 = 0 ∧ (x.1 = 1 ∨ x.1 = -1) := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  have z : ∀ t : ℂ, x.2 + (x.1 : ℂ) / 2 = t → t.im = 0 → x.2 = 0 ∧ (x.1 : ℝ) = 2 * t.re := fun t e h0 => by
    have e1 := congrArg Complex.im e
    have e2 := congrArg Complex.re e
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.intCast_im, Complex.add_re, Complex.div_ofNat_re,
      Complex.intCast_re] at e1 e2
    refine ⟨Complex.ext (by simpa using hr) (by simp; linarith), by linarith⟩
  rcases h with e | e
  · obtain ⟨a, b⟩ := z _ e (by simp)
    refine ⟨a, Or.inl ?_⟩
    have : ((x.1 : ℤ) : ℝ) = 1 := by rw [b]; simp
    exact_mod_cast this
  · obtain ⟨a, b⟩ := z _ e (by simp)
    refine ⟨a, Or.inr ?_⟩
    have : ((x.1 : ℤ) : ℝ) = -1 := by rw [b]; norm_num
    exact_mod_cast this

theorem par_of {M : Multiset (ℤ × ℂ)} (h : AutomorphicRepresentationsGL.pz M = {1 / 2, -1 / 2}) (h0 : ∀ a ∈ M, a.2.re = 0) :
    M = {(1, 0), (-1, 0)} := by
  have hc : Multiset.card M = 2 := by
    have := congrArg Multiset.card h
    simpa [AutomorphicRepresentationsGL.pz] using this
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hc
  have mem : ∀ x ∈ ({a, b} : Multiset (ℤ × ℂ)), x.2 = 0 ∧ (x.1 = 1 ∨ x.1 = -1) := fun x hx =>
    one_of (h0 x hx) (h ▸ Multiset.mem_map_of_mem (fun a : ℤ × ℂ => a.2 + (a.1 : ℂ) / 2) hx)
  obtain ⟨a2, a1⟩ := mem a (by simp)
  obtain ⟨b2, b1⟩ := mem b (by simp)
  have hs := congrArg Multiset.sum h
  simp only [AutomorphicRepresentationsGL.pz, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, a2, b2, zero_add] at hs
  have hs' : ((a.1 + b.1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination 2 * hs
  have hab : a.1 + b.1 = 0 := by exact_mod_cast hs'
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only at a2 b2 a1 b1 hab
  subst a2 b2
  rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl
  · norm_num at hab
  · rfl
  · exact Multiset.pair_comm _ _
  · norm_num at hab

theorem res_eq {l : ℕ} [Fact l.Prime] {x y : Ol l} (h : ‖(x : Ql l) - (y : Ql l)‖ < 1) :
    residue (Ol l) x = residue (Ol l) y := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  intro hu
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  have e := congrArg (fun t : Ol l => ‖(t : Ql l)‖) hz
  simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, norm_mul, OneMemClass.coe_one, norm_one] at e
  have hz1 : ‖(z : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 z.2
  have : ‖(x : Ql l) - (y : Ql l)‖ * ‖(z : Ql l)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz1) h
  linarith

end ModularityOverCMFields.ComplexParameterHeckeResidue
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ComplexParameterHeckeResidue

theorem satR_eq_satake_loc {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (v : AutomorphicTensorProduct.Pl k) :
    RamanujanSelberg.satR π v = AutomorphicTensorProduct.sat (π.loc v) := rfl

theorem hp2_of {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) {α β c : ℂ}
    (hs : AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt k P hP).v) = {α, β}) (ab : α * β = 1)
    (hc : ((√(GaloisComparison.qq k P : ℝ) : ℝ) : ℂ) * (α + β) = c) :
    TotallyRealModularity.hp2 π P hP = X ^ 2 - C c * X + C ((GaloisComparison.qq k P : ℕ) : ℂ) := by
  set s : ℂ := ((√(GaloisComparison.qq k P : ℝ) : ℝ) : ℂ) with hs0
  have ss : s * s = ((GaloisComparison.qq k P : ℕ) : ℂ) := by
    rw [hs0, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have sq : ((GaloisComparison.qq k P : ℕ) : ℂ) = s * α * (s * β) := by linear_combination -ss - (s * s) * ab
  rw [TotallyRealModularity.hp2, hs, sq, ← hc]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, map_mul, map_add]
  rw [← hs0]
  ring

theorem cong_H {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (A : Matrix (Fin 2) (Fin 2) (Ol l)) (c : ℂ) (q : ℕ)
    (hc : ‖ι.symm c‖ ≤ 1) (ht : ‖ι.symm c - ((A.trace : Ol l) : Ql l)‖ < 1) (hd : ((A.det : Ol l) : Ql l) = q) :
    ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = X ^ 2 - C c * X + C (q : ℂ) ∧
      H.map (residue (Ol l)) = (A.map (residue (Ol l))).charpoly := by
  refine ⟨X ^ 2 - C (⟨ι.symm c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hc⟩ : Ol l) * X + C A.det, ?_, ?_⟩
  · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    have e1 : algebraMap (Ol l) (Ql l) A.det = q := hd
    have e2 : algebraMap (Ol l) (Ql l) (⟨ι.symm c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hc⟩ : Ol l) = ι.symm c := rfl
    rw [e1, e2]
    simp
  · rw [Matrix.charpoly_map, Matrix.charpoly_fin_two]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rw [res_eq (x := ⟨ι.symm c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hc⟩) (y := A.trace) ht]

end ModularityOverCMFields.ComplexParameterHeckeResidue
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsLocalRing Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ComplexParameterHeckeResidue
variable {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k] {σ : k ≃+* K}
  {τ : Qb ≃+* AlgebraicClosure K} {e : G → TotallyRealModularity.Γ K} {p : ℕ} [Fact p.Prime]

theorem place_map_ringEquiv_cancel {pl : RamanujanSelberg.Pl K ≃ RamanujanSelberg.Pl k}
    (hpl : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* K) x ∈ v.asIdeal) (u : RamanujanSelberg.Pl k) :
    pl (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u) = u := by
  refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [hpl]
  show (RingOfIntegers.mapRingEquiv σ).symm (RingOfIntegers.mapRingHom (σ : k →+* K) x) ∈ u.asIdeal ↔ x ∈ u.asIdeal
  have : (RingOfIntegers.mapRingEquiv σ).symm (RingOfIntegers.mapRingHom (σ : k →+* K) x) = x := by ext; simp
  rw [this]

theorem det_frob (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)} {R : Rep 2 (Ol p)}
    {Y : GL (Fin 2) (Ql p)}
    (dt : ∀ s : TotallyRealModularity.Γ K, (ρ s).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (AlgebraicClosure K) p s.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (hY : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (p : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ) :
    (((R φ⁻¹).val.det : Ol p) : Ql p) = ((GaloisComparison.qq k P : ℕ) : Ql p) := by
  have hg : φ⁻¹ ∈ Gal k := inv_mem hφ.1
  have hdet : (ρ (e φ⁻¹)).val.det = eps p φ⁻¹ := by
    rw [dt, eps]
    exact congrArg (fun x : ℤ_[p]ˣ => algebraMap ℚ_[p] (PadicAlgCl p) ((x : ℤ_[p]) : ℚ_[p])) (TotallyRealModularity.Se.cyc_e M p hg)
  have h1 := TotallyRealModularity.Se.det_dual (ρ := fun g => ρ (e g)) hdet (hY _ hg)
  rw [DworkFamily.CyclotomicEmbeddingExponent.eps_inv hP hl hφ] at h1
  have h2 : (gen R φ⁻¹).val.det = (((R φ⁻¹).val.det : Ol p) : Ql p) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]; rfl
  rw [← h2]
  have hq : ((GaloisComparison.qq k P : ℕ) : Ql p) ≠ 0 := fun h => by
    rw [h, inv_zero, zero_mul] at h1; exact zero_ne_one h1
  calc (gen R φ⁻¹).val.det = (GaloisComparison.qq k P : Ql p) * ((GaloisComparison.qq k P : Ql p)⁻¹ * (gen R φ⁻¹).val.det) := by
        rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    _ = _ := by rw [h1, mul_one]

theorem tr_frob (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)} {R : Rep 2 (Ol p)}
    (dual : TotallyRealModularity.DualRed (Gal k) R (fun g => r (e g))) {φ : G} (hφ : φ ∈ Gal k) (ι : Ql p ≃+* ℂ) {c : ℂ}
    (h : ‖ι.symm c - ((r (e φ)).val.trace.val : PadicAlgCl p)‖ < 1) :
    ‖ι.symm c‖ ≤ 1 ∧ ‖ι.symm c - (((R φ⁻¹).val.trace : Ol p) : Ql p)‖ < 1 := by
  have h2 := TotallyRealModularity.Se.res_tr dual (TotallyRealModularity.Se.hom_of M r) hφ
  have g1 : (gen R φ⁻¹).val.trace = (((R φ⁻¹).val.trace : Ol p) : Ql p) := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]; rfl
  rw [g1] at h2
  have hn : ‖(((r (e φ)).val.trace.val : ℕ) : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  constructor
  · have : ι.symm c = (ι.symm c - (((r (e φ)).val.trace.val : ℕ) : PadicAlgCl p)) +
        (((r (e φ)).val.trace.val : ℕ) : PadicAlgCl p) := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hn)
  · have : ι.symm c - (((R φ⁻¹).val.trace : Ol p) : Ql p) =
        (ι.symm c - (((r (e φ)).val.trace.val : ℕ) : PadicAlgCl p)) -
        ((((R φ⁻¹).val.trace : Ol p) : Ql p) - (((r (e φ)).val.trace.val : ℕ) : PadicAlgCl p)) := by ring
    rw [this, sub_eq_add_neg _ (_ - _)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rwa [norm_neg]))

end ModularityOverCMFields.ComplexParameterHeckeResidue
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsLocalRing Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ComplexParameterHeckeResidue

theorem formOverModelExists_of_inputs (dn : RamanujanSelberg.Dn) (tr : RamanujanSelberg.Tr) (ez : RamanujanSelberg.HalfIntegralExponentsVanish) (cc : TotallyRealModularity.CentralCharacterFromSatake) : ModelFieldAutomorphy.FormOverModelExists := by
  intro K _ _ _ k _ _ σ τ e M p _ ρ r R Y ι f' p5 sp rep hY res dual dt tr' w0 hp ev
  obtain ⟨π, hn, hsat, hinf, -, -⟩ := dn K f'
  obtain ⟨pl, hpl, hT⟩ := tr k K σ
  obtain ⟨⟨⟨m, π₀⟩, hm, hU⟩, hn', hinf', hv⟩ := hT π
  have m2 : m = 2 := hn'.trans (hn.trans w0.1)
  subst m2
  have pp : ∀ u, pl (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u) = u := place_map_ringEquiv_cancel hpl
  have eig : ∀ u c, HasEig f' (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u) c → ∃ α β : ℂ, (π₀.loc u).Sph ∧
      AutomorphicTensorProduct.sat (π₀.loc u) = {α, β} ∧ α * β = 1 ∧
      (√(TotallyRealModularity.q (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u)) : ℝ) * (α + β) = c := fun u c ⟨α, β, hS, ab, hc⟩ => by
    obtain ⟨s1, s2⟩ := hsat _ _ hS
    have h1 := (hv (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u)).1.2 s1
    have h2 := (hv (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u)).2.1 s1
    rw [pp] at h1 h2
    exact ⟨α, β, h1, h2.trans s2, ab, hc⟩
  have inf0 : ∀ t : k →+* ℂ, π₀.inf t = {1 / 2, -1 / 2} := fun t => by
    have h1 := hinf' (t.comp (σ.symm : K →+* k))
    have h2 : (t.comp (σ.symm : K →+* k)).comp (σ : k →+* K) = t := by ext; simp
    rw [h2] at h1
    exact h1.trans (hinf _ _ (w0.2 _))
  have ez' := ez k ⟨⟨2, π₀⟩, hm, hU⟩ fun t z hz => by
    have hz' : z ∈ ({1 / 2, -1 / 2} : Multiset ℂ) := inf0 t ▸ hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  have par : ∀ w, π₀.parC w = {(1, 0), (-1, 0)} := fun w =>
    par_of (by rw [← inf_embedding_eq_complexParameter]; exact inf0 _) (ez'.2 w)
  have evk := (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ)).injective.tendsto_cofinite.eventually ev
  have W : W0 π₀ := ⟨hU, par, cc k 2 π₀ two_pos hU (evk.mono fun u ⟨c, hE, _⟩ => by
    obtain ⟨α, β, -, hs, ab, -⟩ := eig u c hE
    show (AutomorphicTensorProduct.sat (π₀.loc u)).prod = 1
    rw [hs]; simpa using ab)⟩
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev evk
  refine ⟨π₀, W, fun P hP hpP => ?_, insert p B, fun P hP o => ?_⟩
  · have hu : (p : 𝓞 K) ∈ (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) (PolarisedDeformation.pt k P hP).v).asIdeal := by
      show (RingOfIntegers.mapRingEquiv σ).symm (p : 𝓞 K) ∈ (PolarisedDeformation.pt k P hP).v.asIdeal
      rw [map_natCast]
      change (p : 𝓞 k) ∈ P.under (𝓞 k)
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hpP
    obtain ⟨c, hE⟩ := hp _ hu
    obtain ⟨α, β, s, -⟩ := eig _ c hE
    exact ⟨hP, s⟩
  · have o' : Off B P := fun q hq => o q (Finset.mem_insert_of_mem hq)
    have hl : (p : Zb) ∉ P := o p (Finset.mem_insert_self _ _) Fact.out
    obtain ⟨c, hE, hc⟩ := hB P hP o'
    obtain ⟨α, β, s, hs, ab, hcv⟩ := eig _ c hE
    refine ⟨⟨hP, s⟩, fun φ hφ => ?_⟩
    obtain ⟨Φ, hΦ⟩ := TotallyRealModularity.OpenLevelForms.frob_ex M hP hφ (u := (PolarisedDeformation.pt k P hP).v) rfl
    have h1 := hc Φ
    rw [hΦ] at h1
    obtain ⟨n1, t1⟩ := tr_frob M dual hφ.1 ι h1
    have hq : TotallyRealModularity.q (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) (PolarisedDeformation.pt k P hP).v) = GaloisComparison.qq k P :=
      ((HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ P rfl).trans (ArtinSatoTate.Tr.absNorm_comap (RingOfIntegers.mapRingEquiv σ) _).symm).symm
    rw [hq] at hcv
    obtain ⟨H, h3, h4⟩ := cong_H ι (R φ⁻¹).val c (GaloisComparison.qq k P) n1 t1 (det_frob M dt hY hP hl hφ)
    exact ⟨H, h3.trans (hp2_of π₀ P hP hs ab hcv).symm, h4⟩

end ModularityOverCMFields.ComplexParameterHeckeResidue
end
end
