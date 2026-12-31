import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Q
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

theorem sq_mem_of_two {H K : Subgroup G} (h : H.relIndex K = 2) {x : G} (hx : x ∈ K) : x * x ∈ H :=
  (Subgroup.mul_mem_iff_of_index_two (H := H.subgroupOf K) h (a := ⟨x, hx⟩) (b := ⟨x, hx⟩)).2 Iff.rfl

variable {F k F₁ k₁ : Fld} {c : G}

theorem idx (h : Plus F k) (cm : IsCMField k) (hc : IsCx c) : (Gal k).relIndex (Gal F) = 2 := by
  show ((Gal k).subgroupOf (Gal F)).index = 2
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨c, P.cx h hc⟩, fun b => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  by_cases hb : (b : G) ∈ Gal k
  · have : (b : G) * c ∉ Gal k := fun m => P.complexConj_not_mem_gal_of_isCMField h cm hc (by simpa using mul_mem (inv_mem hb) m)
    simp [hb, this]
  · have := P.two h hc b.2 hb
    simp [hb, this]

theorem le_plus (h : Plus F k) (h₁ : Plus F₁ k₁) (le : k ≤ k₁) : F ≤ F₁ := fun a ha =>
  (h₁.2.2 a).2 ⟨le ((h.2.2 a).1 ha).1, ((h.2.2 a).1 ha).2⟩

theorem inf_eq (h : Plus F k) (h₁ : Plus F₁ k₁) (cm : IsCMField k) (hc : IsCx c) (le : k ≤ k₁) :
    Gal k ⊓ Gal F₁ = Gal k₁ := by
  refine le_antisymm (fun g hg => ?_) (le_inf (Gal_anti le) (Gal_anti (P.le h₁)))
  obtain ⟨gk, gF⟩ := Subgroup.mem_inf.1 hg
  by_contra hn
  exact P.complexConj_not_mem_gal_of_isCMField h cm hc (by simpa using mul_mem (inv_mem gk) (Gal_anti le (P.two h₁ hc gF hn)))

theorem idx₁ (h : Plus F k) (h₁ : Plus F₁ k₁) (cm : IsCMField k) (cm₁ : IsCMField k₁) (hc : IsCx c)
    (le : k ≤ k₁) (two : (Gal k₁).relIndex (Gal k) = 2) : (Gal F₁).relIndex (Gal F) = 2 := by
  have a := Subgroup.relIndex_mul_relIndex _ _ _ (Gal_anti le) (Gal_anti (P.le h))
  have b := Subgroup.relIndex_mul_relIndex _ _ _ (Gal_anti (P.le h₁)) (Gal_anti (le_plus h h₁ le))
  rw [two, idx h cm hc] at a
  rw [idx h₁ cm₁ hc, ← a] at b
  omega

theorem pow_mem₁ (h : Plus F k) (h₁ : Plus F₁ k₁) (cm : IsCMField k) (cm₁ : IsCMField k₁) (hc : IsCx c)
    (le : k ≤ k₁) (two : (Gal k₁).relIndex (Gal k) = 2) {φ : G} (hφ : φ ∈ Gal F) (hn : φ ∉ Gal k) {j : ℕ}
    (hj : φ ^ j ∈ Gal k) : φ ^ j ∈ Gal k₁ := by
  have s : φ * φ ∈ Gal k := sq_mem_of_two (idx h cm hc) hφ
  have s₁ : φ * φ ∈ Gal F₁ := sq_mem_of_two (idx₁ h h₁ cm cm₁ hc le two) hφ
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [pow_mul, sq, ← inf_eq h h₁ cm hc le]
    exact ⟨Subgroup.pow_mem _ s m, Subgroup.pow_mem _ s₁ m⟩
  · rw [pow_succ, pow_mul, sq] at hj
    exact (hn (by simpa using mul_mem (inv_mem (Subgroup.pow_mem _ s m)) hj)).elim

theorem strong (h : Plus F k) (h₁ : Plus F₁ k₁) (cm : IsCMField k) (cm₁ : IsCMField k₁) (hc : IsCx c)
    (le : k ≤ k₁) [FiniteDimensional ℚ k₁] (two : (Gal k₁).relIndex (Gal k) = 2) {Q : Ideal Zb} [Q.IsMaximal]
    (hI : Ine Q ⊓ Gal F ≤ Gal k₁) {t : G} (ht : t ∈ Dec Q ⊓ Gal F) (tn : t ∉ Gal k) :
    Dec Q ⊓ Gal k ≤ Gal k₁ := by
  have := h.1
  have : FiniteDimensional ℚ F := P.fd h
  have := nf F
  obtain ⟨φ, hφ⟩ := exists_frob F Q
  have leF : F ≤ k₁ := (P.le h).trans le
  have hk₁ : Gal k₁ ≤ Gal k := Gal_anti le
  obtain ⟨b, i, hi, n, hn, e⟩ := cyc k₁ leF hφ ht.2 ht.1
  have φn : φ ∉ Gal k := fun m => tn (by
    rw [e]; exact mul_mem (mul_mem (Subgroup.pow_mem _ m b) (hk₁ (hI hi))) (hk₁ hn))
  intro g hg
  obtain ⟨gD, gk⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨j, i', hi', n', hn', rfl⟩ := cyc k₁ leF hφ (Gal_anti (P.le h) gk) gD
  have : φ ^ j ∈ Gal k := by
    simpa [mul_assoc] using mul_mem (mul_mem gk (inv_mem (hk₁ hn'))) (inv_mem (hk₁ (hI hi')))
  exact mul_mem (mul_mem (pow_mem₁ h h₁ cm cm₁ hc le two hφ.1 φn this) (hI hi')) hn'

end BaseChangeAndInduction.Q
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
namespace BaseChangeAndInduction.Q
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

variable {F k : Fld} [NumberField k] {c : G}

theorem under_smul {g : G} (hg : g ∈ Gal k) (P : Ideal Zb) : (g • P).under (𝓞 k) = P.under (𝓞 k) := by
  ext x
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • algebraMap (𝓞 k) Zb x = algebraMap (𝓞 k) Zb x :=
    NumberField.RingOfIntegers.ext (mem_Gal.1 (inv_mem hg) _ (x : k).2)
  rw [this]

theorem conjPlace_asIdeal_eq_under_smul [IsCMField k] (hc : IsCx c) (v : AutomorphicTensorProduct.Pl k) {P : Ideal Zb}
    (hP : P.under (𝓞 k) = v.asIdeal) : (AutomorphicTensorProduct.cv v).asIdeal = (c • P).under (𝓞 k) := by
  ext x
  rw [AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap, Ideal.mem_comap, ← hP]
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rw [inv_eq_of_mul_eq_one_right (complexConjugation_sq hc)]
  suffices e : algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom x) =
      c • algebraMap (𝓞 k) Zb x by rw [e]
  exact NumberField.RingOfIntegers.ext (cc_eq hc (x : k))

theorem split_iff [IsCMField k] (h : Plus F k) (hc : IsCx c) (v : AutomorphicTensorProduct.Pl k) {P : Ideal Zb} [P.IsMaximal]
    (hP : P.under (𝓞 k) = v.asIdeal) : AutomorphicTensorProduct.Split v ↔ Dec P ⊓ Gal F ≤ Gal k := by
  have cm : IsCMField k := inferInstance
  have e := conjPlace_asIdeal_eq_under_smul hc v hP
  constructor
  · intro hs t ht
    obtain ⟨tD, tF⟩ := Subgroup.mem_inf.1 ht
    by_contra tn
    have s := AutomorphicRepresentationsGL.La.P.two h hc tF tn
    apply hs
    ext1
    rw [e, ← hP]
    have : c • P = (t * c)⁻¹ • P := by
      rw [mul_inv_rev, mul_smul, mem_Dec.1 (inv_mem tD), inv_eq_of_mul_eq_one_right (complexConjugation_sq hc)]
    rw [this, under_smul (inv_mem s)]
  · intro H hs
    have : P.under (𝓞 k) = (c • P).under (𝓞 k) := by rw [← e, hs, hP]
    obtain ⟨g, gk, hg⟩ := trans_primes k P (c • P) this
    have d : g⁻¹ * c ∈ Dec P := by rw [mem_Dec, mul_smul, hg, inv_smul_smul]
    have f : g⁻¹ * c ∈ Gal F := mul_mem (inv_mem (Gal_anti (AutomorphicRepresentationsGL.La.P.le h) gk)) (AutomorphicRepresentationsGL.La.P.cx h hc)
    exact AutomorphicRepresentationsGL.La.P.complexConj_not_mem_gal_of_isCMField h cm hc (by simpa using mul_mem gk (H ⟨d, f⟩))

theorem galoisGroup_maximalRealSubfield [IsCMField k] (h : Plus F k) :
    letI : Algebra (maximalRealSubfield k) Qb :=
      ((algebraMap k Qb).comp (algebraMap (maximalRealSubfield k) k)).toAlgebra
    GaloisFixingSubgroupOfAlgebra (maximalRealSubfield k) = Gal F := by
  letI : Algebra (maximalRealSubfield k) Qb :=
    ((algebraMap k Qb).comp (algebraMap (maximalRealSubfield k) k)).toAlgebra
  have mG : ∀ g, g ∈ GaloisFixingSubgroupOfAlgebra (maximalRealSubfield k) ↔
      ∀ x : maximalRealSubfield k, g (algebraMap _ Qb x) = algebraMap _ Qb x := fun _ => Iff.rfl
  ext g
  rw [mG, mem_Gal]
  constructor
  · intro H a ha
    obtain ⟨ak, ar⟩ := (h.2.2 a).1 ha
    have mem : (⟨a, ak⟩ : k) ∈ maximalRealSubfield k := fun ψ => by
      obtain ⟨φ, hφ⟩ := ext_emb ψ
      rw [← hφ]; exact ar φ
    exact H ⟨_, mem⟩
  · intro H x
    exact H _ ((h.2.2 _).2 ⟨(x : k).2, fun φ => x.2 (φ.comp (algebraMap k Qb))⟩)

theorem unramifiedCM_iff_inertia_le [IsCMField k] (h : Plus F k) :
    AutomorphicTensorProduct.IsUnramifiedCMField k ↔ ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal k := by
  letI : Algebra (maximalRealSubfield k) Qb :=
    ((algebraMap k Qb).comp (algebraMap (maximalRealSubfield k) k)).toAlgebra
  have tw : IsScalarTower (maximalRealSubfield k) k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  constructor
  · intro H P _
    have := (@CharactersWithLocalConditions.dict (maximalRealSubfield k) k _ _ _ _ _ _ _ tw P _).1.1
      (Ideal.ramificationIdx_eq_one_iff.2 (H ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩))
    rwa [galoisGroup_maximalRealSubfield h, galoisFixingSubgroupOfAlgebra_eq_gal] at this
  · rintro H ⟨q, hq, hq0⟩
    have : q.IsMaximal := (⟨q, hq, hq0⟩ : AutomorphicTensorProduct.Pl k).isMaximal
    obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) q
      (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 k) Zb)]; exact bot_le)
    have e' : P.under (𝓞 k) = q := e
    subst e'
    exact Ideal.ramificationIdx_eq_one_iff.1 ((@CharactersWithLocalConditions.dict (maximalRealSubfield k) k _ _ _ _ _ _ _ tw P _).1.2
      (by rw [galoisGroup_maximalRealSubfield h, galoisFixingSubgroupOfAlgebra_eq_gal]; exact H P hP))

end BaseChangeAndInduction.Q
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace BaseChangeAndInduction.Q
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

variable {F k F₁ k₁ F' k' : Fld} {c : G}

theorem tr_plus (h : Plus F k) : TR F :=
  ⟨AutomorphicRepresentationsGL.La.P.fd h, (isTotallyReal_iff_le_maximalRealSubfield (E := F.toSubfield)).2 fun a ha φ =>
    ((h.2.2 a).1 ha).2 φ⟩

theorem gal_sup (k₁ k' : Fld) : Gal (k₁ ⊔ k') = Gal k₁ ⊓ Gal k' := by
  ext g; rw [mem_Gal_sup, Subgroup.mem_inf]

theorem gal_comp (h : Plus F k) (h₁ : Plus F₁ k₁) (h' : Plus F' k') (cm : IsCMField k) (hc : IsCx c)
    (le₁ : k ≤ k₁) (le' : k ≤ k') : Gal (k₁ ⊔ k') = Gal k ⊓ Gal (F₁ ⊔ F') := by
  rw [gal_sup, gal_sup, ← inf_eq h h₁ cm hc le₁, ← inf_eq h h' cm hc le']
  ext g; simp only [Subgroup.mem_inf]; tauto

theorem fin_idx (k : Fld) [FiniteDimensional ℚ k] : (Gal k).FiniteIndex :=
  ⟨by rw [WeilDeligneTheory.gal_index]; exact Module.finrank_pos.ne'⟩

theorem idx_comp (h : Plus F k) (h₁ : Plus F₁ k₁) (h' : Plus F' k') (cm : IsCMField k) (hc : IsCx c)
    (le₁ : k ≤ k₁) (le' : k ≤ k') : (Gal (k₁ ⊔ k')).relIndex (Gal (F₁ ⊔ F')) = 2 := by
  have := h.1
  have := fin_idx k
  rw [gal_comp h h₁ h' cm hc le₁ le', Subgroup.inf_relIndex_right]
  have hle : Gal (F₁ ⊔ F') ≤ Gal F := Gal_anti ((le_plus h h₁ le₁).trans le_sup_left)
  have two := idx h cm hc
  have a := Subgroup.relIndex_le_of_le_right hle (by rw [two]; norm_num)
  have b : (Gal k).relIndex (Gal (F₁ ⊔ F')) ≠ 1 := fun e =>
    AutomorphicRepresentationsGL.La.P.complexConj_not_mem_gal_of_isCMField h cm hc (Subgroup.relIndex_eq_one.1 e (mem_Gal_sup.2 ⟨AutomorphicRepresentationsGL.La.P.cx h₁ hc, AutomorphicRepresentationsGL.La.P.cx h' hc⟩))
  have z : (Gal k).relIndex (Gal (F₁ ⊔ F')) ≠ 0 := by
    haveI := Subgroup.isFiniteRelIndex_of_finiteIndex (H := Gal k) (K := Gal (F₁ ⊔ F'))
    exact Subgroup.relIndex_ne_zero
  omega

theorem comp_cm (h : Plus F k) (h₁ : Plus F₁ k₁) (h' : Plus F' k') (cm : IsCMField k) (hc : IsCx c)
    (le₁ : k ≤ k₁) (le' : k ≤ k') [NumberField k₁] [IsCMField k₁] :
    ∃ _ : NumberField ↥(k₁ ⊔ k'), IsCMField ↥(k₁ ⊔ k') := by
  have := fd_sup h₁.1 h'.1
  have nK := nf (k₁ ⊔ k')
  refine ⟨nK, ?_⟩
  have trF := (tr_plus h₁).sup (tr_plus h')
  have := trF.1
  have := nf (F₁ ⊔ F')
  have := trF.2
  have hle : F₁ ⊔ F' ≤ k₁ ⊔ k' := sup_le_sup (AutomorphicRepresentationsGL.La.P.le h₁) (AutomorphicRepresentationsGL.La.P.le h')
  letI := (AutomorphicRepresentationsGL.incl hle).toAlgebra
  have : IsTotallyComplex ↥(k₁ ⊔ k') := by
    letI := (AutomorphicRepresentationsGL.incl (le_sup_left : k₁ ≤ k₁ ⊔ k')).toAlgebra
    exact isTotallyComplex_of_algebra (F := ↥k₁) (K := ↥(k₁ ⊔ k'))
  have : Module.Free ↥(F₁ ⊔ F') ↥(k₁ ⊔ k') := Module.Free.of_divisionRing _ _
  have : Algebra.IsQuadraticExtension ↥(F₁ ⊔ F') ↥(k₁ ⊔ k') :=
    { finrank_eq_two' := by rw [finrank_eq hle]; exact idx_comp h h₁ h' cm hc le₁ le' }
  exact IsCMField.ofCMExtension ↥(F₁ ⊔ F') ↥(k₁ ⊔ k')

theorem comp_unr {F₂ : Fld} [NumberField k₁] [NumberField k'] [IsCMField k₁] [IsCMField k']
    [NumberField ↥(k₁ ⊔ k')] [IsCMField ↥(k₁ ⊔ k')] (h₁ : Plus F₁ k₁) (h' : Plus F' k')
    (h₂ : Plus F₂ (k₁ ⊔ k')) (u₁ : AutomorphicTensorProduct.IsUnramifiedCMField k₁) (u' : AutomorphicTensorProduct.IsUnramifiedCMField k') : AutomorphicTensorProduct.IsUnramifiedCMField (k₁ ⊔ k') := by
  rw [unramifiedCM_iff_inertia_le h₂]
  intro P hP g hg
  obtain ⟨gI, gF⟩ := Subgroup.mem_inf.1 hg
  exact mem_Gal_sup.2 ⟨(unramifiedCM_iff_inertia_le h₁).1 u₁ P hP (Subgroup.mem_inf.2 ⟨gI, Gal_anti (le_plus h₁ h₂ le_sup_left) gF⟩),
    (unramifiedCM_iff_inertia_le h').1 u' P hP (Subgroup.mem_inf.2 ⟨gI, Gal_anti (le_plus h' h₂ le_sup_right) gF⟩)⟩

end BaseChangeAndInduction.Q
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace BaseChangeAndInduction.Ch
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem inf_dec (k N : Fld) [NumberField k] [FiniteDimensional ℚ N]
    (hN : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) :
    {v : AutomorphicTensorProduct.Pl k | ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → Dec P ≤ Gal N}.Infinite := by
  have hC : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  intro hfin
  have hp : ∀ v : AutomorphicTensorProduct.Pl k, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    haveI := hP
    obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP⟩
  choose p hp1 hp2 using hp
  obtain ⟨P, hP, hB, hI, φ', hF, hg⟩ := hC ⊥ N inferInstance ⟨bot_le, fun g _ h hh => hN g h hh⟩ 1
    (AutomorphicTensorProduct.mem_Gal_bot 1) (hfin.toFinset.image p) (fun q hq => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq; exact hp1 v)
  haveI := hP
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have hφN : φ' ∈ Gal N := by simpa using hg
  have hD : Dec P ≤ Gal N := fun g hg' => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N bot_le hF (AutomorphicTensorProduct.mem_Gal_bot g) hg'
    exact mul_mem (mul_mem (pow_mem hφN j) (hI hi)) hn
  let v : AutomorphicTensorProduct.Pl k := ⟨P.under (𝓞 k), inferInstance, CharactersWithLocalConditions.under_ne_bot k P⟩
  have hv : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → Dec Q ≤ Gal N := by
    intro Q hQ e t ht
    haveI := hQ
    obtain ⟨g, -, e2⟩ := CharactersWithLocalConditions.trans_primes k P Q e.symm
    have hd : g⁻¹ * t * g ∈ Dec P := by
      rw [CharactersWithLocalConditions.mem_Dec, mul_smul, mul_smul, ← e2, CharactersWithLocalConditions.mem_Dec.1 ht, e2, inv_smul_smul]
    have := hN g _ (hD hd)
    have e3 : g * (g⁻¹ * t * g) * g⁻¹ = t := by group
    rwa [e3] at this
  have hmem : v ∈ hfin.toFinset := by simpa using hv
  exact hB _ (Finset.mem_image_of_mem p hmem) ((CharactersWithLocalConditions.nat_mem_under k P _).1 (hp2 v))

end BaseChangeAndInduction.Ch

namespace BaseChangeAndInduction
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem splInf_le (h : k ≤ k') : {v : AutomorphicTensorProduct.Pl k | AutomorphicTensorProduct.SplitIn h v}.Infinite := by
  obtain ⟨N, hNf, hkN, hN⟩ := CharactersWithLocalConditions.exists_normal k'
  haveI := hNf
  refine (Ch.inf_dec k N hN).mono fun v hv => ?_
  exact (Q.splitIn_iff h v).2 fun P hP e => inf_le_left.trans ((hv P hP e).trans (Gal_anti hkN))

theorem splInf2_le [IsCMField k] (h : k ≤ k') : {v : AutomorphicTensorProduct.Pl k | AutomorphicTensorProduct.SplitIn h v ∧ AutomorphicTensorProduct.Split v}.Infinite := by
  obtain ⟨N, hNf, hkN, hN⟩ := CharactersWithLocalConditions.exists_normal k'
  haveI := hNf
  obtain ⟨F, hF⟩ := AutomorphicRepresentationsGL.La.ex_plus (k := k) inferInstance (Or.inr inferInstance)
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  refine (Ch.inf_dec k N hN).mono fun v hv => ?_
  refine ⟨(Q.splitIn_iff h v).2 fun P hP e => inf_le_left.trans ((hv P hP e).trans (Gal_anti hkN)), ?_⟩
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
  haveI := hP
  exact (Q.split_iff hF hc v e).2 (inf_le_left.trans ((hv P hP e).trans (Gal_anti (h.trans hkN))))

end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace BaseChangeAndInduction.Ch
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem frob_dec {k : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {g : G} (h : IsFrob k P g) : g ∈ Dec P := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (CharactersWithLocalConditions.under_ne_bot k P)
  have q0 : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ≠ 0 := Nat.card_pos.ne'
  refine mem_Dec_of fun x => ?_
  have e := h.2 x
  constructor
  · intro hx
    have : x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ∈ P := by simpa using P.sub_mem hx e
    exact hP.isPrime.mem_of_pow_mem _ this
  · intro hx
    have := P.add_mem e (P.pow_mem_of_mem hx _ (Nat.pos_of_ne_zero q0))
    simpa using this

end BaseChangeAndInduction.Ch

namespace BaseChangeAndInduction
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem infinite_split_not_splitIn [IsCMField k] (h : k ≤ k') {t : G} (ht : t ∈ Gal k) (hn : t ∉ Gal k') :
    {v : AutomorphicTensorProduct.Pl k | ¬ AutomorphicTensorProduct.SplitIn h v ∧ AutomorphicTensorProduct.Split v}.Infinite := by
  have hC : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨N, hNf, hkN, hN⟩ := CharactersWithLocalConditions.exists_normal k'
  haveI := hNf
  obtain ⟨F, hF⟩ := AutomorphicRepresentationsGL.La.ex_plus (k := k) inferInstance (Or.inr inferInstance)
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hFk : F ≤ k := AutomorphicRepresentationsGL.La.P.le hF
  haveI : FiniteDimensional ℚ F := FiniteDimensional.of_injective (IntermediateField.inclusion hFk).toLinearMap
    (IntermediateField.inclusion hFk).toRingHom.injective
  haveI : NumberField F := CharactersWithLocalConditions.nf F
  intro hfin
  have hp : ∀ v : AutomorphicTensorProduct.Pl k, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    haveI := hP
    obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP⟩
  choose p hp1 hp2 using hp
  obtain ⟨P, hP, hB, hI, φ', hFr, hg⟩ := hC F N inferInstance
    ⟨hFk.trans (h.trans hkN), fun g _ x hx => hN g x hx⟩ t (Gal_anti hFk ht) (hfin.toFinset.image p) (fun q hq => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq; exact hp1 v)
  haveI := hP
  have hNk : Gal N ≤ Gal k := Gal_anti (h.trans hkN)
  have hφk : φ' ∈ Gal k := by
    have := mul_mem ht (inv_mem (hNk hg))
    simpa using this
  have hφn : φ' ∉ Gal k' := fun m => hn (by
    have := mul_mem m (Gal_anti hkN hg)
    simpa using this)
  let v : AutomorphicTensorProduct.Pl k := ⟨P.under (𝓞 k), inferInstance, CharactersWithLocalConditions.under_ne_bot k P⟩
  have hS : AutomorphicTensorProduct.Split v := (Q.split_iff hF hc v (P := P) rfl).2 fun g hg' => by
    obtain ⟨j, i, hi, n, hn', rfl⟩ := CharactersWithLocalConditions.cyc N (hFk.trans (h.trans hkN)) hFr hg'.2 hg'.1
    exact mul_mem (mul_mem (pow_mem hφk j) (hNk (hI hi))) (hNk hn')
  have hNS : ¬ AutomorphicTensorProduct.SplitIn h v := fun e =>
    hφn ((Q.splitIn_iff h v).1 e P hP rfl ⟨Ch.frob_dec hFr, hφk⟩)
  have hmem : v ∈ hfin.toFinset := by simpa using ⟨hNS, hS⟩
  exact hB _ (Finset.mem_image_of_mem p hmem) ((CharactersWithLocalConditions.nat_mem_under k P _).1 (hp2 v))

theorem infinite_nonsplit_split_over_plus [IsCMField k] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) :
    {v : AutomorphicTensorProduct.Pl k | ¬ AutomorphicTensorProduct.SplitIn C.le v ∧ AutomorphicTensorProduct.Split v}.Infinite := by
  haveI : Fact d.Prime := ⟨hd⟩
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  refine infinite_split_not_splitIn C.le C.mem fun m => ?_
  have := (hξ ⟨s, C.mem⟩).2 m
  rw [hs] at this
  exact one_ne_zero (ofAdd_eq_one.1 this)

theorem infinite_nonsplit_places_cm [IsCMField k] [IsCMField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) :
    {v : AutomorphicTensorProduct.Pl k | ¬ AutomorphicTensorProduct.SplitIn C.le v ∧ AutomorphicTensorProduct.Split v}.Infinite := infinite_nonsplit_split_over_plus C hd

end BaseChangeAndInduction
end
end
