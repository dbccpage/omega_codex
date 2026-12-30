import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.UnitsModPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.DistinctConjugates
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.Parts.Part02
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace PolarisedDeformation.hf

def LocWild : Prop := ∀ (l : ℕ) [Fact l.Prime] (L M : Fld) (P : Ideal Zb) (p : ℕ),
  FiniteDimensional ℚ M → L ≤ M → P.IsMaximal → p.Prime → (p : Zb) ∈ P →
  (∀ g ∈ loc L P, ∀ h ∈ loc L P, g * h * g⁻¹ * h⁻¹ ∈ Gal M) → p.Coprime ((loc M P).relIndex (loc L P)) →
  ∃ φ : G → (Ol l)ˣ, IsRep (loc M P) (c1 φ) ∧ (∀ h ∈ Ine P ⊓ Gal M, φ h ^ p = 1) ∧
    ∀ g ∈ loc L P, g ∉ Gal M → ∃ h ∈ Ine P ⊓ Gal M, φ (g * h * g⁻¹) ≠ φ h

def ActsAffinelyOnCosets {c c' l : ℕ} (M : Fld) (σ : Fin c → G) (e : Fin c ≃ ZMod l × ZMod c') (g : G) (s b : ZMod l)
    (d : ZMod c') : Prop :=
  ∀ i j, (σ i)⁻¹ * g * σ j ∈ Gal M → e i = (s * (e j).1 + b, (e j).2 + d)

def AuxiliaryFieldsExist : Prop := ∀ (l m k a : ℕ) [Fact l.Prime] (K X : Fld) (D Z : Set (Ideal Zb)), m.Prime → m ≠ 2 →
  (k = 1 ∨ k.Prime) → Odd k → k ≠ m → a ≤ 2 → (l ∣ m ^ a * k → a = 1) → Fd K → FiniteDimensional ℚ X →
  GalOver (kp K) X → IsSplitPlaceSetAwayFromEll l K D → (∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m]) → (∀ P ∈ D, (k : Zb) ∉ P) →
  D.Nonempty → IsSplitPlaceSetAwayFromEll l K Z → Disjoint D Z →
  ∃ (L M Mt L₂ : Fld) (σ : Fin (m ^ a * k) → G), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧
    LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K Mt X ∧ HarrisFields _ L M Mt L₂ σ ∧
    (∀ P : Ideal Zb, (P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc K P ≤ Gal L) ∧
    (∀ P ∈ Z, Ine P ⊓ Gal K ≤ Gal L ∧ loc L P ≤ Gal Mt) ∧
    (∃ P ∈ D, ∃ g ∈ Gal (kp K), ¬ Same (kp L) P (g • P)) ∧
    (∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq K P ^ (m ^ (a - 1) * k) ∧
      (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal K) = m ^ min a 1) ∧
    (∀ P ∈ D, loc L P ≤ Gal L₂ ∧ ∀ j, ∃ g ∈ loc L P, (σ j)⁻¹ * g ∈ Gal M) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal Mt) ∧
    (¬ l ∣ m ^ a * k → L₂ = L ∧ Mt = M) ∧ (l ∣ m ^ a * k → ∃ (c' : ℕ) (e : Fin (m ^ a * k) ≃ ZMod l × ZMod c'), ¬ l ∣ c' ∧
      (∀ g ∈ Gal L, ∃ s b d, (s = 1 ∨ s = -1) ∧ ActsAffinelyOnCosets M σ e g s b d) ∧
      ∀ b d, ∃ g ∈ Gal L ⊓ Gal (cyc l), ActsAffinelyOnCosets M σ e g (-1) b d)

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf

lemma conj_sq {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun x => φ.injective ?_
  show φ (c (c x)) = φ x
  rw [hφ, hφ]; simp

lemma conj_inv {c : G} (hc : GreenbergWilesCohomology.Conj c) : c⁻¹ = c :=
  (eq_inv_of_mul_eq_one_left (conj_sq hc)).symm

lemma tr_conj {k : Fld} (hk : TR k) {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal k := by
  obtain ⟨φ, hφ⟩ := hc
  refine mem_Gal.2 fun x hx => φ.injective ?_
  rw [hφ]
  have hr := hk.2.isReal (InfinitePlace.mk (φ.comp (algebraMap k Qb)))
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hr
  have := RingHom.congr_fun hr ⟨x, hx⟩
  simpa [ComplexEmbedding.conjugate_coe_eq] using this

lemma tr_of {k : Fld} (hk : FiniteDimensional ℚ k) (h : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal k) : TR k := by
  refine ⟨hk, ⟨fun w => ?_⟩⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb w.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hck := h c ⟨φ, hc⟩
  ext a
  simp only [ComplexEmbedding.conjugate_coe_eq, Function.comp_apply]
  rw [← hφ, ← hc, mem_Gal.1 hck a a.2]

lemma fd_le {K K' : Fld} (h : K ≤ K') [FiniteDimensional ℚ K'] : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

lemma totallyReal_maximalRealSubfield₂ (K : Fld) [FiniteDimensional ℚ K] : TR (kp K) :=
  tr_of (fd_le (inf_le_left : kp K ≤ K)) fun _ hc => hu.conj_mem hc

lemma mem_maximalRealSubfield_iff₂ {K : Fld} {x : Qb} : x ∈ kp K ↔ x ∈ K ∧ ∀ c, GreenbergWilesCohomology.Conj c → c x = x := by
  constructor
  · intro hx
    exact ⟨(IntermediateField.mem_inf.1 hx).1, fun c hc => mem_Gal.1 (hu.conj_mem (K := K) hc) x hx⟩
  · rintro ⟨h1, h2⟩
    refine IntermediateField.mem_inf.2 ⟨h1, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_⟩
    have : Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c} ≤ MulAction.stabilizer G x :=
      (Subgroup.closure_le _).2 fun c hc => MulAction.mem_stabilizer_iff.2 (h2 c hc)
    exact MulAction.mem_stabilizer_iff.1 (this hf)

lemma totallyReal_le_maximalRealSubfield {M₀ N : Fld} (hM : TR M₀) (h : M₀ ≤ N) : M₀ ≤ kp N := fun x hx =>
  mem_maximalRealSubfield_iff₂.2 ⟨h hx, fun _ hc => mem_Gal.1 (tr_conj hM hc) x hx⟩

theorem fd_sup {L M L' : Fld} (hL : Fd L) (hM : Fd M) (hL' : Fd L') (h1 : L ≤ M) (h2 : L ≤ L') :
    Fd (M ⊔ L') := by
  have fM := hM.1.fd
  have fL' := hL'.1.fd
  have key : ∀ g ∈ Gal (kp (M ⊔ L')), g ∈ Gal L → g ∈ Gal (M ⊔ L') := fun g hg hgL => by
    rw [Gal_sup]
    exact ⟨hu.cm_key hL hM h1 ⟨Gal_anti (hu.totally_real_subfield_mono le_sup_left) hg, hgL⟩,
      hu.cm_key hL hL' h2 ⟨Gal_anti (hu.totally_real_subfield_mono le_sup_right) hg, hgL⟩⟩
  have kL : Gal (kp (M ⊔ L')) ≤ Gal (kp L) := Gal_anti (hu.totally_real_subfield_mono (h1.trans le_sup_left))
  refine ⟨⟨totallyReal_maximalRealSubfield₂ _, inf_le_left, inferInstance, fun g hg h hh gn hn => ?_, fun c hc m => ?_,
    fun P _ g hg => ?_⟩, ?_, ?_⟩
  · exact key _ (mul_mem hg hh) (hL.1.two g (kL hg) h (kL hh) (fun z => gn (key g hg z))
      (fun z => hn (key h hh z)))
  · exact hM.1.cx c hc (Gal_anti le_sup_left m)
  · exact key g hg.2 (hL.1.unr P ‹_› ⟨hg.1, kL hg.2⟩)
  · obtain ⟨E, a, b, c⟩ := hL.2.1
    exact ⟨E, a, b.trans (h1.trans le_sup_left), c⟩
  · obtain ⟨m, x, a, b, c⟩ := hL.2.2
    exact ⟨m, x, a, h1.trans le_sup_left b, c⟩

lemma disj_trans {K L L' X : Fld} (h : LinearlyDisjointFromGalois K L X) (h' : LinearlyDisjointFromGalois L L' X) : LinearlyDisjointFromGalois K L' X := fun g hg => by
  obtain ⟨h1, a, b⟩ := h g hg
  obtain ⟨h2, c, d⟩ := h' h1 a
  exact ⟨h2, c, by simpa [mul_assoc] using mul_mem d b⟩

lemma disj_mono {K L X X' : Fld} (h : LinearlyDisjointFromGalois K L X') (hX : X ≤ X') : LinearlyDisjointFromGalois K L X := fun g hg => by
  obtain ⟨h1, a, b⟩ := h g hg
  exact ⟨h1, a, Gal_anti hX b⟩

end PolarisedDeformation.hf
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem gen_tw_val (ρ : Rep n (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (gen (TensorProductLifting.tw ρ θ) g).val = (((θ g : Ol l) : Ql l)) • (gen ρ g).val := by
  ext i j
  simp only [gen, TensorProductLifting.tw, Matrix.GeneralLinearGroup.map_apply, Units.val_mul, Matrix.mul_apply, TensorProductLifting.diagonalCharacters_val₂,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem irr_tw {H : Subgroup G} {ρ : Rep n (Ol l)} (θ : G → (Ol l)ˣ) (h : Irr H (gen ρ)) :
    Irr H (gen (TensorProductLifting.tw ρ θ)) := by
  intro V hV
  refine h V fun g hg v hv => ?_
  have e := V.smul_mem ((((θ g : Ol l) : Ql l)))⁻¹ (hV g hg v hv)
  have u : (((θ g : Ol l) : Ql l)) ≠ 0 := fun h0 => (θ g).ne_zero (Subtype.ext h0)
  rwa [gen_tw_val, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ u, one_smul] at e

theorem semisimple_of_irreducible₁₀ {H : Subgroup G} {r : Rep n (Ql l)} (h : Irr H r) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r := by
  intro V hV
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun _ _ v hv => by rw [(Submodule.mem_bot _).1 hv, Matrix.mulVec_zero]; exact zero_mem _,
      isCompl_top_bot⟩

theorem far_or {P P₁ P₂ : Ideal Zb} (hP : P.IsMaximal) (h : Far P₁ P₂) : Far P P₁ ∨ Far P P₂ := by
  by_contra hc
  simp only [Far, not_or, not_forall, not_not] at hc
  obtain ⟨⟨p, pp, hp, hp1⟩, ⟨q, qq, hq, hq2⟩⟩ := hc
  have hpq : p ≠ q := fun e => h p pp hp1 (e ▸ hq2)
  have cop : Nat.Coprime p q := (Nat.coprime_primes pp qq).2 hpq
  have := Nat.gcd_eq_gcd_ab p q
  rw [cop] at this
  have key : ((p : ℤ) * p.gcdA q + (q : ℤ) * p.gcdB q : ℤ) = 1 := by rw [← this]; simp
  have m : ((((p : ℤ) * p.gcdA q + (q : ℤ) * p.gcdB q : ℤ)) : Zb) ∈ P := by
    push_cast
    exact P.add_mem (P.mul_mem_right _ hp) (P.mul_mem_right _ hq)
  rw [key, Int.cast_one] at m
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 m)

def te (l : ℕ) [Fact l.Prime] (k : ℤ) : G → (Ol l)ˣ := fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ k

theorem cyclotomicPower_val (k : ℤ) (g : G) : (((te l k g : Ol l)) : Ql l) = eps l g ^ k := by
  rw [te, ← WeilDeligneTheory.A.coe_integralUnit_inclusion, map_zpow, Units.val_zpow_eq_zpow_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]

theorem eps_ne (g : G) : eps l g ≠ 0 := by
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter]; exact fun h0 => (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g).ne_zero (Subtype.ext h0)

theorem eps_pow_mul_te_neg (c : ℕ) (g : G) : eps l g ^ c * (((te l (-(c : ℤ)) g : Ol l)) : Ql l) = 1 := by
  rw [cyclotomicPower_val, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (eps_ne g))]

theorem att_twist_normalisation_hf (hAt : K.At) {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} (hn : 0 < n) (hu : π.Unitary) {e : ℤ} (h : IsAttachedIntegerExponent π ι e R) :
    IsAttachedIntegerExponent π ι (hf n) (TensorProductLifting.tw R (te l (e - hf n))) := by
  obtain ⟨-, -, h3, -⟩ := hAt l n K ι π e R hn hu h
  rcases le_or_gt e (hf n) with he | he
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = hf n - e := ⟨(hf n - e).toNat, Int.toNat_of_nonneg (by omega)⟩
    have := (h3 c _ (eps_pow_mul_te_neg c)).1
    rwa [show e + c = hf n by omega, show -(c : ℤ) = e - hf n by omega] at this
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = e - hf n := ⟨(e - hf n).toNat, Int.toNat_of_nonneg (by omega)⟩
    have := (h3 c _ (eps_pow_mul_te_neg c)).2
    rw [show e - c = hf n by omega] at this
    convert this using 2
    funext g
    simp only [te, ← zpow_neg, neg_neg, hc]

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

structure Ctx (l n e : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (L Mt : Fld) [NumberField Mt] (ρ : Rep n (Ol l))
    (Ψ : Cusp Mt (Fin n)) (P₁ P₂ : Ideal Zb) : Prop where
  fdL : Fd L
  le : L ≤ Mt
  pos : 0 < n
  rg : Rg Ψ
  att : IsAttachedIntegerExponent Ψ ι e ρ
  rep : IsRep (Gal L) ρ
  pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen ρ)
  irr : Irr (Gal Mt) (gen ρ)
  s1 : Spl L P₁
  s2 : Spl L P₂
  c1 : IsSupercuspidalAt₂ Ψ P₁
  c2 : IsSupercuspidalAt₂ Ψ P₂
  n1 : (l : Zb) ∉ P₁
  n2 : (l : Zb) ∉ P₂
  far : Far P₁ P₂
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P
  ns : ∀ P : Ideal Zb, P.IsMaximal → ¬ Spl L P → Sph Ψ P ∧ Ine P ⊓ Gal L ≤ Gal Mt

abbrev rt (ρ : Rep n (Ol l)) (e : ℕ) : Rep n (Ol l) := TensorProductLifting.tw ρ (te l ((e : ℤ) - hf n))

variable {e : ℕ} {ι : Ql l ≃+* ℂ} {L Mt : Fld} [NumberField Mt] {ρ : Rep n (Ol l)} {Ψ : Cusp Mt (Fin n)}
  {P₁ P₂ : Ideal Zb}

theorem Ctx.cmp (hAt : K.At) (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂) : Cmp Ψ ι (rt ρ e) :=
  (hAt l n Mt ι Ψ (hf n) (rt ρ e) C.pos C.rg.conjSelfDual₂.1 (att_twist_normalisation_hf hAt C.pos C.rg.conjSelfDual₂.1 C.att)).2.2.2.2.2.2.2 P₁
    C.rg (Or.inr fun P hP hl => spl_mono C.fdL C.rg.fd C.le (C.ell P hP hl)) rfl
    (spl_mono C.fdL C.rg.fd C.le C.s1) C.c1 C.n1 (semisimple_of_irreducible₁₀ (irr_tw _ C.irr))

theorem Ctx.nl (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂) {P : Ideal Zb} (hP : P.IsMaximal) (hs : ¬ Spl L P) :
    (l : Zb) ∉ P := fun hl => hs (C.ell P hP hl)

theorem Ctx.oth (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂) {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ P', Spl L P' ∧ IsSupercuspidalAt₂ Ψ P' ∧ (l : Zb) ∉ P' ∧ Far P P' := by
  rcases far_or hP C.far with h | h
  · exact ⟨P₁, C.s1, C.c1, C.n1, h⟩
  · exact ⟨P₂, C.s2, C.c2, C.n2, h⟩

theorem Ctx.unramified_of_not_split (hAt : K.At) (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂) {P : Ideal Zb} (hP : P.IsMaximal)
    (hs : ¬ Spl L P) : Unram Mt P (rt ρ e) := by
  obtain ⟨P', s', c', n', f'⟩ := C.oth hP
  exact (((C.cmp hAt).2 P hP ⟨P', spl_mono C.fdL C.rg.fd C.le s', c', n', f'⟩).1 (C.nl hP hs)).1
    (C.ns P hP hs).1 |>.1

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime] {e : ℕ} {ι : Ql l ≃+* ℂ} {L Mt : Fld} [NumberField Mt]
  {ρ : Rep n (Ol l)} {Ψ : Cusp Mt (Fin n)} {P₁ P₂ : Ideal Zb}

theorem Ctx.bc (hAt : K.At) (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂) {K : Fld} [NumberField K] (hT : FieldTower₃ K Mt)
    {π : Cusp K (Fin n)} (hu : π.Unitary) (ha : IsAttachedIntegerExponent π ι e ρ) : IsWeakBaseChangeOf π Ψ :=
  ((hAt l n K ι π e ρ C.pos hu ha).1 Mt Ψ (le_of_fieldTower₂ hT)).2 C.att

theorem Ctx.unr (hAt : K.At) (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hs : Sph Ψ P) : Unram Mt P (rt ρ e) := by
  obtain ⟨P', s', c', n', f'⟩ := C.oth hP
  exact (((C.cmp hAt).2 P hP ⟨P', spl_mono C.fdL C.rg.fd C.le s', c', n', f'⟩).1 hl).1 hs |>.1

theorem Ctx.sph_down (hAt : K.At) (hUp : K.Up) (hGt : K.InertialTypeCompatibility) (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂) {K : Fld}
    [NumberField K] (hKL : L ≤ K) (hT : FieldTower₃ K Mt) {π : Cusp K (Fin n)} (hr : Rg π) (ha : IsAttachedIntegerExponent π ι e ρ)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hs : Sph Ψ P) (hu : Ine P ⊓ Gal L ≤ Gal Mt) :
    Sph π P := by
  have hbc := C.bc hAt hT hr.conjSelfDual₂.1 ha
  have U := (hUp n K Mt π Ψ hr.fd hT hr.conjSelfDual₂.1 C.rg.conjSelfDual₂.1 hbc).2.2.2.2.2.2
  obtain ⟨P', s', c', n', f'⟩ := C.oth hP
  have hKM := le_of_fieldTower₂ hT
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (rt ρ e)) := semisimple_of_irreducible₁₀ (irr_tw _ (irr_mono (Gal_anti hKM) C.irr))
  refine (hGt l n K ι π (rt ρ e) P P' hr (att_twist_normalisation_hf hAt C.pos hr.conjSelfDual₂.1 ha) (spl_mono C.fdL hr.fd hKL s')
    ((U P').2.2.2.2.2.1 c') n' f' ss hP hl).2 Mt Ψ hT C.rg.conjSelfDual₂.1 hbc hs ?_
  intro g hg
  obtain ⟨gi, gk⟩ := Subgroup.mem_inf.1 hg
  exact C.unr hAt hP hl hs g (Subgroup.mem_inf.2 ⟨gi, hu (Subgroup.mem_inf.2 ⟨gi, Gal_anti hKL gk⟩)⟩)

theorem Ctx.good (hAt : K.At) (hUp : K.Up) (hGt : K.InertialTypeCompatibility) (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂) {K : Fld}
    [NumberField K] (hKL : L ≤ K) (hT : FieldTower₃ K Mt) {π : Cusp K (Fin n)} (hr : Rg π) (ha : IsAttachedIntegerExponent π ι e ρ) :
    IsSupercuspidalAt₂ π P₁ ∧ IsSupercuspidalAt₂ π P₂ ∧ ∀ P : Ideal Zb, P.IsMaximal → Spl L P ∨ Sph π P := by
  have hbc := C.bc hAt hT hr.conjSelfDual₂.1 ha
  have U := (hUp n K Mt π Ψ hr.fd hT hr.conjSelfDual₂.1 C.rg.conjSelfDual₂.1 hbc).2.2.2.2.2.2
  refine ⟨(U P₁).2.2.2.2.2.1 C.c1, (U P₂).2.2.2.2.2.1 C.c2, fun P hP => ?_⟩
  by_cases hs : Spl L P
  · exact .inl hs
  exact .inr (C.sph_down hAt hUp hGt hKL hT hr ha hP (C.nl hP hs) (C.ns P hP hs).1 (C.ns P hP hs).2)

theorem Ctx.desc (hAt : K.At) (hUp : K.Up) (hGt : K.InertialTypeCompatibility) (hDe : K.DescentAlongOneStep) (C : Ctx l n e ι L Mt ρ Ψ P₁ P₂)
    {K : Fld} (hT : FieldTower₃ K Mt) : ∀ (_ : NumberField K), Fd K → L ≤ K →
      ∃ π : Cusp K (Fin n), Rg π ∧ IsAttachedIntegerExponent π ι e ρ := by
  induction hT using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ _ => ⟨Ψ, C.rg, C.att⟩
  | head hs hrest ih =>
    rename_i K K₁
    intro _ hK hKL
    obtain ⟨d, s⟩ := hs
    have : NumberField K₁ := nf s.2.1
    have hKK₁ : K ≤ K₁ := s.2.2.2.1
    obtain ⟨π₁, hr₁, ha₁⟩ := ih inferInstance s.2.1 (hKL.trans hKK₁)
    obtain ⟨sc₁, -, gd₁⟩ := C.good hAt hUp hGt (hKL.trans hKK₁) hrest hr₁ ha₁
    obtain ⟨π, hr, -, ha⟩ := hDe l n d e K K₁ ι π₁ ρ P₁ s hr₁
      (.inr fun P hP hl => spl_mono C.fdL hK hKL (C.ell P hP hl)) (isRep_mono (Gal_anti hKL) C.rep)
      (isPolarisedOnTraces_mono C.fdL hK hKL C.pol) (irr_mono (Gal_anti (le_of_fieldTower₂ hrest)) C.irr) ha₁
      (spl_mono C.fdL hK hKL C.s1) sc₁ C.n1 (fun P hP => (gd₁ P hP).imp (spl_mono C.fdL hK hKL) id)
    exact ⟨π, hr, ha⟩

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

theorem tower_of_odd_steps {a b : Fld} (h : Relation.ReflTransGen (fun a b => ∃ d, Odd d ∧ Step d a b) a b) :
    FieldTower₃ a b := by
  induction h with
  | refl => exact .refl
  | tail _ s ih =>
    obtain ⟨d, -, s⟩ := s
    exact ih.tail ⟨d, s⟩

theorem harrisFields_isUnramifiedCMField (h : HarrisFields c L M Mt L₂ σ) : Fd Mt :=
  h.two.elim (fun ⟨_, e⟩ => e ▸ h.fdM) (fun ⟨_, s⟩ => s.2.1)

theorem harrisFields_fieldTower (h : HarrisFields c L M Mt L₂ σ) : FieldTower₃ L Mt := by
  have t : FieldTower₃ L₂ Mt := tower_of_odd_steps h.twr
  rcases h.two with ⟨e, _⟩ | ⟨s, _⟩
  · exact e ▸ t
  · exact Relation.ReflTransGen.head ⟨2, s⟩ t

theorem univ_map_eq {n : ℕ} (u : ℕ) (f : Fin n → ℂ)
    (hf : ∀ i : Fin n, f i = (u : ℂ) * ((i : ℂ) - ((n : ℂ) - 1) / 2)) : Finset.univ.val.map f = apM n u := by
  have : f = (fun i : ℕ => (u : ℂ) * ((i : ℂ) - ((n : ℂ) - 1) / 2)) ∘ Fin.val := funext hf
  rw [this, ← Multiset.map_map, apM]
  congr 1
  have e := congrArg Finset.val (Fin.map_valEmbedding_univ (n := n))
  rw [Finset.map_val] at e
  rw [← Finset.range_val, ← Nat.Iio_eq_range, ← e]
  rfl

theorem infinitesimalCharacter_of_weight_zero {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (h : π.Wt 0) (τ : K →+* ℂ) :
    π.inf τ = apM n 1 := by
  rw [(h τ).2]
  refine univ_map_eq 1 _ fun i => ?_
  simp [AutomorphicRepresentationsGL.rhoB]

theorem fixes_mono {H : Type} [Group H] {ρ : AutomorphicComparison.Rp H} {J J' : Subgroup H} (h : J ≤ J') :
    Fixes ρ J' → Fixes ρ J := fun ⟨y, hy, f⟩ => ⟨y, hy, fun k hk => f k (h hk)⟩

theorem iwahori_le_parahoric₄ {K : Fld} [NumberField K] {n : ℕ} (v : AutomorphicTensorProduct.Pl K) (β : SymplecticTransfer.Blocks n) :
    AutomorphicRepresentationsGL.Iw v n ≤ AutomorphicTensorProduct.Par v β :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, fun a b h => hg.2 a b (β.mono.reflect_lt h)⟩

theorem hasIwahoriFixedVector_of_hook₂ {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {P : Ideal Zb} {d : ℕ} :
    HasHookParahoricFixedVector π P d → HasIwahoriFixedVector π P :=
  fun ⟨hP, β, _, h⟩ => ⟨hP, fixes_mono (iwahori_le_parahoric₄ _ β) h⟩

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation

theorem H.uninduction_of_inputs (hU : hu.UMt) (hAt : K.At) (hUp : K.Up) (hGt : K.InertialTypeCompatibility) (hDe : K.DescentAlongOneStep) : H.Uninducing := by
  intro l n c e _ L M Mt L₂ _ _ σ ι e' w D X θ W χ B B' A' ρ ρ' har fil hno hn1 hD hTwo hell hee hB0 hGd
    hatB hrep polarization_condition hA'u hB'u hatA' hB' hDp
  have : NumberField Mt := hu.nf (hu.harrisFields_isUnramifiedCMField har)
  obtain ⟨Ψ, hrg, hat, hinf, hsc, hsph, hsp, hpot⟩ := hU l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ'
    har fil hno hn1 hD hTwo hell hee hB0 hGd hatB hrep polarization_condition hA'u hB'u hatA' hB' hDp
  obtain ⟨P₁, h₁, P₂, h₂, far, x₁, x₂⟩ := hTwo
  have hT := hu.harrisFields_fieldTower har
  have C : hu.Ctx l n e ι L Mt ρ Ψ P₁ P₂ :=
    { fdL := har.fdL, le := hu.le_of_fieldTower₂ hT, pos := by omega, rg := hrg, att := hat, rep := hrep, pol := polarization_condition,
      irr := hu.irr_mono inf_le_right (hDp P₁ h₁).2.1, s1 := hD.spl P₁ h₁, s2 := hD.spl P₂ h₂,
      c1 := hsc P₁ h₁ x₁, c2 := hsc P₂ h₂ x₂, n1 := hD.ne P₁ h₁, n2 := hD.ne P₂ h₂, far := far, ell := hell,
      ns := fun P hP hs => by
        have hPD : P ∉ D := fun m => hs (hD.spl P m)
        exact ⟨hsph P hP hPD ((hGd P hP).resolve_left hs), (fil.out P hP hPD).2.1⟩ }
  obtain ⟨A, hrA, haA⟩ := C.desc hAt hUp hGt hDe hT inferInstance har.fdL le_rfl
  have hbc := C.bc hAt hT hrA.conjSelfDual₂.1 haA
  have U := hUp n L Mt A Ψ hrA.fd hT hrA.conjSelfDual₂.1 hrg.conjSelfDual₂.1 hbc
  refine ⟨A, hrA, haA, fun φ => ?_, fun P hP => ⟨fun hPD hsB => ?_, fun hPD hPX =>
    ⟨(U.2.2.2.2.2.2 P).2.2.2.2.2.1 (hsc P hPD hPX), hpot A hrA.conjSelfDual₂.1 haA P hPD hPX⟩, fun hPD hloc => ?_⟩⟩
  · obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L Φ = φ := RingHom.ext hΦ
    rw [← e1, ← U.2.2.1 Φ, hinf Φ, hu.infinitesimalCharacter_of_weight_zero hB0.2]
  · have hsΨ := hsph P hP hPD hsB
    by_cases hl : (l : Zb) ∈ P
    · exact ((U.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (fil.ell P hP hl).1).1 hsΨ
    · exact C.sph_down hAt hUp hGt le_rfl hT hrA haA hP hl hsΨ (fil.out P hP hPD).2.1
  · have S := (U.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 hloc
    refine ⟨fun Y hY => ?_, fun s b d hb hd hcd => ?_⟩
    · obtain ⟨Y', h'⟩ := (hsp P hP hPD hloc).1 Y hY
      exact ⟨Y', S.2.2.2.2 Y' h'⟩
    · have hk := (hsp P hP hPD hloc).2 s b d hb hd hcd
      exact (((U.2.2.2.2.2.2 P).2.2.2.2.1 (S.2.2.1 (hu.hasIwahoriFixedVector_of_hook₂ hk))).2 d).2 hk

end PolarisedDeformation
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf

lemma conj_mem_gal_of_cm₃ {K : Fld} (h : CM (kp K) K) {g x : G} (hg : g ∈ Gal (kp K)) (hx : x ∈ Gal K) :
    g * x * g⁻¹ ∈ Gal K := by
  by_cases a : g ∈ Gal K
  · exact mul_mem (mul_mem a hx) (inv_mem a)
  · have l := Gal_anti h.le
    refine h.two _ (mul_mem hg (l hx)) _ (inv_mem hg) (fun z => a ?_) (fun z => a (by simpa using inv_mem z))
    simpa using mul_mem z (inv_mem hx)

abbrev OddStep₂ : Fld → Fld → Prop := fun a b => ∃ d, Odd d ∧ Step d a b

lemma le_of_oddStep_reflTransGen {a b : Fld} (h : Relation.ReflTransGen OddStep₂ a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨d, -, s⟩ := s; exact ih.trans (hu.step_le s)

theorem step_up {d : ℕ} {A B L L' : Fld} (hs : Step d A B) (hL : Fd L) (hL' : Fd L') (hLA : L ≤ A)
    (hLL' : L ≤ L') (hgen : ∀ g ∈ Gal A, ∃ h ∈ Gal (A ⊔ L'), h⁻¹ * g ∈ Gal B) :
    Step d (A ⊔ L') (B ⊔ L') := by
  obtain ⟨fA, fB, dp, hAB, ⟨ξ, hξ, hk, s, hs1, hs2⟩, hr⟩ := hs
  have sub : Gal (A ⊔ L') ≤ Gal A := Gal_sup_le_left
  refine ⟨fd_sup hL fA hL' hLA hLL', fd_sup hL fB hL' (hLA.trans hAB) hLL', dp, sup_le_sup_right hAB _,
    ⟨ξ, fun a ha b hb => hξ a (sub ha) b (sub hb), fun g hg => ?_, ?_⟩, fun P hP => ?_⟩
  · have hg' := hg
    rw [Gal_sup] at hg'
    rw [hk g (sub hg), Gal_sup]
    exact ⟨fun z => ⟨z, hg'.2⟩, fun z => z.1⟩
  · obtain ⟨h, hh, hm⟩ := hgen s hs1
    refine ⟨h, hh, ?_⟩
    have e := hξ h (sub hh) _ (mul_mem (inv_mem (sub hh)) hs1)
    rw [mul_inv_cancel_left, (hk _ (mul_mem (inv_mem (sub hh)) hs1)).2 hm, mul_one] at e
    exact e.symm.trans hs2
  · rcases hr P hP with h | h
    · exact Or.inl (hu.spl_mono fA (fd_sup hL fA hL' hLA hLL') le_sup_left h)
    · refine Or.inr fun g hg => ?_
      rw [Gal_sup] at hg ⊢
      exact ⟨h ⟨hg.1, hg.2.1⟩, hg.2.2⟩

theorem oddStep_reflTransGen_sup {L L' L₂ Mt : Fld} (h : Relation.ReflTransGen OddStep₂ L₂ Mt) (hL : Fd L) (hL' : Fd L')
    (hLL₂ : L ≤ L₂) (hLL' : L ≤ L') (hd : LinearlyDisjointFromGalois L L' Mt) :
    Relation.ReflTransGen OddStep₂ (L₂ ⊔ L') (Mt ⊔ L') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b s rest ih =>
    obtain ⟨d, od, s⟩ := s
    have hab := hu.step_le s
    refine Relation.ReflTransGen.head ⟨d, od, step_up s hL hL' hLL₂ hLL' fun g hg => ?_⟩ (ih (hLL₂.trans hab))
    have bM := le_of_oddStep_reflTransGen rest
    obtain ⟨h, hh, hm⟩ := hd g (Gal_anti hLL₂ hg)
    refine ⟨h, ?_, Gal_anti bM hm⟩
    rw [Gal_sup]
    exact ⟨by simpa using mul_mem hg (inv_mem (Gal_anti (hab.trans bM) hm)), hh⟩

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf

lemma harrisFields_base_le_intermediate₂ {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFields c L M Mt L₂ σ) : L ≤ L₂ := by
  rcases h.two with ⟨e, -⟩ | ⟨s, -⟩
  · exact e ▸ le_rfl
  · exact hu.step_le s

lemma harrisFields_intermediate_le_top₂ {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFields c L M Mt L₂ σ) : L₂ ≤ Mt :=
  le_of_oddStep_reflTransGen h.twr

lemma harrisFields_inducing_le_top₂ {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFields c L M Mt L₂ σ) : M ≤ Mt := by
  rcases h.two with ⟨-, e⟩ | ⟨-, s⟩
  · exact e ▸ le_rfl
  · exact hu.step_le s

theorem exists_harrisFields_sup {c : ℕ} {L M Mt L₂ L' : Fld} {σ : Fin c → G} (h : HarrisFields c L M Mt L₂ σ) (hL' : Fd L')
    (hle : L ≤ L') (hd : LinearlyDisjointFromGalois L L' Mt) : ∃ σ' : Fin c → G,
      HarrisFields c L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ' ∧ ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt := by
  have fMt := hu.harrisFields_isUnramifiedCMField h
  have L₂Mt := harrisFields_intermediate_le_top₂ h
  have LL₂ := harrisFields_base_le_intermediate₂ h
  have MMt := harrisFields_inducing_le_top₂ h
  have σL : ∀ j, σ j ∈ Gal L := fun j => Gal_anti LL₂ (h.mem j).1
  choose σ' hσ₀ hu₀ using fun j => hd (σ j) (σL j)
  have hσ' : ∀ j, σ' j ∈ Gal L' := hσ₀
  have hu' : ∀ j, (σ' j)⁻¹ * σ j ∈ Gal Mt := hu₀
  have σ'L₂ : ∀ j, σ' j ∈ Gal L₂ := fun j => by
    simpa using mul_mem (h.mem j).1 (inv_mem (Gal_anti L₂Mt (hu' j)))
  refine ⟨σ', ⟨h.odd, hL', fd_sup h.fdL h.fdM hL' h.le hle, le_sup_right, ?_, ?_, ?_, fun j => ?_,
    fun j c' hc => ?_, fun g hg => ?_, fun g hg x hx => ?_, fun a ha b hb => ?_⟩, fun j => ⟨hσ' j, hu' j⟩⟩
  · rcases h.two with ⟨e1, e2⟩ | ⟨s1, s2⟩
    · exact Or.inl ⟨by rw [e1, sup_eq_right.2 hle], by rw [e2]⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have := step_up s1 h.fdL hL' le_rfl hle fun g hg => by
          obtain ⟨x, hx, hm⟩ := hd g hg
          exact ⟨x, by rw [sup_eq_right.2 hle]; exact hx, Gal_anti L₂Mt hm⟩
        rwa [sup_eq_right.2 hle] at this
      · exact step_up s2 h.fdL hL' h.le hle fun g hg => by
          obtain ⟨x, hx, hm⟩ := hd g (Gal_anti h.le hg)
          refine ⟨x, ?_, Gal_anti le_rfl hm⟩
          rw [Gal_sup]
          exact ⟨by simpa using mul_mem hg (inv_mem (Gal_anti MMt hm)), hx⟩
  · exact oddStep_reflTransGen_sup h.twr h.fdL hL' LL₂ hle hd
  · rw [Gal_sup, Gal_sup, Gal_sup, h.cap]
    ext x; simp only [Subgroup.mem_inf]; tauto
  · have : σ' j ∈ Gal (L₂ ⊔ L') := by rw [Gal_sup]; exact ⟨σ'L₂ j, hσ' j⟩
    exact ⟨this, Gal_anti inf_le_left this⟩
  · rw [Gal_sup, Subgroup.mem_inf]
    have cc := conj_inv hc
    refine ⟨?_, ?_⟩
    · have e : (σ' j)⁻¹ * c' * σ' j * c' = ((σ' j)⁻¹ * σ j) * ((σ j)⁻¹ * c' * σ j * c') *
          (c'⁻¹ * ((σ' j)⁻¹ * σ j)⁻¹ * c'⁻¹⁻¹) := by
        group
      rw [e]
      have m1 := conj_mem_gal_of_cm₃ fMt.1 (inv_mem (hu.conj_mem (K := Mt) hc)) (inv_mem (hu' j))
      exact mul_mem (mul_mem (hu' j) (h.real j c' hc)) m1
    · have e : (σ' j)⁻¹ * c' * σ' j * c' = (σ' j)⁻¹ * (c' * σ' j * c'⁻¹) := by rw [cc]; group
      rw [e]
      exact mul_mem (inv_mem (hσ' j)) (conj_mem_gal_of_cm₃ hL'.1 (hu.conj_mem (K := L') hc) (hσ' j))
  · have hgL : g ∈ Gal L := Gal_anti hle hg
    have key : ∀ j, (σ' j)⁻¹ * g ∈ Gal (M ⊔ L') ↔ (σ j)⁻¹ * g ∈ Gal M := fun j => by
      rw [Gal_sup, Subgroup.mem_inf]
      have a : (σ' j)⁻¹ * g = ((σ' j)⁻¹ * σ j) * ((σ j)⁻¹ * g) := by group
      constructor
      · intro z
        have := mul_mem (inv_mem (Gal_anti MMt (hu' j) : (σ' j)⁻¹ * σ j ∈ Gal M)) z.1
        rwa [a, ← mul_assoc, inv_mul_cancel, one_mul] at this
      · intro z
        exact ⟨a ▸ mul_mem (Gal_anti MMt (hu' j) : (σ' j)⁻¹ * σ j ∈ Gal M) z, mul_mem (inv_mem (hσ' j)) hg⟩
    obtain ⟨j, hj, hu1⟩ := h.rep g hgL
    exact ⟨j, (key j).2 hj, fun j' hj' => hu1 j' ((key j').1 hj')⟩
  · rw [Gal_sup, Subgroup.mem_inf] at hx ⊢
    exact ⟨h.nor g (Gal_anti (hu.totally_real_subfield_mono hle) hg) x hx.1, conj_mem_gal_of_cm₃ hL'.1 hg hx.2⟩
  · rw [Gal_sup, Subgroup.mem_inf] at ha hb ⊢
    exact ⟨h.comm a ha.1 b hb.1, mul_mem (mul_mem (mul_mem ha.2 hb.2) (inv_mem ha.2)) (inv_mem hb.2)⟩

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

lemma harrisFields_rep_mem_gal₂ (h : HarrisFields c L M Mt L₂ σ) (j : Fin c) : σ j ∈ Gal L := Gal_anti (harrisFields_base_le_intermediate₂ h) (h.mem j).1

lemma harrisFields_gal_top_le_gal_base₂ (h : HarrisFields c L M Mt L₂ σ) : Gal Mt ≤ Gal L := Gal_anti ((harrisFields_base_le_intermediate₂ h).trans (harrisFields_intermediate_le_top₂ h))

lemma harrisFields_exists_coset_perm₂ (h : HarrisFields c L M Mt L₂ σ) {g : G} (hg : g ∈ Gal L) :
    ∃ π : Fin c → Fin c, ∀ i j, (σ i)⁻¹ * g * σ j ∈ Gal M ↔ j = π i := by
  choose π hπ hu using fun i => h.rep (g⁻¹ * σ i) (mul_mem (inv_mem hg) (harrisFields_rep_mem_gal₂ h i))
  refine ⟨π, fun i j => ⟨fun hm => hu i j ?_, fun e => ?_⟩⟩
  · simpa [mul_assoc] using inv_mem hm
  · subst e; simpa [mul_assoc] using inv_mem (hπ i)

lemma harrisFields_inv_mul_mem_iff (h : HarrisFields c L M Mt L₂ σ) (i j : Fin c) : (σ i)⁻¹ * σ j ∈ Gal M ↔ i = j := by
  obtain ⟨π, hπ⟩ := harrisFields_exists_coset_perm₂ h (one_mem _)
  have e : ∀ j, (σ i)⁻¹ * σ j ∈ Gal M ↔ j = π i := fun j => by simpa using hπ i j
  rw [e, ← (e i).1 (by simp), eq_comm]

def indA (M : Fld) (σ : Fin c → G) (θ : G → (Ol l)ˣ) (g : G) : Matrix (Fin c) (Fin c) (Ol l) :=
  Matrix.of fun i j => if (σ i)⁻¹ * g * σ j ∈ Gal M then (θ ((σ i)⁻¹ * g * σ j) : Ol l) else 0

lemma hom_one {A : Type} [Group A] {H : Subgroup G} {θ : G → A} (hθ : IsHom H θ) : θ 1 = 1 := by
  have := hθ 1 (one_mem _) 1 (one_mem _)
  simpa using this

lemma indA_mul (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {g : G}
    (hg : g ∈ Gal L) (g' : G) : indA M σ θ (g * g') = indA M σ θ g * indA M σ θ g' := by
  obtain ⟨π, hπ⟩ := harrisFields_exists_coset_perm₂ h hg
  ext i k : 2
  have p := (hπ i _).2 rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single (π i) (fun j _ hj => by
    simp only [indA, Matrix.of_apply]; rw [if_neg (by rw [hπ]; exact hj), zero_mul]) (by simp)]
  simp only [indA, Matrix.of_apply, if_pos p]
  have e : (σ i)⁻¹ * (g * g') * σ k = ((σ i)⁻¹ * g * σ (π i)) * ((σ (π i))⁻¹ * g' * σ k) := by group
  rw [e]
  simp only [mul_mem_cancel_left p]
  split_ifs with x
  · rw [hθ _ p _ x, Units.val_mul]
  · simp

lemma indA_one (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) :
    indA M σ θ 1 = 1 := by
  ext i j : 2
  simp only [indA, Matrix.of_apply, mul_one, harrisFields_inv_mul_mem_iff h, Matrix.one_apply]
  by_cases e : i = j
  · subst e; simp [hom_one hθ]
  · simp [e]

def ind (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) : Rep c (Ol l) := fun g =>
  if hg : g ∈ Gal L then
    ⟨indA M σ θ g, indA M σ θ g⁻¹, by rw [← indA_mul h hθ hg, mul_inv_cancel, indA_one h hθ],
      by rw [← indA_mul h hθ (inv_mem hg), inv_mul_cancel, indA_one h hθ]⟩ else 1

variable (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ

lemma ind_val {g : G} (hg : g ∈ Gal L) : (ind h hθ g).val = indA M σ θ g := by
  simp only [ind, dif_pos hg]

lemma ind_isInd : TensorProductLifting.IsInd L M σ θ (ind h hθ) := fun g hg i j => by rw [ind_val h hθ hg]; rfl

lemma ind_hom : IsHom (Gal L) (ind h hθ) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, ind_val h hθ ha, ind_val h hθ hb, ind_val h hθ (mul_mem ha hb), indA_mul h hθ ha])

lemma ind_diag {g : G} (hg : g ∈ Gal Mt) :
    ind h hθ g = TensorProductLifting.dg (fun j x => θ ((σ j)⁻¹ * x * σ j)) g := by
  have gL := harrisFields_gal_top_le_gal_base₂ h hg
  refine Units.ext ?_
  rw [ind_val h hθ gL]
  ext i j : 2
  have m : (σ i)⁻¹ * g * σ i ∈ Gal M := Gal_anti (harrisFields_inducing_le_top₂ h) (by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal₂ h i))) g hg)
  have e : (σ i)⁻¹ * g * σ j = ((σ i)⁻¹ * g * σ i) * ((σ i)⁻¹ * σ j) := by group
  simp only [indA, Matrix.of_apply, TensorProductLifting.dg, Matrix.diagonal_apply]
  rw [e, mul_mem_cancel_left m, harrisFields_inv_mul_mem_iff h, ← e]
  split_ifs with x
  · subst x; rfl
  · rfl

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

lemma eps_mul (g h : G) : eps l (g * h) = eps l g * eps l h := by
  simp only [eps]
  rw [show (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv from rfl, map_mul]
  simp

lemma eps_one : eps l 1 = 1 := by
  simp only [eps]
  rw [show (1 : G).toRingEquiv = 1 from rfl, map_one]
  simp

lemma c1_gen (θ : G → (Ol l)ˣ) (g : G) (i j : Fin 1) :
    (gen (c1 θ) g).val i j = ((θ g : Ol l) : Ql l) := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [gen, TensorProductLifting.dg]

lemma c1_hom {H : Subgroup G} {θ : G → (Ol l)ˣ} (hr : IsRep H (c1 θ)) : IsHom H θ :=
  fun a ha b hb => Units.ext (by
    have := congrArg (fun x : GL (Fin 1) (Ol l) => x.val 0 0) (hr.1 a ha b hb)
    simpa [TensorProductLifting.dg, Matrix.diagonal_mul_diagonal] using this)

lemma c1_cont {H : Subgroup G} {θ : G → (Ol l)ˣ} (hr : IsRep H (c1 θ)) :
    ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) H := by
  simpa only [c1_gen] using continuousOn_pi.1 (continuousOn_pi.1 hr.2 0) 0

lemma c1_rep {H : Subgroup G} {θ : G → (Ol l)ˣ} (hθ : IsHom H θ)
    (hc : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) H) : IsRep H (c1 θ) :=
  ⟨fun a ha b hb => Units.ext (by simp [TensorProductLifting.dg, Matrix.diagonal_mul_diagonal, hθ a ha b hb]),
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by simpa only [c1_gen] using hc⟩

variable (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ

lemma ind_gen {g : G} (hg : g ∈ Gal L) (i j : Fin c) : (gen (ind h hθ) g).val i j =
    if (σ i)⁻¹ * g * σ j ∈ Gal M then ((θ ((σ i)⁻¹ * g * σ j) : Ol l) : Ql l) else 0 := by
  show algebraMap (Ol l) (Ql l) ((ind h hθ g).val i j) = _
  rw [ind_val h hθ hg]; simp only [indA, Matrix.of_apply]; split_ifs <;> simp

lemma ind_rep (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M)) :
    IsRep (Gal L) (ind h hθ) := by
  have := h.fdM.1.fd
  refine ⟨ind_hom h hθ, continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_⟩
  refine ContinuousOn.congr (fun g₀ _ => ContinuousAt.continuousWithinAt ?_) fun g hg => ind_gen h hθ hg i j
  have cc : Continuous fun g : G => (σ i)⁻¹ * g * σ j := by fun_prop
  by_cases hm : (σ i)⁻¹ * g₀ * σ j ∈ Gal M
  · have n := (isOpen_Gal M).mem_nhds hm
    refine (ContinuousAt.comp (f := fun g : G => (σ i)⁻¹ * g * σ j) (cθ.continuousAt n)
      cc.continuousAt).congr ?_
    filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
    exact (if_pos hg).symm
  · have n := (isClosed_Gal M).isOpen_compl.mem_nhds hm
    refine (continuousAt_const (y := (0 : Ql l))).congr ?_
    filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
    exact (if_neg hg).symm

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

lemma grp_id {s g c' : G} (hsq : c' * c' = 1) : s⁻¹ * (c' * g * c') * s =
    (s⁻¹ * c' * s * c') * (c' * ((s⁻¹ * g * s) * (s⁻¹ * c' * s * c')) * c') := by
  have hcc : ∀ X : G, c' * (c' * X) = X := fun X => by rw [← mul_assoc, hsq, one_mul]
  simp only [mul_assoc, hcc, hsq, mul_one, mul_inv_cancel_left]

lemma eps_conj (s g : G) : eps l (s⁻¹ * g * s) = eps l g := by
  rw [eps_mul, eps_mul, mul_comm, ← mul_assoc, ← eps_mul, mul_inv_cancel, eps_one, one_mul]

variable (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ

lemma ind_tr {g : G} (hg : g ∈ Gal L) : (gen (ind h hθ) g).val.trace =
    ∑ i, if (σ i)⁻¹ * g * σ i ∈ Gal M then ((θ ((σ i)⁻¹ * g * σ i) : Ol l) : Ql l) else 0 := by
  simp only [Matrix.trace, Matrix.diag, ind_gen h hθ hg]

lemma ind_pol_conj {e : ℕ} (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {c' : G} (hc : GreenbergWilesCohomology.Conj c') {g : G} (hg : g ∈ Gal L) :
    eps l g ^ (2 * e) * (gen (ind h hθ) (c' * g * c')).val.trace = (gen (ind h hθ) g⁻¹).val.trace := by
  have hsq := conj_sq hc
  have ci := conj_inv hc
  have cL : c' * g * c' ∈ Gal L := by
    simpa [ci] using conj_mem_gal_of_cm₃ h.fdL.1 (hu.conj_mem (K := L) hc) hg
  rw [ind_tr h hθ cL, ind_tr h hθ (inv_mem hg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set y := (σ i)⁻¹ * g * σ i with hy
  set r := (σ i)⁻¹ * c' * σ i * c' with hr
  have rM : r ∈ Gal M := Gal_anti (harrisFields_inducing_le_top₂ h) (h.real i c' hc)
  have cM : c' ∈ Gal (kp M) := hu.conj_mem hc
  have cnM : c' ∉ Gal M := h.fdM.1.cx c' hc
  have nor : ∀ z, z ∈ Gal M → c' * z * c' ∈ Gal M := fun z hz => by
    simpa [ci] using conj_mem_gal_of_cm₃ h.fdM.1 cM hz
  have e1 := grp_id (s := σ i) (g := g) hsq
  rw [← hy, ← hr] at e1
  have e2 : (σ i)⁻¹ * g⁻¹ * σ i = y⁻¹ := by rw [hy]; group
  rw [e1, e2, inv_mem_iff]
  have iff : r * (c' * (y * r) * c') ∈ Gal M ↔ y ∈ Gal M := by
    rw [mul_mem_cancel_left rM]
    refine ⟨fun z => ?_, fun z => nor _ (mul_mem z rM)⟩
    have := nor _ z
    rw [show c' * (c' * (y * r) * c') * c' = y * r by
      simp only [mul_assoc, ← mul_assoc c' c', hsq, one_mul, mul_one]] at this
    simpa using mul_mem this (inv_mem rM)
  by_cases hyM : y ∈ Gal M
  · rw [if_pos (iff.2 hyM), if_pos hyM]
    have zM := mul_mem hyM rM
    have p := polarization_condition c' cM cnM _ zM
    rw [ci] at p
    have epsr : eps l r = 1 := by
      rw [hr, eps_mul, eps_conj, ← eps_mul, hsq, eps_one]
    have epsz : eps l (y * r) = eps l g := by rw [eps_mul, epsr, mul_one, hy, eps_conj]
    rw [epsz] at p
    rw [hθ _ rM _ (nor _ zM), hθ _ hyM _ rM] at *
    have u1 : θ y⁻¹ * θ y = 1 := by rw [← hθ _ (inv_mem hyM) _ hyM, inv_mul_cancel, hom_one hθ]
    have yy : ((θ y⁻¹ : Ol l) : Ql l) * ((θ y : Ol l) : Ql l) = 1 := by
      have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) u1
      simpa using this
    have ne : ((θ y : Ol l) : Ql l) ≠ 0 := by simp
    refine mul_right_cancel₀ ne (Eq.trans ?_ yy.symm)
    simp only [Units.val_mul] at p ⊢
    push_cast at p ⊢
    linear_combination p
  · rw [if_neg (fun z => hyM (iff.1 z)), if_neg hyM, mul_zero]

lemma gen_mul {a b : G} (ha : a ∈ Gal L) (hb : b ∈ Gal L) :
    (gen (ind h hθ) (a * b)).val = (gen (ind h hθ) a).val * (gen (ind h hθ) b).val := by
  simp only [gen, ind_hom h hθ a ha b hb, map_mul, Units.val_mul]

lemma ind_pol {e : ℕ} (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) :
    IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen (ind h hθ)) := by
  intro s hs sn g hg
  obtain ⟨c', hc⟩ := hu.conj_ex
  have ci := conj_inv hc
  have u : c' * s ∈ Gal L :=
    h.fdL.1.two c' (hu.conj_mem hc) s hs (h.fdL.1.cx c' hc) sn
  have hsq := conj_sq hc
  have e1 : c' * ((c' * s) * g * (c' * s)⁻¹) * c' = s * g * s⁻¹ := by
    have : c' * (c' * s * g * (c' * s)⁻¹) * c' = (c' * c') * (s * g * s⁻¹) * (c'⁻¹ * c') := by group
    rw [this, hsq, inv_mul_cancel, one_mul, mul_one]
  have g'L : (c' * s) * g * (c' * s)⁻¹ ∈ Gal L := mul_mem (mul_mem u hg) (inv_mem u)
  have ee : eps l ((c' * s) * g * (c' * s)⁻¹) = eps l g := by
    simpa using eps_conj (l := l) (c' * s)⁻¹ g
  rw [← e1, ← ee, ind_pol_conj h hθ polarization_condition hc g'L]
  have e2 : ((c' * s) * g * (c' * s)⁻¹)⁻¹ = (c' * s) * (g⁻¹ * (c' * s)⁻¹) := by group
  have gi : g⁻¹ * (c' * s)⁻¹ ∈ Gal L := mul_mem (inv_mem hg) (inv_mem u)
  rw [e2, gen_mul h hθ u gi, Matrix.trace_mul_comm, ← gen_mul h hθ gi u, inv_mul_cancel_right]

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {k : Type} [Field k] {N : ℕ}

lemma sep_line (D : Set (Matrix (Fin N) (Fin N) k)) (V : Submodule k (Fin N → k))
    (hdg : ∀ A ∈ D, ∀ i j, i ≠ j → A i j = 0) (hV : ∀ A ∈ D, ∀ v ∈ V, A *ᵥ v ∈ V)
    (hsep : ∀ i j, i ≠ j → ∃ A ∈ D, A i i ≠ A j j) : ∀ (n : ℕ) (v : Fin N → k),
    (Finset.univ.filter fun j => v j ≠ 0).card ≤ n → v ∈ V → ∀ i, v i ≠ 0 → Pi.single i 1 ∈ V := by
  intro n
  induction n with
  | zero =>
    intro v hc _ i hi
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    exact absurd hi (hc (Finset.mem_univ i))
  | succ n ih =>
    intro v hc hv i hi
    by_cases hj : ∃ j, j ≠ i ∧ v j ≠ 0
    · obtain ⟨j, ji, vj⟩ := hj
      obtain ⟨A, hA, hne⟩ := hsep i j ji.symm
      have hmv : ∀ a, (A *ᵥ v) a = A a a * v a := fun a => by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single a (fun b _ hb => by rw [hdg A hA a b (Ne.symm hb), zero_mul])
          (by simp)]
      let w := A *ᵥ v - A j j • v
      have hw : w ∈ V := V.sub_mem (hV A hA v hv) (V.smul_mem _ hv)
      have we : ∀ a, w a = (A a a - A j j) * v a := fun a => by
        simp [w, hmv, sub_mul]
      refine ih w ?_ hw i (by rw [we]; exact mul_ne_zero (sub_ne_zero.2 hne) hi)
      have sub : (Finset.univ.filter fun a => w a ≠ 0) ⊆
          (Finset.univ.filter fun a => v a ≠ 0).erase j := fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at ha ⊢
        rw [we] at ha
        refine ⟨fun e => ha (by rw [e, sub_self, zero_mul]), fun e => ha (by rw [e, mul_zero])⟩
      have := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem (by simpa using vj)] at this
      omega
    · push Not at hj
      have : v = v i • Pi.single i 1 := funext fun a => by
        by_cases e : a = i
        · subst e; simp
        · simp [e, hj a e]
      have h2 : Pi.single i 1 = (v i)⁻¹ • v := by
        rw [this, smul_smul]; simp [hi]
      rw [h2]; exact V.smul_mem _ hv

lemma irr_sep {H : Subgroup G} {ρ : Rep N k} (D : Set G) (hD : D ⊆ H)
    (hdg : ∀ x ∈ D, ∀ i j, i ≠ j → (ρ x).val i j = 0)
    (hsep : ∀ i j, i ≠ j → ∃ x ∈ D, (ρ x).val i i ≠ (ρ x).val j j)
    (htr : ∀ i j, ∃ g ∈ H, (ρ g).val j i ≠ 0 ∧ ∀ j', j' ≠ j → (ρ g).val j' i = 0) : Irr H ρ := by
  intro V hV
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact v0 (funext h)
  have e1 := sep_line ((fun x => (ρ x).val) '' D) V (by rintro _ ⟨x, hx, rfl⟩; exact hdg x hx)
    (by rintro _ ⟨x, hx, rfl⟩ w hw; exact hV x (hD hx) w hw)
    (fun i j ij => by obtain ⟨x, hx, ne⟩ := hsep i j ij; exact ⟨_, ⟨x, hx, rfl⟩, ne⟩) _ v le_rfl hv i hi
  have e2 : ∀ j, Pi.single j (1 : k) ∈ V := fun j => by
    obtain ⟨g, hg, a, b⟩ := htr i j
    have := hV g hg _ e1
    have ee : (ρ g).val *ᵥ Pi.single i 1 = (ρ g).val j i • Pi.single j 1 := funext fun j' => by
      rw [Matrix.mulVec_single_one]
      by_cases e : j' = j
      · subst e; simp
      · simp [e, b j' e]
    rw [ee] at this
    have := V.smul_mem ((ρ g).val j i)⁻¹ this
    rwa [smul_smul, inv_mul_cancel₀ a, one_smul] at this
  rw [eq_top_iff]
  intro w _
  rw [show w = ∑ j, w j • Pi.single j (1 : k) from by
    ext a; simp [Finset.sum_apply, Pi.single_apply]]
  exact V.sum_mem fun j _ => V.smul_mem _ (e2 j)

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

lemma char_kl : CharP (kl l) l := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (IsLocalRing.residue (Ol l)), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  show Valued.v ((l : ℕ) : Ql l) < 1
  rw [PadicAlgCl.valuation_p]
  have := (Fact.out : l.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)

lemma red_root {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) {x y : (Ol l)ˣ} (hx : x ^ p = 1) (hy : y ^ p = 1)
    (e : IsLocalRing.residue (Ol l) (x : Ol l) = IsLocalRing.residue (Ol l) (y : Ol l)) : x = y := by
  by_contra ne
  set z : Ol l := ((x * y⁻¹ : (Ol l)ˣ) : Ol l) with hz
  have zp : z ^ p = 1 := by
    rw [hz, ← Units.val_pow_eq_pow_val, mul_pow, hx, inv_pow, hy, inv_one, mul_one, Units.val_one]
  have z1 : z ≠ 1 := fun h1 => ne (by
    have : x * y⁻¹ = 1 := Units.ext (by rw [← hz, h1, Units.val_one])
    simpa using congrArg (· * y) this)
  have gs : ∑ i ∈ Finset.range p, z ^ i = 0 := by
    have := geom_sum_mul z p
    rw [zp, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 z1)
  have rz : IsLocalRing.residue (Ol l) z = 1 := by
    rw [hz, Units.val_mul, map_mul]
    have : IsLocalRing.residue (Ol l) ((y⁻¹ : (Ol l)ˣ) : Ol l) * IsLocalRing.residue (Ol l) (y : Ol l) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    rw [e, mul_comm]; exact this
  have := congrArg (IsLocalRing.residue (Ol l)) gs
  simp only [map_sum, map_pow, rz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    map_zero] at this
  have cp := char_kl (l := l)
  exact hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).1 ((CharP.cast_eq_zero_iff (kl l) l p).1 this)).symm

lemma conj_mem_inertia_of_mem_decomposition₆ {P : Ideal Zb} {g y : G} (hg : g ∈ Dec P) (hy : y ∈ Ine P) : g * y * g⁻¹ ∈ Ine P := by
  intro a
  have h1 := hy (g⁻¹ • a)
  have hg' : g • P = P := hg
  have : g • (y • (g⁻¹ • a) - g⁻¹ • a) ∈ g • P := Ideal.smul_mem_pointwise_smul_iff.2 h1
  rw [hg', smul_sub, smul_smul, smul_smul, smul_inv_smul] at this
  simpa [mul_smul] using this

lemma red_val {n : ℕ} (ρ : Rep n (Ol l)) (g : G) (i j : Fin n) :
    (red ρ g).val i j = IsLocalRing.residue (Ol l) ((ρ g).val i j) := rfl

lemma res_unit (u : (Ol l)ˣ) : IsLocalRing.residue (Ol l) (u : Ol l) ≠ 0 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit _).2 u.isUnit

variable (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ

lemma ind_diag_val {x : G} (hx : x ∈ Gal Mt) (i j : Fin c) :
    (ind h hθ x).val i j = if i = j then (θ ((σ j)⁻¹ * x * σ j) : Ol l) else 0 := by
  rw [ind_diag h hθ hx]
  by_cases e : i = j
  · subst e; simp [TensorProductLifting.dg]
  · simp [TensorProductLifting.dg, e]

lemma θ_conj {u z : G} (hu : u ∈ Gal M) (hz : z ∈ Gal M) : θ (u * z * u⁻¹) = θ z := by
  rw [hθ _ (mul_mem hu hz) _ (inv_mem hu), hθ _ hu _ hz, mul_comm (θ u), mul_assoc,
    ← hθ _ hu _ (inv_mem hu), mul_inv_cancel, hom_one hθ, mul_one]

theorem ind_sep {P : Ideal Zb} (hlP : (l : Zb) ∉ P) (hw : Wild L M Mt L₂ σ θ P) :
    ∀ i j, i ≠ j → ∃ x ∈ Ine P ⊓ Gal Mt, (red (ind h hθ) x).val i i ≠ (red (ind h hθ) x).val j j := by
  obtain ⟨-, hg, p, hp, hpP, -, hpow, hsep⟩ := hw
  have hpl : p ≠ l := fun e => hlP (e ▸ hpP)
  choose gg hgg hgu using hg
  have MtM := Gal_anti (harrisFields_inducing_le_top₂ h)
  have norL : ∀ a ∈ Gal L, ∀ x ∈ Gal Mt, a * x * a⁻¹ ∈ Gal Mt := fun a ha x hx =>
    h.nor a (Gal_anti (inf_le_left : kp L ≤ L) ha) x hx
  have tc : ∀ i, ∀ x ∈ Gal Mt, θ ((σ i)⁻¹ * x * σ i) = θ ((gg i)⁻¹ * x * gg i) := fun i x hx => by
    have e : (σ i)⁻¹ * x * σ i = ((σ i)⁻¹ * gg i) * ((gg i)⁻¹ * x * gg i) * ((σ i)⁻¹ * gg i)⁻¹ := by
      group
    rw [e, θ_conj h hθ (hgu i) (MtM (by simpa using norL _ (inv_mem (hgg i).2) x hx))]
  intro i j ij
  set g := (gg i)⁻¹ * gg j
  have gL : g ∈ loc L P := mul_mem (inv_mem (hgg i)) (hgg j)
  have gM : g ∉ Gal M := fun z => ij ((harrisFields_inv_mul_mem_iff h i j).1 (by
    have e : (σ i)⁻¹ * σ j = ((σ i)⁻¹ * gg i) * g * ((σ j)⁻¹ * gg j)⁻¹ := by simp only [g]; group
    rw [e]; exact mul_mem (mul_mem (hgu i) z) (inv_mem (hgu j))))
  obtain ⟨y, hy, ne⟩ := hsep g gL gM
  set x := gg j * y * (gg j)⁻¹
  have hx : x ∈ Ine P ⊓ Gal Mt := ⟨conj_mem_inertia_of_mem_decomposition₆ (hgg j).1 hy.1, norL _ (hgg j).2 _ hy.2⟩
  refine ⟨x, hx, fun e => ne ?_⟩
  rw [red_val, red_val, ind_diag_val h hθ hx.2, ind_diag_val h hθ hx.2, if_pos rfl, if_pos rfl,
    tc i x hx.2, tc j x hx.2] at e
  have e1 : (gg i)⁻¹ * x * gg i = g * y * g⁻¹ := by simp only [x, g]; group
  have e2 : (gg j)⁻¹ * x * gg j = y := by simp only [x]; group
  rw [e1, e2] at e
  have gy : g * y * g⁻¹ ∈ Ine P ⊓ Gal Mt := ⟨conj_mem_inertia_of_mem_decomposition₆ gL.1 hy.1, norL _ gL.2 _ hy.2⟩
  exact red_root hp hpl (hpow _ gy) (hpow _ hy) e

lemma ind_tr1 (htr : ∀ x ∈ Gal L, ∃ y ∈ Gal Mt, y⁻¹ * x ∈ Gal (cyc l)) (i j : Fin c) :
    ∃ g ∈ Gal L ⊓ Gal (cyc l), (red (ind h hθ) g).val j i ≠ 0 ∧
      ∀ j', j' ≠ j → (red (ind h hθ) g).val j' i = 0 := by
  have MtM := Gal_anti (harrisFields_inducing_le_top₂ h)
  have norL : ∀ a ∈ Gal L, ∀ x ∈ Gal Mt, a * x * a⁻¹ ∈ Gal Mt := fun a ha x hx =>
    h.nor a (Gal_anti (inf_le_left : kp L ≤ L) ha) x hx
  obtain ⟨y, hy, hyc⟩ := htr (σ j * (σ i)⁻¹) (mul_mem (harrisFields_rep_mem_gal₂ h j) (inv_mem (harrisFields_rep_mem_gal₂ h i)))
  set g := y⁻¹ * (σ j * (σ i)⁻¹)
  have gL : g ∈ Gal L := mul_mem (inv_mem (harrisFields_gal_top_le_gal_base₂ h hy)) (mul_mem (harrisFields_rep_mem_gal₂ h j) (inv_mem (harrisFields_rep_mem_gal₂ h i)))
  have e : (σ j)⁻¹ * g * σ i = (σ j)⁻¹ * y⁻¹ * (σ j)⁻¹⁻¹ := by simp only [g]; group
  have m : (σ j)⁻¹ * g * σ i ∈ Gal M := e ▸ MtM (norL _ (inv_mem (harrisFields_rep_mem_gal₂ h j)) _ (inv_mem hy))
  refine ⟨g, ⟨gL, hyc⟩, ?_, fun j' ne => ?_⟩
  · rw [red_val, ind_val h hθ gL]
    simp only [indA, Matrix.of_apply, if_pos m]
    exact res_unit _
  · rw [red_val, ind_val h hθ gL]
    simp only [indA, Matrix.of_apply]
    rw [if_neg, map_zero]
    intro z
    exact ne ((harrisFields_inv_mul_mem_iff h j' j).1 (by
      have e' : (σ j')⁻¹ * σ j = ((σ j')⁻¹ * g * σ i) * ((σ j)⁻¹ * g * σ i)⁻¹ := by group
      rw [e']; exact mul_mem z (inv_mem m)))

theorem ind_irr {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∉ P) (hw : Wild L M Mt L₂ σ θ P)
    (htr : ∀ x ∈ Gal L, ∃ y ∈ Gal Mt, y⁻¹ * x ∈ Gal (cyc l)) :
    Irr (Gal L ⊓ Gal (cyc l)) (red (ind h hθ)) := by
  obtain ⟨p, hp, hpP⟩ : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := ⟨_, hw.2.2.choose_spec.1, hw.2.2.choose_spec.2.1⟩
  have hpl : p ≠ l := fun e => hlP (e ▸ hpP)
  refine irr_sep (Ine P ⊓ Gal Mt : Subgroup G) (fun x hx => ⟨harrisFields_gal_top_le_gal_base₂ h hx.2,
    AutomorphyLiftingStatement.unram_cyc hp Fact.out hpl P hP hpP hx.1⟩) (fun x hx i j ij => ?_) (ind_sep h hθ hlP hw)
    (ind_tr1 h hθ htr)
  rw [red_val, ind_diag_val h hθ hx.2, if_neg ij, map_zero]

end PolarisedDeformation.hf
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A
noncomputable section
namespace PolarisedDeformation.hg
variable {l : ℕ} [Fact l.Prime]

lemma valuation_natCast_lt_one₂ (x : WeilDeligneTheory.Pt) {p : ℕ} (h : (p : Zb) ∈ x.P) : Valued.v (p : x.K) < 1 := by
  have m : (p : 𝓞 x.k) ∈ x.v.asIdeal := by
    rw [← x.ov, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h
  have := (x.v.valuation_lt_one_iff_mem (K := x.k) (p : 𝓞 x.k)).2 m
  rw [← val_alg] at this
  simpa using this

lemma exists_character_moved_on_inertia (h : CFT) (x : WeilDeligneTheory.Pt) {g : G} {σ : x.k ≃+* x.k} {F : x.K ≃+* x.K} (t : Tp x x g σ F) {p d : ℕ}
    (hp : p.Prime) (hpd : p.Coprime d) (pP : (p : Zb) ∈ x.P) (hd : ∀ a, F^[d] a = a) (hne : ∃ a, F a ≠ a) :
    ∃ ψ : G → (Ol l)ˣ, Gd x.D p ψ ∧ ∃ h ∈ LocalInertiaGroup x.k x.P, ψ (g * h * g⁻¹) ≠ ψ h := by
  obtain ⟨T, o, fi, hT, u, hu, hn⟩ := exists_open_subgroup_unit_moved F t.val hd hp hpd (valuation_natCast_lt_one₂ x pP) hne
  obtain ⟨lam, l1, l2⟩ := chT l hp.pos T fi hT hn
  obtain ⟨ψ₀, y, le, y1, y2, y3⟩ := exists_galoisCharacter_of_local h x o fi lam l1
  let ψ : G → (Ol l)ˣ := fun a => if m : a ∈ x.D then ψ₀ ⟨a, m⟩ else 1
  have ev : ∀ a (m : a ∈ x.D), ψ a = ψ₀ ⟨a, m⟩ := fun a m => dif_pos m
  obtain ⟨w, rfl⟩ := rec_surj h x u
  obtain ⟨w', e, e'⟩ := t.rc h w
  have iw : (w : G) ∈ LocalInertiaGroup x.k x.P := by
    have d0 : deg x.k x.P w = 0 := by
      have := ord_weilReciprocityMap h x w
      rw [mem_completionUnits_iff_ord.1 hu] at this
      omega
    have := isDeg_deg w.2
    rw [d0] at this
    exact isDeg_zero.1 this
  have := y.fd
  refine ⟨ψ, ⟨fun a ha b hb => ?_, fun a ha => ?_, Gal y.k, isOpen_Gal y.k, fun a ha hy => ?_⟩, w, iw,
    fun eq => l2 ?_⟩
  · rw [ev a ha, ev b hb, ev _ (mul_mem ha hb), ← map_mul]; rfl
  · obtain ⟨b, eb⟩ := y2 ⟨a, ha⟩
    rw [ev a ha, eb, ← map_pow, l1 _ (hT b)]
  · rw [ev a ha]; exact y1 _ ((ab_D le).ge ⟨ha, hy⟩)
  · have m1 : (w' : G) ∈ x.D := weilGroup_le_loc w'.2
    have m0 : (w : G) ∈ x.D := weilGroup_le_loc w.2
    rw [← e, ev _ m1, ev _ m0] at eq
    have a1 : ψ₀ ⟨w', m1⟩ = lam (weilReciprocityMap x w') := y3 w'
    have a2 : ψ₀ ⟨w, m0⟩ = lam (weilReciprocityMap x w) := y3 w
    rw [a1, a2, e'] at eq
    rw [map_mul, map_inv, eq, mul_inv_cancel]

lemma exists_character_moved_of_coprime_order (h : CFT) (x : WeilDeligneTheory.Pt) {g : G} (gD : g ∈ Dec x.P) (st : ∀ a ∈ x.k, g a ∈ x.k)
    (st' : ∀ a ∈ x.k, g⁻¹ a ∈ x.k) (hn : g ∉ Gal x.k) {p c : ℕ} (hp : p.Prime) (hpc : p.Coprime c)
    (pP : (p : Zb) ∈ x.P) (gc : g ^ c ∈ Gal x.k) :
    ∃ ψ : G → (Ol l)ˣ, Gd x.D p ψ ∧ ∃ h ∈ LocalInertiaGroup x.k x.P, ψ (g * h * g⁻¹) ≠ ψ h := by
  let σ : x.k ≃+* x.k :=
    { toFun := fun a => ⟨g a, st a a.2⟩
      invFun := fun a => ⟨g⁻¹ a, st' a a.2⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hσ : ∀ a : x.k, (σ a : Qb) = g a := fun _ => rfl
  obtain ⟨F, t⟩ := exists_localTransport (x := x) (x' := x) (s := g) (σ := σ) hσ (MulAction.mem_stabilizer_iff.1 gD).symm
  have e1 : ∀ a : x.k, F (algebraMap x.k x.K a) = algebraMap x.k x.K (σ a) := t.ex.2
  have it : ∀ (i : ℕ) (a : x.k), F^[i] (algebraMap x.k x.K a) = algebraMap x.k x.K (σ^[i] a) := fun i a => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, e1, Function.iterate_succ_apply']
  have it' : ∀ (i : ℕ) (a : x.k), ((σ^[i] a : x.k) : Qb) = (g ^ i) a := fun i a => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hσ, ih, pow_succ']; rfl
  refine exists_character_moved_on_inertia h x t hp hpc pP (fun a => ?_) ?_
  · have cont : Continuous F^[c] := Continuous.iterate (f := F) t.ex.1 c
    refine dense_ext (f := F^[c]) (g := id) cont continuous_id (fun a => ?_) a
    rw [it, id]
    congr 1
    exact Subtype.ext ((it' c a).trans (mem_Gal.1 gc a a.2))
  · obtain ⟨a, ha, ne⟩ : ∃ a ∈ x.k, g a ≠ a := by
      by_contra hq
      exact hn (mem_Gal.2 fun a ha => by_contra fun e => hq ⟨a, ha, e⟩)
    refine ⟨algebraMap x.k x.K ⟨a, ha⟩, fun e => ne ?_⟩
    rw [e1] at e
    exact congrArg Subtype.val ((algebraMap x.k x.K).injective e)
end PolarisedDeformation.hg

namespace PolarisedDeformation.hg
theorem exists_inertia_character_conj_ne {C : Type} [CommGroup C] [Finite C] (l : ℕ) [Fact l.Prime] (L M : Fld) (P : Ideal Zb) (p c : ℕ)
    (ξ : G → C) (fd : FiniteDimensional ℚ M) (le : L ≤ M) (hP : P.IsMaximal) (hp : p.Prime) (pP : (p : Zb) ∈ P)
    (hpc : p.Coprime c) (hξ : IsHom (AutomorphyLiftingStatement.loc L P) ξ) (ker : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ξ g = 1 ↔ g ∈ Gal M)
    (hc : ∀ z : C, z ^ c = 1) :
    ∃ φ : G → (Ol l)ˣ, IsRep (AutomorphyLiftingStatement.loc M P) (c1 φ) ∧ (∀ h ∈ Ine P ⊓ Gal M, φ h ^ p = 1) ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc L P, g ∉ Gal M → ∃ h ∈ Ine P ⊓ Gal M, φ (g * h * g⁻¹) ≠ φ h := by
  have := fd
  have LM : AutomorphyLiftingStatement.loc M P ≤ AutomorphyLiftingStatement.loc L P := inf_le_inf_left _ (Gal_anti le)
  have nH0 : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ h ∈ AutomorphyLiftingStatement.loc M P, g * h * g⁻¹ ∈ AutomorphyLiftingStatement.loc M P := fun g hg h hh => by
    have hb := LM hh
    have xi1 : ξ 1 = 1 := by
      have := hξ 1 (one_mem _) 1 (one_mem _)
      rw [mul_one] at this
      exact mul_eq_left.1 this.symm
    have m := mul_mem (mul_mem hg hb) (inv_mem hg)
    refine ⟨m.1, (ker _ m).1 ?_⟩
    rw [hξ _ (mul_mem hg hb) _ (inv_mem hg), hξ _ hg _ hb, (ker _ hb).2 hh.2, mul_one,
      ← hξ _ hg _ (inv_mem hg), mul_inv_cancel, xi1]
  have K : IsKernelConfiguration (AutomorphyLiftingStatement.loc M P) (Ine P ⊓ Gal M) (AutomorphyLiftingStatement.loc L P) ξ :=
    { IH := fun h m => ⟨Ine_le_Dec P m.1, m.2⟩
      HB := LM
      nI := fun g hg h hh => ⟨by
        simpa using conj_Ine (inv_mem hg.1) hh.1, (nH0 g hg h ⟨Ine_le_Dec P hh.1, hh.2⟩).2⟩
      hξ := hξ
      ker := fun g hg => (ker g hg).trans ⟨fun m => ⟨hg.1, m⟩, fun m => m.2⟩ }
  let N : Fld := IntermediateField.normalClosure ℚ M Qb
  have nN : Normal ℚ N := normalClosure.normal ℚ M Qb
  have fN : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ M Qb
  let M₀ : Fld := N ⊓ IntermediateField.fixedField (AutomorphyLiftingStatement.loc M P)
  have hin : M₀ ≤ N := inf_le_left
  have fd₀ : FiniteDimensional ℚ M₀ := FiniteDimensional.of_injective
    (IntermediateField.inclusion hin).toLinearMap (IntermediateField.inclusion hin).injective
  have leM : M ≤ M₀ := le_inf (IntermediateField.le_normalClosure M) fun a ha =>
    (IntermediateField.mem_fixedField_iff _ _).2 fun h hh => mem_Gal.1 hh.2 a ha
  have eD : AutomorphyLiftingStatement.loc M₀ P = AutomorphyLiftingStatement.loc M P := le_antisymm (inf_le_inf_left _ (Gal_anti leM)) fun h hh =>
    ⟨hh.1, mem_Gal.2 fun a ha => (IntermediateField.mem_fixedField_iff _ _).1 ha.2 h hh⟩
  have st : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ a ∈ M₀, g a ∈ M₀ := fun g hg a ha =>
    ⟨(IntermediateField.normal_iff_forall_map_le'.1 nN g) ⟨a, ha.1, rfl⟩,
      (IntermediateField.mem_fixedField_iff _ _).2 fun h hh => by
        have := (IntermediateField.mem_fixedField_iff _ _).1 ha.2 _ (nH0 _ (inv_mem hg) h hh)
        have := congrArg g this
        simpa [AlgEquiv.mul_apply] using this⟩
  have faith : ∀ g ∈ AutomorphyLiftingStatement.loc L P, g ∉ AutomorphyLiftingStatement.loc M P → ∃ ψ : G → (Ol l)ˣ, Gd (AutomorphyLiftingStatement.loc M P) p ψ ∧
      ∃ h ∈ Ine P ⊓ Gal M, ψ (g * h * g⁻¹) ≠ ψ h := fun g hg hn => by
    have gM : g ∉ Gal M₀ := fun m => hn (eD ▸ (⟨hg.1, m⟩ : g ∈ AutomorphyLiftingStatement.loc M₀ P))
    have gc : g ^ c ∈ Gal M₀ := by
      have := (K.ker _ (pow_mem hg c)).1 (by rw [K.xi_pow hg, hc])
      rw [← eD] at this
      exact this.2
    obtain ⟨ψ, a, h, hI, ne⟩ := exists_character_moved_of_coprime_order (l := l) ClassFieldsTheory.classFieldTheory_of_reciprocity (ptP M₀ fd₀ P hP) hg.1 (st g hg) (st g⁻¹ (inv_mem hg))
      gM hp hpc pP gc
    have a' : Gd (AutomorphyLiftingStatement.loc M₀ P) p ψ := a
    rw [eD] at a'
    exact ⟨ψ, a', h, ⟨hI.1, Gal_anti leM hI.2⟩, ne⟩
  obtain ⟨ψ, a, b⟩ := K.distinct hpc hc faith
  exact ⟨ψ, TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => a.isCharacter_of_good, fun h m => a.ex h (K.IH m), fun g hg hn => b g hg fun m => hn m.2⟩
end PolarisedDeformation.hg

namespace PolarisedDeformation.hf
open PolarisedDeformation.hg
theorem locWild : LocWild := by
  intro l _ L M P p fd le hP hp pP ab hpc
  have LM : AutomorphyLiftingStatement.loc M P ≤ AutomorphyLiftingStatement.loc L P := inf_le_inf_left _ (Gal_anti le)
  let H := (AutomorphyLiftingStatement.loc M P).subgroupOf (AutomorphyLiftingStatement.loc L P)
  have cm : ∀ a b : AutomorphyLiftingStatement.loc L P, a * b * a⁻¹ * b⁻¹ ∈ H := fun a b => Subgroup.mem_subgroupOf.2
    ⟨(a * b * a⁻¹ * b⁻¹).2.1, ab _ a.2 _ b.2⟩
  have : H.Normal := ⟨fun n hn g => by
    have := mul_mem (cm g n) hn
    simpa [mul_assoc] using this⟩
  let _ : CommGroup (AutomorphyLiftingStatement.loc L P ⧸ H) :=
    { (inferInstance : Group (AutomorphyLiftingStatement.loc L P ⧸ H)) with
      mul_comm := fun a b => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
        refine QuotientGroup.eq.2 ?_
        have e : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ := by group
        rw [e]; exact cm _ _ }
  have hpc' : p.Coprime H.index := hpc
  have fi : H.index ≠ 0 := fun e => by
    rw [e] at hpc'
    exact hp.one_lt.ne' ((Nat.coprime_zero_right _).1 hpc')
  have : H.FiniteIndex := ⟨fi⟩
  have : Finite (AutomorphyLiftingStatement.loc L P ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let ξ : G → AutomorphyLiftingStatement.loc L P ⧸ H := fun g => if m : g ∈ AutomorphyLiftingStatement.loc L P then ((⟨g, m⟩ : AutomorphyLiftingStatement.loc L P) : _ ⧸ H) else 1
  have ev : ∀ g (m : g ∈ AutomorphyLiftingStatement.loc L P), ξ g = ((⟨g, m⟩ : AutomorphyLiftingStatement.loc L P) : _ ⧸ H) := fun g m => dif_pos m
  refine exists_inertia_character_conj_ne l L M P p H.index ξ fd le hP hp pP hpc' (fun a ha b hb => ?_) (fun g hg => ?_) fun z => ?_
  · rw [ev a ha, ev b hb, ev _ (mul_mem ha hb)]; rfl
  · rw [ev g hg, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨fun m => m.2, fun m => ⟨hg.1, m⟩⟩
  · have := pow_card_eq_one' (x := z)
    rwa [← Subgroup.index_eq_card] at this
end PolarisedDeformation.hf
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WeilDeligneTheory WeilDeligneTheory.B
noncomputable section
namespace PolarisedDeformation.hg
theorem grunwald_character_trivial_at_real_places (F : Fld) [NumberField F] {r : ℕ} (hr : r.Prime) (T : Finset (Ideal Zb)) (hT : GreenbergWilesCohomology.Reps F T)
    (ψ : ∀ Q : Ideal Zb, AutomorphyLiftingStatement.loc F Q →* Multiplicative (ZMod r)) (M₀ : Ideal Zb → Fld)
    (fM : ∀ Q, FiniteDimensional ℚ (M₀ Q))
    (h : ∀ Q ∈ T, ∀ g : AutomorphyLiftingStatement.loc F Q, (g : G) ∈ Gal (M₀ Q) → ψ Q g = 1) :
    ∃ (ξ : Gal F →* Multiplicative (ZMod r)) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal F, (g : G) ∈ Gal N → ξ g = 1) ∧ RealTrivial ξ ∧
      ∀ Q ∈ T, ∀ g : AutomorphyLiftingStatement.loc F Q, ξ ⟨g, g.2.2⟩ = ψ Q g := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have hC := chebotarev ClassFieldsTheory.chebotarev_holds₂
  have mx := hT.1
  let pl : {Q // Q ∈ T} → HeightOneSpectrum (𝓞 F) := fun q => haveI := mx _ q.2; placeUnderMaximalIdeal₃ F q.1
  let S : Finset (HeightOneSpectrum (𝓞 F)) := T.attach.image pl
  have ne : ∀ (Q Q' : Ideal Zb) (hQ : Q ∈ T) (hQ' : Q' ∈ T), Q ≠ Q' → pl ⟨Q, hQ⟩ ≠ pl ⟨Q', hQ'⟩ := fun Q Q' hQ hQ' n e => by
    have := mx _ hQ
    have := mx _ hQ'
    refine n (hT.2 Q hQ Q' hQ' ?_)
    obtain ⟨s, hs, e'⟩ := trans_primes F Q Q' (congrArg HeightOneSpectrum.asIdeal e)
    exact ⟨s, hs, e'⟩
  have key : ∀ T' ⊆ T, ∃ (ξ : Gal F →* Multiplicative (ZMod r)) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal F, (g : G) ∈ Gal N → ξ g = 1) ∧ RealTrivial ξ ∧
      (∀ Q ∈ T', ∀ g : AutomorphyLiftingStatement.loc F Q, ξ ⟨g, g.2.2⟩ = ψ Q g) ∧
      ∀ Q ∈ T, Q ∉ T' → ∀ g : Gal F, (g : G) ∈ Dec Q → ξ g = 1 := fun T' => by
    induction T' using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨1, ⊥, inferInstance, fun _ _ => rfl, fun _ _ _ => rfl, by simp,
        fun _ _ _ _ _ => rfl⟩
    | insert Q₀ T' hn ih =>
      intro hs
      obtain ⟨ξ', N', f', a', b', c', d'⟩ := ih fun _ m => hs (Finset.mem_insert_of_mem m)
      have m₀ : Q₀ ∈ T := hs (Finset.mem_insert_self _ _)
      have := mx _ m₀
      have := fM Q₀
      obtain ⟨ξ₀, N₀, f₀, a₀, b₀, c₀, d₀⟩ := grunwald_finite_place hC hc.gr (hecke' hc weil) (rec' hc weil) weil hr S Q₀
        (Finset.mem_image.2 ⟨⟨Q₀, m₀⟩, Finset.mem_attach _ _, rfl⟩) (ψ Q₀) (M₀ Q₀) (h Q₀ m₀)
      have dd : ∀ Q ∈ T, Q ≠ Q₀ → ∀ g : Gal F, (g : G) ∈ Dec Q → ξ₀ g = 1 := fun Q hQ n g hg => by
        have := mx _ hQ
        exact d₀ Q (Finset.mem_image.2 ⟨⟨Q, hQ⟩, Finset.mem_attach _ _, rfl⟩) (ne Q Q₀ hQ m₀ n) g hg
      refine ⟨ξ' * ξ₀, N' ⊔ N₀, inferInstance, fun g hg => ?_, fun φ c hc' => ?_, fun Q hQ g => ?_,
        fun Q hQ hn' g hg => ?_⟩
      · rw [Gal_sup] at hg
        exact (congrArg₂ (· * ·) (a' g hg.1) (a₀ g hg.2)).trans (one_mul _)
      · exact (congrArg₂ (· * ·) (b' φ c hc') (b₀ φ c hc')).trans (one_mul _)
      · rcases Finset.mem_insert.1 hQ with rfl | hQ
        · have e1 : ξ' ⟨g, g.2.2⟩ = 1 := d' _ m₀ hn _ g.2.1
          exact (congrArg₂ (· * ·) e1 (c₀ g)).trans (one_mul _)
        · have e1 : ξ₀ ⟨g, g.2.2⟩ = 1 := dd Q (hs (Finset.mem_insert_of_mem hQ))
            (fun e => hn (e ▸ hQ)) _ g.2.1
          exact (congrArg₂ (· * ·) (c' Q hQ g) e1).trans (mul_one _)
      · have h1 : Q ∉ T' := fun m => hn' (Finset.mem_insert_of_mem m)
        have h2 : Q ≠ Q₀ := fun e => hn' (e ▸ Finset.mem_insert_self _ _)
        exact (congrArg₂ (· * ·) (d' Q hQ h1 g hg) (dd Q hQ h2 g hg)).trans (one_mul _)
  obtain ⟨ξ, N, f, a, b, c, -⟩ := key T subset_rfl
  exact ⟨ξ, N, f, a, b, c⟩

end PolarisedDeformation.hg
end
end
