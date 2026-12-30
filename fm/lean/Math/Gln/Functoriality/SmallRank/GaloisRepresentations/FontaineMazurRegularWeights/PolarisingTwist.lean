import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.TotallyRealStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.T

def IsPolarisedOverField (p : ℕ) [Fact p.Prime] (F : Fld) {n : ℕ} (r : Rep n (Ol p)) : Prop :=
  ∀ g ∈ Gal F, eps p g ^ (n - 1) * (gen r g).val.trace = (gen r g⁻¹).val.trace

structure FontaineMazurHypotheses (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Fld) [NumberField K] (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) : Prop where
  deg : n * n < (Gal (cyc p)).relIndex (Gal K)
  rep : IsRep (Gal K) r
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P r
  reg : IsRegularHodgeTate n μ
  cr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P r ∧ PadicHodge.D.dR n p K P r μ
  big : PolarisedDeformation.Big K (red r)

def PolTwist : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (χ : G → (Ol p)ˣ) (μ : HodgeTateWeightFamily p), TR F → FontaineMazurHypotheses p n F r μ →
  IsRep (Gal F) (PolarisedDeformation.c1 χ) → (∀ g ∈ Gal F, (gen r g).val.trace = ((χ g : Ol p) : Ql p) * (gen r g⁻¹).val.trace) →
  ∃ (θ : G → (Ol p)ˣ) (μ' : HodgeTateWeightFamily p), IsRep (Gal F) (PolarisedDeformation.c1 θ) ∧
    (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P (PolarisedDeformation.c1 θ)) ∧
    Sm (Gal F) (fun g => Units.map (IsLocalRing.residue (Ol p)).toMonoidHom (θ g)) ∧ IsRegularHodgeTate n μ' ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P (TensorProductLifting.tw r θ) ∧ PadicHodge.D.dR n p F P (TensorProductLifting.tw r θ) μ') ∧
    IsPolarisedOverField p F (TensorProductLifting.tw r θ) ∧
    ∃ (η : AutomorphicRepresentationsGL.Hecke F) (e' : ℤ), AutomorphyLifting.E.IsAttachedHalfExponent η.cusp ι e' (PolarisedDeformation.c1 fun g => (θ g)⁻¹) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ x, η.χ x ^ N = 1

def CMQuad : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), TR F → FontaineMazurHypotheses p n F r μ → IsPolarisedOverField p F r →
  ∃ (F' : Fld) (_ : NumberField F') (_ : IsCMField F'), F ≤ F' ∧ PolarisedDeformation.kp F' = F ∧
    n * n < (Gal (cyc p)).relIndex (Gal F') ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F' P r ∧ PadicHodge.D.dR n p F' P r μ) ∧ PolarisedDeformation.Big F' (red r)

def QuadDesc : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∀ (p : ℕ) [Fact p.Prime] (F F' : Fld) [NumberField F] [NumberField F']
  [IsCMField F'] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (π' : Cusp F' (Fin n)), TR F → F ≤ F' → PolarisedDeformation.kp F' = F →
  IsRep (Gal F) r → IsPolarisedOverField p F r → Irr (Gal F') (gen r) → PolarisedDeformation.IsUnitaryConjSelfDual π' → π'.IsRegularAlgebraic → PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) r →
  ∃ (π : Cusp F (Fin n)) (k : ℤ), π.Unitary ∧ π.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι k r

end DworkFamily.X.T
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.T

def quadSgn (p : ℕ) [Fact p.Prime] (F' : Fld) (g : G) : (Ol p)ˣ := if g ∈ Gal F' then 1 else -1

def QuadDescent : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∀ (p : ℕ) [Fact p.Prime] (F F' : Fld) [NumberField F]
  [NumberField F'] [IsCMField F'] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (π' : Cusp F' (Fin n)), TR F → F ≤ F' →
  PolarisedDeformation.kp F' = F → IsRep (Gal F) r → PolarisedDeformation.IsUnitaryConjSelfDual π' → π'.IsRegularAlgebraic → PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) r →
  ∃ π : Cusp F (Fin n), π.Unitary ∧ π.IsRegularAlgebraic ∧ π.dual = π ∧ PolarisedDeformation.IsWeakBaseChangeOf π π'

def QuadSign : Prop := ∀ (p : ℕ) [Fact p.Prime] (F F' : Fld) [NumberField F] [NumberField F'] [IsCMField F']
  (ι : Ql p ≃+* ℂ), TR F → F ≤ F' → PolarisedDeformation.kp F' = F →
  ∃ (η : AutomorphicRepresentationsGL.Hecke F) (e' : ℤ), η.cusp.Unitary ∧ (∀ x, η.χ x ^ 2 = 1) ∧ AutomorphyLifting.E.IsAttachedHalfExponent η.cusp ι e' (PolarisedDeformation.c1 (quadSgn p F'))

end DworkFamily.X.T
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.T.PolarisationTwistHypotheses

variable {n p : ℕ} [Fact p.Prime]

theorem chr_mul {F : Fld} {θ : G → (Ol p)ˣ} (h : IsHom (Gal F) (PolarisedDeformation.c1 θ)) {a b : G} (ha : a ∈ Gal F)
    (hb : b ∈ Gal F) : θ (a * b) = θ a * θ b := by
  have := congrArg (fun M : GL (Fin 1) (Ol p) => M.val 0 0) (h a ha b hb)
  simp [PolarisedDeformation.c1, TensorProductLifting.dg] at this
  exact Units.ext this

theorem dg_const_val_eq_smul_one {A : Type} [CommRing A] (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.dg (fun _ : Fin n => θ) g).val = (θ g : A) • (1 : Matrix (Fin n) (Fin n) A) := by
  ext i j
  simp [TensorProductLifting.dg, Matrix.diagonal_apply, Matrix.one_apply]

theorem tw_val {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = (θ g : A) • (r g).val := by
  simp [TensorProductLifting.tw, dg_const_val_eq_smul_one]

theorem tw_hom {F : Fld} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (hr : IsHom (Gal F) r)
    (hθ : IsHom (Gal F) (PolarisedDeformation.c1 θ)) : IsHom (Gal F) (TensorProductLifting.tw r θ) := by
  intro a ha b hb
  apply Units.ext
  rw [Units.val_mul, tw_val, tw_val, tw_val, hr a ha b hb, chr_mul hθ ha hb, Units.val_mul, Units.val_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem tw_unr {F : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (hr : Unram F P r)
    (hθ : Unram F P (PolarisedDeformation.c1 θ)) : Unram F P (TensorProductLifting.tw r θ) := by
  intro g hg
  have h1 := congrArg (fun M : GL (Fin 1) (Ol p) => M.val 0 0) (hθ g hg)
  simp [PolarisedDeformation.c1, TensorProductLifting.dg] at h1
  apply Units.ext
  rw [tw_val, hr g hg, h1]
  simp

theorem tw_cont {F : Fld} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (hr : IsRep (Gal F) r)
    (hθ : IsRep (Gal F) (PolarisedDeformation.c1 θ)) : IsRep (Gal F) (TensorProductLifting.tw r θ) := by
  refine ⟨tw_hom hr.1 hθ.1, ?_⟩
  have h0 : ContinuousOn (fun g => algebraMap (Ol p) (Ql p) (θ g : Ol p)) (Gal F) := by
    have := ((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))).comp_continuousOn hθ.2
    refine this.congr fun g _ => ?_
    simp only [Function.comp_apply, gen, PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map]
    rfl
  refine (h0.smul hr.2).congr fun g _ => ?_
  ext i j
  simp [gen, tw_val]

abbrev rd (θ : G → (Ol p)ˣ) : G → (kl p)ˣ := fun g => Units.map (IsLocalRing.residue (Ol p)).toMonoidHom (θ g)

theorem red_tw (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) : red (TensorProductLifting.tw r θ) = TensorProductLifting.tw (red r) (rd θ) := by
  funext g
  apply Units.ext
  rw [tw_val]
  ext i j
  simp [red, tw_val]

theorem tw_big {F : Fld} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (hr : IsRep (Gal F) r)
    (hθ : IsRep (Gal F) (PolarisedDeformation.c1 θ)) (hs : Sm (Gal F) (rd θ)) (hb : PolarisedDeformation.Big F (red r)) :
    PolarisedDeformation.Big F (red (TensorProductLifting.tw r θ)) := by
  rw [red_tw]
  refine DworkFamily.F.big_image_twist_stable p n F (red r) (rd θ) (fun a ha b hb => ?_) (fun a ha b hb => ?_) hs hb
  · apply Units.ext
    simp [red, hr.1 a ha.1 b hb.1]
  · simp [rd, chr_mul hθ.1 ha hb]

theorem hyp_tw {F : Fld} [NumberField F] {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} {μ μ' : HodgeTateWeightFamily p} (h : FontaineMazurHypotheses p n F r μ)
    (hθ : IsRep (Gal F) (PolarisedDeformation.c1 θ)) (hu : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P (PolarisedDeformation.c1 θ))
    (hs : Sm (Gal F) (rd θ)) (hreg : IsRegularHodgeTate n μ')
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P (TensorProductLifting.tw r θ) ∧ PadicHodge.D.dR n p F P (TensorProductLifting.tw r θ) μ') :
    FontaineMazurHypotheses p n F (TensorProductLifting.tw r θ) μ' := by
  refine ⟨h.deg, tw_cont h.rep hθ, ?_, hreg, hc, tw_big h.rep hθ hs h.big⟩
  obtain ⟨B, hB⟩ := h.unr
  obtain ⟨B', hB'⟩ := hu
  exact ⟨B ∪ B', fun P hP hO => tw_unr (hB P hP fun q hq => hO q (Finset.mem_union_left _ hq))
    (hB' P hP fun q hq => hO q (Finset.mem_union_right _ hq))⟩

end DworkFamily.X.T.PolarisationTwistHypotheses
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X.CMQuadraticExtensionChoice

theorem exists_sqrt_notMem (X : Fld) (hX : FiniteDimensional ℚ X) :
    ∃ (d : ℕ) (δ : Qb), 0 < d ∧ δ ^ 2 = -(d : Qb) ∧ δ ∉ X := by
  by_contra hc
  push Not at hc
  have hs : ∀ q : ℕ, ∃ δ : Qb, δ ^ 2 = -(q : Qb) := fun q => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose δ hδ using hs
  have : Finite (IntermediateField ℚ X) :=
    Field.finite_intermediateField_of_exists_primitive_element (F := ℚ) (E := X) (Field.exists_primitive_element ℚ X)
  have fin : {E : Fld | E ≤ X}.Finite :=
    (Set.finite_range (fun E : IntermediateField ℚ X => IntermediateField.lift E)).subset fun E hE =>
      ⟨IntermediateField.restrict hE, IntermediateField.lift_restrict hE⟩
  have maps : Set.MapsTo (fun q => IntermediateField.adjoin ℚ {δ q}) {q : ℕ | q.Prime} {E : Fld | E ≤ X} :=
    fun q hq => IntermediateField.adjoin_simple_le_iff.2 (hc q (δ q) (Nat.Prime.pos hq) (hδ q))
  obtain ⟨q, hq, q', hq', hne, he⟩ := Nat.infinite_setOfPred_prime.exists_ne_map_eq_of_mapsTo maps fin
  have hq : q.Prime := hq
  have hq' : q'.Prime := hq'
  have he : IntermediateField.adjoin ℚ {δ q} = IntermediateField.adjoin ℚ {δ q'} := he
  have hg : ∀ g : G, g (δ q) = δ q ↔ g (δ q') = δ q' := fun g => by
    rw [← mem_Gal_adjoin, ← mem_Gal_adjoin, he]
  have two : ∀ (m : ℕ) (g : G), g (δ m) = δ m ∨ g (δ m) = -δ m := fun m g =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hδ]; simp)
  have nz : δ q ≠ 0 := fun h => by
    have := hδ q
    rw [h] at this
    have h0 : (q : Qb) = 0 := by simpa using this.symm
    exact hq.pos.ne' (by exact_mod_cast h0)
  have ht : δ q * δ q' ∈ (⊥ : Fld) := mem_of_fixed fun g _ => by
    rw [map_mul]
    rcases two q g with a | a
    · rw [a, (hg g).1 a]
    · have b : g (δ q') = -δ q' := (two q' g).resolve_left fun b => by
        have h1 := (hg g).2 b
        rw [a] at h1
        exact nz (self_eq_neg.1 h1.symm)
      rw [a, b, neg_mul_neg]
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 ht
  have h2 : algebraMap ℚ Qb (a ^ 2) = algebraMap ℚ Qb ((q * q' : ℕ) : ℚ) := by
    rw [map_pow, ha, mul_pow, hδ, hδ]
    simp
  have h3 : a ^ 2 = ((q * q' : ℕ) : ℚ) := (algebraMap ℚ Qb).injective h2
  have h4 : IsSquare ((q * q' : ℕ) : ℚ) := ⟨a, by rw [← h3, sq]⟩
  obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.1 h4
  have h5 : q ∣ m := (hq.dvd_mul.1 (hm ▸ dvd_mul_right q q')).elim id id
  obtain ⟨c, rfl⟩ := h5
  have h6 : q' = q * (c * c) := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [hm]; ring)
  exact hne ((Nat.prime_dvd_prime_iff_eq hq hq').1 (h6 ▸ dvd_mul_right _ _))

theorem maximalReal_sup_imaginaryQuadratic {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) : PolarisedDeformation.kp (F ⊔ E₀) = F := by
  obtain ⟨-, -, -, c1, ⟨c, hc⟩, c3, -, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf F E₀ hF hE
  refine le_antisymm (fun a ha => mem_of_fixed fun g hg => ?_) (le_inf le_sup_left fun a ha => ?_)
  · obtain ⟨h1, h2⟩ := IntermediateField.mem_inf.1 ha
    have hca : c a = a := (IntermediateField.mem_fixedField_iff _ _).1 h2 c (Subgroup.subset_closure hc)
    by_cases gE : g ∈ Gal E₀
    · exact mem_Gal.1 (mem_Gal_sup.2 ⟨hg, gE⟩) a h1
    · have := mem_Gal.1 (mem_Gal_sup.2 ⟨mul_mem hg (c1 c hc).1,
        c3 g hg c (c1 c hc).1 gE (c1 c hc).2.1⟩) a h1
      simpa [hca] using this
  · refine (IntermediateField.mem_fixedField_iff _ _).2 fun s hs => ?_
    have : Subgroup.closure {c | PolarisedDeformation.GreenbergWilesCohomology.Conj c} ≤ Gal F := (Subgroup.closure_le _).2 fun c hc => (c1 c hc).1
    exact mem_Gal.1 (this hs) a ha

theorem disj_quad {F X : Fld} {d : ℕ} {δ : Qb} (hF : TR F) (hFX : F ≤ X) (hd : 0 < d) (hδ : δ ^ 2 = -(d : Qb))
    (hn : δ ∉ X) : LinearlyDisjointFromGalois F (F ⊔ IntermediateField.adjoin ℚ {δ}) X := by
  obtain ⟨-, -, -, -, -, c3, -, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf F _ hF ⟨d, δ, hd, hδ, rfl⟩
  intro g hg
  by_cases gE : g ∈ Gal (IntermediateField.adjoin ℚ {δ})
  · exact ⟨g, mem_Gal_sup.2 ⟨hg, gE⟩, by simp [one_mem]⟩
  · have : ∃ s ∈ Gal X, s δ ≠ δ := by
      by_contra hc
      push Not at hc
      exact hn (mem_of_fixed hc)
    obtain ⟨s, hs, hsδ⟩ := this
    have sF := Gal_anti hFX hs
    refine ⟨g * s, mem_Gal_sup.2 ⟨mul_mem hg sF, c3 g hg s sF gE fun h => hsδ (mem_Gal_adjoin.1 h)⟩, ?_⟩
    have : (g * s)⁻¹ * g = s⁻¹ := by group
    rw [this]
    exact inv_mem hs

theorem rel_index_eq {F F' X : Fld} {p : ℕ} (hle : F ≤ F') (hX : cyc p ≤ X) (hd : LinearlyDisjointFromGalois F F' X) :
    (Gal (cyc p)).relIndex (Gal F') = (Gal (cyc p)).relIndex (Gal F) := by
  have : (Gal (cyc p)).Normal := ⟨fun h hh g => mem_Gal_cyc.2 fun z hz => by
    have e : (g⁻¹ z) ^ p = 1 := by rw [← map_pow, hz, map_one]
    have e2 := mem_Gal_cyc.1 hh _ e
    show g (h (g⁻¹ z)) = z
    rw [e2]
    simp⟩
  have e : Gal F' ⊔ Gal (cyc p) = Gal F ⊔ Gal (cyc p) := by
    refine le_antisymm (sup_le_sup_right (Gal_anti hle) _) (sup_le (fun g hg => ?_) le_sup_right)
    obtain ⟨h, hh, hx⟩ := hd g hg
    have e1 : g = h * (h⁻¹ * g) := by group
    rw [e1]
    exact mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right (Gal_anti hX hx))
  rw [← Subgroup.relIndex_sup_right, e, Subgroup.relIndex_sup_right]

theorem big_up {n p : ℕ} [Fact p.Prime] {F F' X : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal F) r) (hle : F ≤ F')
    (hX : cyc p ≤ X) (sub : ∀ g ∈ Gal X, g ∈ Gal F ∧ red r g = 1) (hd : LinearlyDisjointFromGalois F F' X) (hB : PolarisedDeformation.Big F (red r)) :
    PolarisedDeformation.Big F' (red r) := by
  have e : red r '' (Gal F' ⊓ Gal (cyc p) : Subgroup G) = red r '' (Gal F ⊓ Gal (cyc p) : Subgroup G) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, Subgroup.mem_inf.2 ⟨Gal_anti hle (Subgroup.mem_inf.1 hg).1, (Subgroup.mem_inf.1 hg).2⟩, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨h, hh, hx⟩ := hd g hg1
      have hx' := sub _ hx
      have hc : h⁻¹ * g ∈ Gal (cyc p) := Gal_anti hX hx
      refine ⟨h, Subgroup.mem_inf.2 ⟨hh, ?_⟩, ?_⟩
      · have := mul_mem hg2 (inv_mem hc)
        simpa [mul_assoc] using this
      · have hK' : h ∈ Gal F := Gal_anti hle hh
        rw [← mul_one (red r h), ← hx'.2, ← hr.1.red _ hK' _ hx'.1]
        simp
  obtain ⟨b1, b2, b3⟩ := hB
  exact ⟨PolarisedDeformation.ha.irr_of_sub e.ge b1, e ▸ b2, fun h2 z hz => hle (b3 h2 z hz)⟩

theorem local_up {n p : ℕ} [Fact p.Prime] {F F' : Fld} {r : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (fF : FiniteDimensional ℚ F)
    (fF' : FiniteDimensional ℚ F') (hr : IsRep (Gal F) r) (hle : F ≤ F')
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) :
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F' P r ∧ PadicHodge.D.dR n p F' P r μ := by
  intro P hP hp
  obtain ⟨⟨k, hk, fk, hcr⟩, hdr⟩ := hc P hP hp
  have rep : ∀ k' : Fld, F ≤ k' → IsRep (loc k' P) r := fun k' h =>
    have s : loc k' P ≤ Gal F := loc_le.trans (Gal_anti h)
    ⟨fun a ha b hb => hr.1 a (s ha) b (s hb), hr.2.mono s⟩
  have iso : ∀ H : Subgroup G, Iso H (gen r) (gen r) := fun H => ⟨1, fun h _ => by simp⟩
  have fs : FiniteDimensional ℚ ↥(k ⊔ F') := IntermediateField.finiteDimensional_sup _ _
  exact ⟨⟨k ⊔ F', le_sup_right, fs, (FamilyDeRhamWeights.laws.res n p k (k ⊔ F') P r r ⟨fk, hP, hp⟩ ⟨fs, hP, hp⟩
      (loc_mono le_sup_left) (rep k hk) (rep _ (hk.trans le_sup_left)) (iso _)).1 hcr⟩,
    (FamilyDeRhamWeights.laws.res n p F F' P r r ⟨fF, hP, hp⟩ ⟨fF', hP, hp⟩ (loc_mono hle) (rep F le_rfl) (rep F' hle)
      (iso _)).2 μ hdr⟩

end DworkFamily.X.CMQuadraticExtensionChoice

namespace DworkFamily.X.T

theorem cmQuad : CMQuad := by
  intro n _ _ p _ F _ r μ hF h _
  have fF : FiniteDimensional ℚ F := hF.1
  obtain ⟨N, hN, hNk⟩ := exists_ker' fF h.rep
  have := fd_cyc (n := p) (Fact.out : p.Prime).pos
  have f1 : FiniteDimensional ℚ ↥(N ⊔ cyc p) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨X, fX, le, -, -⟩ := exists_normal' f1
  have sub : ∀ g ∈ Gal X, g ∈ Gal F ∧ red r g = 1 := fun g hg =>
    (hNk g).1 (Gal_anti (le_sup_left.trans le) hg)
  have hFX : F ≤ X := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (sub g hg).1 x hx
  have hcX : cyc p ≤ X := le_sup_right.trans le
  obtain ⟨d, δ, hd, hδ, hn⟩ := CMQuadraticExtensionChoice.exists_sqrt_notMem X fX
  have hE : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨d, δ, hd, hδ, rfl⟩
  obtain ⟨f', nf', cm', -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf F _ hF hE
  have hj := CMQuadraticExtensionChoice.disj_quad hF hFX hd hδ hn
  refine ⟨F ⊔ IntermediateField.adjoin ℚ {δ}, nf', cm', le_sup_left, CMQuadraticExtensionChoice.maximalReal_sup_imaginaryQuadratic hF hE, ?_,
    CMQuadraticExtensionChoice.local_up fF f' h.rep le_sup_left h.cr, CMQuadraticExtensionChoice.big_up h.rep le_sup_left hcX sub hj h.big⟩
  rw [CMQuadraticExtensionChoice.rel_index_eq le_sup_left hcX hj]
  exact h.deg

end DworkFamily.X.T

end
end
