import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.RingRamificationGroups
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open WeilDeligneTheory (Pt LocalInertiaGroup)
open TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup TotallyRealModularity.EllipticConductor.RamificationQuotients.DedekindAdicOrder
noncomputable section
namespace TotallyRealModularity.EllipticConductor.RamificationQuotients.IntegerRingStabilizerOrder

def Stab (F : Fld) (g : G) : Prop := ∀ z : Qb, g z ∈ F ↔ z ∈ F

theorem stab_inv {F : Fld} {g : G} (h : Stab F g) : Stab F g⁻¹ := fun z => by
  have := h (g⁻¹ z)
  have e : g (g⁻¹ z) = z := by
    change (g * g⁻¹) z = z
    simp
  rw [e] at this
  exact this.symm

theorem stab_mul {F : Fld} {g g' : G} (h : Stab F g) (h' : Stab F g') : Stab F (g * g') := fun z =>
  (h (g' z)).trans (h' z)

def resAut (F : Fld) (g : G) (h : Stab F g) : F ≃+* F where
  toFun z := ⟨g z, (h z).2 z.2⟩
  invFun z := ⟨g⁻¹ z, (stab_inv h z).2 z.2⟩
  left_inv z := Subtype.ext (by
    change (g⁻¹ * g) (z : Qb) = z
    simp)
  right_inv z := Subtype.ext (by
    change (g * g⁻¹) (z : Qb) = z
    simp)
  map_mul' a b := Subtype.ext (map_mul g _ _)
  map_add' a b := Subtype.ext (map_add g _ _)

def rhoAut (F : Fld) (g : G) (h : Stab F g) : RingAut (𝓞 F) := RingOfIntegers.mapRingEquiv (resAut F g h)

theorem coeInj {F : Fld} {a b : 𝓞 F} (h : ((a : F) : Qb) = ((b : F) : Qb)) : a = b :=
  RingOfIntegers.ext (Subtype.ext h)

theorem coe_rhoAut_apply (F : Fld) (g : G) (h : Stab F g) (z : 𝓞 F) : ((rhoAut F g h z : F) : Qb) = g ((z : F) : Qb) := rfl

theorem rhoAut_mul {F : Fld} {g g' : G} (h : Stab F g) (h' : Stab F g') :
    rhoAut F (g * g') (stab_mul h h') = rhoAut F g h * rhoAut F g' h' := RingEquiv.ext fun _ => coeInj rfl

theorem rhoAut_apply_of_mem_gal {F : Fld} {g : G} (h : Stab F g) (hg : g ∈ Gal F) (z : 𝓞 F) : rhoAut F g h z = z :=
  coeInj ((IntermediateField.mem_fixingSubgroup_iff F g).1 hg _ (z : F).2)

theorem stab_gal {k F : Fld} (hF : GalOver k F) {g : G} (hg : g ∈ Gal k) : Stab F g := by
  have key : ∀ g ∈ Gal k, ∀ z : Qb, z ∈ F → g z ∈ F := by
    intro g hg z hz
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    rintro ⟨u, hu⟩
    change u (g z) = g z
    have h1 : g⁻¹ * u * g⁻¹⁻¹ ∈ Gal F := hF.2 _ (inv_mem hg) u hu
    have h2 : (g⁻¹ * u * g⁻¹⁻¹) z = z := (IntermediateField.mem_fixingSubgroup_iff F _).1 h1 z hz
    have h3 : g⁻¹ (u (g z)) = z := by simpa [AlgEquiv.mul_apply] using h2
    calc u (g z) = (g * g⁻¹) (u (g z)) := by simp
      _ = g z := by rw [AlgEquiv.mul_apply, h3]
  intro z
  refine ⟨fun a => ?_, key g hg z⟩
  have := key _ (inv_mem hg) _ a
  have e : g⁻¹ (g z) = z := by
    change (g⁻¹ * g) z = z
    simp
  rwa [e] at this

instance integral_over (F : Fld) : Algebra.IsIntegral (𝓞 F) Zb :=
  ⟨fun z => IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral z)⟩

theorem underMax (F : Fld) {P : Ideal Zb} [P.IsMaximal] : (P.under (𝓞 F)).IsMaximal :=
  CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P

theorem underNeBot (F : Fld) [NumberField F] {P : Ideal Zb} [P.IsMaximal] : P.under (𝓞 F) ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField (underMax F) (RingOfIntegers.not_isField F)

theorem finite_quot (F : Fld) [NumberField F] {P : Ideal Zb} [P.IsMaximal] : Finite (𝓞 F ⧸ P.under (𝓞 F)) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (underNeBot F)

theorem finite_aut (F : Fld) [NumberField F] : Finite (RingAut (𝓞 F)) := by
  let f : RingAut (𝓞 F) → (F →+* Qb) := fun φ =>
    (algebraMap F Qb).comp (IsFractionRing.ringEquivOfRingEquiv (K := F) (L := F) φ : F →+* F)
  refine Finite.of_injective f fun φ ψ h => RingEquiv.ext fun z => coeInj ?_
  have := congrArg (fun e : F →+* Qb => e (algebraMap (𝓞 F) F z)) h
  simpa [f, IsFractionRing.ringEquivOfRingEquiv_algebraMap] using this

theorem exists_unif (F : Fld) [NumberField F] (P : Ideal Zb) [P.IsMaximal] :
    ∃ π : 𝓞 F, π ∈ P.under (𝓞 F) ∧ π ∉ (P.under (𝓞 F)) ^ 2 := by
  obtain ⟨π, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ (underNeBot F (P := P)) (underMax F).ne_top 1
  exact ⟨π, by simpa using h1, h2⟩

theorem inRamificationGroup_zero_rhoAut {F : Fld} {P : Ideal Zb} {g : G} (h : Stab F g) (hg : g ∈ Ine P) : InRamificationGroup (P.under (𝓞 F)) 0 (rhoAut F g h) := by
  intro z
  rw [zero_add, pow_one]
  change algebraMap (𝓞 F) Zb _ ∈ P
  rw [map_sub]
  have e : algebraMap (𝓞 F) Zb (rhoAut F g h z) = g • algebraMap (𝓞 F) Zb z := RingOfIntegers.ext rfl
  rw [e]
  exact hg _

abbrev inclAlg {F F' : Fld} (h : F ≤ F') : Algebra F F' := (IntermediateField.inclusion h).toRingHom.toAlgebra

theorem alg_coe {F F' : Fld} (h : F ≤ F') (m : 𝓞 F) :
    letI := inclAlg h; (((algebraMap (𝓞 F) (𝓞 F') m : F') : Qb)) = ((m : F) : Qb) := rfl

theorem qOrd_zero {B : Type*} [CommRing B] (q : Ideal B) : qOrd q 0 = ⊤ := by
  rw [qOrd, Ideal.span_singleton_eq_bot.2 rfl, ← Ideal.zero_eq_bot, emultiplicity_zero]

theorem qOrd_algebraMap_eq_mul (P : Ideal Zb) [P.IsMaximal] {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') (m : 𝓞 F) :
    letI := inclAlg h
    qOrd (P.under (𝓞 F')) (algebraMap (𝓞 F) (𝓞 F') m) =
      ((Gal F').relIndex (Ine P ⊓ Gal F) : ℕ∞) * qOrd (P.under (𝓞 F)) m := by
  letI := inclAlg h
  haveI : IsScalarTower F F' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm := underMax F (P := P)
  have hm' := underMax F' (P := P)
  have h0 := underNeBot F (P := P)
  have h0' := underNeBot F' (P := P)
  haveI : (P.under (𝓞 F')).LiesOver (P.under (𝓞 F)) := ⟨by rw [Ideal.under_under]⟩
  have he := WeilDeligneTheory.ram_eq F F' P
  rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal] at he
  rw [← he, ← Ideal.ramificationIdx'_eq_ramificationIdx (P.under (𝓞 F)) (P.under (𝓞 F')) h0]
  by_cases hz : m = 0
  · subst hz
    rw [map_zero, qOrd_zero, qOrd_zero, ENat.mul_top]
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver (P.under (𝓞 F')) h0
  · unfold qOrd
    rw [← Set.image_singleton, ← Ideal.map_span]
    exact Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul (by simpa using hz)
      (Ideal.prime_of_isPrime h0 hm.isPrime).irreducible (Ideal.prime_of_isPrime h0' hm'.isPrime).irreducible h0'

theorem exists_of_mem {F F' : Fld} (h : F ≤ F') (z : 𝓞 F') (hz : ((z : F') : Qb) ∈ F) :
    letI := inclAlg h; ∃ m : 𝓞 F, algebraMap (𝓞 F) (𝓞 F') m = z := by
  letI := inclAlg h
  let f : F →ₐ[ℤ] F' := (IntermediateField.inclusion h).restrictScalars ℤ
  have hi : IsIntegral ℤ (⟨_, hz⟩ : F) := by
    rw [← isIntegral_algHom_iff f (IntermediateField.inclusion h).injective]
    exact RingOfIntegers.isIntegral_coe z
  exact ⟨⟨⟨_, hz⟩, hi⟩, coeInj rfl⟩

def inertiaJoinFixedField (x : Pt) (N N' : Fld) : Fld := IntermediateField.fixedField (LocalInertiaGroup x.k x.P ⊓ Gal N ⊔ Gal N')

theorem mem_inertiaFixedField_of_fixed {x : Pt} {N N' : Fld} {z : Qb} (h1 : ∀ g ∈ LocalInertiaGroup x.k x.P ⊓ Gal N, g z = z) (h2 : ∀ g ∈ Gal N', g z = z) :
    z ∈ inertiaJoinFixedField x N N' := by
  rw [inertiaJoinFixedField, IntermediateField.mem_fixedField_iff]
  intro g hg
  have : LocalInertiaGroup x.k x.P ⊓ Gal N ⊔ Gal N' ≤ MulAction.stabilizer G z :=
    sup_le (fun g hg => MulAction.mem_stabilizer_iff.2 (h1 g hg)) (fun g hg => MulAction.mem_stabilizer_iff.2 (h2 g hg))
  exact MulAction.mem_stabilizer_iff.1 (this hg)

theorem apply_eq_of_mem_inertiaFixedField {x : Pt} {N N' : Fld} {z : Qb} (hz : z ∈ inertiaJoinFixedField x N N') {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P ⊓ Gal N ⊔ Gal N') :
    g z = z := by
  rw [inertiaJoinFixedField, IntermediateField.mem_fixedField_iff] at hz
  exact hz g hg

theorem inertiaFixedField_le {x : Pt} {N N' : Fld} : inertiaJoinFixedField x N N' ≤ N' := by
  intro z hz
  rw [← InfiniteGalois.fixedField_fixingSubgroup N']
  rintro ⟨u, hu⟩
  exact apply_eq_of_mem_inertiaFixedField hz (le_sup_right (a := LocalInertiaGroup x.k x.P ⊓ Gal N) hu)

theorem galAnti {a b : Fld} (h : a ≤ b) : Gal b ≤ Gal a := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff a g).2 fun z hz => (IntermediateField.mem_fixingSubgroup_iff b g).1 hg z (h hz)

theorem le_inertiaFixedField {x : Pt} {N N' : Fld} (hle : N ≤ N') : N ≤ inertiaJoinFixedField x N N' := fun z hz =>
  mem_inertiaFixedField_of_fixed (fun g hg => (IntermediateField.mem_fixingSubgroup_iff N g).1 hg.2 z hz)
    (fun g hg => (IntermediateField.mem_fixingSubgroup_iff N g).1 (galAnti hle hg) z hz)

theorem J_eq {x : Pt} {N : Fld} (hN : TotallyRealModularity.EllipticConductor.Lev x N) : LocalInertiaGroup x.k x.P ⊓ Gal N = Ine x.P ⊓ Gal N := by
  ext g
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, galAnti hN.2.1 h.2⟩, h.2⟩⟩

theorem inertia_inf_gal_inertiaFixedField {x : Pt} {N N' : Fld} (hN : TotallyRealModularity.EllipticConductor.Lev x N) (hle : N ≤ N') :
    Ine x.P ⊓ Gal (inertiaJoinFixedField x N N') = Ine x.P ⊓ Gal N := by
  refine le_antisymm (inf_le_inf_left _ (galAnti (le_inertiaFixedField hle))) fun g hg => ⟨hg.1, ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ g).2 fun z hz => apply_eq_of_mem_inertiaFixedField hz ?_
  exact le_sup_left (b := Gal N') (by rw [J_eq hN]; exact hg)

theorem stab_inertiaFixedField_of_mem_inertia {x : Pt} {N N' : Fld} (hN : TotallyRealModularity.EllipticConductor.Lev x N) (hN' : TotallyRealModularity.EllipticConductor.Lev x N') {c : G} (hc : c ∈ LocalInertiaGroup x.k x.P) :
    Stab (inertiaJoinFixedField x N N') c := by
  have key : ∀ c ∈ LocalInertiaGroup x.k x.P, ∀ z ∈ inertiaJoinFixedField x N N', c z ∈ inertiaJoinFixedField x N N' := by
    intro c hc z hz
    rw [inertiaJoinFixedField, IntermediateField.mem_fixedField_iff]
    intro h hh
    have hk : c ∈ Gal x.k := hc.2
    have hsub : LocalInertiaGroup x.k x.P ⊓ Gal N ⊔ Gal N' ≤ (LocalInertiaGroup x.k x.P ⊓ Gal N ⊔ Gal N').comap (MulAut.conj c⁻¹).toMonoidHom := by
      refine sup_le (fun g hg => ?_) (fun g hg => ?_)
      · refine le_sup_left (b := Gal N') ⟨?_, ?_⟩
        · change c⁻¹ * g * c⁻¹⁻¹ ∈ LocalInertiaGroup x.k x.P
          exact mul_mem (mul_mem (inv_mem hc) hg.1) (inv_mem (inv_mem hc))
        · exact hN.2.2 _ (inv_mem hk) g hg.2
      · exact le_sup_right (a := LocalInertiaGroup x.k x.P ⊓ Gal N) (hN'.2.2 _ (inv_mem hk) g hg)
    have h1 := apply_eq_of_mem_inertiaFixedField hz (hsub hh)
    change (c⁻¹ * h * c⁻¹⁻¹) z = z at h1
    have h3 : c⁻¹ (h (c z)) = z := by simpa [AlgEquiv.mul_apply] using h1
    calc h (c z) = (c * c⁻¹) (h (c z)) := by simp
      _ = c z := by rw [AlgEquiv.mul_apply, h3]
  intro z
  refine ⟨fun a => ?_, key c hc z⟩
  have := key _ (inv_mem hc) _ a
  have e : c⁻¹ (c z) = z := by
    change (c⁻¹ * c) z = z
    simp
  rwa [e] at this

theorem iOf_eq (R : TotallyRealModularity.EllipticConductor.RamificationGroupProperties) {x : Pt} {F : Fld} [NumberField F] (hF : TotallyRealModularity.EllipticConductor.Lev x F) {π : 𝓞 F}
    (h1 : π ∈ x.P.under (𝓞 F)) (h2 : π ∉ (x.P.under (𝓞 F)) ^ 2) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) (hs : Stab F g) :
    TotallyRealModularity.EllipticConductor.iOf F x.P g = (qOrd (x.P.under (𝓞 F)) (rhoAut F g hs π - π)).toNat := by
  have e : {i : ℕ | TotallyRealModularity.EllipticConductor.InRam F x.P i g} = {i : ℕ | ((i + 1 : ℕ) : ℕ∞) ≤ qOrd (x.P.under (𝓞 F)) (rhoAut F g hs π - π)} := by
    ext i
    rw [Set.mem_ofPred_eq, R.unif x F i π hF h1 h2 g hg, Set.mem_ofPred_eq, ← mem_pow_iff_le_qOrd]
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
    have : rhoAut F g hs π - π = y := coeInj e.symm
    rwa [this]
  rw [TotallyRealModularity.EllipticConductor.iOf, e, card_succ_le_eq_toNat]

end TotallyRealModularity.EllipticConductor.RamificationQuotients.IntegerRingStabilizerOrder
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open WeilDeligneTheory (Pt LocalInertiaGroup)
open TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup TotallyRealModularity.EllipticConductor.RamificationQuotients.DedekindAdicOrder TotallyRealModularity.EllipticConductor.RamificationQuotients.IntegerRingStabilizerOrder
noncomputable section
namespace TotallyRealModularity.EllipticConductor.RamificationQuotients.RamificationQuotientIndex

abbrev InertiaGalQuotient (x : Pt) (N N' : Fld) : Type := (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G) ⧸ (Gal N').subgroupOf (LocalInertiaGroup x.k x.P ⊓ Gal N)

theorem out_smul {x : Pt} {N N' : Fld} (h : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G)) (d : InertiaGalQuotient x N N') :
    ∃ j ∈ Gal N', (((h • d).out : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G)) : G) = (h : G) * (d.out : G) * j := by
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul ((Gal N').subgroupOf (LocalInertiaGroup x.k x.P ⊓ Gal N)) (h * d.out)
  refine ⟨((j : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G)) : G), Subgroup.mem_subgroupOf.1 j.2, ?_⟩
  have e : h • d = (QuotientGroup.mk (h * d.out) : InertiaGalQuotient x N N') := by
    conv_lhs => rw [← QuotientGroup.out_eq' d]
    rfl
  rw [e, hj]
  rfl

theorem enat_cancel {e : ℕ} (he : e ≠ 0) {o : ℕ∞} (h : (e : ℕ∞) * o = e) : o = 1 := by
  induction o using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by exact_mod_cast he)] at h
    exact absurd h (by simp)
  | coe n =>
    norm_cast at h ⊢
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he) (h.trans (mul_one e).symm)

theorem core (R : TotallyRealModularity.EllipticConductor.RamificationGroupProperties) {x : Pt} {N N' : Fld} (hN : TotallyRealModularity.EllipticConductor.Lev x N) (hN' : TotallyRealModularity.EllipticConductor.Lev x N') (hle : N ≤ N') {c : G}
    (hc : c ∈ LocalInertiaGroup x.k x.P) (hcN : c ∉ Gal N) [Fintype (InertiaGalQuotient x N N')] :
    ∑ d : InertiaGalQuotient x N N', TotallyRealModularity.EllipticConductor.iOf N' x.P (c * (d.out : G)) =
      (Gal N').relIndex (LocalInertiaGroup x.k x.P ⊓ Gal N) * TotallyRealModularity.EllipticConductor.iOf N x.P c := by
  haveI : NumberField N := { to_finiteDimensional := hN.1 }
  haveI : NumberField N' := { to_finiteDimensional := hN'.1 }
  haveI := x.max
  have hMN' : inertiaJoinFixedField x N N' ≤ N' := inertiaFixedField_le
  have hNM : N ≤ inertiaJoinFixedField x N N' := le_inertiaFixedField hle
  haveI : FiniteDimensional ℚ (inertiaJoinFixedField x N N') :=
    Module.Finite.of_injective (IntermediateField.inclusion hMN').toLinearMap (IntermediateField.inclusion hMN').injective
  haveI : NumberField (inertiaJoinFixedField x N N') := { to_finiteDimensional := this }
  haveI := IntegerRingStabilizerOrder.finite_aut (inertiaJoinFixedField x N N')
  haveI := IntegerRingStabilizerOrder.finite_quot (inertiaJoinFixedField x N N') (P := x.P)
  haveI := IntegerRingStabilizerOrder.underMax (inertiaJoinFixedField x N N') (P := x.P)
  letI := inclAlg hMN'
  letI := inclAlg hNM
  set e := (Gal N').relIndex (LocalInertiaGroup x.k x.P ⊓ Gal N) with he
  have he1 : (Gal N').relIndex (Ine x.P ⊓ Gal (inertiaJoinFixedField x N N')) = e := by rw [inertia_inf_gal_inertiaFixedField hN hle, ← J_eq hN]
  have he2 : (Gal (inertiaJoinFixedField x N N')).relIndex (Ine x.P ⊓ Gal N) = 1 :=
    Subgroup.relIndex_eq_one.2 (by rw [← inertia_inf_gal_inertiaFixedField hN hle]; exact inf_le_right)
  have hcard : Fintype.card (InertiaGalQuotient x N N') = e := by rw [← Nat.card_eq_fintype_card]; rfl
  have he0 : e ≠ 0 := by
    rw [← hcard]
    exact Fintype.card_ne_zero
  obtain ⟨π, hπ1, hπ2⟩ := IntegerRingStabilizerOrder.exists_unif N x.P
  obtain ⟨π', hπ1', hπ2'⟩ := IntegerRingStabilizerOrder.exists_unif N' x.P
  have stN' : ∀ g ∈ LocalInertiaGroup x.k x.P, Stab N' g := fun g hg => stab_gal hN'.2 hg.2
  have hJI : ∀ d : InertiaGalQuotient x N N', ((d.out : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G)) : G) ∈ LocalInertiaGroup x.k x.P := fun d => d.out.2.1
  let σ : InertiaGalQuotient x N N' → RingAut (𝓞 N') := fun d => rhoAut N' _ (stN' _ (hJI d))
  let y : InertiaGalQuotient x N N' → 𝓞 N' := fun d => σ d π'
  let σc := rhoAut N' c (stN' c hc)
  let σM := rhoAut (inertiaJoinFixedField x N N') c (stab_inertiaFixedField_of_mem_inertia hN hN' hc)
  let σN := rhoAut N c (stab_gal hN.2 hc.2)
  have F1 : ∀ d : InertiaGalQuotient x N N', TotallyRealModularity.EllipticConductor.iOf N' x.P (c * (d.out : G)) = (qOrd (x.P.under (𝓞 N')) (σc (y d) - π')).toNat :=
    fun d => by
      rw [iOf_eq R hN' hπ1' hπ2' (mul_mem hc (hJI d)) (stab_mul (stN' c hc) (stN' _ (hJI d))), rhoAut_mul]
      rfl
  have Fperm : ∀ h (hh : h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N) (d : InertiaGalQuotient x N N'),
      rhoAut N' h (stN' h hh.1) (y d) = y ((⟨h, hh⟩ : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G)) • d) := by
    intro h hh d
    obtain ⟨j, hj, ej⟩ := out_smul ⟨h, hh⟩ d
    apply IntegerRingStabilizerOrder.coeInj
    change h ((d.out : G) ((π' : N') : Qb)) = (((⟨h, hh⟩ : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G)) • d).out : G) ((π' : N') : Qb)
    rw [ej, AlgEquiv.mul_apply, AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff N' j).1 hj _ (π' : N').2]
  have inM : ∀ z : 𝓞 N', (∀ h (hh : h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N), rhoAut N' h (stN' h hh.1) z = z) →
      ((z : N') : Qb) ∈ inertiaJoinFixedField x N N' := by
    intro z hz
    refine mem_inertiaFixedField_of_fixed (fun h hh => ?_) (fun h hh => (IntermediateField.mem_fixingSubgroup_iff N' h).1 hh _ (z : N').2)
    exact congrArg (fun w : 𝓞 N' => ((w : N') : Qb)) (hz h hh)
  have fix_prod : ∀ h (hh : h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N), rhoAut N' h (stN' h hh.1) (∏ d, y d) = ∏ d, y d := by
    intro h hh
    rw [map_prod]
    simp_rw [Fperm h hh]
    exact Equiv.prod_comp (MulAction.toPerm (⟨h, hh⟩ : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G))) y
  have fix_coef : ∀ (j : ℕ) h (hh : h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N),
      rhoAut N' h (stN' h hh.1) ((∏ d, (X - C (y d))).coeff j) = (∏ d, (X - C (y d))).coeff j := by
    intro j h hh
    have hmap : (∏ d, (X - C (y d))).map (rhoAut N' h (stN' h hh.1) : 𝓞 N' →+* 𝓞 N') = ∏ d, (X - C (y d)) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.coe_toRingHom]
      simp_rw [Fperm h hh]
      exact Equiv.prod_comp (MulAction.toPerm (⟨h, hh⟩ : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G))) (fun d => X - C (y d))
    have := congrArg (fun g => Polynomial.coeff g j) hmap
    simpa [coeff_map] using this
  obtain ⟨w0, hw0⟩ := exists_of_mem hMN' (∏ d, y d) (inM _ fix_prod)
  have coefM : ∀ j : ℕ, ∃ m : 𝓞 (inertiaJoinFixedField x N N'), algebraMap _ (𝓞 N') m = (∏ d, (X - C (y d))).coeff j :=
    fun j => exists_of_mem hMN' _ (inM _ (fix_coef j))
  have compM : ∀ m : 𝓞 (inertiaJoinFixedField x N N'), σc (algebraMap _ (𝓞 N') m) = algebraMap _ (𝓞 N') (σM m) := fun m => IntegerRingStabilizerOrder.coeInj rfl
  have compN : ∀ m : 𝓞 N, σM (algebraMap _ (𝓞 (inertiaJoinFixedField x N N')) m) = algebraMap _ (𝓞 (inertiaJoinFixedField x N N')) (σN m) :=
    fun m => IntegerRingStabilizerOrder.coeInj rfl
  have vqM : ∀ m : 𝓞 (inertiaJoinFixedField x N N'), qOrd (x.P.under (𝓞 N')) (algebraMap _ (𝓞 N') m) = e * qOrd (x.P.under (𝓞 (inertiaJoinFixedField x N N'))) m :=
    fun m => by rw [qOrd_algebraMap_eq_mul x.P hMN', he1]
  have vqN : ∀ m : 𝓞 N, qOrd (x.P.under (𝓞 (inertiaJoinFixedField x N N'))) (algebraMap _ (𝓞 (inertiaJoinFixedField x N N')) m) = qOrd (x.P.under (𝓞 N)) m :=
    fun m => by rw [qOrd_algebraMap_eq_mul x.P hNM, he2, Nat.cast_one, one_mul]
  have hy1 : ∀ d, qOrd (x.P.under (𝓞 N')) (y d) = 1 := fun d => by
    rw [qOrd_ringAut_apply (inRamificationGroup_zero_rhoAut _ (hJI d).1), qOrd_eq_one_of_uniformizer hπ1' hπ2']
  have hw1 : qOrd (x.P.under (𝓞 (inertiaJoinFixedField x N N'))) w0 = 1 := by
    refine enat_cancel he0 ?_
    rw [← vqM, hw0, qOrd_prod (IntegerRingStabilizerOrder.underNeBot N'), Finset.sum_congr rfl fun d _ => hy1 d]
    simp [hcard]
  have hπM : qOrd (x.P.under (𝓞 (inertiaJoinFixedField x N N'))) (algebraMap _ (𝓞 (inertiaJoinFixedField x N N')) π) = 1 := by
    rw [vqN, qOrd_eq_one_of_uniformizer hπ1 hπ2]
  obtain ⟨hw1a, hw1b⟩ := uniformizer_of_qOrd_eq_one hw1
  obtain ⟨hπa, hπb⟩ := uniformizer_of_qOrd_eq_one hπM
  have hsM := inRamificationGroup_zero_rhoAut (stab_inertiaFixedField_of_mem_inertia hN hN' hc) hc.1
  have KL1 : qOrd (x.P.under (𝓞 (inertiaJoinFixedField x N N'))) (σM w0 - w0) =
      qOrd (x.P.under (𝓞 (inertiaJoinFixedField x N N'))) (σN π - π |> algebraMap _ (𝓞 (inertiaJoinFixedField x N N'))) := by
    rw [map_sub, ← compN]
    exact le_antisymm (qOrd_sub_uniformizer_le hsM hw1a hw1b _) (qOrd_sub_uniformizer_le hsM hπa hπb _)
  have hcoef : ∀ (j n : ℕ), σc (∏ d, y d) - ∏ d, y d ∈ (x.P.under (𝓞 N')) ^ n →
      σc ((∏ d, (X - C (y d))).coeff j) - (∏ d, (X - C (y d))).coeff j ∈ (x.P.under (𝓞 N')) ^ n := by
    intro j n hn
    obtain ⟨m, hm⟩ := coefM j
    rw [← hw0, compM, ← map_sub, mem_pow_iff_le_qOrd, vqM] at hn
    rw [← hm, compM, ← map_sub, mem_pow_iff_le_qOrd, vqM]
    exact hn.trans (by gcongr; exact qOrd_sub_uniformizer_le hsM hw1a hw1b m)
  obtain ⟨j1, hj1⟩ := QuotientGroup.mk_out_eq_mul ((Gal N').subgroupOf (LocalInertiaGroup x.k x.P ⊓ Gal N)) 1
  have hyi : y (QuotientGroup.mk 1) = π' := by
    apply IntegerRingStabilizerOrder.coeInj
    change (((QuotientGroup.mk 1 : InertiaGalQuotient x N N').out : (LocalInertiaGroup x.k x.P ⊓ Gal N : Subgroup G)) : G) ((π' : N') : Qb) = _
    rw [hj1, one_mul]
    exact (IntermediateField.mem_fixingSubgroup_iff N' _).1 (Subgroup.mem_subgroupOf.1 j1.2) _ (π' : N').2
  have F3 := fun n => prod_conj_iff (x.P.under (𝓞 N')) σc y π' (QuotientGroup.mk 1) hyi hπ1' hcoef n
  have hfin : qOrd (x.P.under (𝓞 N)) (σN π - π) ≠ ⊤ := by
    intro htop
    obtain ⟨b, hb⟩ := R.fin x N hN
    refine hcN (hb c hc ((R.unif x N b π hN hπ1 hπ2 c hc).2 ⟨σN π - π, ?_, rfl⟩))
    rw [mem_pow_iff_le_qOrd, htop]
    exact le_top
  have key : qOrd (x.P.under (𝓞 N')) (∏ d, (σc (y d) - π')) = e * qOrd (x.P.under (𝓞 N)) (σN π - π) := by
    rw [qOrd_eq_of_mem_pow_iff F3, ← hw0, compM, ← map_sub, vqM, KL1, vqN]
  rw [qOrd_prod (IntegerRingStabilizerOrder.underNeBot N')] at key
  have hne : ∀ d ∈ Finset.univ, qOrd (x.P.under (𝓞 N')) (σc (y d) - π') ≠ ⊤ := fun d _ => by
    refine ne_top_of_le_ne_top ?_ (Finset.single_le_sum (f := fun d => qOrd (x.P.under (𝓞 N')) (σc (y d) - π')) (fun _ _ => zero_le)
      (Finset.mem_univ d))
    rw [key]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin
    rw [← hn, ← Nat.cast_mul]
    exact ENat.coe_ne_top _
  rw [Finset.sum_congr rfl fun d _ => F1 d, ← ENat.toNat_sum hne, key, ENat.toNat_mul, ENat.toNat_natCast,
    iOf_eq R hN hπ1 hπ2 hc (stab_gal hN.2 hc.2)]

end TotallyRealModularity.EllipticConductor.RamificationQuotients.RamificationQuotientIndex
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open WeilDeligneTheory (Pt LocalInertiaGroup)
open TotallyRealModularity.EllipticConductor.RamificationQuotients.IntegerRingStabilizerOrder TotallyRealModularity.EllipticConductor.RamificationQuotients.RamificationQuotientIndex
noncomputable section
namespace TotallyRealModularity.EllipticConductor

namespace RamificationQuotients.RamificationQuotientFormula

def phiMul (I A A' : Subgroup G) (p : (I ⧸ A.subgroupOf I) × ((I ⊓ A : Subgroup G) ⧸ A'.subgroupOf (I ⊓ A))) :
    I ⧸ A'.subgroupOf I :=
  QuotientGroup.mk (⟨(p.1.out : G) * (p.2.out : G), I.mul_mem p.1.out.2 p.2.out.2.1⟩ : I)

theorem phi_bij {I A A' : Subgroup G} (hA : A' ≤ A) : Function.Bijective (phiMul I A A') := by
  refine ⟨fun ⟨a, d⟩ ⟨a', d'⟩ h => ?_, fun q => ?_⟩
  · have h1 := QuotientGroup.eq.1 h
    rw [Subgroup.mem_subgroupOf] at h1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h1
    have haa : a = a' := by
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' a']
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
      have := A.mul_mem (A.mul_mem d.out.2.2 (hA h1)) (A.inv_mem d'.out.2.2)
      convert this using 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    subst haa
    have hdd : d = d' := by
      rw [← QuotientGroup.out_eq' d, ← QuotientGroup.out_eq' d']
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
      convert h1 using 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [hdd]
  · obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) q.out
    have htJ : ((t : I) : G) ∈ I ⊓ A := ⟨(t : I).2, Subgroup.mem_subgroupOf.1 t.2⟩
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (A'.subgroupOf (I ⊓ A)) (⟨_, htJ⟩ : (I ⊓ A : Subgroup G))⁻¹
    have hs' : (((s : (I ⊓ A : Subgroup G)) : G)) ∈ A' := Subgroup.mem_subgroupOf.1 s.2
    refine ⟨(QuotientGroup.mk q.out, QuotientGroup.mk (⟨_, htJ⟩ : (I ⊓ A : Subgroup G))⁻¹), ?_⟩
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    have e1 : ((((QuotientGroup.mk q.out : I ⧸ A.subgroupOf I).out : I) : G)) = (q.out : G) * ((t : I) : G) := by
      rw [ht]
      rfl
    have e2 : (((QuotientGroup.mk (⟨_, htJ⟩ : (I ⊓ A : Subgroup G))⁻¹ :
        (I ⊓ A : Subgroup G) ⧸ A'.subgroupOf (I ⊓ A)).out : (I ⊓ A : Subgroup G)) : G) =
          ((t : I) : G)⁻¹ * ((s : (I ⊓ A : Subgroup G)) : G) := by
      rw [hs]
      rfl
    have e3 : (((phiMul I A A' (QuotientGroup.mk q.out, QuotientGroup.mk (⟨_, htJ⟩ : (I ⊓ A : Subgroup G))⁻¹)).out : I) : G) =
        _ := rfl
    simp only [phiMul, Subgroup.coe_mul, Subgroup.coe_inv, e1, e2]
    convert A'.inv_mem hs' using 1
    group

theorem card_fib {I A A' : Subgroup G} (hA : A' ≤ A) :
    Nat.card (I ⧸ A'.subgroupOf I) = Nat.card (I ⧸ A.subgroupOf I) * Nat.card ((I ⊓ A : Subgroup G) ⧸ A'.subgroupOf (I ⊓ A)) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ (phi_bij hA))).symm

theorem sum_fib {I A A' : Subgroup G} (hA : A' ≤ A) [Fintype (I ⧸ A.subgroupOf I)]
    [Fintype ((I ⊓ A : Subgroup G) ⧸ A'.subgroupOf (I ⊓ A))] [Fintype (I ⧸ A'.subgroupOf I)] (F : G → ℂ)
    (hF : ∀ g ∈ I, ∀ s ∈ I ⊓ A', F (g * s) = F g) :
    ∑ q : I ⧸ A'.subgroupOf I, F (q.out : G) =
      ∑ a : I ⧸ A.subgroupOf I, ∑ d : (I ⊓ A : Subgroup G) ⧸ A'.subgroupOf (I ⊓ A), F ((a.out : G) * (d.out : G)) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective _ (phi_bij hA) _ _ fun p => ?_).symm
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (A'.subgroupOf I)
    (⟨(p.1.out : G) * (p.2.out : G), I.mul_mem p.1.out.2 p.2.out.2.1⟩ : I)
  change F _ = F ((((QuotientGroup.mk _ : I ⧸ A'.subgroupOf I).out : I) : G))
  rw [hs, Subgroup.coe_mul]
  exact (hF _ (I.mul_mem p.1.out.2 p.2.out.2.1) _ ⟨(s : I).2, Subgroup.mem_subgroupOf.1 s.2⟩).symm

theorem iOf_mul {N : Fld} {P : Ideal Zb} {g h : G} (hh : h ∈ Gal N) : iOf N P (g * h) = iOf N P g := by
  have e : ∀ z : 𝓞 N, (g * h) ((z : N) : Qb) = g ((z : N) : Qb) := fun z => by
    rw [AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (z : N).2]
  simp only [iOf, InRam, e]

end RamificationQuotients.RamificationQuotientFormula

open RamificationQuotients.RamificationQuotientFormula in
theorem quotOf : QuotOf := by
  intro R x N N' θ hN hN' hle hθ
  haveI := WeilDeligneTheory.gal_fi hN.1
  haveI := WeilDeligneTheory.gal_fi hN'.1
  haveI : Finite (InertiaQuotientGroup x N) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (InertiaQuotientGroup x N') := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (InertiaGalQuotient x N N') := Subgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite (InertiaQuotientGroup x N)
  letI := Fintype.ofFinite (InertiaQuotientGroup x N')
  letI := Fintype.ofFinite (InertiaGalQuotient x N N')
  have hA : Gal N' ≤ Gal N := galAnti hle
  have hF : ∀ g ∈ LocalInertiaGroup x.k x.P, ∀ s ∈ LocalInertiaGroup x.k x.P ⊓ Gal N',
      (iOf N' x.P (g * s) : ℂ) * (θ 1 - θ (g * s)) = (iOf N' x.P g : ℂ) * (θ 1 - θ g) :=
    fun g hg s hs => by rw [iOf_mul hs.2, hθ g hg s ⟨hs.1, hA hs.2⟩]
  have inner : ∀ a : InertiaQuotientGroup x N, ∑ d : InertiaGalQuotient x N N', (iOf N' x.P ((a.out : G) * (d.out : G)) : ℂ) *
      (θ 1 - θ ((a.out : G) * (d.out : G))) =
        ((Gal N').relIndex (LocalInertiaGroup x.k x.P ⊓ Gal N) : ℂ) * ((iOf N x.P a.out : ℂ) * (θ 1 - θ a.out)) := by
    intro a
    have hd : ∀ d : InertiaGalQuotient x N N', θ ((a.out : G) * (d.out : G)) = θ a.out := fun d => hθ _ a.out.2 _ d.out.2
    simp_rw [hd]
    by_cases ha : (a.out : G) ∈ Gal N
    · have h0 : θ 1 - θ a.out = 0 := by
        rw [← hθ 1 (one_mem _) _ ⟨a.out.2, ha⟩, one_mul, sub_self]
      simp [h0]
    · rw [← Finset.sum_mul, ← Nat.cast_sum, core R hN hN' hle a.out.2 ha]
      push_cast
      ring
  have hcard := card_fib (I := LocalInertiaGroup x.k x.P) hA
  have he0 : (Nat.card (InertiaGalQuotient x N N') : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hN0 : (Nat.card (InertiaQuotientGroup x N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  unfold artin
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_fib hA (fun g => (iOf N' x.P g : ℂ) * (θ 1 - θ g)) hF, Finset.sum_congr rfl fun a _ => inner a,
    ← Finset.mul_sum, hcard, Nat.cast_mul]
  change ((Nat.card (InertiaGalQuotient x N N') : ℕ) : ℂ) * _ / _ = _
  field_simp

end TotallyRealModularity.EllipticConductor

end
end
