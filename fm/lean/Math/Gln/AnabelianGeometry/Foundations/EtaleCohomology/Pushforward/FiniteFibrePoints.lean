import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.Denominators
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.Main
noncomputable section
open Classical Matrix Topology
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.Push0B
open GenericPurity FibrationGenerators InducedMatrices SpecializationOpenStabilizer RigD PtsA Push0A
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
def dn (a : A) (g : FractionFieldGaloisGroup A) : IntegralAwayFromElement A a →+* IntegralAwayFromElement A a := ((g : FractionFieldClosure A →+* FractionFieldClosure A).comp (IntegralAwayFromElement A a).val.toRingHom).codRestrict _ fun c => c.2.imp fun m h => by
  simpa [galois_apply_algebraMap] using h.map (g.restrictScalars A).toAlgHom
def inc (a : A) : Ab A →+* IntegralAwayFromElement A a := (Ab A).val.toRingHom.codRestrict _ fun c => ⟨0, by rw [pow_zero, one_mul]; exact c.2⟩
theorem nz {a : A} (Ψ : IntegralAwayFromElement A a →+* kb) (c : IntegralAwayFromElement A a) (h0 : c.1 ≠ 0) (h : c.1⁻¹ ∈ IntegralAwayFromElement A a) : Ψ c ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := Ψ ⟨_, h⟩) (by rw [← map_mul, ← Ψ.map_one]; exact congrArg Ψ (Subtype.ext (mul_inv_cancel₀ h0)))
variable [Algebra A B] [IsScalarTower ka A B]
theorem core (hb : Base ka kb l) [Algebra.FiniteType ka A] [hB : Algebra.FiniteType ka B] {b : B} (b0 : b ≠ 0) (hi : Function.Injective (algebraMap A B)) [Algebra.IsAlgebraic A B] :
    ∃ (a : A) (r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A), Nice ka A a ∧ Continuous r ∧ Function.Injective r ∧ IsOpen (r.range : Set (FractionFieldGaloisGroup A)) ∧
      ∀ (u : A →ₐ[ka] kb) (ph : Ab A →+* kb), u a ≠ 0 → (∀ x, ph (algebraMap A _ x) = u x) → ∃ Z : FractionFieldGaloisGroup A → B →ₐ[ka] kb, (∀ x, Z x b ≠ 0) ∧
        (∀ z : B →ₐ[ka] kb, (∀ y, z (algebraMap A B y) = u y) ↔ ∃ x, Z x = z) ∧ (∀ x x', Z x = Z x' ↔ x⁻¹ * x' ∈ r.range) ∧
        ∀ g n, (∀ x, ph (ab g x) = ph x ^ Nat.card ka ^ n) → ∀ x, (∀ y, Z (g * x) y = Z x y ^ Nat.card ka ^ n) ∧ ∀ w, r w = x⁻¹ * g * x → Frb (Z x) n w := by
  have := hb.1
  obtain ⟨⟨e, he⟩, h⟩ := localSystemRestriction_holds ka kb A B (IsScalarTower.toAlgHom ka A B) hi
  obtain ⟨r, r1, r2, -⟩ := h e he
  clear h
  change ExtendsAlgHomToClosure _ _ at he
  obtain ⟨E, rfl⟩ : ∃ E : FractionFieldClosure A ≃+* FractionFieldClosure B, (E : FractionFieldClosure A →+* FractionFieldClosure B) = e := ⟨.ofBijective e (CliffordClosureAutomorphism.bij e he), rfl⟩
  have r3 : ∀ g x, r g (E.symm x) = E.symm (g x) := fun g x => E.injective (by simpa using (r2 g (E.symm x)).symm)
  let β : B →+* FractionFieldClosure A := E.symm.toRingHom.comp (algebraMap B _)
  have β1 : ∀ x, β (algebraMap A B x) = algebraMap A _ x := fun x => E.symm_apply_eq.2 (he x).symm
  have β2 : ∀ g, g ∈ r.range ↔ ∀ y, g (β y) = β y := fun g => ⟨by rintro ⟨w, rfl⟩ y; exact (r3 w _).trans (congrArg E.symm (galois_apply_algebraMap w y)), fun H => by
    obtain ⟨w, hw⟩ := GaloisGroupRestriction.mk (E.symm.trans (g.toRingEquiv.trans E)) fun y => (congrArg E (H y)).trans (E.apply_symm_apply _)
    exact ⟨w, AlgEquiv.ext fun x => E.injective ((r2 w x).symm.trans (by simp [hw]))⟩⟩
  obtain ⟨s, hs⟩ := hB.1
  have gen : ∀ T : Subring B, (∀ x, algebraMap A B x ∈ T) → (∀ y ∈ s, y ∈ T) → ∀ y, y ∈ T := fun T h1 h2 y => by
    have hy : y ∈ Algebra.adjoin ka (s : Set B) := hs ▸ trivial
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact h2 x hx
    | algebraMap x => rw [IsScalarTower.algebraMap_apply ka A B]; exact h1 _
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  have β3 : ∀ g, g ∈ r.range ↔ ∀ y ∈ s, g (β y) = β y := fun g => (β2 g).trans ⟨fun H y _ => H y,
    gen (((g : FractionFieldClosure A →+* FractionFieldClosure A).comp β).eqLocus β) fun x => show g (β _) = β _ by rw [β1, galois_apply_algebraMap]⟩
  have fin : ∀ c : FractionFieldClosure A, (Set.range fun g : FractionFieldGaloisGroup A => g c).Finite := fun c => (FrobeniusDegreeDensity.lc c).range_finite
  obtain ⟨a₀, a0, h0⟩ := dn_ex _ ((((s.finite_toSet.image β).insert (β b)⁻¹)).union (s.finite_toSet.biUnion fun y _ => (fin (β y)).image fun c => (c - β y)⁻¹))
  obtain ⟨a, a1, hN, -⟩ := (pts_holds ka kb l A hb inferInstance).1 a₀ a0
  have h0 := h0 a a1
  have h1 := gen ((IntegralAwayFromElement A a).toSubring.comap β) (fun x => show β _ ∈ IntegralAwayFromElement A a from β1 x ▸ Subalgebra.algebraMap_mem _ x) fun y hy => h0 _ (.inl (.inr ⟨y, hy, rfl⟩))
  let γ : Ab B →+* IntegralAwayFromElement A a := (E.symm.toRingHom.comp (Ab B).val.toRingHom).codRestrict _ fun y => dn_int hN.1
    (IsIntegral.map_of_comp_eq (β.codRestrict (IntegralAwayFromElement A a) h1) E.symm.toRingHom rfl y.2)
  have γ1 : ∀ x, γ (ExtendsAlgHomToClosure.t he x) = inc a x := fun x => Subtype.ext (E.symm_apply_apply x)
  refine ⟨a, r, hN, r1, fun g g' h => AlgEquiv.ext fun x => E.symm.injective (by rw [← r3, h, r3]), ?_, fun u ph u0 hph => ?_⟩
  · convert isOpen_biInter_finset (s := s) fun y _ => stab_open (K := FractionRing A) (β y)
    ext g; simpa using β3 g
  have L := lift (F := kb) (inc a) (fun x y h => Subtype.ext (congrArg Subtype.val h :)) (algebraMap A _ a) fun y => y.2.imp fun m h => ⟨⟨_, h⟩, rfl⟩
  obtain ⟨Ψ, hΨ, -⟩ := L ph (hph a ▸ u0)
  have hΨ' : ∀ g x, Ψ (dn a g (γ (ExtendsAlgHomToClosure.t he x))) = ph (ab g x) := fun g x => by rw [γ1]; exact hΨ (ab g x)
  have z1 : ∀ g x, Ψ (dn a g (γ (algebraMap B _ (algebraMap A B x)))) = u x := fun g x => by
    rw [← hph, ← ab_alg g, ← hΨ', ExtendsAlgHomToClosure.t_alg]; rfl
  refine ⟨fun g => ⟨Ψ.comp ((dn a g).comp (γ.comp (algebraMap B _))), fun k => by rw [IsScalarTower.algebraMap_apply ka A B]; exact (z1 g _).trans (u.commutes k)⟩,
    fun g => nz (Ψ.comp (dn a g)) _ ((map_ne_zero_iff β (E.symm.injective.comp inj)).2 b0) (h0 _ (.inl (.inl rfl))), fun z => ⟨fun hz => ?_, by rintro ⟨g, rfl⟩; exact z1 g⟩,
    fun x x' => ⟨fun H => (β3 _).2 fun y hy => by_contra fun hn => ?_, fun H => AlgHom.ext fun y => congrArg Ψ (Subtype.ext ?_)⟩, fun g n hg x => ?_⟩
  · obtain ⟨p, hp⟩ := RigE.exists_absoluteIntegralClosure_extension hb z
    have hp' : ∀ y, p (ExtendsAlgHomToClosure.t he (algebraMap A _ y)) = u y := fun y => by rw [ExtendsAlgHomToClosure.t_alg, hp]; exact hz y
    obtain ⟨g, hg⟩ := conj hN ph (p.comp (ExtendsAlgHomToClosure.t he)) (fun y => (hph y).trans (hp' y).symm) (hph a ▸ u0)
    have := (lift (ExtendsAlgHomToClosure.t he) (fun x y h => Subtype.ext (E.injective (congrArg Subtype.val h :))) (algebraMap A _ a) (fun y => (γ y).2.imp fun m h => ⟨⟨_, h⟩, Subtype.ext (by
      show E _ ^ m * y.1 = E (_ ^ m * E.symm y)
      simp)⟩) (p.comp (ExtendsAlgHomToClosure.t he)) ((hp' a).symm ▸ u0 :)).unique (y₁ := Ψ.comp ((dn a g).comp γ)) (y₂ := p) (fun x => (hΨ' g x).trans (hg x)) fun _ => rfl
    exact ⟨g, AlgHom.ext fun y => (RingHom.congr_fun this _).trans (hp y)⟩
  · refine nz (Ψ.comp (dn a x)) (dn a (x⁻¹ * x') (γ (algebraMap B _ y)) - γ (algebraMap B _ y)) (sub_ne_zero.2 hn) (h0 _ (.inr (Set.mem_biUnion hy ⟨_, ⟨x⁻¹ * x', rfl⟩, rfl⟩))) ?_
    rw [map_sub, sub_eq_zero]
    exact (congrArg Ψ (Subtype.ext (x.apply_symm_apply _))).trans (AlgHom.congr_fun H y).symm
  · exact (congrArg x ((β2 _).1 H y)).symm.trans (x.apply_symm_apply _)
  · obtain ⟨φ, hφ⟩ := exists_frobenius_pow_ringHom ka kb n
    have := RingHom.congr_fun ((L (φ.comp ph) ((_root_.map_ne_zero φ).2 (hph a ▸ u0))).unique (y₁ := Ψ.comp (dn a g)) (y₂ := φ.comp Ψ)
      (fun x => (hΨ (ab g x)).trans ((hg x).trans (hφ _).symm)) fun x => congrArg φ (hΨ x))
    refine ⟨fun y => (this (dn a x _)).trans (hφ _), fun w hw => Frb_iff_exists_ringHom.2 ⟨Ψ.comp ((dn a x).comp γ), fun _ => rfl, fun y => Eq.trans (congrArg Ψ (Subtype.ext ?_)) ((this (dn a x (γ y))).trans (hφ _))⟩⟩
    show x (E.symm (w y)) = g (x (E.symm y))
    rw [← r3, hw]; simp
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.Push0B
