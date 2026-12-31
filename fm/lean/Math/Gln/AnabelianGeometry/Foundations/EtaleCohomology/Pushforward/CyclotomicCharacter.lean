import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.TraceDecomposition
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.PushforwardCyclotomicCharacter
open SpecializationOpenStabilizer LocalSystemEquidistribution HE
theorem trace_eq_add_of_shortExact {E U V W : Type} [Field E] [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    [FiniteDimensional E V] (i : U →ₗ[E] V) (p : V →ₗ[E] W) (hi : Function.Injective i) (hp : Function.Surjective p) (hx : LinearMap.range i = LinearMap.ker p)
    (a : U →ₗ[E] U) (b : V →ₗ[E] V) (c : W →ₗ[E] W) (h1 : b ∘ₗ i = i ∘ₗ a) (h2 : p ∘ₗ b = c ∘ₗ p) :
    LinearMap.trace E V b = LinearMap.trace E U a + LinearMap.trace E W c := by
  have := Module.Finite.of_injective i hi
  have := Module.Finite.of_surjective p hp
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hs' : ∀ w, p (s w) = w := LinearMap.congr_fun hs
  have hr' : ∀ w, r (i w) = w := LinearMap.congr_fun hr
  have h0 : ∀ u, p (i u) = 0 := fun u => LinearMap.mem_ker.1 (hx ▸ ⟨u, rfl⟩)
  have e : b = (b ∘ₗ i) ∘ₗ (r ∘ₗ (LinearMap.id - s ∘ₗ p)) + (b ∘ₗ s) ∘ₗ p := by
    ext v
    obtain ⟨u, hu⟩ : v - s (p v) ∈ LinearMap.range i := by rw [hx]; simp [hs']
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [← hu, hr', hu, ← map_add, sub_add_cancel]
  conv_lhs => rw [e, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' p]
  congr 2
  · rw [h1]; ext u; simp [h0, hr']
  · rw [← LinearMap.comp_assoc, h2]; ext u; simp [hs']
theorem four {E V Z : Type} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup Z] [Module E Z] [FiniteDimensional E V] [FiniteDimensional E Z]
    (d : V →ₗ[E] Z) (K : Submodule E V) (hK : K = LinearMap.ker d) (a : K →ₗ[E] K) (b : V →ₗ[E] V) (c : Z →ₗ[E] Z) (f : (Z ⧸ LinearMap.range d) →ₗ[E] (Z ⧸ LinearMap.range d))
    (h1 : ∀ v, (a v : V) = b v) (h2 : ∀ v, c (d v) = d (b v)) (h3 : ∀ z, f (Submodule.Quotient.mk z) = Submodule.Quotient.mk (c z)) :
    LinearMap.trace E V b - LinearMap.trace E Z c = LinearMap.trace E K a - LinearMap.trace E _ f := by
  have hc : ∀ x ∈ LinearMap.range d, c x ∈ LinearMap.range d := by rintro _ ⟨v, rfl⟩; exact ⟨_, (h2 v).symm⟩
  rw [trace_eq_add_of_shortExact K.subtype d.rangeRestrict K.subtype_injective d.surjective_rangeRestrict (by simp [hK]) a b (c.restrict hc)
      (LinearMap.ext fun v => (h1 v).symm) (LinearMap.ext fun v => Subtype.ext (h2 v).symm),
    trace_eq_add_of_shortExact (LinearMap.range d).subtype (LinearMap.range d).mkQ (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (by simp) (c.restrict hc) c f
      rfl (LinearMap.ext fun v => (h3 v).symm)]
  ring
variable {l : ℕ} [Fact l.Prime]
def Gd (l : ℕ) [Fact l.Prime] (G : Type) [TopologicalSpace G] : Subalgebra (PadicAlgCl l) (G → PadicAlgCl l) where
  carrier := {f | Continuous f ∧ ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧ ∀ g, f g ∈ E}
  mul_mem' := fun ⟨a, E, _, h⟩ ⟨b, E', _, h'⟩ => ⟨a.mul b, E ⊔ E', inferInstance, fun g =>
    mul_mem ((le_sup_left : E ≤ E ⊔ E') (h g)) ((le_sup_right : E' ≤ E ⊔ E') (h' g))⟩
  add_mem' := fun ⟨a, E, _, h⟩ ⟨b, E', _, h'⟩ => ⟨a.add b, E ⊔ E', inferInstance, fun g =>
    add_mem ((le_sup_left : E ≤ E ⊔ E') (h g)) ((le_sup_right : E' ≤ E ⊔ E') (h' g))⟩
  algebraMap_mem' r := ⟨continuous_const, IntermediateField.adjoin ℚ_[l] {r},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r), fun _ => IntermediateField.mem_adjoin_simple_self _ r⟩
theorem finiteExtensionValued_comp {G H : Type} [TopologicalSpace G] [TopologicalSpace H] {f : G → PadicAlgCl l} (hf : f ∈ Gd l G) {k : H → G} (hk : Continuous k) :
    (fun h => f (k h)) ∈ Gd l H := ⟨hf.1.comp hk, hf.2.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
theorem finiteExtensionValued_dual_apply {G V ι : Type} [TopologicalSpace G] [AddCommGroup V] [Module (PadicAlgCl l) V] [Fintype ι] (j : V →ₗ[PadicAlgCl l] (ι → PadicAlgCl l))
    (hj : Function.Injective j) (f : G → V) (hf : ∀ k, (fun g => j (f g) k) ∈ Gd l G) (φ : V →ₗ[PadicAlgCl l] PadicAlgCl l) : (fun g => φ (f g)) ∈ Gd l G := by
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have : (fun g => φ (f g)) = ∑ k, (φ ∘ₗ r) (fun i => if k = i then 1 else 0) • fun g => j (f g) k := by
    ext g
    have := LinearMap.pi_apply_eq_sum_univ (φ ∘ₗ r) (j (f g))
    rw [LinearMap.comp_apply, show r (j (f g)) = f g from LinearMap.congr_fun hr _] at this
    rw [this, Finset.sum_apply]; simp [mul_comm]
  rw [this]; exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hf k) _
variable {A : Type} [CommRing A] [IsDomain A]
theorem desc {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (q : G →* FractionFieldGaloisGroup A) (hq : Function.Surjective q) (hc : Continuous q) {d : ℕ}
    (σ : G →* GL (Fin d) (PadicAlgCl l)) (hk : ∀ g, q g = 1 → σ g = 1) (hg : ∀ i j, (fun g => (σ g).val i j) ∈ Gd l G) :
    ∃ (ρ : FractionFieldGaloisGroup A →* GL (Fin d) (PadicAlgCl l)) (_ : ∀ i j, Continuous fun g => (ρ g).val i j)
      (_ : ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧ ∀ g i j, (ρ g).val i j ∈ E), ∀ g, ρ (q g) = σ g := by
  have : T2Space (FractionFieldGaloisGroup A) := krullTopology_t2
  have h : ∀ g, q.liftOfSurjective hq ⟨σ, hk⟩ (q g) = σ g := fun g => q.liftOfRightInverse_comp_apply _ _ _ g
  generalize q.liftOfSurjective hq ⟨σ, hk⟩ = ρ at h
  refine ⟨ρ, fun i j => ?_, ?_, h⟩
  · rw [(hc.isClosedMap.isQuotientMap hc hq).continuous_iff]
    exact (hg i j).1.congr fun g => by simp [h]
  · choose E h1 h2 using fun p : Fin d × Fin d => (hg p.1 p.2).2
    refine ⟨⨆ p, E p, inferInstance, fun g i j => ?_⟩
    obtain ⟨g, rfl⟩ := hq g
    rw [h]; exact le_iSup E (i, j) (h2 (i, j) g)
theorem mk {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup V] [Module (PadicAlgCl l) V] [FiniteDimensional (PadicAlgCl l) V]
    (q : G →* FractionFieldGaloisGroup A) (hq : Function.Surjective q) (hc : Continuous q) (τ : G →* Module.End (PadicAlgCl l) V) (hk : ∀ g, q g = 1 → τ g = 1)
    (hg : ∀ v (φ : V →ₗ[PadicAlgCl l] PadicAlgCl l), (fun g => φ (τ g v)) ∈ Gd l G) (χ : FractionFieldGaloisGroup A →* (PadicAlgCl l)ˣ) (hχ : (fun g => (χ g).val) ∈ Gd l (FractionFieldGaloisGroup A)) :
    ∃ (R : LadicGaloisSystem l A) (i : (Fin R.d → PadicAlgCl l) ≃ₗ[PadicAlgCl l] V), ∀ g, (∀ v, (χ (q g)).val • i (v ᵥ* (R.ρ (q g)).val) = τ g⁻¹ (i v)) ∧
      (R.ρ (q g)⁻¹).val.trace = (χ (q g)).val * LinearMap.trace _ V (τ g) ∧ (χ (q g) = 1 → τ g = 1 → R.ρ (q g) = 1) := by
  let b := Module.finBasis (PadicAlgCl l) V
  let σ : G →* Matrix (Fin (Module.finrank (PadicAlgCl l) V)) (Fin (Module.finrank (PadicAlgCl l) V)) (PadicAlgCl l) :=
    { toFun := fun g => (χ (q g⁻¹)).val • (LinearMap.toMatrix b b (τ g⁻¹))ᵀ
      map_one' := by simp
      map_mul' := fun g h => by
        rw [_root_.mul_inv_rev, map_mul, map_mul, map_mul, LinearMap.toMatrix_mul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul, mul_comm] }
  have hσ : ∀ g, (σ.toHomUnits g).val = (χ (q g⁻¹)).val • (LinearMap.toMatrix b b (τ g⁻¹))ᵀ := fun _ => rfl
  have h1 : ∀ g, χ (q g) = 1 → τ g = 1 → σ.toHomUnits g = 1 := fun g a c => by
    rw [← inv_eq_one, ← map_inv]
    ext1; rw [hσ, inv_inv, a, c]; simp
  obtain ⟨ρ, c1, c2, h⟩ := desc q hq hc σ.toHomUnits (fun g e => h1 g (by rw [e, map_one]) (hk g e)) fun i j => by
    have := (Gd l G).mul_mem (finiteExtensionValued_comp hχ (hc.comp continuous_inv)) (finiteExtensionValued_comp (hg (b i) (b.coord j)) continuous_inv)
    convert this using 1
    ext g; rw [hσ]; simp [LinearMap.toMatrix_apply]
  refine ⟨⟨_, ρ, c1, c2⟩, b.equivFun.symm, fun g => ⟨fun v => ?_, ?_, fun a c => (h g).trans (h1 g a c)⟩⟩
  · dsimp only at v ⊢
    obtain ⟨v, rfl⟩ := b.equivFun.surjective v
    rw [h, hσ, vecMul_smul, map_smul, smul_smul, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one, one_smul,
      vecMul_transpose, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
    exact LinearMap.toMatrix_mulVec_repr b b _ v
  · dsimp only
    rw [← map_inv q, h, hσ, inv_inv, trace_smul, trace_transpose, ← LinearMap.trace_eq_matrix_trace, smul_eq_mul]
theorem root {D k : Type} [CommRing D] [IsDomain D] [Field k] (r : D →+* k) {N : ℕ} (hN : (N : k) ≠ 0) {a b : D} (ha : a ^ N = 1) (hb : b ^ N = 1) (h : r a = r b) : a = b := by
  have h1 := geom_sum₂_mul a b N
  rw [ha, hb, sub_self, mul_eq_zero] at h1
  refine sub_eq_zero.1 (h1.resolve_left fun h2 => ?_)
  have h3 := congrArg r h2
  simp only [map_sum, map_mul, map_pow, h, map_zero] at h3
  rw [geom_sum₂_self, mul_eq_zero] at h3
  have h4 := congrArg r hb
  rw [map_pow, pow_eq_zero_iff'.1 (h3.resolve_left hN) |>.1, map_one, zero_pow (by rintro rfl; simp at hN)] at h4
  exact zero_ne_one h4
theorem cyc (hl : (l : FractionFieldClosure A) ≠ 0) : ∃ cy : FractionFieldGaloisGroup A →* (PadicAlgCl l)ˣ, (fun g => (cy g).val) ∈ Gd l (FractionFieldGaloisGroup A) ∧
    ∀ (g : FractionFieldGaloisGroup A) (N : ℕ) (k : Type) [Field k] (ph : Ab A →+* k), (l : k) ≠ 0 → (∀ x y : Ab A, g (x : FractionFieldClosure A) = y → ph y = ph x ^ N) → (cy g).val = N := by
  have : NeZero (l : FractionFieldClosure A) := ⟨hl⟩
  let f : ℤ_[l] →+* PadicAlgCl l := (algebraMap ℚ_[l] _).comp PadicInt.Coe.ringHom
  let c := (cyclotomicCharacter (FractionFieldClosure A) l).comp (MulSemiringAction.toRingAut (FractionFieldGaloisGroup A) (FractionFieldClosure A))
  refine ⟨(Units.map f.toMonoidHom).comp c, ⟨?_, ⊥, inferInstance, fun g => IntermediateField.algebraMap_mem _ _⟩, fun g N k _ ph hk h => ?_⟩
  · exact (continuous_algebraMap ℚ_[l] (PadicAlgCl l)).comp (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[l])).comp (cyclotomicCharacter.continuous l _ _)))
  · rw [← map_natCast f]
    refine congrArg f (PadicInt.ext_of_toZModPow.1 fun n => ?_)
    obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (FractionFieldClosure A) (l ^ n)
    have h1 : g t = t ^ (PadicInt.toZModPow n (c g).val).val := cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (FractionFieldGaloisGroup A) (FractionFieldClosure A) g) t ht.pow_eq_one
    have hi : IsIntegral A t := IsIntegral.of_pow (pow_pos (Fact.out : l.Prime).pos n) (ht.pow_eq_one ▸ isIntegral_one)
    have h0 : (⟨t, hi⟩ : Ab A) ^ l ^ n = 1 := Subtype.ext ht.pow_eq_one
    have h2 := root ph (N := l ^ n) (by exact_mod_cast pow_ne_zero n hk) (a := ⟨t, hi⟩ ^ (PadicInt.toZModPow n (c g).val).val) (b := ⟨t, hi⟩ ^ N)
      (by rw [pow_right_comm, h0, one_pow]) (by rw [pow_right_comm, h0, one_pow]) ((h _ _ h1).trans (map_pow _ _ _).symm)
    have h3 : t ^ (PadicInt.toZModPow n (c g).val).val = t ^ N := congrArg Subtype.val h2
    rw [(ht.isOfFinOrder (pow_ne_zero n (Fact.out : l.Prime).ne_zero)).pow_eq_pow_iff_modEq, ← ht.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h3
    rw [map_natCast]; exact h3
end PadicSections.G.FunctionFieldLanglands.PushforwardCyclotomicCharacter
