import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Torelli
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Steinitz
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Tate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open Filter Topology Module AnabelianReciprocityLaw ProP.Count

variable {p g r : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem eventually_exists_extension {k : Type} [Field k] [IsAlgClosed k] (ι : AlgebraicClosure K →+* k)
    {q : (k ≃+* k) → Prop} (h : ∀ᶠ σ in globalGalois k, q σ) :
    ∀ᶠ s : GaloisGroup K in 𝓝 1, ∃ σ, q σ ∧ ∀ y, ι (s y) = σ (ι y) := by
  obtain ⟨T, h⟩ := eventually_globalGalois.1 h
  let f : MvPolynomial T (AlgebraicClosure K) →+* k := MvPolynomial.eval₂Hom ι Subtype.val
  obtain ⟨S, hS⟩ : (RingHom.ker f).FG := IsNoetherian.noetherian _
  rw [nhds_one_eq_comap_globalGalois]
  filter_upwards [(S.eventually_all.2 fun Q _ => Q.support.eventually_all.2 fun m _ =>
    eventually_globalGalois_apply (Q.coeff m)).comap _] with s hs
  have fixed : Set.EqOn (MvPolynomial.mapEquiv T s.toRingEquiv) id S := fun Q hQ => by
    ext m
    by_cases hm : Q.coeff m = 0
    · simp [MvPolynomial.coeff_map, hm]
    · simpa [MvPolynomial.coeff_map] using hs Q hQ m (by simpa using hm)
  let s' := Ideal.quotientEquiv (RingHom.ker f) (RingHom.ker f) (MvPolynomial.mapEquiv T s.toRingEquiv) <| by
    rw [← hS, Ideal.map_span]
    exact congrArg Ideal.span fixed.image_eq_self.symm
  have extend {R : Type} [CommRing R] {j : R →+* k} (hj : Function.Injective j) (e : R ≃+* R) :
      ∃ σ : k ≃+* k, ∀ x, σ (j x) = j (e x) := by
    have := hj.isDomain j
    let _ := (IsFractionRing.lift (K := FractionRing R) hj).toAlgebra
    refine (Bound.Weight.exists_ringEquiv_extend (F := FractionRing R) (Ω := k)
      (IsFractionRing.ringEquivOfRingEquiv e)).imp fun σ h x => ?_
    simpa [RingHom.algebraMap_toAlgebra] using h (algebraMap R _ x)
  obtain ⟨σ, hσ⟩ := extend f.kerLift_injective s'
  have key (Q) : σ (f Q) = f (MvPolynomial.mapEquiv T s.toRingEquiv Q) := hσ (Ideal.Quotient.mk _ Q)
  exact ⟨σ, h σ fun t ht => by simpa [f] using key (.X ⟨t, ht⟩), fun x => by simpa [f] using (key (.C x)).symm⟩

variable {X : Extension K} (V : OpenNormalSubgroup X.Δ)

def normaliser : OpenSubgroup X.E :=
  let G : Subgroup X.E :=
    { carrier := {e | ∀ x, x ∈ V.toSubgroup ↔ MulAut.conjNormal e x ∈ V.toSubgroup}
      one_mem' := by simp
      mul_mem' h h' x := by rw [map_mul, MulAut.mul_apply, ← h, ← h']
      inv_mem' {e} h x := by simpa using (h (MulAut.conjNormal e⁻¹ x)).symm }
  ⟨G, by
    obtain ⟨N, hN⟩ := (Marking.id X).exists_openNormalSubgroup V.mem_nhds_one
    refine Subgroup.isOpen_mono (H₁ := N.toSubgroup) (fun e he x => ?_) N.isOpen
    obtain ⟨_, h, rfl : _ = x⁻¹ * _⟩ := hN (x⁻¹ * MulAut.conjNormal e x) <| show _ ∈ N.toSubgroup by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, mul_assoc]
        using mul_mem (N.isNormal'.conj_mem' e he x) (inv_mem he)
    rw [← V.toSubgroup.mul_mem_cancel_right h, mul_inv_cancel_left]⟩

theorem le_normaliser : X.Δ ≤ (normaliser V).toSubgroup := fun e he x =>
  show _ ↔ (⟨e, he⟩ * x * ⟨e, he⟩⁻¹ : X.Δ) ∈ V.toSubgroup by rw [V.isNormal'.mem_comm_iff, inv_mul_cancel_left]

def levelAction : (normaliser V).toSubgroup →* MulAut V.toSubgroup :=
  .mk' (fun e => restrictAut V.toSubgroup (MulAut.conjNormal e.1)) fun e e' => by
    rw [← restrictAut_mul e.2 e'.2, ← map_mul, Subgroup.coe_mul]

theorem coe_levelAction (e y) : (levelAction V e y).1 = MulAut.conjNormal e.1 y.1 := coe_restrictAut e.2 y

theorem continuous_levelAction : Continuous fun z : _ × _ => levelAction V z.1 z.2 := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
  simp only [Function.comp_def, coe_levelAction, MulAut.conjNormal_apply]
  fun_prop

theorem mem_torelliPart_of_levelAction {e} (h : e ∈ torelliPart p (levelAction V)) :
    e.1 ∈ torelliPart p (MulAut.conjNormal : X.E →* MulAut X.Δ) := fun l y => by
  have : l (levelAction V e ⟨_, V.toSubgroup.pow_index_mem y⟩) = l (y ^ V.toSubgroup.index) :=
    h (l.comp ⟨V.toSubgroup.subtype, continuous_subtype_val⟩) _
  simp only [coe_levelAction, map_pow] at this
  exact pow_left_injective V.toSubgroup.index_ne_zero_of_finite this

variable (ι : AlgebraicClosure K →+* PadicAlgCl p)

def compatiblePairs : Subgroup ((normaliser V).toSubgroup × Automorphism p) where
  carrier := {z | ∀ y, ι (X.proj z.1 y) = z.2 (ι y)}
  one_mem' y := by simp
  mul_mem' h h' y := by simp [h _, h' _]
  inv_mem' {z} h := (X.proj z.1).surjective.forall.2 fun y => by simp [h y]

theorem frequently_inertia [NumberField K] (h : HasBigLayers p X) :
    ∃ᶠ a in 𝓝 1, a ∉ torelliPart p (levelAction V) ∧ ∃ τ, InInertia τ ∧ (a, τ) ∈ compatiblePairs V ι := by
  refine fun none => one_ne_zero (Density.tateInertia p 1 ?_)
  filter_upwards [localGalois_le_globalGalois <| eventually_exists_lift X ι <|
    inter_mem ((normaliser V).isOpen.isOpenMap_subtype_val.image_mem_nhds none) h.cyclotomic]
  rintro τ ⟨_, ⟨⟨a, none, rfl⟩, cyclotomic⟩, above⟩ inertial s - -
  replace cyclotomic := cyclotomic <| mem_torelliPart_of_levelAction V <| by_contra fun moves =>
    none ⟨moves, τ, ⟨AddMonoidHomClass.isometry_of_norm τ inertial.1, inertial.2⟩, above⟩
  suffices (cyclotomicCharacter (PadicAlgCl p) p τ).1 = cyclotomicCharacter _ p (X.proj a).toRingEquiv by
    rw [this, cyclotomic]
    simp
  refine PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p ^ n)
  have hξ := hζ.map_of_injective ι.injective
  refine hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec p τ _ hξ.pow_eq_one, ← map_pow, ← cyclotomicCharacter.spec p _ _ hζ.pow_eq_one]
  exact (above ζ).symm

theorem eventually_of_pairs {q : (normaliser V).toSubgroup → Prop}
    (h : ∀ᶠ z in 𝓝 1 ×ˢ globalGalois _, z ∈ compatiblePairs V ι → q z.1) : ∀ᶠ e in 𝓝 1, q e := by
  obtain ⟨_, near, _, fixes, h⟩ := eventually_prod_iff.1 h
  filter_upwards [near, ((X.continuous.comp continuous_subtype_val).tendsto' (1 : (normaliser V).toSubgroup) 1
    X.proj.map_one).eventually (eventually_exists_extension ι fixes)] with e he ⟨σ, hσ, above⟩ using h he hσ above

variable {V ι} {Ψ : Automorphism p → MulAut X.Δ} (hΨ : (Marking.id X).Induces ι (globalGalois _) Ψ)
  {t : Character p V.toSubgroup} (ht : IsOpen (t.ker : Set V.toSubgroup)) (b : Basis (Fin r) (PadicAlgCl p) (Member t))
include hΨ ht

theorem eventually_memberMatrix_eq : ∀ᶠ z in 𝓝 1 ×ˢ globalGalois _, z ∈ compatiblePairs V ι →
    memberMatrix b Ψ z.2 = actionMatrix (levelAction V) b z.1 := by
  have H := hΨ.restrict (V := V.toSubgroup) V.isOpen
  obtain ⟨N, hN⟩ := ((Marking.id X).restrict V.toSubgroup V.isOpen).exists_openNormalSubgroup (ht.mem_nhds t.ker.one_mem)
  filter_upwards [prod_mem_prod (continuous_subtype_val.tendsto (1 : (normaliser V).toSubgroup) N.mem_nhds_one)
    ((H _ N.mem_nhds_one).and (H.tendsToOne.fixesCharacter ht))] with ⟨e, σ⟩ ⟨he, ⟨d, hd, above, h⟩, fix⟩ pair
  have same : X.proj e = X.proj d := AlgEquiv.ext fun y => ι.injective ((pair y).trans (above y).symm)
  obtain ⟨w, hw : t w = 1, eq⟩ := hN ⟨e * d⁻¹, by simp [same]⟩ (N.toSubgroup.mul_mem he (N.toSubgroup.inv_mem hd))
  simp only [Marking.restrict_hom_apply, Marking.id_hom_apply, Function.comp_apply] at eq h fix
  have : levelAction V e = MulAut.conj w * restrictAut V.toSubgroup (Ψ σ) :=
    MulEquiv.ext fun γ => Subtype.ext <| Subtype.ext <| by simp [coe_levelAction, h, eq, mul_assoc]
  simp [actionMatrix, memberMatrix, this, memberAction_mul (.conj w) fix, hw]

theorem isFull_memberMatrix (h : IsFull (𝓝 1) (actionMatrix (levelAction V) b)) :
    IsFull (globalGalois _) (memberMatrix b Ψ) := fun U hU stable => h U hU <| eventually_of_pairs V ι <| by
  filter_upwards [eventually_memberMatrix_eq hΨ ht b, stable.prod_inr _] with z eq stable pair using eq pair ▸ stable

theorem isLinked_actionMatrix {a τ} (pair : (a, τ) ∈ compatiblePairs V ι) {i : ℕ}
    (h : IsLinked (globalGalois _) (memberMatrix b Ψ) (shift τ i (memberMatrix b Ψ))) :
    IsLinked (𝓝 1) (actionMatrix (levelAction V) b) (shift a i (actionMatrix (levelAction V) b)) := by
  refine h.imp fun f hf => eventually_of_pairs V ι ?_
  have eq := eventually_memberMatrix_eq hΨ ht b
  have conj : Tendsto (fun e => (a ^ i)⁻¹ * e * a ^ i) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) 1 1 (by simp)
  filter_upwards [eq, (conj.prodMap (tendsto_globalGalois_conj (τ ^ i))).eventually eq, hf.prod_inr _] with z eq eq' hf hz
  replace eq' : shift τ i (memberMatrix b Ψ) z.2 = shift a i (actionMatrix (levelAction V) b) z.1 :=
    eq' (mul_mem (mul_mem (inv_mem (pow_mem pair i)) hz) (pow_mem pair i) :)
  rwa [← eq hz, ← eq']

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
