import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedBaseChange.FrobeniusRelativelyPerfect
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct
open Function
namespace ArtinAllFields.SphereSpectrum.Pat.Der
variable {p : ℕ} [hp : Fact p.Prime] {ι R A G G' B B' X Y : Type} [Fintype ι] [CommRing R] [CommRing A] [CommGroup G] [CommGroup G']
  [CommMonoid B] [CommMonoid B'] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] {C : Set R} {u v : ι → R} {h t : ι → G}

variable (X C u v) in
def RelativeHigmanCondition : Prop := ∃ s : X →+ X, (∀ c ∈ C, ∀ x, s (c • x) = c • s x) ∧ ∀ x, ∑ j, u j • s (v j • x) = x

theorem RelativeHigmanCondition.mono {C'} (k : RelativeHigmanCondition X C u v) (le : C' ⊆ C) : RelativeHigmanCondition X C' u v := k.imp fun _ k => ⟨fun c m => k.1 c (le m), k.2⟩

theorem RelativeHigmanCondition.projective (k : RelativeHigmanCondition R C u v) [Module.Projective R X] : RelativeHigmanCondition X C u v := by
  obtain ⟨s, a, b⟩ : RelativeHigmanCondition (X →₀ R) C u v := by
    obtain ⟨s, a, b⟩ := k
    exact ⟨Finsupp.mapRange.addMonoidHom s, fun c m x => Finsupp.ext fun z => a c m _, fun x => Finsupp.ext fun z => by simpa using b (x z)⟩
  obtain ⟨i, e⟩ := Module.Projective.out (R := R) (P := X)
  generalize Finsupp.linearCombination R (id : X → X) = r at e
  exact ⟨.mk' (fun x => r (s (i x))) (by simp), fun c m x => by simp [a c m], fun x => by simpa [e x] using congrArg r (b (i x))⟩

variable (R) in
theorem higman_criterion_group_ring (q : G →* G') (inj : Injective h) (ker : ∀ g, q g = 1 ↔ ∃ j, h j = g) :
    RelativeHigmanCondition (R := MonoidAlgebra R G) (MonoidAlgebra R G) (.range (.single 1)) (fun j => .single (h j) 1) fun j => .single (h j)⁻¹ 1 := by
  obtain ⟨s, e⟩ : ∃ s : MonoidAlgebra R G →+ MonoidAlgebra R G, ∀ g a, s (.single g a) = if invFun q (q g) = g then .single g a else 0 :=
    ⟨MonoidAlgebra.liftNC (MonoidAlgebra.singleAddHom 1) fun g => if invFun q (q g) = g then .single g 1 else 0, by simp⟩
  refine ⟨s, Set.forall_mem_range.2 fun c x => ?_, fun x => ?_⟩
  · induction x using MonoidAlgebra.induction_linear <;> simp_all [mul_add]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp only [smul_add, map_add, Finset.sum_add_distrib, a, b]
  | single g a =>
    obtain ⟨j, k⟩ := (ker (g / invFun q (q g))).1 (by simp [invFun_eq])
    simp [e, fun j => (ker _).2 ⟨j, rfl⟩, show invFun q (q g) = (h j)⁻¹ * g by simp [k], inj.eq_iff]

variable (p) in
abbrev mp (q : B →* B') : ZModMonoidAlgebra p B →+* ZModMonoidAlgebra p B' := al p ((el p).comp q)

variable (p) in
theorem exists_hom_basisElement_eq [Module (ZMod p) X] (y : B → X) : ∃ F : ZModMonoidAlgebra p B →+ X, ∀ b, F (el p b) = y b :=
  ⟨((MonoidAlgebra.basis B (ZMod p)).constr ℕ y).toAddMonoidHom, (MonoidAlgebra.basis B (ZMod p)).constr_basis ℕ y⟩

theorem pure_of_retraction (q : G →* G') [Module (ZModMonoidAlgebra p G) X] [Module (ZModMonoidAlgebra p G) Y] (i : X →ₗ[ZModMonoidAlgebra p G] Y) (r : Y →+ X) (e : ∀ x, r (i x) = x)
    (eqv : ∀ g, q g = 1 → ∀ y, r (el p g • y) = el p g • r y) : Pure (mp p q) i := by
  obtain ⟨σ, hσ⟩ : ∃ σ : G' → G, ∀ g a, q (σ (q g * a)) = q g * q (σ a) := by
    choose σ k using fun a : G' => (QuotientGroup.eq (s := q.range)).1 (QuotientGroup.out_eq' (a : G' ⧸ q.range))
    exact ⟨σ, fun g a => by rw [k, k, mul_left_comm, mul_comm (q g) a, QuotientGroup.mk_mul_of_mem (s := q.range) a ⟨g, rfl⟩]⟩
  let T (a : G') : Y →+ X := .mk' (fun y => el p (σ a)⁻¹ • r (el p (σ a) • y)) (by simp)
  have t1 (a x) : T a (i x) = x := by simp only [T, AddMonoidHom.mk'_apply, ← i.map_smul, e, smul_smul, ← map_mul]; simp
  have t2 (g a y) : T a (el p g • y) = el p g • T (q g * a) y := by
    obtain ⟨c, k, m⟩ : ∃ c, q c = 1 ∧ σ (q g * a) = c * (σ a * g) := ⟨_, by rw [map_div, hσ, map_mul, mul_comm, div_self'], (div_mul_cancel _ _).symm⟩
    simp only [T, AddMonoidHom.mk'_apply, m, map_mul, mul_smul, eqv c k]
    simp only [smul_smul, ← map_mul]
    congr 2; group
  clear_value T
  let _ := (mp p q).toAlgebra
  obtain ⟨F, k⟩ := exists_hom_basisElement_eq p (X := Y →+ ZModMonoidAlgebra p G' ⊗[ZModMonoidAlgebra p G] X) fun a => .mk' (fun y => el p a ⊗ₜ T a y) (by simp [TensorProduct.tmul_add])
  refine .of_inj (LeftInverse.injective (g := TensorProduct.liftAddHom F ?_) fun z => ?_)
  · refine el_additive_induction (by simp) (by simp +contextual [add_smul]) fun g => el_additive_induction (by simp) (by simp +contextual) fun a y => ?_
    have : el p g • el p a = el p (q g * a) := by change mp p q _ * _ = _; simp
    simp only [this, k, AddMonoidHom.mk'_apply, t2, ← TensorProduct.smul_tmul]
  · induction z with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a x =>
      change F a (i x) = _
      induction a using el_additive_induction <;> simp [*, TensorProduct.add_tmul]

theorem RelativeHigmanCondition.indep (q : G →* G') (inj : Injective h) (ker : ∀ g, q g = 1 ↔ ∃ j, h j = g) [Module (ZModMonoidAlgebra p G) X] :
    RelativeHigmanCondition X ∅ (fun j => el p (h j)) (fun j => el p (h j)⁻¹) → Indep (mp p q) X := by
  refine Indep.coind (Λ := ZModMonoidAlgebra p G) (fun X _ _ => RelativeHigmanCondition X ∅ (fun j => el p (h j)) fun j => el p (h j)⁻¹) ?_
  rintro X K _ _ _ _ i ses ⟨s, -, e⟩
  generalize Finsupp.linearCombination (ZModMonoidAlgebra p G) (id : X → X) = π at ses
  obtain ⟨σ, k⟩ : ∃ σ : X →+ X →₀ ZModMonoidAlgebra p G, ∀ x, π (σ x) = x := by
    let _ := Module.compHom X (algebraMap (ZMod p) (ZModMonoidAlgebra p G))
    obtain ⟨σ, k⟩ := proj_lift (π' := π.toAddMonoidHom.toZModLinearMap p) ses.surj .id
    exact ⟨σ.toAddMonoidHom, k⟩
  have one (j) := (ker _).2 ⟨j, rfl⟩
  obtain ⟨T, t1, t2⟩ : ∃ T : X →+ X →₀ ZModMonoidAlgebra p G, (∀ x, π (T x) = x) ∧ ∀ g, q g = 1 → ∀ x, T (el p g • x) = el p g • T x := by
    refine ⟨.mk' (fun x => ∑ j, el p (h j) • σ (s (el p (h j)⁻¹ • x))) (by simp [Finset.sum_add_distrib]), by simpa [k] using e, fun g m x => ?_⟩
    choose w hw using fun j => (ker (g * h j)).1 (by simp [m, one])
    simp only [AddMonoidHom.mk'_apply, Finset.smul_sum, smul_smul, ← map_mul]
    exact (Fintype.sum_bijective w (Finite.injective_iff_bijective.1 fun a b e => inj (by simpa [hw] using congrArg h e)) _ _ (by simp [hw])).symm
  choose r hr using fun y => (ses.ex (y - T (π y))).1 (by simp [t1])
  have r0 (x y) : r (x + y) = r x + r y := ses.inj (by simp only [map_add, hr]; abel)
  have r1 (x) : r (i x) = x := ses.inj (by simp [hr, ses.zero])
  have r2 (g) (m : q g = 1) (y) : r (el p g • y) = el p g • r y := ses.inj (by simp [hr, t2 g m, smul_sub])
  obtain ⟨s, -, e⟩ : RelativeHigmanCondition (X →₀ ZModMonoidAlgebra p G) _ (fun j => el p (h j)) fun j => el p (h j)⁻¹ := (higman_criterion_group_ring (ZMod p) q inj ker).projective
  refine ⟨pure_of_retraction q i (.mk' r r0) r1 r2, .mk' (fun x => r (s (i x))) (by simp [r0]), by simp, fun x => ?_⟩
  simpa [r1, r2, one] using (map_sum ..).symm.trans (congrArg (AddMonoidHom.mk' r r0) (e (i x)))

variable {β : G →* R}

variable (p h t β) in
structure RelativelyPerfectCondition : Prop where
  inj : Injective h
  ker : ∀ g, g ^ p = 1 ↔ ∃ j, h j = g
  cov : ∀ g, ∃ j b, t j * b ^ p = g
  hig : RelativeHigmanCondition R ∅ (fun j => β (h j)) fun j => β (h j)⁻¹
  surj : ∀ y, ∃ x : ι → R, ∑ j, β (t j) * x j ^ p = y
  rel : ∀ x : ι → R, ∑ j, β (t j) * x j ^ p = 0 → ∀ j, (∑ k, β (h k)⁻¹) * x j = 0

theorem RelativelyPerfectCondition.relPerfect (c : RelativelyPerfectCondition p h t β) [Algebra (ZModMonoidAlgebra p G) R] (e : ∀ g (x : R), el p g • x = β g * x) : RelPerfect p (ZModMonoidAlgebra p G) R := by
  obtain ⟨s, -, hs⟩ := c.hig
  refine ⟨?_, fun N g => ?_⟩
  · rw [show frob p (ZModMonoidAlgebra p G) = mp p (powMonoidHom p) from ringHom_ext_basisElement (by simp [frob_apply])]
    exact RelativeHigmanCondition.indep _ c.inj c.ker ⟨s, by simp, by simpa [e] using hs⟩
  have eg (b x) : g (β b * x) = el p (b ^ p) • g x := by rw [← e, g.map_smulₛₗ, frob_apply, map_pow]
  let T {N : Type} [AddCommGroup N] [Module (ZModMonoidAlgebra p G) N] (g : R →ₛₗ[frob p (ZModMonoidAlgebra p G)] N) : (ι → R) →+ N :=
    .mk' (fun x => ∑ j, el p (t j) • g (x j)) (by simp [Finset.sum_add_distrib])
  have ef (x) : frobₗ p (ZModMonoidAlgebra p G) R x = x ^ p := rfl
  have eT (x) : T (frobₗ p _ R) x = ∑ j, β (t j) * x j ^ p := by simp [T, e, ef]
  obtain ⟨μ, k⟩ := exists_desc (φ := .id ℤ) (ψ := .id ℤ) (χ := .id ℤ) (f := (T (frobₗ p _ R)).toIntLinearMap) (fun _ => rfl) surjective_id
    (by simpa [Surjective, eT] using c.surj) (T g).toIntLinearMap fun x z => Finset.sum_eq_zero fun j _ => smul_eq_zero_of_right _ <| by
      rw [← hs (x j)]
      simpa [Finset.sum_mul, eg, fun j => (c.ker _).2 ⟨j, rfl⟩] using congrArg (g ∘ s) (c.rel x ((eT x).symm.trans z) j)
  have key (b x) : μ (β b * x ^ p) = el p b • g x := by
    obtain ⟨j, b, rfl⟩ := c.cov b
    simpa [T, Pi.single_apply, apply_ite g, e, ef, eg, hp.out.ne_zero, mul_pow, mul_assoc, mul_smul] using k (Pi.single j (β b * x))
  refine ⟨semi (.id (ZModMonoidAlgebra p G)) μ.toAddMonoidHom fun b y => ?_, by simpa using key 1⟩
  obtain ⟨x, rfl⟩ := c.surj y
  simp only [LinearMap.toAddMonoidHom_coe, Finset.smul_sum, map_sum, RingHom.id_apply]
  simp only [e, ← mul_assoc, ← map_mul, key, smul_smul]

theorem RelativelyPerfectCondition.units [PerfectRing R p] : RelativelyPerfectCondition p (fun _ : Unit => 1) (fun _ => 1) (Units.coeHom R) := by
  have b := PerfectRing.bijective_frobenius (R := R) (p := p)
  have u := PerfectRing.bijective_frobenius (R := Rˣ) (p := p) (self := ⟨by convert Units.map_bijective (f := powMonoidHom p) b; ext; rfl⟩)
  exact ⟨fun _ _ _ => rfl, fun g => (u.1.eq_iff' (one_pow p)).trans (by simp [eq_comm]), fun g => by simpa using u.2 g, ⟨.id _, by simp⟩,
    fun y => let ⟨x, e⟩ := b.2 y; ⟨fun _ => x, by simpa⟩, fun x z j => b.1 (by simpa [hp.out.ne_zero] using z)⟩

variable [Algebra (ZMod p) R] [Algebra (ZMod p) A]

variable (p R X) in
theorem exists_alg [Module.Projective R X] : ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (a : X →ₗ[R] S) (b : S →ₗ[R] X), (∀ x, b (a x) = x) ∧
    ∀ (ι : Type) [Fintype ι] (h t : ι → G), RelativelyPerfectCondition p h t β → RelativelyPerfectCondition p h t ((algebraMap R S).toMonoidHom.comp β) := by
  obtain ⟨W, _, idem, f, su⟩ : ∃ (W : Type) (_ : CommMonoid W), (∀ w : W, w ^ p = w) ∧ ∃ f : W → X, Surjective f :=
    ⟨X → ZMod p, inferInstance, fun _ => funext fun _ => ZMod.pow_card _, _, invFun_surjective (f := fun x : X => Pi.single x (1 : ZMod p))
      fun x y e => by simpa [Pi.single_apply] using congrFun e x⟩
  let E := MonoidAlgebra.basis W R
  obtain ⟨a, k⟩ := proj_lift (π' := E.constr ℕ f) (su.forall.2 fun w => ⟨_, E.constr_basis ℕ f w⟩) .id
  have add (x y : MonoidAlgebra R W) : (x + y) ^ p = x ^ p + y ^ p := (frob p _).map_add x y
  refine ⟨MonoidAlgebra R W, inferInstance, inferInstance, a, _, k, fun ι _ h t c => ⟨c.inj, c.ker, c.cov, ?_, ?_, ?_⟩⟩ <;>
    simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ← Algebra.smul_def]
  · exact (c.hig.projective (X := MonoidAlgebra R W)).imp fun s k => ⟨by simp, by simpa only [algebraMap_smul] using k.2⟩
  · refine fun y => MonoidAlgebra.induction_linear y ⟨0, by simp [hp.out.ne_zero]⟩ ?_ fun w a => ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by simp [add, Finset.sum_add_distrib]⟩
    · obtain ⟨x, rfl⟩ := c.surj a
      exact ⟨fun j => .single w (x j), .trans (by simp [idem]) (map_sum (MonoidAlgebra.singleAddHom w) ..).symm⟩
  · intro x z j
    ext w
    have (x : MonoidAlgebra R W) : (x ^ p).coeff w = frob p R (x.coeff w) := by
      induction x using MonoidAlgebra.induction_linear with
      | add x y a b => simp [add, a, b]
      | _ => simp [hp.out.ne_zero, idem, frob_apply, Finsupp.single_apply]
    rw [← map_sum, ← Algebra.smul_def]
    exact c.rel (fun j => (x j).coeff w) (by simpa [this, frob_apply] using congrArg (·.coeff w) z) j

variable (p X) in
def IndepOn (β : B →* R) (γ : B →* A) : Prop := letI := Module.compHom X (al p β); Indep (al p γ) X

theorem IndepOn.retract {β : B →* R} {γ : B →* A} (k : IndepOn p Y β γ) (a : X →ₗ[R] Y) (b : Y →ₗ[R] X) (e : ∀ x, b (a x) = x) : IndepOn p X β γ :=
  letI := Module.compHom X (al p β)
  letI := Module.compHom Y (al p β)
  Indep.retract k ⟨a.toAddHom, fun _ => a.map_smul _⟩ ⟨b.toAddHom, fun _ => b.map_smul _⟩ e

theorem RelativelyPerfectCondition.indep (c : RelativelyPerfectCondition p h t β) [Module.Projective R X] [PerfectRing A p] {γ : G →* A} (fl : (al p γ).range.subtype.Flat) : IndepOn p X β γ := by
  obtain ⟨S, _, _, a, b, e, k⟩ := exists_alg p R X (β := β)
  let _ := Module.compHom X (al p β)
  let _ := Algebra.compHom S (al p β)
  exact (((k _ _ _ c).relPerfect fun g x => (Algebra.smul_def (al p β _) x).trans (by simp)).tor fl).retract
    ⟨a.toAddHom, fun _ => a.map_smul _⟩ ⟨b.toAddHom, fun _ => b.map_smul _⟩ e

theorem IndepOn.of_loc {R' X' : Type} [CommRing R'] [Algebra (ZMod p) R'] [AddCommGroup X'] [Module R' X'] {β : B →* R} {γ : B →* A} {β' : B' →* R'}
    {γ' : B' →* A} (k : IndepOn p X' β' γ') (q : B →* B') (f : X →+ X') (sq : Surjective q) (sf : Surjective f) (eγ : ∀ b, γ b = γ' (q b))
    (eβ : ∀ b x, f (β b • x) = β' (q b) • f x) (kq : ∀ a b, q a = q b → ∃ e, q e = 1 ∧ e * a = e * b) (kf : ∀ x, f x = 0 → ∃ e, q e = 1 ∧ β e • x = 0) :
    IndepOn p X β γ := by
  let _ := Module.compHom X (al p β)
  let _ := Module.compHom X' (al p β')
  have sm (b) (x : X) : el p b • x = β b • x := congrArg (· • x) (al_el_eq_apply p β b)
  have sm' (b) (x : X') : el p b • x = β' b • x := congrArg (· • x) (al_el_eq_apply p β' b)
  choose σ hσ using sq
  obtain ⟨T, hT⟩ := exists_hom_basisElement_eq p fun b => el p (σ b)
  have su : Surjective (mp p q) := fun a => ⟨T a, el_additive_induction (by simp) (by simp +contextual) (by simp [hT, hσ]) a⟩
  have key : ∀ a, ∃ e, mp p q e = 1 ∧ e * a = e * T (mp p q a) := el_additive_induction ⟨1, by simp⟩
    (fun x y ⟨e, a, b⟩ ⟨e', a', b'⟩ => ⟨e * e', by simp [a, a'], by simp only [map_add]; linear_combination e' * b + e * b'⟩) fun b =>
      let ⟨e, a, c⟩ := kq _ _ (hσ (q b))
      ⟨el p e, by simp [a], by simpa [hT] using congrArg (el p) c.symm⟩
  rw [IndepOn, show al p γ = (al p γ').comp (mp p q) from ringHom_ext_basisElement (by simp [eγ])]
  refine ((Indep.of_flat (flat_of_idem su fun a z => by simpa only [z, map_zero, mul_zero] using key a)).comp
    (f := semi (mp p q) f (by simp [sm, sm', eβ])) ⟨fun g => exists_desc (fun _ => rfl) su sf g fun x z => ?_, fun S => sf.forall.2⟩ _).2 k
  obtain ⟨e, a, b⟩ := kf x z
  simpa [← sm, a] using congrArg g b

end ArtinAllFields.SphereSpectrum.Pat.Der
