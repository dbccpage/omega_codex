import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.ModelSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.NormaliserComponents

open NumberField IsDedekindDomain RamanujanSelberg Matrix Topology SteinbergForms.Hasse

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open SteinbergRankThree.Statement (Adeles)
open SteinbergForms (Base Cyclic F M n ℓ Alg Mat trd reducedNorm₂)
variable [Base] {B A R : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [CommRing A] [Algebra F A] [CommRing R] [Algebra F R]

theorem exists_matrices (k : IsNorm M R (Cyclic.param B)) : Nonempty (B →ₐ[F] Mat R) := by
  obtain ⟨t, e⟩ := k
  obtain ⟨f, -⟩ := (pres B).exists_lift ((Pres.split R generates.pow_eq).twist generates t (by simpa)) generates.pos (bijective_lin B)
  exact ⟨((LinearMap.toMatrixAlgEquiv (Algebra.TensorProduct.basis R (Module.finBasisOfFinrankEq F M SteinbergForms.finrank_M))).toAlgHom.restrictScalars F).comp f⟩

theorem exists_inverse {e : A} (he : e * e = e) (θ : Alg B A →ₗ[A] Mat A) (mul : ∀ x y, θ (x * y) = θ x * θ y) (one : θ 1 = e • 1)
    (tr : ∀ x, (θ x).trace = e * trd x) : ∃ σ : Mat A →ₗ[A] Alg B A, (∀ x y, σ (x * y) = σ x * σ y) ∧ σ 1 = e • 1 ∧ (∀ x, θ (σ x) = e • x) ∧ ∀ x, σ (θ x) = e • x := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property ((LinearMap.mul A (Alg B A)).compr₂ trd)
    (((LinearMap.mul A (Mat A)).compr₂ (traceLinearMap _ A A)).compl₂ θ) fun f => (Alg.exists_eq_reducedTrace_mul f).imp fun c h => LinearMap.ext fun x => (h x).symm
  replace hσ (m x) : trd (σ m * x) = (m * θ x).trace := congr($hσ m x)
  have ext {x y : Alg B A} (h : ∀ z, trd (x * z) = trd (y * z)) : x = y := sub_eq_zero.1 (Alg.eq_zero_of_reducedTrace_mul fun d => by rw [sub_mul, map_sub, h, sub_self])
  have eθ (x) : e • θ x = θ x := by simpa [one] using (mul 1 x).symm
  have eσ (m) : e • σ m = σ m := ext fun z => by rw [smul_mul_assoc, ← mul_smul_comm, hσ, hσ, map_smul, eθ]
  have l (x) : σ (θ x) = e • x := ext fun z => by simp [hσ, ← mul, tr]
  let i : Mat A ≃ₗ[A] Alg B A := (stdBasis A _ _).equiv (Alg.basis B A) (Fintype.equivOfCardEq (by simp [sq]))
  have z : (1 - e) * e = 0 := by rw [sub_mul, he, one_mul, sub_self]
  have inj := OrzechProperty.injective_of_surjective_of_injective i.toLinearMap (σ + (1 - e) • i.toLinearMap) i.injective fun x =>
    ⟨e • θ x + (1 - e) • i.symm x, by
      have : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, z, mul_one, sub_zero]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, l, smul_add, smul_smul, he, mul_comm e, z, this]
      rw [← eσ, smul_smul, z]; simp [sub_smul]⟩
  have r (m) : θ (σ m) = e • m := inj (by
    rw [← eθ]; simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, l, smul_add, smul_smul, he, mul_comm e, z, zero_smul])
  refine ⟨σ, fun x y => ?_, by rw [← l, one, map_smul, eσ], r, l⟩
  rw [← eσ x, smul_mul_assoc, ← l, mul, r, r]; simp [eσ]

theorem det_emb (p : A →+* R) (ι : R →ₙ+* A) (h : ∀ x, p (ι x) = x) (h' : ∀ x, ι (p x) = ι 1 * x) (m : GL (Fin n) R) : (emb ι m).val.det = 1 + ι (m.val.det - 1) := by
  have v : (emb ι m).val = 1 + (m.val - 1).map ι := rfl
  obtain ⟨c, hc⟩ : ι 1 ∣ (emb ι m).val.det - 1 := by
    have (x : R) : Ideal.Quotient.mk (Ideal.span {ι 1}) (ι x) = 0 := (Ideal.Quotient.eq_zero_iff_dvd ..).2 ⟨ι x, by rw [← map_mul, one_mul]⟩
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, RingHom.map_det, v, map_add, show RingHom.mapMatrix _ ((m.val - 1).map ι) = 0 from Matrix.ext fun _ _ => this _]
    simp
  have := congrArg p hc
  rw [map_sub, RingHom.map_det, v, map_add, map_one, map_one, show p.mapMatrix ((m.val - 1).map ι) = m.val - 1 from Matrix.ext fun _ _ => h _, add_sub_cancel, map_mul, h, one_mul] at this
  rw [this, h', ← hc, add_sub_cancel]

open SteinbergForms.Away in
omit [SteinbergForms.Base] in
theorem s_away : St_away := by
  intro _ _ B _ _ _ S N _ _ hS _
  obtain ⟨ρ⟩ := exists_matrices (B := B) (isNorm_away.2 hS)
  have e : cut S 1 = adele (1 : SteinbergForms.Away S) := (Main.Top.adelic_analysis_basis_statement F).ext _ _ (((N.cut 1).1.trans (map_one _)).trans (arch_idem (S := S)).symm) fun v => by
    rw [(N.cut 1).2.1]; split_ifs with h; exacts [(ev_idem_of_mem h).symm, (ev_idem h).symm]
  have c (x) : adele (proj S x) = cut S 1 * x := by rw [adele_proj, e]
  have s (a x) : adele (proj S a * x) = a * adele x := by rw [map_mul, adele_proj, mul_right_comm, ← map_mul, one_mul, mul_comm]
  let Θ : Alg B (Ad F) →+* Mat (SteinbergForms.Away S) := Alg.lift (proj S) ρ.toRingHom fun a => (ρ.commutes a).trans (IsScalarTower.algebraMap_apply ..)
  have hΘ (a) : Θ (algebraMap _ _ a) = algebraMap _ _ (proj S a) := Alg.lift_algebraMap ..
  let θ : Alg B (Ad F) →ₗ[Ad F] Mat (Ad F) := ⟨⟨fun x => (Θ x).map adele, fun x y => by rw [map_add, Matrix.map_add _ (map_add _)]⟩,
    fun a x => by ext1; simp [Θ, s]⟩
  have mul (x y) : θ (x * y) = θ x * θ y := by change (Θ _).map _ = _; rw [map_mul, Matrix.map_mul]; rfl
  have one : θ 1 = cut S 1 • 1 := by ext1; simp [θ, e, one_apply, apply_ite adele]
  obtain ⟨σ, m, o, i⟩ := exists_inverse (by rw [← map_mul, one_mul]) θ mul one fun x => by
    rw [← c, ← SteinbergForms.trace_eq_reducedTrace₂ Θ _ hΘ]; exact (map_sum adele ..).symm
  have f (g : G F n) : off S g = emb adele (GeneralLinearGroup.map (proj S) g) := by
    ext a b : 2
    refine congrArg (_ + ·) (((N.cut _).2.2.trans (c _).symm).trans (congrArg adele ?_))
    simp [one_apply, apply_ite (proj S)]
  let r₁ : (Alg B (Ad F))ˣ →* G F n := (emb adele).comp (Units.map Θ.toMonoidHom)
  have v (x) : (r₁ x).val = 1 + θ (x.val - 1) := by change _ = 1 + (Θ _).map _; rw [map_sub, map_one]; rfl
  let r : (Alg B (Ad F))ˣ →* AwayPartTimesOrders n S := (r₁.codRestrict _ fun x => (N.off _).2.2.2 fun w hw => by
    ext a b : 2
    change pv w (_ + adele _) = _
    rw [map_add, show pv w (adele _) = 0 from ev_adele hw _]; simp [one_apply, apply_ite (pv w)]).prod ((ordersOn₂ S).comp SteinbergForms.unitReducedNorm)
  refine ⟨⟨θ, σ, ⟨mul, m⟩, ⟨one, o⟩, i⟩, r, fun x => ⟨v x, rfl⟩, ?_, fun (x : (Alg B (Ad F))ˣ) hx => funext fun w => ?_, fun z => ?_, fun δ => ?_⟩
  · have t : Continuous fun x : (Alg B (Ad F))ˣ => (r₁ x).val := by
      simp only [v]; exact continuous_const.add ((IsModuleTopology.continuous_of_linearMap θ).comp (Units.continuous_val.sub continuous_const))
    have d : Continuous (ordersOn₂ S) := ((IwahoriNormaliser.cont_nu (n := 1) S).comp IwahoriNormaliser.continuous_scalarMatrix₂).snd.congr fun z => congrArg (ordersOn₂ S) (Units.ext (by simp [scalarUnit_val_eq_smul_one]))
    exact ((Units.continuous_iff.2 ⟨t, (t.comp continuous_inv).congr fun x => congrArg Units.val (map_inv r₁ x)⟩).subtype_mk _).prodMk (d.comp (SteinbergForms.continuous_reducedNorm₃.units_map _))
  · let φ : Ad F →ₐ[F] w.1.adicCompletion F := ⟨pv w.1, fun _ => rfl⟩
    have : Alg.map (B := B) φ (cut S 1 • (x.val - 1)) = Alg.map φ (x.val - 1) := congrArg _ hx
    rw [Alg.map_smul, show φ (cut S 1) = 0 from ((N.cut 1).2.1 w).trans (ite_eq_left w.2), zero_smul, map_sub, map_one, eq_comm, sub_eq_zero] at this
    change Arcs.ordAt (φ (reducedNorm₂ (B := B) x.val)) = 0
    rw [← SteinbergForms.reducedNorm_map₃, this]; simp [Arcs.ordAt]
  · refine Prod.ext (Subtype.ext ((congrArg (emb adele) (Units.ext ((hΘ z).trans ?_))).trans (f _).symm)) (congrArg (ordersOn₂ S) (Units.ext ((SteinbergForms.reducedNorm_algebraMap₅ z.val).trans ?_)))
    · rw [map_scalarMatrix, scalarUnit_val_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl
    · simp [scalarUnit_val_eq_smul_one]
  · obtain ⟨γ, hγ⟩ := GeneralLinearGroup.det_surjective (n := Fin n) (Units.map SteinbergForms.baseReducedNorm δ)
    have : reducedNorm₂ (Alg.of (Ad F) δ.val) = (rat γ).val.det := (SteinbergForms.reducedNorm_of₂ _).trans ((congrArg _ congr(($hγ).val).symm).trans (RingHom.map_det ..))
    refine ⟨γ, ?_, congrArg (ordersOn₂ S) (Units.ext this)⟩
    rw [f]
    refine (det_emb _ _ proj_adele adele_proj _).trans (Eq.trans ?_ (det_emb _ _ proj_adele adele_proj _).symm)
    congr 3
    exact (SteinbergForms.det_eq_reducedNorm₂ Θ _ hΘ _).trans ((congrArg _ this).trans (RingHom.map_det ..))

end GeneralLinearForms.JacquetLanglandsSteinberg
