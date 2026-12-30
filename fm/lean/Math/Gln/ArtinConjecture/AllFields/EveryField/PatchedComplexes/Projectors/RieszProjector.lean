import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
noncomputable section
namespace ArtinAllFields.EF.Sh.OperatorProjectors
open CategoryTheory IsLocalRing Polynomial
open ArtinAllFields.OperatorCalculus hiding Cx
open HomologicalComplex hiding X eval
variable {A B C H H' : Type} {κ : Type*} [CommRing A] [CommRing B] [CommRing C] [AddCommGroup H] [Module C H] [AddCommGroup H'] [Module C H']
  (g : B →+* C) {j : ℤ} {Y Z P : ArtinAllFields.OperatorCalculus.Cx B} {I : Ideal B} {a : κ → Module.End C H} {a' : κ → Module.End C H'}

structure Cut (a : κ → Module.End C H) (z : κ) (Q : B[X]) (I : Ideal B) (v : FreeAlgebra B κ → B) (c : H) : Prop where
  ann : ∀ r : C, r • c = 0 ↔ r ∈ I.map g
  span : ∀ h, ∃ r : C, aeval (a z) (Q.map g) h = r • c
  val : ∀ w, aeval (a z) (Q.map g) (act g a w c) = g (v w) • c
  eigen : ∃ ζ, IsUnit ζ ∧ a z c = g ζ • c
  fix : ∀ ζ h, IsUnit ζ → a z h = g ζ • h → aeval (a z) (Q.map g) h = h

variable {g} in
theorem Eqv.cut {z Q v} : Eqv a a' → (∃ c, Cut g a z Q I v c) → ∃ c, Cut g a' z Q I v c := by
  rintro ⟨e, m⟩ ⟨c, k⟩
  have q (h) : aeval (a' z) (Q.map g) (e h) = e (aeval (a z) (Q.map g) h) := (aeval_map e.1 (m z) _ h).symm
  have t (w h) : act g a' w (e h) = e (act g a w h) := (act_map g e.1 m w h).symm
  refine ⟨e c, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e.surjective.forall, t, q, ← m, ← e.map_smul, e.injective.eq_iff, e.map_eq_zero_iff]
  exacts [k.1, k.2, k.3, k.4, k.5]

theorem exists_val {ε : P.X j →ₗ[B] B ⧸ I} (su : Function.Surjective ε) (ex : Function.Exact (P.d (j - 1) j).hom ε) (f : P ⟶ P) :
    ∃ b : B, ∀ y, ε ((f.f j).hom y) = b • ε y := by
  obtain ⟨o, ho⟩ := su 1
  have s (x : B ⧸ I) : ∃ b : B, x = b • 1 := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨b, Algebra.algebraMap_eq_smul_one (A := B ⧸ I) b⟩
  refine (s (ε ((f.f j).hom o))).imp fun b hb y => ?_
  obtain ⟨r, hr⟩ := s (ε y)
  obtain ⟨x, hx⟩ := (ex (y - r • o)).1 (by simp [ho, hr])
  have : ε ((P.d _ j).hom _) = ε ((f.f j).hom ((P.d _ j).hom x)) := congr(ε ($(f.comm (j - 1) j).hom x))
  rw [ex.apply_apply_eq_zero, hx, map_sub, map_sub, eq_comm, sub_eq_zero] at this
  rw [this, map_smul, map_smul, hb, hr, smul_comm]

theorem exists_top {ε : P.X j →ₗ[B] B ⧸ I} (su : Function.Surjective ε) (ex : Function.Exact (P.d (j - 1) j).hom ε) (ab : Subsingleton (P.X (j + 1))) :
    ∃ c : HAt g j P, (∀ r : C, r • c = 0 ↔ r ∈ I.map g) ∧ (∀ h, ∃ r : C, h = r • c) ∧
      ∀ (f : P ⟶ P) (b : B), (∀ y, ε ((f.f j).hom y) = b • ε y) → ∀ h, hm g j f h = g b • h := by
  let _ := g.toAlgebra
  have := sub_tens g ab
  obtain ⟨q, sq, eq, nq⟩ : ∃ q : TensorProduct B C (P.X j) →ₗ[C] HAt g j P, Function.Surjective q ∧ Function.Exact ((P.d (j - 1) j).hom.baseChange C) q ∧
      ∀ (f : P ⟶ P) y, q ((f.f j).hom.baseChange C y) = hm g j f (q y) := by
    obtain ⟨q, a, b, c⟩ := exists_cls j ((tens g).cx.obj P) ((ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _)
    exact ⟨q, a, b, fun f => c ((tens g).cx.map f)⟩
  have ex' : Function.Exact ((P.d (j - 1) j).hom.baseChange C) (ε.baseChange C) := lTensor_exact C ex su
  have e : (C ⧸ I.map g) ≃ₗ[C] HAt g j P := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I).toLinearEquiv ≪≫ₗ
    (ex'.linearEquivOfSurjective (LinearMap.lTensor_surjective C su)).symm ≪≫ₗ eq.linearEquivOfSurjective sq
  have k (r : C) : r • e 1 = e (Ideal.Quotient.mk _ r) := by rw [← map_smul, ← Algebra.algebraMap_eq_smul_one]; rfl
  refine ⟨e 1, fun r => by rw [k, e.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem],
    (e.surjective.comp Ideal.Quotient.mk_surjective).forall.2 fun r => ⟨r, (k r).symm⟩, fun f b h => sq.forall.2 fun y => ?_⟩
  rw [← nq, ← map_smul, ← sub_eq_zero, ← map_sub, eq, ← ex', map_sub, sub_eq_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show ε ∘ₗ (f.f j).hom = b • ε from LinearMap.ext h, LinearMap.baseChange_smul, map_smul]
  exact (algebraMap_smul C b (ε.baseChange C y)).symm

variable (j) in
theorem exists_monic [IsNoetherianRing B] {u r} (be : Betti u Z r) (z : End Z) :
    ∃ V : B[X], V.Monic ∧ ∀ {C : Type} [CommRing C] (g : B →+* C), IsUnit (g u) → aeval (hr g j Z z) (V.map g) = 0 := by
  obtain ⟨V, k, m, h⟩ := be.integral z j
  refine ⟨V, m, fun {C} _ g un => ?_⟩
  have : hr g j Z (u ^ k • aeval z V) = 0 := congrArg ModuleCat.Hom.hom <| Mod.homologyMap_null <| (tens g).rankAt (x := .id C) <|
    h.of_ker (fun a (e : a = 0) => by rw [e, map_zero]) fun _ e => e.map g
  rwa [Algebra.smul_def, map_mul, hr_algebraMap₂, hr_aeval_eq_aeval_map, map_pow, ((un.pow k).map _).mul_right_eq_zero] at this

theorem drazin_fix {f : Module.End C H} {V q : B[X]} (z : aeval f (V.map g) = 0) (d : Mod.Drazin V q) (ζ h) (un : IsUnit ζ) (e : f h = g ζ • h) :
    aeval f ((q * X).map g) h = h := by
  obtain ⟨i, hi⟩ := un.exists_left_inv
  have c := (d.2 (Polynomial.C i)).map (evalRingHom ζ)
  simp only [coe_evalRingHom, eval_sub, eval_one, eval_mul, eval_C, eval_X, ← mul_assoc, hi, one_mul, sub_sub_cancel] at c
  obtain ⟨k, hk⟩ : V.eval ζ ∣ (q * X).eval ζ - 1 := c.of_mul_right_left.dvd_of_dvd_mul_left ((eval_dvd d.1).trans (dvd_of_eq (by simp; ring)))
  rw [aeval_eigen g e, sub_eq_iff_eq_add.1 hk, mul_comm, map_add, map_mul, add_smul, mul_smul, ← aeval_eigen g e, z]
  simp

theorem drazin_kill [IsNoetherianRing B] {J : Ideal B} [∀ i, IsAdicComplete J (Z.X i)] {z : Z ⟶ Z} (m : Model J z) {V q : B[X]}
    (k : aeval (hm g j z) (V.map g) = 0) (d : Mod.Drazin V q) (h) (e : hm g j m.π h = 0) : aeval (hm g j z) ((q * X).map g) h = 0 := by
  obtain ⟨co, -, nil⟩ := (Mod.serves_iff m.ι m.π z).1 ⟨m.comm, m.inv, m.nil⟩
  obtain ⟨y, hy⟩ := (nil.mul (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton B (Mod.cl z) (p := q))
    ((Commute.refl _).sub_left (co.mul_left (.refl _))))).exists_inv
  obtain ⟨y, rfl⟩ := Mod.cl_surj y
  rw [show aeval (Mod.cl z) q = _ from aeval_algHom_apply Mod.clHom (End.of z) q] at hy
  have down {a b : End Z} (h : Mod.clHom a = Mod.clHom b) : hr g j Z a = hr g j Z b := homologyMapAt_eq_of_homotopic g j (Mod.cl_eq.1 h)
  have i : hr g j Z (End.of y * (1 - (End.of z - End.of (m.π ≫ m.ι) * End.of z) * aeval (End.of z) q)) = hr g j Z 1 := 
    down (by simp only [map_mul, map_sub, map_one]; exact hy)
  have c : hr g j Z (End.of (m.π ≫ m.ι) * End.of z) = hr g j Z (End.of z * End.of (m.π ≫ m.ι)) := homologyMapAt_eq_of_homotopic g j m.comm
  replace e : hr g j Z (End.of (m.π ≫ m.ι)) h = 0 := (homologyMapAt_comp ..).trans (by rw [e, map_zero])
  simp only [map_mul, map_sub, map_one, hr_aeval_eq_aeval_map] at i c
  rw [show hm g j z = hr g j Z (End.of z) from rfl] at k ⊢
  generalize hr g j Z (End.of z) = f at *
  generalize hr g j Z (End.of (m.π ≫ m.ι)) = π at *
  have a := aeval_map π (f := f) (f' := f) (fun h => congr($c h)) ((q * X).map g) h
  have b := aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.map_dvd g (d.1.trans (⟨X, by ring⟩ : _ ∣ X * q * (q * X) - q * X))) k
  generalize q * X = Q at a b ⊢
  replace b : f (aeval f (q.map g) (aeval f (Q.map g) h)) = aeval f (Q.map g) h := by simpa [sub_eq_zero] using congr($b h)
  simpa [b, a, e] using congr($i (aeval f (Q.map g) h)).symm

theorem model_cut [IsNoetherianRing B] [IsLocalRing B] {J : Ideal B} (_ : ∀ i, IsAdicComplete J (Z.X i)) (T : κ → (Z ⟶ Z)) (z : κ) (m : Model J (T z))
    {ε : m.P.X j →ₗ[B] B ⧸ I} (su : Function.Surjective ε) (ex : Function.Exact (m.P.d (j - 1) j).hom ε) (ab : Subsingleton (m.P.X (j + 1)))
    {t : κ → B} (ht : ∀ k y, ε (((m.ι ≫ T k ≫ m.π).f j).hom y) = t k • ε y) {u r} (be : Betti u Z r) :
    ∃ (v : FreeAlgebra B κ → B) (V : B[X]), (∀ k, v (.ι B k) = t k) ∧ V.Monic ∧ ∀ q, Mod.Drazin V q → ∀ (C : Type) [CommRing C] (g : B →+* C), IsUnit (g u) →
      ∃ c, Cut g (fun k => hm g j (T k)) z (q * X) I v c := by
  have (w : FreeAlgebra B κ) : ∃ b, (∀ k, w = .ι B k → b = t k) ∧ ∀ y, ε (((m.ι ≫ (FreeAlgebra.lift B (fun k => End.of (T k)) w).asHom ≫ m.π).f j).hom y) = b • ε y := by
    by_cases h : ∃ k, w = .ι B k
    · obtain ⟨k, rfl⟩ := h
      rw [FreeAlgebra.lift_ι_apply]
      exact ⟨t k, fun _ e => congrArg t (FreeAlgebra.ι_injective e), ht k⟩
    · exact (exists_val su ex _).imp fun _ e => ⟨fun k e => (h ⟨k, e⟩).elim, e⟩
  choose v vt hv using this
  obtain ⟨V, mo, hV⟩ := exists_monic j be (T z)
  refine ⟨v, V, fun k => vt _ k rfl, mo, fun q d C _ g un => ?_⟩
  obtain ⟨c, ann, sp, sc⟩ := exists_top g su ex ab
  have ret (h) : hm g j m.π (hm g j m.ι h) = h := by rw [← homologyMapAt_comp, m.ι_π, homologyMapAt_id]
  have ez := sc _ _ (ht z)
  have ei : ∃ ζ, IsUnit ζ ∧ hm g j (T z) (hm g j m.ι c) = g ζ • hm g j m.ι c := by
    obtain ⟨e, he⟩ := m.inv
    obtain ⟨b, hb⟩ := exists_val su ex e.inv
    rcases isUnit_or_isUnit_one_sub_self (b * t z) with h | h
    · refine ⟨t z, isUnit_of_mul_isUnit_right h, ?_⟩
      rw [← map_smul, ← ez]
      simpa only [homologyMapAt_comp, ret] using congr($(homologyMapAt_eq_of_homotopic g j m.comm) (hm g j m.ι c)).symm
    · have := congr($(homologyMapAt_eq_of_homotopic g j ⟨e.homotopyHomInvId⟩) c)
      rw [homologyMapAt_comp, homologyMapAt_id, he, ez, sc _ _ hb] at this
      have : c = 0 := (h.map g).smul_eq_zero.1 (by simp [sub_smul, mul_smul, this])
      exact ⟨1, isUnit_one, by simp [this]⟩
  have fix := drazin_fix g (f := hm g j (T z)) (hV g un) d
  have key (h) : aeval (hm g j (T z)) ((q * X).map g) h = hm g j m.ι (hm g j m.π h) := by
    have := drazin_kill g m (hV g un) d (h - hm g j m.ι (hm g j m.π h)) (by rw [map_sub, ret, sub_self])
    obtain ⟨r, e⟩ := sp (hm g j m.π h)
    obtain ⟨ζ, a, b⟩ := ei
    rw [map_sub, sub_eq_zero] at this
    rw [this, e, map_smul, map_smul, fix ζ _ a b]
  refine ⟨hm g j m.ι c, fun r => ?_, fun h => (sp (hm g j m.π h)).imp fun r e => by rw [key, e, map_smul], fun w => ?_, ei, fix⟩
  · rw [← ann, ← map_smul, map_eq_zero_iff _ (Function.LeftInverse.injective ret)]
  · rw [key, ← map_smul, ← sc _ _ (hv w), homologyMapAt_comp, homologyMapAt_comp]
    exact congr(hm g j m.ι (hm g j m.π ($(act_homologyMapAt g j (fun k => End.of (T k)) w) _)))

theorem exists_cut [ArtinSoluble.CA.IsCNL B] {f : A →+* B} {Y : ArtinAllFields.OperatorCalculus.Cx A} (T : κ → (Y ⟶ Y)) (z : κ) {t} (df : Defines f (maximalIdeal B) (T z) j I t) {u r} (be : Betti u Y r) :
    ∃ (v : FreeAlgebra B κ → B) (V : B[X]), (∀ k, v (.ι B k) = t (T k)) ∧ V.Monic ∧ ∀ q, Mod.Drazin V q → ∀ (C : Type) [CommRing C] (g : B →+* C), IsUnit (g (f u)) →
      ∃ c, Cut g (fun k => hm (g.comp f) j (T k)) z (q * X) I v c := by
  obtain ⟨m, min⟩ := exists_summand (df _ (residue B) ⟨1, (pow_one _).trans (Ideal.map_quotient_self _)⟩).1.riesz
  obtain ⟨ε, tp⟩ := df.top m min
  obtain ⟨v, V, a, b, c⟩ := model_cut (Z := (hat f).cx.obj Y) (J := maximalIdeal B) inferInstance (fun k => (hat f).cx.map (T k)) z m tp.surj tp.exact (tp.above _ (by omega))
    (fun k => tp.val (T k)) (be.coeff (hat f))
  exact ⟨v, V, a, b, fun q d C _ g un => ((eqv_compl g j (be.coeff (tens f)) un fun k => (tens f).cx.map (T k)).symm.trans
    (eqv_nat j (Tot.tens_comp f g).some T)).cut (c q d C g un)⟩

end ArtinAllFields.EF.Sh.OperatorProjectors
