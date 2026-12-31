import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
noncomputable section
namespace ArtinAllFields.EF.Sh.OperatorProjectors
open CategoryTheory IsLocalRing Polynomial
open ArtinAllFields.OperatorCalculus hiding Cx
open HomologicalComplex hiding X eval
variable {A B C H H' : Type} {κ : Type*} [CommRing A] [CommRing B] [CommRing C] [AddCommGroup H] [Module C H] [AddCommGroup H'] [Module C H']
  (g : B →+* C) (j : ℤ) {Y Z P : ArtinAllFields.OperatorCalculus.Cx B}

def Faint (f : Module.End C H) : Prop := ∃ Q : C[X], aeval f Q = 0 ∧ ∀ θ, IsUnit θ → IsUnit (Q.eval θ)

theorem Faint.eq_zero {f : Module.End C H} (s : Faint f) {f' : Module.End C H'} (φ : H →ₗ[C] H') (c : ∀ h, φ (f h) = f' (φ h)) {θ : C} (u : IsUnit θ) {h}
    (e : f' (φ h) = θ • φ h) : φ h = 0 := by
  obtain ⟨Q, z, k⟩ := s
  rw [← (k θ u).smul_eq_zero, ← Module.End.aeval_apply_of_mem_apply_eq_smul e, ← aeval_map φ c, z]; simp

theorem Faint.onto {f : Module.End C H} (s : Faint f) {f' : Module.End C H'} (φ : H →ₗ[C] H') (su : Function.Surjective φ) (c : ∀ h, φ (f h) = f' (φ h)) : Faint f' :=
  s.imp fun Q k => ⟨LinearMap.ext (su.forall.2 fun h => by simp [← aeval_map φ c, k.1]), k.2⟩

variable {L : Type} [Field L] [IsLocalRing C] (k : C →+* L) [IsLocalHom k] in
theorem faint_of_fibre {Y : ArtinAllFields.OperatorCalculus.Cx C} {u r} (be : Betti u Y r) (un : IsUnit u) (bd : ∀ i > 0, Subsingleton (Y.X i)) {f : Y ⟶ Y} (z : hm k j f = 0) :
    Faint (homologyMap f j).hom := by
  obtain ⟨P, fr, min, ⟨e⟩⟩ := be.exists_minimal un ⟨0, bd⟩
  obtain ⟨_, _, -⟩ := fr j
  refine .onto (f := (homologyMap (e.hom ≫ f ≫ e.inv) j).hom) ?_ (homologyMap e.hom j).hom (e.toHomologyIso j).toLinearEquiv.surjective fun h => by
    rw [homologyMap_comp, homologyMap_comp]; exact (e.toHomologyIso j).toLinearEquiv.apply_symm_apply _
  replace z (h) : hm k j (e.hom ≫ f ≫ e.inv) h = 0 := by simp [homologyMapAt_comp, z]
  generalize e.hom ≫ f ≫ e.inv = t at z
  let _ := k.toAlgebra
  have d (a b) : ((tens k).cx.obj P).d a b = 0 := ModuleCat.hom_ext <|
    Mod.baseChange_zero (fun x m => by_contra fun n => m (.of_map k x (Ne.isUnit n))) (min a b)
  obtain ⟨q, -, ex, nq⟩ := exists_cls j _ (d j _)
  have b : (t.f j).hom.baseChange L = 0 := LinearMap.ext fun y => by
    obtain ⟨x, e⟩ := (ex _).1 ((nq ((tens k).cx.map t) y).trans (z _))
    rw [d] at e; exact e.symm
  refine .onto (f := (cyclesMap t j).hom) ⟨(t.f j).hom.charpoly, LinearMap.ext fun h => ?_, fun θ u => .of_map k _ ?_⟩ (P.homologyπ j).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance) fun h => congr($(homologyπ_naturality t j).hom h).symm
  · apply (ModuleCat.mono_iff_injective (P.iCycles j)).1 inferInstance
    exact (aeval_map (P.iCycles j).hom (f' := (t.f j).hom) (fun h => congr($(cyclesMap_i t j).hom h)) _ h).trans (by simp [LinearMap.aeval_self_charpoly])
  · rw [← eval_map_apply, ← show _ = (t.f j).hom.charpoly.map k from LinearMap.charpoly_baseChange _ L, b, LinearMap.charpoly_zero, eval_pow, eval_X]
    exact (u.map k).pow _

theorem faint_act {L : Type} [Field L] [IsLocalRing C] (k : C →+* L) [IsLocalHom k] (f : A →+* B) {Y : ArtinAllFields.OperatorCalculus.Cx A} {u r} (be : Betti u Y r) (un : IsUnit (g (f u)))
    (bd : ∀ i > 0, Subsingleton (Y.X i)) (T : κ → (Y ⟶ Y)) {w} (z : act (k.comp g) (fun a => hm ((k.comp g).comp f) j (T a)) w = 0) :
    Faint (act g (fun a => hm (g.comp f) j (T a)) w) := by
  let U (a) : End ((tens f).cx.obj Y) := (tens f).cx.map (T a)
  have q {C : Type} [CommRing C] (g : B →+* C) : ∃ e : HAt g j _ ≃ₗ[C] HAt (g.comp f) j Y,
      ∀ h, e (hr g j _ (FreeAlgebra.lift B U w) h) = act g (fun a => hm (g.comp f) j (T a)) w (e h) := by
    obtain ⟨e, c⟩ : Eqv (fun a => hm g j (U a)) fun a => hm (g.comp f) j (T a) := eqv_nat j (Tot.tens_comp f g).some T
    rw [← act_homologyMapAt]; exact ⟨e, act_map g e.1 c w⟩
  generalize FreeAlgebra.lift B U w = t at q
  obtain ⟨e, c⟩ := q g
  refine .onto (f := hr g j _ t) (faint_of_fibre j k ((be.coeff (tens f)).coeff (tens g)) un (fun i h => sub_tens g (sub_tens f (bd i h))) (f := (tens g).cx.map t) ?_) e.1 e.surjective c
  obtain ⟨e, c⟩ := q (k.comp g)
  obtain ⟨e', c'⟩ : Eqv (fun _ : Unit => hm k j ((tens g).cx.map t)) fun _ => hr (k.comp g) j _ t := eqv_nat j (Tot.tens_comp g k).some fun _ => t
  exact LinearMap.ext fun h => e'.map_eq_zero_iff.1 (e.map_eq_zero_iff.1 (by rw [c' (), c, z]; rfl))

theorem hm_comm_of_carries {f : Y ⟶ Z} {T : κ → _} {U} (c : Carries f T U) (k h) : hm g j f (hm g j (T k) h) = hm g j (U k) (hm g j f h) := by
  rw [← homologyMapAt_comp, c k, homologyMapAt_comp]

theorem exists_conn {i : P ⟶ Y} {r : Y ⟶ Z} (sp : CyclicPatchedModules.IsSplit i r) {t : κ → _} {T U} (ci : Carries i t T) (cr : Carries r T U) :
    ∃ δ : HAt g j Z →ₗ[C] HAt g (j + 1) P, Function.Exact (hm g j i) (hm g j r) ∧ Function.Exact (hm g j r) δ ∧ ∀ k h, δ (hm g j (U k) h) = hm g _ (t k) (δ h) := by
  obtain ⟨w, s⟩ := sp.coeff (tens g)
  have se : (ShortComplex.mk _ _ w).ShortExact := shortExact_of_degreewise_shortExact _ fun n => by
    obtain ⟨a, b, c, d, e⟩ := s n
    exact ShortComplex.Splitting.shortExact ⟨a, b, c, d, e⟩
  exact ⟨(se.δ j (j + 1) rfl).hom, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (se.homology_exact₂ j),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (se.homology_exact₃ j _ rfl), fun k h =>
    congr($(HomologySequence.δ_naturality (S₁ := .mk _ _ w) (S₂ := .mk _ _ w) ⟨_, _, _, carries_map (tens g).cx ci k, carries_map (tens g).cx cr k⟩ se se j (j + 1) rfl).hom h).symm⟩

theorem chase (φ : A →+* C) {P Y Z P' Y' : ArtinAllFields.OperatorCalculus.Cx A} {i : P ⟶ Y} {r : Y ⟶ Z} {i' : P' ⟶ Y'} {r' : Y' ⟶ Z} (sp : CyclicPatchedModules.IsSplit i r) (sp' : CyclicPatchedModules.IsSplit i' r')
    {t : κ → _} {T U t' T'} (ci : Carries i t T) (cr : Carries r T U) (ci' : Carries i' t' T') (cr' : Carries r' T' U) {w}
    (s : Faint (act g (fun k => hm φ j (t k)) w)) (s' : Faint (act g (fun k => hm φ (j + 1) (t' k)) w)) {θ a : C} (u : IsUnit θ) {c}
    (e : act g (fun k => hm φ j (T k)) w c = θ • c) (kill : ∀ h, a • act g (fun k => hm φ j (T' k)) w h = 0) : a • c = 0 := by
  obtain ⟨-, ex, -⟩ := exists_conn φ j sp ci cr
  obtain ⟨δ, -, ex', n⟩ := exists_conn φ j sp' ci' cr'
  have er := act_map g _ (hm_comm_of_carries φ j cr) w c
  rw [e, map_smul] at er
  obtain ⟨h, eh⟩ := (ex' (hm φ j r c)).1 (s'.eq_zero .id (fun _ => rfl) u (h := δ (hm φ j r c)) (by rw [LinearMap.id_apply, ← act_map g δ n, ← er, map_smul]))
  obtain ⟨x, ex⟩ := (ex (a • c)).1 (by
    rw [← u.smul_eq_zero, map_smul, smul_comm, er, ← eh, ← act_map g _ (hm_comm_of_carries φ j cr'), ← map_smul, kill, map_zero])
  rw [← ex]
  exact s.eq_zero _ (act_map g _ (hm_comm_of_carries φ j ci) w) u (by rw [ex, map_smul, e, smul_comm])

end ArtinAllFields.EF.Sh.OperatorProjectors
