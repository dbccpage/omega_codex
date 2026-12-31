import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CharacterPartDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.NullEntries
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.MinimalComplexes
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex
open CategoryTheory IsLocalRing Function
open ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.OperatorCalculus (Htpy tens)
variable {B B' H : Type} {Ω : Type*} [CommRing B] [CommRing B'] [CommRing H] {X Y Y' : OrdinaryComplexParts B Ω} {e : Ω →₀ B} {𝔐 : Set Ω} {θ : Ω → B}
  {P P' : CyclicPatchedModules.Cx B} {i j : ℤ} {f : B →+* B'} {I : Ideal B}

theorem linearCombination_emap (f : B →+* B') (θ : Ω → B) (e) : Finsupp.linearCombination B' (f ∘ θ) (emap f e) = f (Finsupp.linearCombination B θ e) := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum]

theorem extendedMap_comp (f : B →+* B') (g : B' →+* H) (e : Ω →₀ B) : emap g (emap f e) = emap (g.comp f) e := Finsupp.ext fun _ => rfl

theorem Unital.map (h : Unital 𝔐 θ e) (f : B →+* B') : Unital 𝔐 (f ∘ θ) (emap f e) :=
  ⟨fun T m => h.supp T (Finsupp.support_mapRange m), linearCombination_emap f θ e ▸ h.unit.map f⟩

namespace OrdinaryComplexParts
theorem cyc_bot {x} : x ∈ cyc P ⊥ i ↔ dif P i (i + 1) x = 0 := by simp [cyc]
theorem mem_boundaries_bot_iff₄ {x} : x ∈ boundary₂ P ⊥ i ↔ ∃ y, dif P (i - 1) i y = x := by simp [boundary₂]

def up (f : B →+* B') (P : CyclicPatchedModules.Cx B) (i) : P.X i →ₛₗ[f] ((tens f).cx.obj P).X i :=
  letI := f.toAlgebra
  ⟨(TensorProduct.mk B B' (P.X i) 1).toAddHom, fun a x => ((TensorProduct.mk B B' (P.X i) 1).map_smul a x).trans (algebraMap_smul B' a _).symm⟩

theorem cent_tens_apply_up (g : P.X i →ₗ[B] P'.X j) (x) : coefficientEntry (tens f) g (up f P i x) = up f P' j (g x) := rfl
theorem dif_up (x) : dif _ i j (up f P i x) = up f P j (dif P i j x) := rfl

theorem up_ind (N : Submodule B' (((tens f).cx.obj P).X i)) (h : ∀ x, up f P i x ∈ N) (x) : x ∈ N := by
  let := f.toAlgebra
  refine TensorProduct.induction_on (R := B) (M := B') (N := P.X i) (motive := fun x => N.carrier x) x N.zero_mem (fun a x => ?_) fun _ _ => N.add_mem
  rw [← mul_one a]; exact N.smul_mem a (h x)

theorem up_ext {M : Type} [AddCommGroup M] [Module B' M] {u v : ((tens f).cx.obj P).X i →ₗ[B'] M} (h : ∀ x, u (up f P i x) = v (up f P i x)) : u = v :=
  LinearMap.ext (up_ind (LinearMap.eqLocus u v) h)

theorem up_mem {J : Ideal B'} (l : I ≤ J.comap f) {x} (h : x ∈ I • (⊤ : Submodule B (P.X i))) : up f P i x ∈ J • (⊤ : Submodule B' _) :=
  Submodule.smul_induction_on h (fun a m x _ => by rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem_smul (l m) trivial) fun _ _ a b => by
    rw [map_add]; exact add_mem a b

theorem up_small (l : I ≤ RingHom.ker f) {x} (h : x ∈ I • (⊤ : Submodule B (P.X i))) : up f P i x = 0 := by
  simpa only [Submodule.bot_smul, Submodule.mem_bot] using up_mem (J := ⊥) l h

theorem exists_form (f : B →+* B') (ε : P.X j →ₗ[B] B) (h : ∀ z ∈ boundary₂ P ⊥ j, f (ε z) = 0) :
    ∃ l : ((tens f).cx.obj P).X j →ₗ[B'] B', (∀ x, l (up f P j x) = f (ε x)) ∧ ∀ z ∈ boundary₂ _ ⊥ j, l z = 0 := by
  obtain ⟨l, k⟩ : ∃ l : ((tens f).cx.obj P).X j →ₗ[B'] B', ∀ x, l (up f P j x) = f (ε x) :=
    letI := f.toAlgebra
    ⟨(Algebra.linearMap B B' ∘ₗ ε).liftBaseChange B', fun x => one_mul (f (ε x))⟩
  refine ⟨l, k, fun z m => ?_⟩
  obtain ⟨z, rfl⟩ := mem_boundaries_bot_iff₄.1 m
  exact up_ind (LinearMap.ker (l ∘ₗ dif _ (j - 1) j)) (fun x => (k _).trans (h _ (mem_boundaries_bot_iff₄.2 ⟨x, rfl⟩))) z

theorem act_eq (X : OrdinaryComplexParts B Ω) (e) : X.act e = ∑ T ∈ e.support, e T • X.op T := rfl
theorem act_single (X : OrdinaryComplexParts B Ω) (T) : X.act (.single T 1) = X.op T := by simp [act]

theorem act_apply (X : OrdinaryComplexParts B Ω) (e x) : ((X.act e).f i).hom x = ∑ T ∈ e.support, e T • ((X.op T).f i).hom x :=
  map_sum (AddMonoidHom.mk' (fun g : X.X ⟶ X.X => (g.f i).hom x) fun _ _ => rfl) (fun T => e T • X.op T) e.support

theorem act_baseChange (X : OrdinaryComplexParts B Ω) (f : B →+* B') (e) : (X.bc f).act (emap f e) = (tens f).cx.map (X.act e) := by
  rw [act, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), act_eq, Functor.map_sum]
  exact Finset.sum_congr rfl fun _ _ => (cx_smul _ _ _).symm

theorem homotopic_tens_map {a b : P ⟶ P'} (h : Htpy a b) (f : B →+* B') : Htpy ((tens f).cx.map a) ((tens f).cx.map b) := ⟨(tens f).F.mapHomotopy h.some⟩

theorem Eqv.refl : X.Eqv X := InductionComplexes.Eqv.refl
theorem Eqv.symm (h : X.Eqv Y) : Y.Eqv X := InductionComplexes.Eqv.symm h
theorem Eqv.trans : X.Eqv Y → Y.Eqv Y' → X.Eqv Y'
  | ⟨e, a, b⟩, ⟨e', a', b'⟩ => ⟨e.trans e', fun T => InductionComplexes.paste (a T) (a' T), fun T => InductionComplexes.paste (b' T) (b T)⟩

theorem Eqv.bc (h : X.Eqv Y) (f : B →+* B') : (X.bc f).Eqv (Y.bc f) := by
  obtain ⟨e, a, b⟩ := h
  have a T := homotopic_tens_map (a T) f
  have b T := homotopic_tens_map (b T) f
  simp only [Functor.map_comp] at a b
  exact ⟨(tens f).F.mapHomotopyEquiv e, a, b⟩

theorem Eqv.act (h : X.Eqv Y) : ∃ a b, Htpy (a ≫ b) (𝟙 X.X) ∧ ∀ z, Htpy (Y.act z) (b ≫ X.act z ≫ a) := by
  obtain ⟨e, a, -⟩ := h
  have b : Htpy _ _ := ⟨e.homotopyInvHomId⟩
  refine ⟨e.hom, e.inv, ⟨e.homotopyHomInvId⟩, fun z => ?_⟩
  simp only [InductionComplexes.htpy_iff, Functor.map_comp, CategoryTheory.Functor.map_id] at a b ⊢
  simp only [act_eq, Functor.map_sum, Functor.map_smul, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, a, reassoc_of% b]

theorem Eqv.retract (h : X.Eqv Y) {ι : P ⟶ X.X} {π} (u : Htpy (ι ≫ π) (𝟙 _)) (v : Htpy (π ≫ ι) (X.act e)) :
    ∃ ι' π', Htpy (ι' ≫ π') (𝟙 P) ∧ Htpy (π' ≫ ι') (Y.act e) ∧ ∀ z, Htpy (ι' ≫ Y.act z ≫ π') (ι ≫ X.act z ≫ π) := by
  obtain ⟨a, b, k, l⟩ := h.act
  refine ⟨ι ≫ a, b ≫ π, ?_⟩
  simp only [InductionComplexes.htpy_iff, Functor.map_comp, CategoryTheory.Functor.map_id] at u v k l ⊢
  simp only [l, Category.assoc, reassoc_of% k, u, reassoc_of% v, implies_true, and_self]

theorem Absent.eqv (a : X.Absent 𝔐 θ) (h : X.Eqv Y) : Y.Absent 𝔐 θ := by
  obtain ⟨z, u, k⟩ := a
  obtain ⟨a, b, -, l⟩ := h.act
  exact ⟨z, u, fun j => by simp [(l z).some.homologyMap_eq, HomologicalComplex.homologyMap_comp, k]⟩

theorem exists_cancel (f : B →+* B') (g : B' →+* H) : ∃ E : ∀ P : CyclicPatchedModules.Cx B, (tens g).cx.obj ((tens f).cx.obj P) ≅ (tens (g.comp f)).cx.obj P,
    ∀ (P P' : CyclicPatchedModules.Cx B) i j (u : P.X i →ₗ[B] P'.X j) x, ((E P').hom.f j).hom (coefficientEntry (tens g) (coefficientEntry (tens f) u) x) = coefficientEntry (tens (g.comp f)) u (((E P).hom.f i).hom x) := by
  algebraize [f, g, g.comp f]
  have k (M N : ModuleCat.{0} B) (u : M →ₗ[B] N) : (TensorProduct.AlgebraTensorModule.cancelBaseChange B B' H H N).toLinearMap ∘ₗ (u.baseChange B').baseChange H =
      u.baseChange H ∘ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange B B' H H M).toLinearMap := by ext; simp
  exact ⟨fun P => HomologicalComplex.Hom.isoOfComponents (fun i => (TensorProduct.AlgebraTensorModule.cancelBaseChange B B' H H (P.X i)).toModuleIso)
    fun i j _ => ModuleCat.hom_ext (k _ _ (P.d i j).hom).symm, fun _ _ _ _ u => LinearMap.congr_fun (k _ _ u)⟩

theorem baseChange_baseChange₂ (X : OrdinaryComplexParts B Ω) (f : B →+* B') (g : B' →+* H) : ((X.bc f).bc g).Eqv (X.bc (g.comp f)) :=
  let ⟨E, k⟩ := exists_cancel f g
  InductionComplexes.Eqv.iso (E X.X) fun T => HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext (k _ _ i i ((X.op T).f i).hom))

theorem IsTr.bc {c γ} (h : IsTr X Y 𝔐 c γ) (f : B →+* B') : IsTr (X.bc f) (Y.bc f) 𝔐 c (coefficientGradedMap (tens f) γ) :=
  ⟨h.ch.coeff _ Ideal.map_bot.le, fun T m => (h.inter T m).coeff _ Ideal.map_bot.le⟩

theorem inv_hom (a : P ≅ P') (i x) : (a.inv.f i).hom ((a.hom.f i).hom x) = x := congrArg (fun f => (f.f i).hom x) a.hom_inv_id
theorem hom_inv (a : P ≅ P') (i x) : (a.hom.f i).hom ((a.inv.f i).hom x) = x := inv_hom a.symm i x

theorem Sees.iso {X' : OrdinaryComplexParts B Ω} {c γ} {γ' : CyclicPatchedModules.Mat X'.X Y'.X} (h : Sees X Y 𝔐 θ j c γ) (a : X.X ≅ X'.X) (b : Y.X ≅ Y'.X)
    (ha : ∀ T i x, ((X'.op T).f i).hom x = (a.hom.f i).hom (((X.op T).f i).hom ((a.inv.f i).hom x)))
    (hb : ∀ T i x, ((Y'.op T).f i).hom x = (b.hom.f i).hom (((Y.op T).f i).hom ((b.inv.f i).hom x)))
    (hγ : ∀ i j x, γ' i j x = (b.hom.f j).hom (γ i j ((a.inv.f i).hom x))) : Sees X' Y' 𝔐 θ j c γ' := by
  obtain ⟨i, l, y, cy, ε, co, k⟩ := h.ex
  refine ⟨⟨((isCh_zero_mat b.hom).comp (k := c) (h.ch.comp (k := c) (isCh_zero_mat a.inv))).congr fun i j l => ?_, fun T m => inter_iff.2 fun i j l => ?_⟩,
    i, l, _, hom_cyc a.hom cy, ε ∘ₗ (b.inv.f j).hom, fun z m => co _ (hom_apply_mem_boundaries₃ b.inv m), by simpa [hb, hγ, inv_hom] using k⟩
  · rw [mat_comp_at _ _ l, comp_mat_at]; exact LinearMap.ext (hγ i j)
  · refine Compression₂.mem_eq (Compression₂.post b.hom (Compression₂.pre a.inv ((h.inter T m).entry i j))) (LinearMap.ext fun x => ?_)
    simp [ha, hb, hγ, inv_hom]

theorem seesAt_comp (f : B →+* B') (g : B' →+* H) {θ c γ} :
    SeesAt (X.bc f) (Y.bc f) 𝔐 g θ j c (coefficientGradedMap (tens f) γ) ↔ SeesAt X Y 𝔐 (g.comp f) θ j c γ := by
  obtain ⟨E, k⟩ := exists_cancel f g
  have a (P P' i j u x) := ((k P P' i j u _).trans (congrArg _ (hom_inv _ _ x))).symm
  have b (P P' i j u x) := (inv_hom _ _ _).symm.trans (congrArg ((E P').inv.f j).hom (k P P' i j u x))
  exact ⟨fun h => h.iso (E _) (E _) (fun T i => a _ _ i i ((X.op T).f i).hom) (fun T i => a _ _ i i ((Y.op T).f i).hom) fun i j => a _ _ i j (γ i j),
    fun h => h.iso (E _).symm (E _).symm (fun T i => b _ _ i i ((X.op T).f i).hom) (fun T i => b _ _ i i ((Y.op T).f i).hom) fun i j => b _ _ i j (γ i j)⟩

variable [IsLocalRing B]

theorem Part.part_homotopic_baseChange (m : X.Part e) (f : B →+* B') :
    Htpy ((tens f).cx.map m.ι ≫ (tens f).cx.map m.π) (𝟙 _) ∧ Htpy ((tens f).cx.map m.π ≫ (tens f).cx.map m.ι) ((X.bc f).act (emap f e)) := by
  rw [act_baseChange, ← Functor.map_comp, ← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  exact ⟨OrdinaryComplexParts.homotopic_tens_map m.ιπ f, OrdinaryComplexParts.homotopic_tens_map m.πι f⟩

def Part.bc [IsLocalRing B'] (m : X.Part e) (f : B →+* B') [IsLocalHom f] : (X.bc f).Part (emap f e) where
  P := (tens f).cx.obj m.P
  ι := (tens f).cx.map m.ι
  π := (tens f).cx.map m.π
  ff i := by
    let := f.toAlgebra
    obtain ⟨_, _⟩ := m.ff i
    exact ⟨inferInstanceAs (Module.Finite B' (TensorProduct B B' (m.P.X i))), inferInstanceAs (Module.Free B' (TensorProduct B B' (m.P.X i)))⟩
  min i j := by
    rintro _ ⟨x, rfl⟩
    exact up_ind (Submodule.comap (dif _ i j) (maximalIdeal B' • ⊤)) (fun x => up_mem (map_nonunit f) (m.min i j ⟨x, rfl⟩)) x
  ιπ := (m.part_homotopic_baseChange f).1
  πι := (m.part_homotopic_baseChange f).2

theorem Prim.eqv (a : X.Prim 𝔐 θ e) (h : X.Eqv Y) : Y.Prim 𝔐 θ e := by
  obtain ⟨m, k⟩ := a
  obtain ⟨ι, π, a, b, c⟩ := h.retract m.ιπ m.πι
  refine ⟨⟨m.P, ι, π, m.ff, m.min, a, b⟩, fun z u => ?_⟩
  have := k z u
  have := fun i => (m.ff i).1
  have := fun i => (m.ff i).2
  refine ArtinAllFields.OperatorCalculus.Mod.isIso_of_minimal m.min m.min (ι ≫ Y.act z ≫ π) ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, (homotopic_tens_map (c z) _).some.homologyMap_eq]; infer_instance

theorem Prim.bc [IsLocalRing B'] (a : X.Prim 𝔐 θ e) (su : Surjective f) : (X.bc f).Prim 𝔐 (f ∘ θ) (emap f e) := by
  have := su.isLocalHom
  obtain ⟨m, k⟩ := a
  refine ⟨m.bc f, fun z u => ?_⟩
  obtain ⟨z, s, rfl⟩ : ∃ y : Ω →₀ B, y.support ⊆ z.support ∧ emap f y = z := by
    classical
    refine ⟨z.mapRange (fun x => if x = 0 then 0 else surjInv su x) (if_pos rfl), Finsupp.support_mapRange, Finsupp.ext fun T => ?_⟩
    by_cases h : z T = 0 <;> simp [h, surjInv_eq]
  have := k z ⟨fun T m => u.supp T (s m), .of_map f _ (linearCombination_emap f θ z ▸ u.unit)⟩
  show IsIso ((tens f).cx.map m.ι ≫ (X.bc f).act (emap f z) ≫ (tens f).cx.map m.π)
  rw [act_baseChange, ← Functor.map_comp, ← Functor.map_comp]; infer_instance

theorem Resolves.eqv {val} (a : X.Resolves e j I val) (h : X.Eqv Y) : Y.Resolves e j I val := by
  obtain ⟨m, R, k⟩ := a
  obtain ⟨ι, π, a, b, c⟩ := h.retract m.ιπ m.πι
  refine ⟨⟨m.P, ι, π, m.ff, m.min, a, b⟩, R, fun T y cy => ?_⟩
  simpa [act_single] using add_mem (Compression₂.map_cyc (Compression₂.htpy (c (.single T 1)) ⊥ j) cy) (k T y cy)

end ArtinAllFields.EF.RankInduction₂.Ex.OrdinaryComplexParts
