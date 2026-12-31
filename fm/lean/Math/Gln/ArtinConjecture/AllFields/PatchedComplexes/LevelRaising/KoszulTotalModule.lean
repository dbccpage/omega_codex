import Gln.ArtinConjecture.AllFields.PatchedComplexes.LevelRaising.Filtration
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.HypothesisDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient.Cohomology
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.LevelRaising
open CategoryTheory OperatorCalculus.RankOneValues
variable {A R ι : Type} [CommRing A] [CommRing R] {x : A →+* R} (C : OperatorCalculus.Coeff x) {Y Y' Y'' : Cx A}

abbrev Tot (Y : Cx A) : Type := ∀ i, C.F.obj (Y.X i)

def D (Y : Cx A) : Module.End R (Tot C Y) := LinearMap.pi fun i => dd C Y (i - 1) i ∘ₗ LinearMap.proj (i - 1)

theorem D_apply (v : Tot C Y) (p q : ℤ) (h : p = q - 1) : D C Y v q = dd C Y p q (v p) := by subst h; rfl

theorem D_succ (v : Tot C Y) (p : ℤ) : D C Y v (p + 1) = dd C Y p _ (v p) := D_apply C v _ _ (by simp)

def tot (f : Y ⟶ Y') : Tot C Y →ₗ[R] Tot C Y' := LinearMap.pi fun i => ff C f i ∘ₗ LinearMap.proj i

theorem tot_apply (f : Y ⟶ Y') (v i) : tot C f v i = ff C f i (v i) := rfl

theorem tot_id : tot C (𝟙 Y) = 1 := by ext; simp [tot_apply, ff]

theorem tot_comp (f : Y ⟶ Y') (g : Y' ⟶ Y'') (v) : tot C (f ≫ g) v = tot C g (tot C f v) := by ext; simp [tot_apply, ff]

theorem tot_add (f g : Y ⟶ Y') : tot C (f + g) = tot C f + tot C g := by ext; simp [tot_apply, ff]

def totalEndHom : End Y →+* Module.End R (Tot C Y) := .mk' ⟨⟨tot C, tot_id C⟩, fun f g => LinearMap.ext (tot_comp C g f)⟩ (tot_add C)

theorem D_tot (f : Y ⟶ Y') (v) : D C Y' (tot C f v) = tot C f (D C Y v) := funext fun i => dd_ff_comm C f (i - 1) i _

theorem D_D (v) : D C Y (D C Y v) = 0 := funext fun i => coeffDifferential_comp_self C _ _ i _

def tt (K : OperatorComplex A ι) (a : ι × A) : End K.X := (K.op a.1 - a.2 • 𝟙 K.X : K.X ⟶ K.X)

def wd (K : OperatorComplex A ι) (L : List ι) : End K.X := (L.map fun a => End.of (K.op a)).prod

theorem totalEndHom_apply_operator (K : OperatorComplex A ι) (a v) : totalEndHom C (tt K a) v = tot C (K.op a.1) v - x a.2 • v := by
  change tot C (K.op a.1 - a.2 • 𝟙 K.X) v = _
  ext; simp [tot_apply, ff, C.smul]

open CochainComplex in
theorem cone_data {K K' : OperatorComplex A ι} {a : ι × A} (h : OperatorComplex.IsCone a.1 a.2 K K') : ∃ (t : K.X ⟶ K.X) (f : K.X ⟶ K'.X)
    (l : ∀ i, K.X.X (i + 1) ⟶ K'.X.X i), tt K a = t ∧ (∀ b, f ≫ K'.op b = K.op b ≫ f) ∧ (∀ b i, l i ≫ (K'.op b).f i = (K.op b).f _ ≫ l i) ∧
    (∀ i, l i ≫ K'.X.d i (i + 1) = t.f _ ≫ f.f _ - K.X.d _ _ ≫ l _) ∧
    ∀ i, ∃ p q, l i ≫ p = 𝟙 _ ∧ f.f i ≫ q = 𝟙 _ ∧ l i ≫ q = 0 ∧ f.f i ≫ p = 0 ∧ p ≫ l i + q ≫ f.f i = 𝟙 _ := by
  obtain ⟨t, ht, c, e, k⟩ : ∃ t : K.X ⟶ K.X, tt K a = t ∧ ∃ (h : ∀ b, t ≫ K.op b = K.op b ≫ t) (e : K'.X ≅ mappingCone t),
    ∀ b, K'.op b ≫ e.hom = e.hom ≫ mappingCone.map t t (K.op b) (K.op b) (h b) := ⟨_, rfl, h⟩
  simp only [← Iso.eq_comp_inv] at k
  have e1 (i) : e.inv.f i ≫ e.hom.f i = 𝟙 _ := congr($(e.inv_hom_id).f i)
  have e2 (i) : e.hom.f i ≫ e.inv.f i = 𝟙 _ := congr($(e.hom_inv_id).f i)
  refine ⟨t, mappingCone.inr t ≫ e.inv, fun i => (mappingCone.inl t).v _ i (by simp) ≫ e.inv.f i, ht, fun b => ?_, fun b i => ?_, fun i => ?_,
    fun i => ⟨e.hom.f i ≫ (mappingCone.fst t).1.v i _ rfl, e.hom.f i ≫ (mappingCone.snd t).v i i (by simp), ?_⟩⟩
  · simp [k, mappingCone.map]
  · simp [k, mappingCone.map, reassoc_of% e1]
  · simp [mappingCone.inl_v_d_assoc t (i + 1) i (i + 1 + 1) (by simp) (by simp)]
  · simpa [reassoc_of% e1, e2] using congr(e.hom.f i ≫ $(mappingCone.id_X t i _ rfl) ≫ e.inv.f i)

theorem cone_tot {K K' : OperatorComplex A ι} {a : ι × A} (h : OperatorComplex.IsCone a.1 a.2 K K') :
    ∃ (f : K.X ⟶ K'.X) (E : (Tot C K.X × Tot C K.X) ≃ₗ[R] Tot C K'.X), (∀ b, f ≫ K'.op b = K.op b ≫ f) ∧ (∀ v, tot C f v = E (0, v)) ∧
      (∀ u v, D C K'.X (E (u, v)) = E (-D C K.X u, totalEndHom C (tt K a) u + D C K.X v)) ∧
      (∀ b u v, tot C (K'.op b) (E (u, v)) = E (tot C (K.op b) u, tot C (K.op b) v)) ∧
      ∀ (u v : Tot C K.X) i, u (i + 1) = 0 → E (u, v) i = ff C f i (v i) := by
  obtain ⟨t, f, l, ht, hf, hl, hd, k⟩ := cone_data h
  obtain ⟨E, hE⟩ : ∃ E : (Tot C K.X × Tot C K.X) ≃ₗ[R] Tot C K'.X, ∀ u v i, E (u, v) i = (C.F.map (l i)).hom (u _) + ff C f i (v i) := by
    choose p q k1 k2 k3 k4 k5 using k
    have cp {M N P : ModuleCat.{0} A} (f : M ⟶ N) (g : N ⟶ P) (v) : (C.F.map g).hom ((C.F.map f).hom v) = (C.F.map (f ≫ g)).hom v := by simp
    refine ⟨.ofBijective (LinearMap.pi fun i => ((C.F.map (l i)).hom ∘ₗ LinearMap.proj (i + 1)).coprod (ff C f i ∘ₗ LinearMap.proj i))
      ⟨(injective_iff_map_eq_zero _).2 fun ⟨u, v⟩ e => ?_, fun w => ?_⟩, fun _ _ _ => rfl⟩
    · replace e (i) : (C.F.map (l i)).hom (u _) + (C.F.map (f.f i)).hom (v i) = 0 := congrFun e i
      refine Prod.ext (funext ((add_right_surjective 1).forall.2 fun i => ?_)) (funext fun i => ?_)
      · simpa [cp, k1, k4] using congr((C.F.map (p i)).hom $(e i))
      · simpa [cp, k2, k3] using congr((C.F.map (q i)).hom $(e i))
    · obtain ⟨u, hu⟩ := (Equiv.piCongrLeft (fun i => C.F.obj (K.X.X i)) (Equiv.addRight 1)).symm.surjective fun i => (C.F.map (p i)).hom (w i)
      replace hu (i) : u (i + 1) = (C.F.map (p i)).hom (w i) := congrFun hu i
      exact ⟨(u, fun i => (C.F.map (q i)).hom (w i)), funext fun i => by simpa [hu] using congr((C.F.map $(k5 i)).hom (w i))⟩
  refine ⟨f, E, hf, fun v => by ext; simp [hE, tot_apply], fun u v => funext ((add_right_surjective 1).forall.2 fun i => ?_),
    fun b u v => funext fun i => ?_, fun u v i h => by simp [hE, h]⟩
  · have : dd C K'.X i (i + 1) ((C.F.map (l i)).hom (u _)) = ff C f _ (ff C t _ (u _)) - (C.F.map (l _)).hom (dd C K.X _ _ (u (i + 1))) := by
      simpa using congr((C.F.map $(hd i)).hom (u _))
    rw [show totalEndHom C (tt K a) = tot C t from congrArg (totalEndHom C) ht]
    simp only [D_succ, hE, map_add, this, Pi.add_apply, Pi.neg_apply, map_neg, tot_apply, dd_ff_comm]; abel
  · simp only [tot_apply, hE, map_add]
    congr 1
    · simpa using congr((C.F.map $(hl b i)).hom (u _))
    · simpa using congr((C.F.map ($(hf b).f i)).hom (v _))

theorem koszul_tot {K K' : OperatorComplex A ι} {l : List (ι × A)} (h : OperatorComplex.IsKoszul l K K') (L : List ι) (j : ℤ) (U W : Submodule R (Tot C K.X))
    (ch : Relation.ReflTransGen (Step l (fun a => totalEndHom C (tt K a)) (D C K.X) (totalEndHom C (wd K L))) U ⊤) (low : ∀ u ∈ U, ∀ i > j, u i = 0)
    (dW : ∀ u ∈ U, D C K.X u ∈ W) (tW : ∀ a ∈ l, ∀ u ∈ U, totalEndHom C (tt K a) u ∈ W) :
    ∃ (f : K.X ⟶ K'.X) (n : ℕ), (∀ b, f ≫ K'.op b = K.op b ≫ f) ∧
      (∀ v, D C K'.X v = 0 → ∃ u ∈ U, ∃ w, ∀ i ≥ j, (totalEndHom C (wd K' L) ^ n) v i - tot C f u i = D C K'.X w i) ∧
      (∀ u ∈ U, ∀ v, D C K'.X v = tot C f u → (totalEndHom C (wd K L) ^ n) u ∈ W) ∧
      ∀ a ∈ l, ∀ u, D C K.X u = 0 → ∃ v, D C K'.X v = tot C f (totalEndHom C (tt K a) u) := by
  induction l generalizing K with
  | nil =>
    obtain rfl : K = K' := h
    have c : Commute (D C K.X) (totalEndHom C (wd K L)) := LinearMap.ext (D_tot C _)
    obtain ⟨n, k⟩ := ghost c (D_D C) ch
    refine ⟨𝟙 _, n, by simp, fun v hv => ?_, fun u hu v hv => ?_, by simp⟩
    · obtain ⟨w, hw⟩ := k v (by simp [hv])
      exact ⟨_, hw, w, by simp [tot_id]⟩
    · obtain rfl : D C K.X v = u := by simpa [tot_id] using hv
      obtain ⟨w, hw⟩ := k v hu
      rw [← Module.End.mul_apply, ← (c.pow_right n).eq]
      simpa [D_D] using dW _ hw
  | cons a l ih =>
    obtain ⟨K₁, c, h⟩ := h
    obtain ⟨g, E, hg, eg, hd, ho, gr⟩ := cone_tot C c
    have ht (b u v) : totalEndHom C (tt K₁ b) (E (u, v)) = E (totalEndHom C (tt K b) u, totalEndHom C (tt K b) v) := by
      simp only [totalEndHom_apply_operator, ho]; rw [← E.map_smul, ← map_sub]; rfl
    have hz (L u v) : totalEndHom C (wd K₁ L) (E (u, v)) = E (totalEndHom C (wd K L) u, totalEndHom C (wd K L) v) := by
      unfold wd
      induction L with
      | nil => simp only [List.map_nil, List.prod_nil, map_one]; rfl
      | cons b L ih => simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih]; exact ho b _ _
    obtain ⟨f, n, hf, k1, k2, k3⟩ := ih h (two E U U) (two E ⊤ W)
      (by
        rw [show (⊤ : Submodule R (Tot C K₁.X)) = two E ⊤ ⊤ by ext; simp]
        generalize (⊤ : Submodule R (Tot C K.X)) = V at ch
        induction ch with
        | refl => rfl
        | tail _ s k => exact k.tail (s.cone hd ht (hz L) (D_tot C _)))
      (forall_two E fun u v hu hv i hi => by rw [gr u v i (low u hu _ (by omega)), low v hv i hi, map_zero])
      (forall_two E fun u v hu hv => by simpa [hd] using add_mem (tW a (.head _) u hu) (dW v hv))
      fun b hb => forall_two E fun u v hu hv => by simpa [ht] using tW b (.tail _ hb) v hv
    refine ⟨g ≫ f, n, by simp [hf, reassoc_of% hg], fun v hv => ?_, fun u hu v hv => ?_, fun b hb u hu => ?_⟩
    · obtain ⟨u, hu, w, k⟩ := k1 v hv
      obtain ⟨⟨u, u'⟩, rfl⟩ := E.surjective u
      replace hu : u ∈ U ∧ u' ∈ U := by simpa using hu
      refine ⟨u', hu.2, w, fun i hi => ?_⟩
      rw [← k i hi, tot_comp, tot_apply, tot_apply, tot_apply, gr u u' i (low u hu.1 _ (by omega))]
    · rw [tot_comp, eg] at hv
      simpa [pow_two (hz L)] using k2 _ (by simpa using hu) v hv
    rw [tot_comp, eg]
    rcases List.mem_cons.1 hb with rfl | hl
    · exact ⟨tot C f (E (u, 0)), by simp [D_tot, hd, hu]⟩
    · simpa [ht] using k3 b hl (E (0, u)) (by simp [hd, hu])

end ArtinAllFields.CyclicPatchedModules.LevelRaising
