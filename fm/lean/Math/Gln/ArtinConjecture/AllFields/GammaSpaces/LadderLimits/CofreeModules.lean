import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Defs
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {A ι E E' : Type} [CommRing A] [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E'] (a b : ι → A)

def Cofree (N : Submodule A E) : Prop := ∀ (s : Finset ι), ∀ i ∉ s, ∀ x y, x = a i ∧ y = b i ∨ x = b i ∧ y = a i →
  ∀ v ∈ N, (∀ l ∈ s, a l • v = 0) → x • v = 0 → ∃ w ∈ N, (∀ l ∈ s, a l • w = 0) ∧ y • w = v

variable {a b} {N : Submodule A E}

theorem cofree_of_zero (h : ∀ v ∈ N, v = 0) : Cofree a b N := fun _ _ _ _ _ _ v hv k _ => ⟨v, hv, k, by rw [h v hv, smul_zero]⟩

theorem cofree_map (f : E →ₗ[A] E') (hf : Function.Injective f) : Cofree a b (N.map f) ↔ Cofree a b N := by
  simp only [Cofree, Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, ← f.map_smul,
    f.map_eq_zero_iff hf, hf.eq_iff]

theorem cofree_range (f : E →ₗ[A] E') (hf : Function.Injective f) : Cofree a b (LinearMap.range f) ↔ Cofree a b (⊤ : Submodule A E) := by
  rw [← cofree_map f hf, Submodule.map_top]

theorem Cofree.equiv (h : Cofree a b (⊤ : Submodule A E)) (e : E ≃ₗ[A] E') : Cofree a b (⊤ : Submodule A E') :=
  e.range ▸ (cofree_range e.toLinearMap e.injective).2 h

open TensorProduct in
theorem Cofree.tensor (h : Cofree a b (⊤ : Submodule A E)) [hP : Module.Projective A E'] : Cofree a b (⊤ : Submodule A (E ⊗[A] E')) := by
  classical
  obtain ⟨σ, hσ⟩ := Module.projective_def'.1 hP
  obtain ⟨f, g, e⟩ : ∃ (f : E ⊗[A] E' →ₗ[A] E' →₀ E) (g : (E' →₀ E) →ₗ[A] E ⊗[A] E'), ∀ v, g (f v) = v :=
    ⟨(finsuppScalarRight A A E E').toLinearMap ∘ₗ σ.lTensor E, (Finsupp.linearCombination A id).lTensor E ∘ₗ (finsuppScalarRight A A E E').symm.toLinearMap,
      fun v => by simp [← LinearMap.lTensor_comp_apply, hσ]⟩
  intro s i hi x y xy v _ k hx
  have z {c : A} (hc : c • v = 0) (t) : c • f v t = 0 := by rw [← Finsupp.smul_apply, ← f.map_smul, hc, f.map_zero]; rfl
  choose w _ kw hw using fun t => h s i hi x y xy (f v t) trivial (fun l hl => z (k l hl) t) (z hx t)
  refine ⟨g (∑ t ∈ (f v).support, .single t (w t)), trivial, fun l hl => ?_, ?_⟩ <;> simp only [← g.map_smul, Finset.smul_sum, Finsupp.smul_single]
  · simp [kw _ l hl]
  · simp only [hw]; exact (congrArg g (f v).sum_single).trans (e v)

variable (ab : ∀ i, a i * b i = 0)
include ab

theorem smul_norm {s : Finset ι} (v : E) (l) (hl : l ∈ s) : a l • (∏ i ∈ s, b i) • v = 0 := by
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem b hl
  rw [hc, smul_smul, ← mul_assoc, ab, zero_mul, zero_smul]

omit ab in
theorem Cofree.norm (h : Cofree a b N) (s : Finset ι) (v) (hv : v ∈ N) (k : ∀ l ∈ s, a l • v = 0) : ∃ w ∈ N, (∏ i ∈ s, b i) • w = v := by
  induction s using Finset.cons_induction generalizing v with
  | empty => exact ⟨v, hv, one_smul _ _⟩
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at k
    obtain ⟨v, hv', k', rfl⟩ := h s i hi _ _ (.inl ⟨rfl, rfl⟩) v hv k.2 k.1
    obtain ⟨w, hw, rfl⟩ := ih v hv' k'
    exact ⟨w, hw, by rw [Finset.prod_cons, mul_smul]⟩

theorem Cofree.ker_iff (f : E →ₗ[A] E') (h : Cofree a b (N.map f)) : Cofree a b (N ⊓ LinearMap.ker f) ↔ Cofree a b N := by
  have z {i x y} (xy : x = a i ∧ y = b i ∨ x = b i ∧ y = a i) (v : E) : x • y • v = 0 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := xy <;> simp only [smul_smul, mul_comm (b i), ab, zero_smul]
  have key (s : Finset ι) (i) (hi : i ∉ s) (x y) (xy : x = a i ∧ y = b i ∨ x = b i ∧ y = a i) (v) (hv : v ∈ N) (k : ∀ l ∈ s, a l • v = 0) (hx : f (x • v) = 0) :
      ∃ w ∈ N, (∀ l ∈ s, a l • w = 0) ∧ v - y • w ∈ N ⊓ LinearMap.ker f ∧ ∀ l ∈ s, a l • (v - y • w) = 0 := by
    obtain ⟨w, hw, kw, e⟩ := h s i hi x y xy (f v) ⟨v, hv, rfl⟩ (fun l hl => by rw [← f.map_smul, k l hl, f.map_zero]) (by rwa [← f.map_smul])
    obtain ⟨_, ⟨w, hw', rfl⟩, rfl⟩ := h.norm s w hw kw
    exact ⟨(∏ i ∈ s, b i) • w, N.smul_mem _ hw', smul_norm ab w, ⟨sub_mem hv (N.smul_mem _ (N.smul_mem _ hw')), by simp [e]⟩,
      fun l hl => by rw [smul_sub, k l hl, smul_comm _ y, smul_norm ab w l hl, smul_zero, sub_zero]⟩
  refine ⟨fun H s i hi x y xy v hv k hx => ?_, fun H s i hi x y xy v hv k hx => ?_⟩
  · obtain ⟨w, hw, kw, m, k'⟩ := key s i hi x y xy v hv k (by rw [hx, f.map_zero])
    obtain ⟨u, hu, ku, e⟩ := H s i hi x y xy _ m k' (by rw [smul_sub, hx, z xy, sub_zero])
    exact ⟨u + w, add_mem hu.1 hw, fun l hl => by rw [smul_add, ku l hl, kw l hl, add_zero], by rw [smul_add, e, sub_add_cancel]⟩
  · obtain ⟨u, hu, ku, rfl⟩ := H s i hi x y xy v hv.1 k hx
    have yx := xy.symm.imp And.symm And.symm
    obtain ⟨w, -, -, m, k'⟩ := key s i hi y x yx u hu ku hv.2
    exact ⟨_, m, k', by rw [smul_sub, z yx, sub_zero]⟩

theorem Cofree.of_ker (f : Module.End A E) (su : Function.Surjective f) (nil : ∀ v, ∃ n : ℕ, (f ^ n) v = 0) (h : Cofree a b (LinearMap.ker f)) :
    Cofree a b (⊤ : Submodule A E) := by
  have (n : ℕ) : Cofree a b (LinearMap.ker (f ^ n)) := by
    induction n with
    | zero => exact cofree_of_zero fun _ h => h
    | succ n ih =>
      refine (Cofree.ker_iff ab (N := (LinearMap.ker (f ^ n)).comap f) f ?_).1 ?_
      · rwa [Submodule.map_comap_eq_of_surjective su]
      · rwa [inf_of_le_right (LinearMap.ker_le_comap f)]
  intro s i hi x y xy v _ k hx
  obtain ⟨n, hn⟩ := nil v
  exact (this n s i hi x y xy v hn k hx).imp fun _ h => ⟨trivial, h.2⟩

variable [Fintype ι]

open HomologicalComplex in
theorem cofree_homology {C C' : ChainComplex (ModuleCat.{0} A) ℕ} (u : C' ⟶ C) (hC : ∀ i, Cofree a b (⊤ : Submodule A (C.X i)))
    (hH : ∀ i, Cofree a b (⊤ : Submodule A (C.homology i))) (inj : ∀ i, Function.Injective (u.f i))
    (kill : ∀ i l (v : C'.X i), a l • v = 0) (ran : ∀ i (v : C.X i), ∃ w, u.f i w = (∏ l, b l) • v) (i : ℕ) : Function.Injective (homologyMap u i) := by
  have ex (C : ChainComplex (ModuleCat.{0} A) ℕ) (i) : LinearMap.range (C.toCycles (i + 1) i).hom = LinearMap.ker (C.homologyπ i).hom :=
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (C.toCycles_comp_homologyπ (i + 1) i)) (C.homologyIsCokernel (i + 1) i (by simp))).moduleCat_range_eq_ker
  have mo (C : ChainComplex (ModuleCat.{0} A) ℕ) (i) : Function.Injective (C.iCycles i) := (ModuleCat.mono_iff_injective _).1 inferInstance
  have step (i) (h : Cofree a b (⊤ : Submodule A (C.cycles i))) : Cofree a b (LinearMap.range (C.toCycles (i + 1) i).hom) := by
    rw [ex, ← top_inf_eq (LinearMap.ker _)]
    refine (Cofree.ker_iff ab _ ?_).2 h
    rw [Submodule.map_top, ModuleCat.range_eq_top_of_epi]; exact hH i
  have cyc (i) : Cofree a b (⊤ : Submodule A (C.cycles i)) := by
    induction i with
    | zero => exact (hC 0).equiv (asIso (C.iCycles 0)).symm.toLinearEquiv
    | succ i ih =>
      have e : LinearMap.range (C.iCycles (i + 1)).hom = LinearMap.ker (C.d (i + 1) i).hom :=
        (ShortComplex.exact_of_f_is_kernel (.mk _ _ (C.iCycles_d (i + 1) i)) (C.cyclesIsKernel (i + 1) i (by simp))).moduleCat_range_eq_ker
      rw [← cofree_range (C.iCycles _).hom (mo C _), e, ← C.toCycles_i, ModuleCat.hom_comp, LinearMap.ker_comp_of_ker_eq_bot _ (ModuleCat.ker_eq_bot_of_mono _),
        ← top_inf_eq (LinearMap.ker _)]
      refine (Cofree.ker_iff ab _ ?_).2 (hC _)
      rw [Submodule.map_top]; exact step i ih
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C'.homologyπ i)).1 inferInstance x
  have c : C.iCycles i (cyclesMap u i z) = u.f i (C'.iCycles i z) := ConcreteCategory.congr_hom (cyclesMap_i u i) z
  obtain ⟨_, ⟨w, rfl⟩, e⟩ := (step i (cyc i)).norm .univ (cyclesMap u i z) ((ex C i).ge ((ConcreteCategory.congr_hom (homologyπ_naturality u i) z).symm.trans hx))
    fun l _ => mo C i (by rw [map_smul, c, ← map_smul, kill, map_zero, map_zero])
  obtain ⟨w', hw⟩ := ran _ w
  refine (ex C' i).le ⟨w', mo C' i (inj i ?_)⟩
  rw [← c, ← e, ← map_smul, ← hw]
  exact ConcreteCategory.congr_hom (show C'.toCycles (i + 1) i ≫ C'.iCycles i ≫ u.f i = u.f _ ≫ C.toCycles _ _ ≫ C.iCycles i by simp) w'

open MonoidalCategory HomologicalComplex in
theorem cofree_tor {E E' : ModuleCat.{0} A} (u : E' ⟶ E) (I : Ideal A) (hE : Cofree a b (⊤ : Submodule A E))
    (hT : ∀ i, Cofree a b (⊤ : Submodule A (Tr.tor E I i))) (inj : Function.Injective u) (ran : ∀ v, (∀ l, a l • v = 0) ↔ ∃ w, u w = v) (i : ℕ) :
    Function.Injective (torMap u I i) ∧ ∀ v, (∀ l, a l • v = 0) ↔ ∃ w, torMap u I i w = v := by
  have P := projectiveResolution (ModuleCat.of A (A ⧸ I))
  let T := tensoringLeft (ModuleCat.{0} A)
  let Φ {M M' : ModuleCat.{0} A} (f : M ⟶ M') := (NatTrans.mapHomologicalComplex (T.map f) _).app P.complex
  let e (M : ModuleCat.{0} A) (i) : Tr.tor M I i ≅ (((T.obj M).mapHomologicalComplex _).obj P.complex).homology i := P.isoLeftDerivedObj (T.obj M) i
  have eq {M M' : ModuleCat.{0} A} (f : M ⟶ M') : torMap f I i = (e M i).hom ≫ homologyMap (Φ f) i ≫ (e M' i).inv := P.leftDerived_app_eq (T.map f) i
  have sΦ (M : ModuleCat.{0} A) (c : A) : Φ (c • 𝟙 M) = c • 𝟙 _ := hom_ext _ _ fun n => show (c • 𝟙 M) ▷ P.complex.X n = c • 𝟙 (M ⊗ P.complex.X n) by simp
  have sm (M : ModuleCat.{0} A) (c : A) : torMap (c • 𝟙 M) I i = c • 𝟙 _ := by
    have (C : ChainComplex (ModuleCat.{0} A) ℕ) : homologyMap (c • 𝟙 C) i = c • homologyMap (𝟙 C) i := ShortComplex.homologyMap_smul (φ := 𝟙 (C.sc i)) c
    rw [eq, sΦ, this, homologyMap_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
  have kill (l) : a l • 𝟙 E' = (0 : A) • 𝟙 E' := ModuleCat.hom_ext (LinearMap.ext fun v => inj (by
    show u (a l • v) = u ((0 : A) • v)
    rw [map_smul, map_smul, (ran _).2 ⟨v, rfl⟩, zero_smul]))
  obtain ⟨r, hr⟩ : ∃ r : E ⟶ E', r ≫ u = (∏ l, b l) • 𝟙 E := by
    choose r hr using fun v : E => (ran _).1 fun l => smul_norm ab v l (Finset.mem_univ l)
    exact ⟨ModuleCat.ofHom ⟨⟨r, fun x y => inj (by simp [hr])⟩, fun c x => inj (by simpa [hr] using smul_comm _ c x)⟩, ModuleCat.hom_ext (LinearMap.ext hr)⟩
  refine ⟨?_, fun v => ⟨fun h => ?_, ?_⟩⟩
  · rw [eq]
    refine (e E i).symm.toLinearEquiv.injective.comp ((cofree_homology ab (Φ u) (fun n => hE.tensor (E' := P.complex.X n)) (fun n => (hT n).equiv (e E n).toLinearEquiv)
      (fun n => Module.Flat.rTensor_preserves_injective_linearMap (M := P.complex.X n) u.hom inj) (fun n l v => ?_) (fun n v => ⟨(Φ r).f n v, ?_⟩) i).comp
      (e E' i).toLinearEquiv.injective)
    · exact (congrArg (fun f => ModuleCat.Hom.hom (Hom.f f n) v) ((sΦ E' _).symm.trans ((congrArg Φ (kill l)).trans (sΦ E' 0)))).trans (zero_smul A v)
    · exact ConcreteCategory.congr_hom (show r ▷ P.complex.X n ≫ u ▷ _ = (∏ l, b l) • 𝟙 _ by rw [← comp_whiskerRight, hr]; simp) v
  · obtain ⟨w, -, rfl⟩ := (hT i).norm .univ v trivial fun l _ => h l
    refine ⟨torMap r I i w, ConcreteCategory.congr_hom (?_ : torMap r I i ≫ torMap u I i = (∏ l, b l) • 𝟙 _) w⟩
    rw [← sm, ← hr, torMap, torMap, torMap, Functor.map_comp]; rfl
  · rintro ⟨w, rfl⟩ l
    have : a l • w = (0 : A) • w := ConcreteCategory.congr_hom ((sm E' _).symm.trans ((congrArg (torMap · I i) (kill l)).trans (sm E' 0))) w
    rw [← map_smul, this, zero_smul, map_zero]

end ArtinAllFields.GammaSpaceModel.Lim
