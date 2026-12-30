import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartResolution
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
open CategoryTheory IsLocalRing Function HomologicalComplex OrdinaryComplexParts ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.OperatorCalculus (Htpy tens)
variable {B B' : Type} {Ω : Type*} [CommRing B] [CommRing B'] {P Q : CyclicPatchedModules.Cx B} {i j : ℤ} {X Y C : OrdinaryComplexParts B Ω} {e : Ω →₀ B} {f : B →+* B'} {w : B}

theorem quasiIso_cycles_boundaries {u : P ⟶ Q} (h : Bijective (homologyMap u i).hom) :
    (∀ x ∈ cyc Q ⊥ i, ∃ y ∈ cyc P ⊥ i, x - (u.f i).hom y ∈ boundary₂ Q ⊥ i) ∧ ∀ y ∈ cyc P ⊥ i, (u.f i).hom y ∈ boundary₂ Q ⊥ i → y ∈ boundary₂ P ⊥ i := by
  have k (P : CyclicPatchedModules.Cx B) (y) : y ∈ cyc P ⊥ i ↔ ∃ z, (P.iCycles i).hom z = y := cyc_bot.trans ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_f_is_kernel (.mk _ _ (P.iCycles_d i (i + 1))) (P.cyclesIsKernel _ _ (by simp))) y)
  have b (P : CyclicPatchedModules.Cx B) (z) : (P.iCycles i).hom z ∈ boundary₂ P ⊥ i ↔ (P.homologyπ i).hom z = 0 := mem_boundaries_bot_iff₄.trans (cls_zero z).symm
  have c (z) : (u.f i).hom ((P.iCycles i).hom z) = (Q.iCycles i).hom ((cyclesMap u i).hom z) := congr($(cyclesMap_i u i).hom z).symm
  have d (z) : (Q.homologyπ i).hom ((cyclesMap u i).hom z) = (homologyMap u i).hom ((P.homologyπ i).hom z) := congr($(homologyπ_naturality u i).hom z).symm
  simp only [k, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and, c, ← map_sub, b]
  simp only [map_sub, d, sub_eq_zero]
  exact ⟨fun x => (h.2.comp ((ModuleCat.epi_iff_surjective (P.homologyπ i)).1 inferInstance) _).imp fun _ => Eq.symm, fun y => (map_eq_zero_iff _ h.1).1⟩

theorem isLine_of_bijective_homologyMap {u : P ⟶ Q} (h : ∀ i, Bijective (homologyMap u i).hom) {I} (l : CyclicPatchedModules.IsLine P ⊥ j I) : CyclicPatchedModules.IsLine Q ⊥ j I := by
  have ac {i} (k : cyc P ⊥ i ≤ boundary₂ P ⊥ i) : cyc Q ⊥ i ≤ boundary₂ Q ⊥ i := fun x c =>
    let ⟨_, a, b⟩ := (quasiIso_cycles_boundaries (h i)).1 x c
    (Submodule.sub_mem_iff_left _ (hom_apply_mem_boundaries₃ u (k a))).1 b
  obtain ⟨v, c, g, an⟩ := l.gen
  refine ⟨⟨fun i k => ac (l.above i k), (u.f j).hom v, hom_cyc u c, fun x c => ?_, fun a => ?_⟩, fun i k => ac (l.below i k)⟩
  · obtain ⟨y, a, b⟩ := (quasiIso_cycles_boundaries (h j)).1 x c
    exact (g y a).imp fun a k => by simpa using add_mem b (hom_apply_mem_boundaries₃ u k)
  · rw [← an, ← map_smul]; exact ⟨(quasiIso_cycles_boundaries (h j)).2 _ (Submodule.smul_mem _ _ c), hom_apply_mem_boundaries₃ u⟩

theorem hasVal_of_bijective_homologyMap {u : P ⟶ Q} (h : Bijective (homologyMap u j).hom) {F F' a} (v : HasVal ⊥ j F a) (k : homologyMap (u ≫ F') j = homologyMap (F ≫ u) j) : HasVal ⊥ j F' a := by
  intro x c
  obtain ⟨y, c, b⟩ := (quasiIso_cycles_boundaries h).1 x c
  rw [← sub_eq_zero, ← homologyMap_sub] at k
  simpa [smul_sub] using sub_mem (add_mem (add_mem (hom_apply_mem_boundaries₃ F' b) (mem_boundaries_bot_iff₄.2 (homologyMap_eq_zero_iff.1 k y (cyc_bot.1 c)))) (hom_apply_mem_boundaries₃ u (v y c))) (Submodule.smul_mem _ a b)

theorem act_square {d : X.X.homology i ⟶ Y.X.homology j} (h : ∀ T, homologyMap (X.op T) i ≫ d = d ≫ homologyMap (Y.op T) j) (e x) :
    d.hom ((homologyMap (X.act e) i).hom x) = (homologyMap (Y.act e) j).hom (d.hom x) := by
  have s {P : CyclicPatchedModules.Cx B} (a : B) (F : P ⟶ P) (i) : homologyMap (a • F) i = a • homologyMap F i := ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ i).map F) a
  unfold OrdinaryComplexParts.act
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | single T a => rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, s, s]; exact (d.hom.map_smul a _).trans congr(a • $(h T).hom x)

theorem up_surj (su : Surjective f) : Surjective (OrdinaryComplexParts.up f P i) :=
  have : RingHomSurjective f := ⟨su⟩
  up_ind (LinearMap.range (OrdinaryComplexParts.up f P i)) fun x => ⟨x, rfl⟩

theorem up_mem_boundary_iff (ff : IsTermwiseFiniteFree P) (su : Surjective f) (ker : RingHom.ker f = .span {w}) {x} : OrdinaryComplexParts.up f P i x ∈ boundary₂ _ ⊥ i ↔ ∃ y z, x = dif P (i - 1) i y + w • z := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, k⟩ := (up_surj su).exists.1 (mem_boundaries_bot_iff₄.1 h)
    rw [dif_up, eq_comm, ← sub_eq_zero, ← map_sub] at k
    obtain ⟨_, _⟩ := ff i
    let := f.toAlgebra
    let b := Module.Free.chooseBasis B (P.X i)
    have d (a) : w ∣ b.repr (x - dif P (i - 1) i y) a := by
      let l := (Algebra.linearMap B B' ∘ₗ b.coord a).liftBaseChange B'
      exact Ideal.mem_span_singleton.1 (ker.le ((one_mul (f _)).symm.trans ((congrArg l k).trans l.map_zero)))
    choose c d using d
    exact ⟨y, ∑ a, c a • b a, by simp only [Finset.smul_sum, smul_smul, ← d, b.sum_repr, add_sub_cancel]⟩
  · rintro ⟨y, z, rfl⟩
    rw [map_add, LinearMap.map_smulₛₗ, show f w = 0 from ker.ge (Ideal.subset_span rfl), zero_smul, add_zero]
    exact mem_boundaries_bot_iff₄.2 ⟨_, dif_up y⟩

variable [IsLocalRing B]

theorem part_tri {I val} (h : Y.Resolves e j I val) (m : X.Part e) (tri : InductionComplexes.Tri Y.op X.op C.op) (z : Htpy (C.act e) 0) :
    CyclicPatchedModules.IsLine m.P ⊥ j I ∧ ∀ T, HasVal ⊥ j (m.ι ≫ X.op T ≫ m.π) (val T) := by
  obtain ⟨n, R, v⟩ := h
  obtain ⟨φ, ψ, k, ex⟩ := tri
  have a {X : OrdinaryComplexParts B Ω} (m : X.Part e) (i x) : (homologyMap m.π i).hom ((homologyMap m.ι i).hom x) = x := by
    simpa [homologyMap_comp] using congr($(m.ιπ.some.homologyMap_eq i).hom x)
  have b {X : OrdinaryComplexParts B Ω} (m : X.Part e) (i x) : (homologyMap (X.act e) i).hom x = (homologyMap m.ι i).hom ((homologyMap m.π i).hom x) := by
    rw [← m.πι.some.homologyMap_eq, homologyMap_comp]; rfl
  replace z (i x) : (homologyMap (C.act e) i).hom x = 0 := by simp [z.some.homologyMap_eq]
  have sφ (i) := act_square (d := homologyMap φ i) fun T => by simpa only [homologyMap_comp] using (k T).1.some.homologyMap_eq i
  have sψ (i) := act_square (d := homologyMap ψ i) (fun T => by simpa only [homologyMap_comp] using (k T).2.some.homologyMap_eq i) e
  have c (i) := sφ i e
  simp only [b m, b n, z] at c sψ
  have bij (i) : Bijective (homologyMap (n.ι ≫ φ ≫ m.π) i).hom := by
    simp only [Bijective, injective_iff_map_eq_zero, Surjective, homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    refine ⟨fun x h => ?_, fun x => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ k, k + 1 = i := ⟨_, sub_add_cancel i 1⟩
      obtain ⟨d, s, -, -, ex⟩ := ex i
      have t := c _ ((homologyMap n.ι _).hom x)
      rw [a, h, map_zero] at t
      obtain ⟨y, (t : d.hom y = _)⟩ := (ex _).1 t
      simpa only [z, t, b n, a, map_zero] using congrArg (homologyMap n.π _).hom (act_square s e y).symm
    · obtain ⟨_, -, ex, -⟩ := ex i
      obtain ⟨y, (t : (homologyMap φ i).hom y = _)⟩ := (ex _).1 (sψ i ((homologyMap m.ι i).hom x))
      exact ⟨(homologyMap n.π i).hom y, by simp only [c, t, a]⟩
  refine ⟨isLine_of_bijective_homologyMap bij R.line, fun T => hasVal_of_bijective_homologyMap (bij j) (v T) ?_⟩
  have t := sφ j (.single T 1)
  simp only [act_single] at t
  ext x
  simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [← c, a, c, a, t]

theorem lift [IsLocalRing B'] [IsNoetherianRing B] {Y C : OrdinaryComplexParts B' Ω} {J val₀} (h : Y.Resolves (emap f e) j J val₀) (m : X.Part e) (bd : ∃ b, ∀ i > b, Subsingleton (X.X.X i))
    (reg : IsSMulRegular B w) (su : Surjective f) (ker : RingHom.ker f = .span {w}) (tri : InductionComplexes.Tri Y.op (X.bc f).op C.op) (z : Htpy (C.act (emap f e)) 0) :
    ∃ I val, X.Resolves e j I val ∧ I ⊔ .span {w} = J.comap f ∧ (∀ x, w * x ∈ I → x ∈ I) ∧ ∀ T, f (val T) - val₀ T ∈ J := by
  have := su.isLocalHom
  obtain ⟨(l : CyclicPatchedModules.IsLine ((tens f).cx.obj m.P) ⊥ j J), hv⟩ := part_tri h (m.bc f) tri z
  have w0 : f w = 0 := ker.ge (Ideal.subset_span rfl)
  have wm := le_maximalIdeal (RingHom.ker_ne_top f) w0
  have can {i} {x y : m.P.X i} (h : w • x = w • y) : x = y :=
    have := (m.ff i).2
    (Module.Free.chooseBasis B _).ext_elem fun a => reg (by simpa using congr((Module.Free.chooseBasis B _).repr $h a))
  have dd (a b c x) : dif m.P b c (dif m.P a b x) = 0 := congr($(m.P.d_comp_d a b c).hom x)
  have key {i k} (ne : i ≠ j) (s : i + 1 = k) {x t} (h : dif m.P i k x = w • t) : ∃ y z, x = dif m.P (i - 1) i y + w • z ∧ dif m.P i k z = t := by
    subst s
    obtain ⟨y, z, rfl⟩ := (up_mem_boundary_iff (x := x) m.ff su ker).1 (ne.lt_or_gt.elim (l.below i) (l.above i) (cyc_bot.2 (by rw [dif_up, h, LinearMap.map_smulₛₗ, w0, zero_smul])))
    exact ⟨y, z, rfl, can (by rwa [map_add, dd, zero_add, map_smul] at h)⟩
  have nak {i} {N N' : Submodule B (m.P.X i)} (h : N ≤ N' ⊔ maximalIdeal B • N) : N ≤ N' :=
    have := (m.ff i).1
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) h
  have ac (i) (ne : i ≠ j) : cyc m.P ⊥ i ≤ boundary₂ m.P ⊥ i := nak fun x c => by
    obtain ⟨y, z, rfl, k⟩ := key ne rfl ((cyc_bot.1 c).trans (smul_zero w).symm)
    exact Submodule.add_mem_sup (mem_boundaries_bot_iff₄.2 ⟨y, rfl⟩) (Submodule.smul_mem_smul wm (cyc_bot.2 k))
  have top (i) := part_above (i := i) m bd fun i l => ac i l.ne'
  obtain ⟨v, cy, g, an⟩ := (up_surj su).exists.1 l.gen
  have all (x) : dif m.P j (j + 1) x = 0 := (top _ (lt_add_one j)).elim _ _
  have gen (x) : ∃ a : B, a • v = x := by
    refine Submodule.mem_span_singleton.1 (nak (N := ⊤) (fun x _ => ?_) trivial)
    obtain ⟨a, k⟩ := su.exists.1 (g (OrdinaryComplexParts.up f _ _ x) (cyc_bot.2 (by rw [dif_up, all, map_zero])))
    rw [← LinearMap.map_smulₛₗ, ← map_sub, up_mem_boundary_iff m.ff su ker] at k
    obtain ⟨y, z, k⟩ := k
    rw [eq_add_of_sub_eq' k]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨a, rfl⟩) (add_mem (m.min _ _ ⟨y, rfl⟩) (Submodule.smul_mem_smul wm trivial))
  choose val eq using fun T => gen ((m.ι ≫ X.op T ≫ m.π).f j v)
  obtain ⟨I, hI⟩ : ∃ I : Ideal B, ∀ a, a • v ∈ boundary₂ m.P ⊥ j ↔ a ∈ I := ⟨(boundary₂ m.P ⊥ j).comap (LinearMap.toSpanSingleton B _ v), fun _ => .rfl⟩
  refine ⟨I, val, ⟨m, ⟨m.ff, top, ⟨fun i l => ac i l.ne', v, cyc_bot.2 (all v), fun y _ => (gen y).imp fun a e => by simp [e], hI⟩, fun i l => ac i l.ne⟩, fun T y _ => ?_⟩,
    Ideal.ext fun a => ?_, fun x k => ?_, fun T => ?_⟩
  · obtain ⟨b, rfl⟩ := gen y
    rw [map_smul, ← eq, smul_comm, sub_self]; exact zero_mem _
  · rw [Ideal.mem_comap, ← an, ← LinearMap.map_smulₛₗ, up_mem_boundary_iff m.ff su ker, sup_comm, Ideal.mem_span_singleton_sup]
    simp only [← hI, mem_boundaries_bot_iff₄]
    constructor
    · rintro ⟨b, c, ⟨y, k⟩, rfl⟩; exact ⟨y, b • v, by rw [k]; module⟩
    · rintro ⟨y, z, k⟩
      obtain ⟨b, rfl⟩ := gen z
      exact ⟨b, a - b * w, ⟨y, by rw [sub_smul, k]; module⟩, by ring⟩
  · rw [← hI, mem_boundaries_bot_iff₄] at k ⊢
    obtain ⟨y, k⟩ := k
    obtain ⟨_, z, -, k⟩ := key (sub_one_lt j).ne (sub_add_cancel j 1) (k.trans (mul_smul ..))
    exact ⟨z, k⟩
  · rw [← an, sub_smul, ← LinearMap.map_smulₛₗ, eq]; exact hv T _ cy

end ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
