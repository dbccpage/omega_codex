import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.SemilinearMaps
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable {R R' R'' ι : Type} [CommRing R] [CommRing R'] [CommRing R''] {r : R →+* R'} {s : R' →+* R''} {t : R →+* R''}
  {χ : ι → R'} {χ' : ι → R''}

section modules
variable {M M' M'' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [AddCommGroup M''] [Module R'' M'']
  {T : ι → M → M} {π : M →ₛₗ[r] M'} {ρ : M' →ₛₗ[s] M''} {π' : M →ₛₗ[t] M''}

def scomp (e : ∀ x, s (r x) = t x) (ρ : M' →ₛₗ[s] M'') (π : M →ₛₗ[r] M') : M →ₛₗ[t] M'' :=
  ⟨⟨fun x => ρ (π x), by simp⟩, by simp [e]⟩

@[simp] theorem scomp_apply (e : ∀ x, s (r x) = t x) (x) : scomp e ρ π x = ρ (π x) := rfl

structure IsCo (T : ι → M → M) (χ : ι → R') (π : M →ₛₗ[r] M') : Prop where
  act : ∀ a x, π (T a x) = χ a • π x
  span : Submodule.span R' (Set.range π) = ⊤
  lift : ∀ (N : Type) [AddCommGroup N] [Module R' N] (g : M →ₛₗ[r] N), (∀ a x, g (T a x) = χ a • g x) →
    ∃ g' : M' →ₗ[R'] N, ∀ x, g' (π x) = g x

abbrev IsBC (π : M →ₛₗ[r] M') : Prop := IsCo Empty.elim Empty.elim π

theorem IsCo.ext (h : IsCo T χ π) (f g : M' →ₛₗ[s] M'') (e : ∀ x, f (π x) = g (π x)) (y) : f y = g y :=
  LinearMap.congr_fun (LinearMap.ext_on_range h.span e) y

theorem IsCo.factor (h : IsCo T χ π) (h' : IsCo T χ' π') (e : ∀ x, s (r x) = t x) (c : ∀ a, s (χ a) = χ' a) :
    ∃ ρ : M' →ₛₗ[s] M'', IsBC ρ ∧ ∀ x, ρ (π x) = π' x := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : M' →ₛₗ[s] M'', ∀ x, ρ (π x) = π' x := by
    let := Module.compHom M'' s
    obtain ⟨g, hg⟩ := h.lift M'' ⟨π'.toAddHom, fun a x => (map_smulₛₗ π' a x).trans (congrArg (· • π' x) (e a).symm)⟩
      fun a x => (h'.act a x).trans (congrArg (· • π' x) (c a).symm)
    exact ⟨⟨g.toAddHom, g.map_smul⟩, hg⟩
  refine ⟨ρ, ⟨fun a => a.elim, eq_top_mono (Submodule.span_mono ?_) h'.span, fun N _ _ g _ => ?_⟩, hρ⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨_, hρ x⟩
  · obtain ⟨g', hg⟩ := h'.lift N (scomp e g π) (by simp [h.act, c])
    exact ⟨g', h.ext (g'.comp ρ) g (by simp [hρ, hg])⟩

theorem span_scomp (e : ∀ x, s (r x) = t x) (h : Submodule.span R' (Set.range π) = ⊤) (h' : Submodule.span R'' (Set.range ρ) = ⊤) :
    Submodule.span R'' (Set.range (scomp e ρ π)) = ⊤ := by
  have : ⊤ ≤ (Submodule.span R'' (Set.range (scomp e ρ π))).comap ρ :=
    h.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => Submodule.subset_span ⟨x, rfl⟩))
  exact eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => this Submodule.mem_top)) h'

theorem IsCo.isCoinvariants_comp_baseChange (h : IsCo T χ π) (h' : IsBC ρ) (e : ∀ x, s (r x) = t x) (c : ∀ a, s (χ a) = χ' a) : IsCo T χ' (scomp e ρ π) := by
  refine ⟨by simp [h.act, c], span_scomp e h.span h'.span, fun N _ _ g hg => ?_⟩
  let := Module.compHom N s
  obtain ⟨f, hf⟩ := h.lift N ⟨g.toAddHom, fun a x => (map_smulₛₗ g a x).trans (congrArg (· • g x) (e a).symm)⟩
    fun a x => (hg a x).trans (congrArg (· • g x) (c a).symm)
  exact (h'.lift N ⟨f.toAddHom, f.map_smul⟩ fun a => a.elim).imp fun _ k x => (k _).trans (hf x)

theorem IsCo.isCoinvariants_of_baseChange_comp {N : Type} [AddCommGroup N] [Module R' N] {ρ : M' →ₗ[R'] N} {T' : ι → M' → M'} (h' : IsCo T' χ ρ) (h : IsBC π)
    (l : ∀ a, IsLinearMap R' (T' a)) (c : ∀ a x, T' a (π x) = π (T a x)) : IsCo T χ (ρ.comp π) := by
  refine ⟨by simp [← c, h'.act], span_scomp (t := r) (fun _ => rfl) h.span h'.span, fun N _ _ g hg => ?_⟩
  obtain ⟨f, hf⟩ := h.lift N g fun a => a.elim
  exact (h'.lift N f fun a => h.ext (f ∘ₗ (l a).mk') (χ a • f) (by simp [c, hf, hg])).imp fun _ k x => (k _).trans (hf x)

theorem IsCo.surjective (h : IsCo T χ π) (hr : Function.Surjective r) : Function.Surjective π := by
  have : RingHomSurjective r := ⟨hr⟩
  exact LinearMap.range_eq_top.1 ((Submodule.span_eq _).symm.trans h.span)

theorem IsBC.bijective {N : Type} [AddCommGroup N] [Module R N] {π : M →ₗ[R] N} (h : IsBC π) : Function.Bijective π :=
  ⟨(h.lift M .id fun a => a.elim).elim fun g e => Function.LeftInverse.injective (g := g) e, h.surjective Function.surjective_id⟩

theorem IsBC.eq_zero_iff [Module.Free R M] (h : IsBC π) (x : M) : π x = 0 ↔ x ∈ RingHom.ker r • (⊤ : Submodule R M) := by
  refine ⟨fun e => ?_, fun e => Submodule.smul_induction_on e (by simp +contextual) (by simp +contextual)⟩
  let b := Module.Free.chooseBasis R M
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ trivial
  obtain ⟨g, hg⟩ := h.lift R' (r.toSemilinearMap.comp (b.coord i)) fun a => a.elim
  exact (hg x).symm.trans (by rw [e, map_zero])

theorem IsBC.of_basis (b : Module.Basis ι R M) (b' : Module.Basis ι R' M') (e : ∀ i, π (b i) = b' i) : IsBC π :=
  ⟨fun a => a.elim, eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨_, e i⟩)) b'.span_eq, fun N _ _ g _ =>
    ⟨b'.constr R' fun i => g (b i), LinearMap.congr_fun (f := (b'.constr R' fun i => g (b i)).comp π) (g := g) (b.ext fun i => by simp [e])⟩⟩
end modules

theorem SMap.isRed {C : ModuleChainComplex R} {D : ModuleChainComplex R'} (u : SMap r C D) (h : ∀ n, IsBC (u.f n)) (_ : ∀ n, Module.Free R (C.X n)) {m : ℕ}
    (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(m : R)}) : u.IsRed m := by
  refine ⟨fun n => (h n).surjective hr, fun n x => ?_⟩
  rw [(h n).eq_zero_iff, hk, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp [Nat.cast_smul_eq_nsmul, eq_comm]

variable {𝒞 : Type*} [Category* 𝒞] {F : 𝒞 ⥤ ModuleChainComplex R} {G : 𝒞 ⥤ ModuleChainComplex R'} {G' : 𝒞 ⥤ ModuleChainComplex R''} {T : ι → ∀ X, F.obj X ⟶ F.obj X}

structure Uni (r : R →+* R') (F : 𝒞 ⥤ ModuleChainComplex R) (G : 𝒞 ⥤ ModuleChainComplex R') (T : ι → ∀ X, F.obj X ⟶ F.obj X) (χ : ι → R') where
  app : ∀ X, SMap r (F.obj X) (G.obj X)
  nat : ∀ {X Y} (f : X ⟶ Y) n x, (G.map f).f n ((app X).f n x) = (app Y).f n ((F.map f).f n x)
  isCo : ∀ X n, IsCo (fun a x => (T a X).f n x) χ ((app X).f n)

structure ComplexFunctorBaseChange (r : R →+* R') (F : 𝒞 ⥤ ModuleChainComplex R) (G : 𝒞 ⥤ ModuleChainComplex R') where
  app : ∀ X, SMap r (F.obj X) (G.obj X)
  nat : ∀ {X Y} (f : X ⟶ Y) n x, (G.map f).f n ((app X).f n x) = (app Y).f n ((F.map f).f n x)
  isBC : ∀ X n, IsBC ((app X).f n)

def ComplexFunctorBaseChange.uni (π : ComplexFunctorBaseChange r F G) : Uni r F G Empty.elim Empty.elim := ⟨π.app, π.nat, fun X n => by convert π.isBC X n⟩

def ComplexFunctorBaseChange.whisker {𝒟 : Type*} [Category* 𝒟] (π : ComplexFunctorBaseChange r F G) (K : 𝒟 ⥤ 𝒞) : ComplexFunctorBaseChange r (K ⋙ F) (K ⋙ G) :=
  ⟨fun _ => π.app _, fun _ => π.nat _, fun _ => π.isBC _⟩

theorem Uni.factor (π : Uni r F G T χ) (π' : Uni t F G' T χ') (s : R' →+* R'') (e : ∀ x, s (r x) = t x) (c : ∀ a, s (χ a) = χ' a) :
    ∃ ρ : ComplexFunctorBaseChange s G G', ∀ X n x, (ρ.app X).f n ((π.app X).f n x) = (π'.app X).f n x := by
  choose ρ b h using fun X n => (π.isCo X n).factor (π'.isCo X n) e c
  exact ⟨⟨fun X => ⟨ρ X, fun i j => (π.isCo X i).ext (((G'.obj X).d i j).hom.comp (ρ X i)) ((ρ X j).comp ((G.obj X).d i j).hom)
    (by simp [h, SMap.comm])⟩, fun {X Y} f n => (π.isCo X n).ext (((G'.map f).f n).hom.comp (ρ X n)) ((ρ Y n).comp ((G.map f).f n).hom)
    (by simp [h, Uni.nat]), b⟩, h⟩

theorem ComplexFunctorBaseChange.quasiIso (π : ComplexFunctorBaseChange r F G) {X Y : 𝒞} (f : X ⟶ Y) (hX : ∀ n, Module.Free R ((F.obj X).X n))
    (hY : ∀ n, Module.Free R ((F.obj Y).X n)) (h : QuasiIso (F.map f)) : QuasiIso (G.map f) := by
  have ex (X Y : 𝒞) (i j) (g : (F.obj X).X i ⟶ (F.obj Y).X j) :
      ∃ g' : (G.obj X).X i ⟶ (G.obj Y).X j, ∀ x, g' ((π.app X).f i x) = (π.app Y).f j (g x) := by
    obtain ⟨g', e⟩ := (π.isBC X i).lift _ (((π.app Y).f j).comp g.hom) fun a => a.elim
    exact ⟨ModuleCat.ofHom g', e⟩
  choose L hL using ex
  have ext {X : 𝒞} {i N} {a b : (G.obj X).X i ⟶ N} (e : ∀ x, a ((π.app X).f i x) = b ((π.app X).f i x)) : a = b :=
    ConcreteCategory.hom_ext _ _ ((π.isBC X i).ext a.hom b.hom e)
  let M {X Y : 𝒞} (g : F.obj X ⟶ F.obj Y) : G.obj X ⟶ G.obj Y :=
    ⟨fun i => L X Y i i (g.f i), fun i j _ => ext fun x => by simp only [ConcreteCategory.comp_apply, hL, SMap.comm, d_f]⟩
  have K {X Y : 𝒞} {a : F.obj X ⟶ F.obj Y} {b} (H : Homotopy (a ≫ b) (𝟙 _)) : Homotopy (M a ≫ M b) (𝟙 _) :=
    ⟨fun i j => L X X i j (H.hom i j), fun i j e => ext fun x => by simp [hL, H.zero i j e], fun i => ext fun x => by
      simpa [M, dNext, prevD, hL, SMap.comm] using congrArg ((π.app X).f i) (ConcreteCategory.congr_hom (H.comm i) x)⟩
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective _).1 h
  rw [show G.map f = (HomotopyEquiv.mk _ _ (K e.homotopyHomInvId) (K e.homotopyInvHomId)).hom from
    HomologicalComplex.hom_ext _ _ fun i => ext fun x => by simp [M, hL, he, π.nat]]
  exact HomotopyEquiv.quasiIso_hom _

end ArtinAllFields.GammaSpaceModel.Twist
