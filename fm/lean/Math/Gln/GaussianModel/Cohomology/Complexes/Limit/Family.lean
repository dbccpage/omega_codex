import Gln.GaussianModel.Cohomology.Complexes.Limit.Space
import Gln.GaussianModel.Cohomology.Complexes.Limit.RegularOnRay

noncomputable section
namespace GaussianCohomology.Cut.Limit
open CategoryTheory Filter Topology Function RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep

section
variable {k Λ Λ' : Type} [Field k] {X : Variety k} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra k Λ']

theorem exists_modHom (E : X.Rep Λ) (F : X.Rep Λ') (f : ∀ g, E.Part g →+ F.Part g) (c : ∀ s g h e m, f h (E.mulPart s g h e m) = F.mulPart s g h e (f g m)) :
    ∃ u : E.toMod ⟶ F.toMod, ∀ g m, u m.1 = (f g m).1 :=
  ⟨Mod.homOfParts (fun g => .mk' (fun m => ⟨_, (f g ⟨m.1, m.2⟩).2⟩) fun m n => Subtype.ext (congrArg Part.val ((f g).map_add ⟨m.1, m.2⟩ ⟨n.1, n.2⟩)))
    fun g h x hx m => congrArg Part.val (c ⟨g, x, hx⟩ h (g + h) (add_comm ..) ⟨m.1, m.2⟩), fun _ m => Mod.homOfParts_apply _ _ m.2⟩

theorem exists_repHom (E F : X.Rep Λ) (f : ∀ g, E.Part g →ₗ[Λ] F.Part g) (c : ∀ s g h e m, f h (E.mulPart s g h e m) = F.mulPart s g h e (f g m)) :
    ∃ u : E ⟶ F, ∀ g, u.part g = f g := by
  obtain ⟨u, e⟩ := exists_modHom E F (fun g => (f g).toAddMonoidHom) c
  refine ⟨⟨u, fun r => E.toMod.induction (fun g m h => ?_) (by simp +contextual)⟩, fun g => LinearMap.ext fun m => Rep.Part.ext (e g m)⟩
  exact (e g (r • ⟨m, h⟩)).trans ((congrArg Part.val ((f g).map_smul r _)).trans (congrArg (F.act r) (e g ⟨m, h⟩).symm))

end

variable {k ι L : Type} [Field k] {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [Ring L] [Algebra k L] (π : (∀ i, R i) →ₐ[k] L)
  {X : Variety k} (M : ∀ i, X.Rep (R i)) {N P : ∀ i, X.Rep (R i)} {g h : X.G} {b : ℕ}

theorem exists_product : ∃ (N : X.Rep (∀ i, R i)) (f : ∀ g, (∀ i, (M i).Part g) ≃ₗ[∀ i, R i] N.Part g),
    ∀ s g h e v, N.mulPart s g h e (f g v) = f h fun i => (M i).mulPart s g h e (v i) := by
  let P : X.Parts fun g => ∀ i, (M i).Part g :=
    ⟨fun e => .mk₂ k (fun a v i => (M i).mulPart ⟨_, a, a.2⟩ _ _ ((add_comm ..).trans e) (v i)) (by intros; ext; simp [add_smul]) (by intros; ext; simp)
      (by intros; ext; simp) (by intros; ext; simp), by intros; ext; simp, by intros; ext; simp [mul_smul]⟩
  have c (r : ∀ i, R i) g h (a : X.deg g) (v : ∀ i, (M i).Part h) : P.act rfl a (r • v) = r • P.act rfl a v := funext fun i =>
    ((M i).mulPart ⟨_, a, a.2⟩ _ _ (add_comm h g)).map_smul (r i) (v i)
  exact ⟨Variety.Rep.ofParts P c, partsEquiv P c, fun s g h e v => Rep.Part.ext (P.smul_of ((add_comm ..).trans e) s.mem v)⟩

def family : X.Rep (∀ i, R i) := (exists_product M).choose

def toFamily : ∀ g, (∀ i, (M i).Part g) ≃ₗ[∀ i, R i] (family M).Part g := (exists_product M).choose_spec.choose

theorem mul_toFamily (s e v) : (family M).mulPart s g h e (toFamily M g v) = toFamily M h fun i => (M i).mulPart s g h e (v i) :=
  (exists_product M).choose_spec.choose_spec s g h e v

theorem exists_proj (i : ι) : ∃ p, IsMap (Pi.evalAlgHom k R i) (family M) (M i) p ∧ ∀ g v, p (toFamily M g v).1 = (v i).1 := by
  obtain ⟨p, e⟩ := exists_modHom (family M) (M i) (fun g => (Pi.evalAddMonoidHom _ i).comp (toFamily M g).symm.toAddMonoidHom)
    fun s g h e => (toFamily M g).surjective.forall.2 (by simp [mul_toFamily])
  refine ⟨p, ⟨(IsChange.of_parts (changes_id X (Pi.evalAlgHom k R i)) (E := family M) (E' := M i) p.hom fun g => ⟨_, ?_, e g⟩).induces⟩, by simp [e]⟩
  exact (induces_eval (R := R) (V := fun i => (M i).Part g) i).congr (toFamily M g).toAddMonoidHom (.id _) (toFamily M g).bijective bijective_id
    (toFamily M g).map_smul (fun _ _ => rfl) fun v => congrFun ((toFamily M g).symm_apply_apply v) i

theorem regular_family [X.Projective] (r : ∀ i, (M i).Regular X.pol g) : (family M).Regular X.pol g :=
  (Mod.regular_iff X.coordinates X.polarises_pol).2 fun n q c hc z => by
    choose p _ e using exists_proj M
    have ex i : ∃ b : ∀ T : Finset (Fin X.width), (M i).Part (g + n • X.pol + ∑ j ∈ T, (X.coordinates.form j).deg),
        Koszul.d (fun j => (X.coordinates.form j).val) (fun T => (b T).1) = (p i).hom ∘ c := by
      obtain w | ⟨_, b, -, hb, w⟩ := ((Mod.regular_iff X.coordinates X.polarises_pol).1 (r i) n q).cases (c := (p i).hom ∘ c)
        ⟨fun T => (p i).map_mem (hc.mem T), fun T t => by simp [hc.zero T t]⟩ (by rw [Koszul.d_comp, z]; ext; simp)
      exacts [⟨0, (map_zero _).trans w.symm⟩, ⟨fun T => ⟨_, hb.mem T⟩, w⟩]
    choose b w using ex
    refine ⟨fun T => (toFamily M _ (b · T)).1, funext fun T => ?_⟩
    have inj (x y : family M) (h : ∀ i, p i x = p i y) : x = y := by
      rw [← sub_eq_zero, ← (family M).sum_proj (x - y)]
      refine Finset.sum_eq_zero fun g _ => ?_
      obtain ⟨v, hv⟩ := (toFamily M g).surjective ((family M).toPart g (x - y))
      obtain rfl : v = 0 := funext fun i => Part.val_eq_zero.1 (by rw [← e, hv]; exact (Mod.proj_hom (p i) g _).symm.trans (by simp [h]))
      exact congrArg Part.val (hv.symm.trans (map_zero _))
    refine inj _ _ fun i => (congrFun (Koszul.d_comp _ (p i).hom _) T).symm.trans ?_
    simpa only [comp_def, e] using congrFun (w i) T

def ulim : X.Rep L := (family M).map π

def mk (g : X.G) : (∀ i, (M i).Part g) →ₛₗ[(π : (∀ i, R i) →+* L)] (ulim π M).Part g := (((family M).isMap π).part g).comp (toFamily M g).toLinearMap

theorem induced_mk (g) : IsInduced (mk π M g) :=
  (((family M).isMap π).induced g).congr (toFamily M g).symm (.refl ..) fun _ => congrArg (((family M).isMap π).part g) (LinearEquiv.apply_symm_apply ..)

theorem mul_mk (s e v) : (ulim π M).mulPart s g h e (mk π M g v) = mk π M h fun i => (M i).mulPart s g h e (v i) :=
  Rep.Part.ext ((((family M).toMap π).hom.map_smul s.val (toFamily M g v).1).symm.trans (congrArg ((family M).toMap π ·.1) (mul_toFamily M s e v)))

theorem mk_surjective (s : Surjective π) (g) : Surjective (mk π M g) := fun z => (induced_mk π M g).induction z
  (s.forall.2 fun r v => ⟨r • v, map_smulₛₗ ..⟩) (by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, map_add ..⟩)

variable {M} (u : ∀ i, M i ⟶ N i) (v : ∀ i, N i ⟶ P i)

theorem exists_limMap : ∃ w : ulim π M ⟶ ulim π N, ∀ g x, w.part g (mk π M g x) = mk π N g fun i => (u i).part g (x i) := by
  obtain ⟨p, e⟩ := exists_repHom (family M) (family N) (fun g => (toFamily N g).toLinearMap ∘ₗ
    (⟨⟨fun x i => (u i).part g (x i), fun _ _ => by ext1; simp⟩, fun _ _ => by ext1; simp⟩ : (∀ i, (M i).Part g) →ₗ[∀ i, R i] ∀ i, (N i).Part g) ∘ₗ (toFamily M g).symm.toLinearMap)
    fun s g h e => (toFamily M g).surjective.forall.2 fun x => by simp [mul_toFamily]; ext; simp
  obtain ⟨w, z⟩ := ((family M).isMap π).exists_hom ((family N).isMap π) p
  exact ⟨w, fun g x => Rep.Part.ext ((z (toFamily M g x).1).trans
    (congrArg ((family N).toMap π ·.1) (show p.part g (toFamily M g x) = toFamily N g fun i => (u i).part g (x i) by simp [e])))⟩

def limMap : ulim π M ⟶ ulim π N := (exists_limMap π u).choose

@[simp] theorem limMap_mk (x) : (limMap π u).part g (mk π M g x) = mk π N g fun i => (u i).part g (x i) := (exists_limMap π u).choose_spec g x

variable {u v}

theorem limMap_surjective (h : ∀ i, Surjective ((u i).part g)) : Surjective ((limMap π u).part g) := fun z => (induced_mk π N g).induction z
  (fun r x => by choose y e using fun i => h i (x i); exact ⟨r • mk π M g y, by simp [e]⟩) (by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, map_add ..⟩)

variable (u g) in
def piPart : (∀ i, (M i).Part g) →ₗ[∀ i, R i] ∀ i, (N i).Part g := ⟨⟨fun x i => (u i).part g (x i), fun _ _ => by ext1; simp⟩, fun _ _ => by ext1; simp⟩

variable [∀ i, Norm (R i)] [∀ i, Neumann (R i)]

theorem limMap_injective (h : ∀ i, Injective ((u i).part g)) : Injective ((limMap π u).part g) :=
  (induced_mk π M g).injective (induced_mk π N g) (f := piPart g u) (limMap_mk π u) fun _ _ e => funext fun i => h i (congrFun e i)

theorem limMap_bijective (h : ∀ i, Bijective ((u i).part g)) : Bijective ((limMap π u).part g) := ⟨limMap_injective π (h · |>.1), limMap_surjective π (h · |>.2)⟩

theorem limMap_exact (h : ∀ i, Exact (u i).hom (v i).hom) (g) : Exact ((limMap π u).part g) ((limMap π v).part g) :=
  (induced_mk π M g).exact (induced_mk π N g) (induced_mk π P g) (f := piPart g u) (g := piPart g v) (limMap_mk π u) (limMap_mk π v) fun x =>
    funext_iff.trans ((forall_congr' fun i => part_exact (h i) g (x i)).trans (Classical.skolem.trans (exists_congr fun y => (funext_iff (f := piPart g u y)).symm)))

variable [X.Projective]

theorem reg_family (r : ∀ i, Reg b (M i)) (c : ∀ n ≥ b, ∃ c : ℕ, ∀ i, rdim (R i) ((M i).Part (n • X.pol)) ≤ c) : Reg b (family M) := fun n l =>
  ⟨(on_ray (Q := (family M).Good)).2 (regular_family M (r · |>.regular)) n l, (space_pi (r · n l |>.2) (c n l).choose_spec).congr (toFamily M _)⟩

theorem Reg.same {M : X.Rep (∀ i, R i)} (r : Reg b M) : Same b (M.map π) (ulim π fun i => M.map (Pi.evalAlgHom k R i)) := by
  let N i := M.map (Pi.evalAlgHom k R i)
  have c i : IsMap _ M (N i) _ := M.isMap (Pi.evalAlgHom k R i)
  let f g : M.Part g →ₗ[∀ i, R i] ∀ i, (N i).Part g := ⟨⟨fun x i => (c i).part g x, fun _ _ => by ext1; simp⟩, fun r x => funext fun i => ((c i).part g).map_smulₛₗ r x⟩
  obtain ⟨p, e⟩ := exists_repHom M (family N) (fun g => (toFamily N g).toLinearMap ∘ₗ f g) fun s g h e x =>
    .trans (congrArg (toFamily N h) (by exact funext fun i => Rep.Part.ext ((M.toMap (Pi.evalAlgHom k R i)).hom.map_smul s.val x.1))) (mul_toFamily N s e (f g x)).symm
  obtain ⟨w, z⟩ := (M.isMap π).exists_hom ((family N).isMap π) p
  refine .of w fun n l => ?_
  have i : Bijective (p.part (n • X.pol)) := e _ ▸ (toFamily N _).bijective.comp (bijective_pi (r n l).2 fun i => ((c i).induced _).induces)
  exact ⟨((M.isMap π).induced _).injective (((family N).isMap π).induced _) (f := p.part _) (fun x => Rep.Part.ext (z x.1)) i.1,
    ((M.isMap π).induced _).surjective (((family N).isMap π).induced _) (f := p.part _) (fun x => Rep.Part.ext (z x.1)) i.2⟩

attribute [irreducible] mk

end GaussianCohomology.Cut.Limit
