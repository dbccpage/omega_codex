import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
noncomputable section
namespace ArtinAllFields.EF.An.KosBC
open CategoryTheory Sh CochainComplex CochainComplex.mappingCone
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] {φ : R →+* R'} {A B : RepCochainComplex R G} {A' B' : RepCochainComplex R' G}

theorem ap {U V : Rep.{0} R G} {f g : U ⟶ V} (h : f = g) (x : U) : f.hom x = g.hom x := by rw [h]

section
variable (f : A ⟶ B) (i : ℤ)
def L : A.X (i + 1) →ₗ[R] (mappingCone f).X i := ((inl f).v (i + 1) i (by omega)).hom.toLinearMap
def T : B.X i →ₗ[R] (mappingCone f).X i := ((inr f).f i).hom.toLinearMap

theorem bij : Function.Bijective ((L f i).coprod (T f i)) := by
  let P := ((fst f).1.v i (i + 1) rfl).hom.toLinearMap
  let Q := ((snd f).v i i (add_zero i)).hom.toLinearMap
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => (P x, Q x), fun x => ?_, fun x => ap (id_X f i (i + 1) rfl) x⟩
  have a : P (L f i x.1) = x.1 := ap (inl_v_fst_v f (i + 1) i rfl) x.1
  have b : Q (L f i x.1) = 0 := ap (inl_v_snd_v f (i + 1) i (by omega)) x.1
  have c : P (T f i x.2) = 0 := ap (inr_f_fst_v f i (i + 1) rfl) x.2
  have d : Q (T f i x.2) = x.2 := ap (inr_f_snd_v f i) x.2
  simp [a, b, c, d]

def E : (A.X (i + 1) × B.X i) ≃ₗ[R] (mappingCone f).X i := .ofBijective _ (bij f i)
theorem E_apply (x) : E f i x = L f i x.1 + T f i x.2 := rfl

theorem d_E (x) : ((mappingCone f).d i (i + 1)).hom (E f i x) = E f (i + 1) (-(A.d _ _).hom x.1, (f.f _).hom x.1 + (B.d _ _).hom x.2) := by
  have a : ((mappingCone f).d i (i + 1)).hom (L f i x.1) = T f _ ((f.f _).hom x.1) - L f _ ((A.d _ _).hom x.1) :=
    ap (inl_v_d f (i + 1) i (i + 1 + 1) (by omega) (by omega)) x.1
  have b : ((mappingCone f).d i (i + 1)).hom (T f i x.2) = T f _ ((B.d _ _).hom x.2) := ap (inr_f_d f i (i + 1)) x.2
  simp only [E_apply, map_add, map_neg, a, b]; abel

theorem map_E {C D : RepCochainComplex R G} (g : C ⟶ D) (a b h x) : ((mappingCone.map f g a b h).f i).hom (E f i x) = E g i ((a.f _).hom x.1, (b.f _).hom x.2) := by
  have l : (inl f).v (i + 1) i (by omega) ≫ (mappingCone.map f g a b h).f i = a.f _ ≫ (inl g).v (i + 1) i (by omega) := by simp [mappingCone.map]
  have r : (inr f).f i ≫ (mappingCone.map f g a b h).f i = b.f _ ≫ (inr g).f i := by simp [mappingCone.map]
  rw [E_apply, map_add]
  exact congrArg₂ (· + ·) (ap l x.1) (ap r x.2)
end

def Comm (a : ComplexBaseChangeData φ A A') (b : ComplexBaseChangeData φ B B') (f : A ⟶ B) (f' : A' ⟶ B') : Prop := ∀ i v, (b.η i).f ((f.f i).hom v) = (f'.f i).hom ((a.η i).f v)

theorem ρ_E (f : A ⟶ B) (i g x) : ((mappingCone f).X i).ρ g (E f i x) = E f i ((A.X _).ρ g x.1, (B.X _).ρ g x.2) := by
  rw [E_apply, map_add]
  exact (congrArg₂ (· + ·) (Rep.hom_comm_apply _ g x.1) (Rep.hom_comm_apply _ g x.2)).symm

theorem cone {a : ComplexBaseChangeData φ A A'} {b : ComplexBaseChangeData φ B B'} {f f'} (h : Comm a b f f') :
    ∃ c : ComplexBaseChangeData φ (mappingCone f) (mappingCone f'), ∀ i x, (c.η i).f (E f i x) = E f' i ((a.η _).f x.1, (b.η _).f x.2) := by
  have (i : ℤ) : ∃ η : (mappingCone f).X i →ₛₗ[φ] (mappingCone f').X i, ∀ x, η (E f i x) = E f' i ((a.η _).f x.1, (b.η _).f x.2) :=
    ⟨(L f' i ∘ₛₗ (a.η _).f ∘ₛₗ LinearMap.fst R _ (B.X i) + T f' i ∘ₛₗ (b.η _).f ∘ₛₗ LinearMap.snd R (A.X (i + 1)) _) ∘ₛₗ (E f i).symm.toLinearMap,
      fun x => by simp [E_apply f']⟩
  choose η e using this
  refine ⟨⟨fun i => ⟨η i, fun g => (E f i).surjective.forall.2 fun x => by simp only [ρ_E, e, Semi.eqv]⟩, fun i j => ?_, fun i => ?_⟩, e⟩
  · obtain rfl | n := eq_or_ne (i + 1) j
    · exact (E f i).surjective.forall.2 fun x => by simp only [d_E, e, map_neg, map_add, a.d, b.d, h _ _]
    · rw [(mappingCone f).shape i j n, (mappingCone f').shape i j n]; exact fun _ => map_zero _
  · obtain ⟨_, u, u', hu⟩ := a.bc (i + 1)
    obtain ⟨_, v, v', hv⟩ := b.bc i
    exact ⟨_, (u.prod v).map (E f i), (u'.prod v').map (E f' i), by rintro (k | k) <;> simp [e, hu, hv]⟩

theorem comm_map {a : ComplexBaseChangeData φ A A'} {b : ComplexBaseChangeData φ B B'} {u : A ⟶ A} {u' : A' ⟶ A'} {v : B ⟶ B} {v' : B' ⟶ B'}
    {c : ComplexBaseChangeData φ (mappingCone u) (mappingCone u')} {d : ComplexBaseChangeData φ (mappingCone v) (mappingCone v')}
    (hc : ∀ i x, (c.η i).f (E u i x) = E u' i ((a.η _).f x.1, (a.η _).f x.2)) (hd : ∀ i x, (d.η i).f (E v i x) = E v' i ((b.η _).f x.1, (b.η _).f x.2))
    {f f'} (h : Comm a b f f') (e e') : Comm c d (mappingCone.map _ _ f f e) (mappingCone.map _ _ f' f' e') :=
  fun i => (E u i).surjective.forall.2 fun x => by simp only [map_E, hc, hd, h _ _]

variable {X Y : Kos ι (Rep.{0} R G)} {X' Y' : Kos ι (Rep.{0} R' G)}

variable (φ) in
def Pair (f : X ⟶ Y) (f' : X' ⟶ Y') : Prop :=
  ∃ (a : ComplexBaseChangeData φ X.C X'.C) (b : ComplexBaseChangeData φ Y.C Y'.C), (∀ k, Comm a a (X.U k) (X'.U k)) ∧ (∀ k, Comm b b (Y.U k) (Y'.U k)) ∧ Comm a b f.1 f'.1

theorem Pair.cone {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : Pair φ f f') (k) : Pair φ ((Kos.cone k).map f) ((Kos.cone k).map f') := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨c, hc⟩ := KosBC.cone (ha k)
  obtain ⟨d, hd⟩ := KosBC.cone (hb k)
  exact ⟨c, d, fun l => comm_map hc hc (ha l) (X.comm k l) (X'.comm k l), fun l => comm_map hd hd (hb l) (Y.comm k l) (Y'.comm k l), comm_map hc hd h (f.2 k) (f'.2 k)⟩

theorem Pair.cones {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : Pair φ f f') : ∀ l, Pair φ ((Kos.cones l).map f) ((Kos.cones l).map f')
  | [] => h
  | k :: l => (h.cones l).cone k

theorem Pair.kos [Fintype ι] {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : Pair φ f f') : ∃ (a : ComplexBaseChangeData φ _ _) (b : _), Comm a b (kos.map f) (kos.map f') :=
  have ⟨a, b, _, _, h⟩ := h.cones Finset.univ.toList
  ⟨a, b, h⟩

variable {U V : Rep.{0} R G} {U' V' : Rep.{0} R' G}

theorem subsingleton (U : Rep.{0} R G) {i : ℤ} (h : i ≠ 0) : Subsingleton ((Sh.one.obj U).X i) :=
  subsingleton_of_forall_eq 0 (ap ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 U i h).eq_of_src (𝟙 _) 0))

theorem single (w : Semi φ U U') (h : IsBC w.f) : ∃ a : ComplexBaseChangeData φ (Sh.one.obj U) (Sh.one.obj U'), a.η 0 = w := by
  refine ⟨⟨Function.update (fun i => ⟨0, by simp⟩) 0 w, fun _ _ _ => map_zero _, fun i => ?_⟩, rfl⟩
  obtain rfl | n := eq_or_ne i 0
  · exact h
  · have := subsingleton U n
    have := subsingleton U' n
    exact ⟨Empty, .empty _, .empty _, nofun⟩

theorem one_map (f : U ⟶ V) : (Sh.one.map f).f 0 = f := rfl

theorem comm_single {a : ComplexBaseChangeData φ (Sh.one.obj U) (Sh.one.obj U')} {b : ComplexBaseChangeData φ (Sh.one.obj V) (Sh.one.obj V')} {w : Semi φ U U'} {z : Semi φ V V'}
    (ha : a.η 0 = w) (hb : b.η 0 = z) {f : U ⟶ V} {f' : U' ⟶ V'} (h : ∀ x, z.f (f.hom x) = f'.hom (w.f x)) : Comm a b (Sh.one.map f) (Sh.one.map f') := fun i v => by
  obtain rfl | n := eq_or_ne i 0
  · subst ha hb; exact h v
  · exact (subsingleton V' n).elim _ _

end ArtinAllFields.EF.An.KosBC
