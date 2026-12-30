import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.ProjectiveModels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Truncation

namespace ArtinSoluble.R.T2
open Function
variable {A : Type} [CommRing A] {T T' N N' M M' X X' : T2 A}

def Hom.Homotopic₂ (f g : T.Hom N) : Prop :=
  ∃ h : T.Z →ₗ[A] N.C, (∀ x, f.c x = g.c x + h (T.d x)) ∧ ∀ x, f.z x = g.z x + N.d (h x)

namespace Hom
variable {f f' f'' : T.Hom N} {g : N.Hom M}

theorem Homotopic₂.symm : f.Homotopic₂ f' → f'.Homotopic₂ f := fun ⟨h, a, b⟩ => ⟨-h, by simp [a], by simp [b]⟩
theorem Homotopic₂.trans : f.Homotopic₂ f' → f'.Homotopic₂ f'' → f.Homotopic₂ f'' := fun ⟨h, a, b⟩ ⟨h', a', b'⟩ =>
  ⟨h' + h, by simp [a, a', add_assoc], by simp [b, b', add_assoc]⟩
theorem Homotopic₂.post (g : N.Hom M) : f.Homotopic₂ f' → (g.comp f).Homotopic₂ (g.comp f') := fun ⟨h, a, b⟩ =>
  ⟨g.c ∘ₗ h, by simp [a], by simp [b, g.comm]⟩
theorem Homotopic₂.pre (g : T'.Hom T) : f.Homotopic₂ f' → (f.comp g).Homotopic₂ (f'.comp g) := fun ⟨h, a, b⟩ =>
  ⟨h ∘ₗ g.z, by simp [a, g.comm], by simp [b]⟩

theorem Homotopic₂.qis (H : f.Homotopic₂ f') (q : f'.IsQuasiIso) : f.IsQuasiIso := by
  obtain ⟨h, a, b⟩ := H
  refine ⟨fun c e e' => q.inj c e (by simpa [a, e] using e'), fun z c e => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl, hx⟩ := q.mid z (c - h z) (by simp [← e, b])
    exact ⟨x, rfl, by simp [a, hx]⟩
  · obtain ⟨x, c, e⟩ := q.surj z
    exact ⟨x, c + h x, by simp [b, e, add_assoc]⟩

theorem IsQuasiIso.injective (hg : g.IsQuasiIso) : Injective (N.d.prod g.c) :=
  (injective_iff_map_eq_zero _).2 fun c h => hg.inj c (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem IsQuasiIso.factor (hg : g.IsQuasiIso) {V : Type} [AddCommGroup V] [Module A V] (z : V →ₗ[A] N.Z) (c : V →ₗ[A] M.C)
    (h : ∀ x, g.z (z x) = M.d (c x)) : ∃ l : V →ₗ[A] N.C, ∀ x, N.d (l x) = z x ∧ g.c (l x) = c x := by
  simpa using exists_factor hg.injective (z.prod c) fun x => by simpa using hg.mid _ _ (h x)

theorem IsQuasiIso.of_comp (hg : g.IsQuasiIso) (q : (g.comp f).IsQuasiIso) : f.IsQuasiIso := by
  refine ⟨fun c e e' => q.inj c e (by simp [e']), fun z c e => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl, hx⟩ := q.mid z (g.c c) (by simp [e, g.comm])
    exact ⟨x, rfl, hg.injective (Prod.ext ((f.comm x).symm.trans e) hx)⟩
  · obtain ⟨x, c, e : g.z (f.z x) = _⟩ := q.surj (g.z z)
    obtain ⟨y, hy, -⟩ := hg.mid (f.z x - z) c (by simp [e])
    exact ⟨x, y, by simp [hy]⟩

theorem IsQuasiIso.cancel (hg : g.IsQuasiIso) : (g.comp f).Homotopic₂ (g.comp f') → f.Homotopic₂ f' := fun ⟨h, a, b⟩ => by
  simp at a b
  obtain ⟨l, hl⟩ := hg.factor (f.z - f'.z) h (by simp [b])
  exact ⟨l, fun x => hg.injective (by simp [hl, a, Hom.comm]), by simp [hl]⟩

theorem IsQuasiIso.exists_homotopic_lift (hg : g.IsQuasiIso) {u : A} (hT : ProjMod u T.Z) (kZ : ∀ z : N.Z, u • z = 0) (kC : ∀ c : M.C, u • c = 0)
    (k : T.Hom M) : ∃ f : T.Hom N, (g.comp f).Homotopic₂ k := by
  obtain ⟨s, hs⟩ := hT _ _ (g.z.coprod (-M.d)) k.z (fun x => Prod.ext (kZ _) (kC _)) fun x => by
    obtain ⟨z, c, e⟩ := hg.surj (k.z x)
    exact ⟨(z, c), by simp [e]⟩
  obtain ⟨l, hl⟩ := hg.factor (.fst _ _ _ ∘ₗ s ∘ₗ T.d) (k.c + .snd _ _ _ ∘ₗ s ∘ₗ T.d) (by simp [← k.comm, ← hs])
  exact ⟨⟨l, .fst _ _ _ ∘ₗ s, fun x => (hl x).1.symm⟩, .snd _ _ _ ∘ₗ s, fun x => (hl x).2, by simp [← hs]⟩

theorem Homotopic₂.zigzag {a : T.Hom M} {a' : T'.Hom M'} {i : N.Hom M} {i' : N'.Hom M'} {q : N.Hom X} {q' : N'.Hom X'}
    {l : T.Hom N} {l' : T'.Hom N'} {τ : T.Hom T'} {α : M.Hom M'} {β : N.Hom N'} {ψ : X.Hom X'} (hi : i'.IsQuasiIso)
    (h : (i.comp l).Homotopic₂ a) (h' : (i'.comp l').Homotopic₂ a') (e1 : α.comp a = a'.comp τ) (e2 : α.comp i = i'.comp β)
    (e3 : q'.comp β = ψ.comp q) : ((q'.comp l').comp τ).Homotopic₂ (ψ.comp (q.comp l)) := by
  have h : ((α.comp i).comp l).Homotopic₂ _ := h.post α
  rw [e1, e2] at h
  show Homotopic₂ _ ((ψ.comp q).comp l)
  rw [← e3]
  exact (hi.cancel (f := l'.comp τ) (f' := β.comp l) ((h'.pre τ).trans h.symm)).post q'

end Hom

@[reducible] def Res.push (P : N.Res) {g : N.Hom M} (hg : g.IsQuasiIso) : M.Res where
  P0 := P.P0
  P1 := P.P1
  P2 := P.P2
  d0 := P.d0
  d1 := P.d1
  a1 := g.c ∘ₗ P.a1
  a2 := g.z ∘ₗ P.a2
  dd := P.dd
  a1_d0 := by simp [P.a1_d0]
  comm := by simp [P.comm, g.comm]
  inj := P.inj
  ex1 x h h' := P.ex1 x h (hg.inj _ (by simp [← P.comm, h]) h')
  ex2 x c h := by
    obtain ⟨y, e, rfl⟩ := hg.mid _ _ h
    obtain ⟨w, e', rfl⟩ := P.ex2 _ _ e.symm
    exact ⟨w, e', rfl⟩
  surj z := by
    obtain ⟨y, c, h⟩ := hg.surj z
    obtain ⟨x, c', h'⟩ := P.surj y
    exact ⟨x, c + g.c c', by simp [h', h, g.comm, add_assoc]⟩

variable {C D D' E : Cx A}

theorem bijective_H_iff (φ : Cx.Hom C D) (n) : Bijective (φ.H n) ↔
    (∀ x, C.d n x = 0 → φ.f n x ∈ D.B n → x ∈ C.B n) ∧ ∀ y, D.d n y = 0 → ∃ x, C.d n x = 0 ∧ φ.f n x - y ∈ D.B n := by
  rw [Bijective, injective_iff_map_eq_zero]
  refine and_congr ⟨fun H x hx h => C.cls_eq_zero.1 (H (C.cls x hx) (D.cls_eq_zero.2 h)), fun H c h => ?_⟩
    ⟨fun H y hy => ?_, fun H c => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := C.cls_surj c
    exact C.cls_eq_zero.2 (H x hx (D.cls_eq_zero.1 h))
  · obtain ⟨c, h⟩ := H (D.cls y hy)
    obtain ⟨x, hx, rfl⟩ := C.cls_surj c
    exact ⟨x, hx, D.cls_eq_cls.1 h⟩
  · obtain ⟨y, hy, rfl⟩ := D.cls_surj c
    obtain ⟨x, hx, h⟩ := H y hy
    exact ⟨C.cls x hx, D.cls_eq_cls.2 h⟩

@[reducible] def ofComplex₂ (C : Cx A) : T2 A where
  C := C.X 1 ⧸ LinearMap.range (C.d 0)
  Z := LinearMap.ker (C.d 2)
  d := Submodule.liftQ _ (Cech.trunc C).d (by rintro _ ⟨x, rfl⟩; exact Subtype.ext (C.dd 0 x))

def ofHom (φ : Cx.Hom C D) : (ofComplex₂ C).Hom (ofComplex₂ D) where
  c := Submodule.mapQ _ _ (φ.f 1) fun _ => φ.mem_B (n := 1)
  z := (Cech.truncMap φ).z
  comm := by rintro ⟨x⟩; exact (Cech.truncMap φ).comm x

theorem ofHom_sq {φ : Cx.Hom C D} {ψ : Cx.Hom D E} {φ' : Cx.Hom C D'} {ψ' : Cx.Hom D' E}
    (h : ∀ n x, ψ.f n (φ.f n x) = ψ'.f n (φ'.f n x)) : (ofHom ψ).comp (ofHom φ) = (ofHom ψ').comp (ofHom φ') :=
  Hom.ext (by rintro ⟨x⟩; exact congrArg (Submodule.mkQ _) (h 1 x)) fun x => Subtype.ext (h 2 x.1)

theorem ofHom_quasiIso {φ : Cx.Hom C D} (h1 : Bijective (φ.H 1)) (h2 : Bijective (φ.H 2)) : (ofHom φ).IsQuasiIso := by
  rw [bijective_H_iff] at h1 h2
  refine ⟨?_, ?_, fun z => ?_⟩
  · rintro ⟨x⟩ e e'
    exact (Submodule.Quotient.mk_eq_zero _).2 (h1.1 x (congrArg Subtype.val e) ((Submodule.Quotient.mk_eq_zero _).1 e'))
  · rintro z ⟨y⟩ e
    have e : φ.f 2 z.1 = D.d 1 y := congrArg Subtype.val e
    obtain ⟨x, hx⟩ := h2.1 z.1 z.2 ⟨y, e.symm⟩
    obtain ⟨w, hw, h⟩ := h1.2 (y - φ.f 1 x) (by rw [map_sub, φ.comm, hx, ← e, sub_self])
    exact ⟨Submodule.Quotient.mk (w + x), Subtype.ext (show C.d 1 (w + x) = _ by rw [map_add, hw, hx, zero_add]),
      (Submodule.Quotient.eq _).2 (show φ.f 1 (w + x) - y ∈ D.B 1 by rwa [map_add, ← sub_sub_eq_add_sub])⟩
  · obtain ⟨x, hx, y, hy⟩ := h2.2 z.1 z.2
    exact ⟨⟨x, hx⟩, Submodule.Quotient.mk y, Subtype.ext (eq_add_of_sub_eq' hy.symm)⟩

def toTrunc (h : ∀ x : C.X 0, x = 0) : (ofComplex₂ C).Hom (Cech.trunc C) :=
  ⟨Submodule.liftQ _ .id (by rintro _ ⟨x, rfl⟩; simp [h x]), .id, by rintro ⟨x⟩; rfl⟩

theorem toTrunc_quasiIso_of_eq_zero (h : ∀ x : C.X 0, x = 0) : (toTrunc h).IsQuasiIso :=
  ⟨by rintro ⟨x⟩ - (rfl : x = 0); rfl, fun _ c e => ⟨Submodule.Quotient.mk c, e.symm, rfl⟩,
    fun z => ⟨z, 0, by rw [map_zero, add_zero]; rfl⟩⟩

end ArtinSoluble.R.T2
