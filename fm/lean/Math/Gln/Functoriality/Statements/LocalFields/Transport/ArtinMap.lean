import Gln.Functoriality.Statements.LocalFields.Transport.Defs
open Matrix
noncomputable section
namespace LocalFieldTransport
namespace ArtinClauseTransport
section gen
variable {K K' B B' : Type} [Field K] [Field K'] [Field B] [Field B'] [Algebra K B] [Algebra K' B']

theorem key (c : K ≃+* K') (b : B ≃+* B') (hc : ∀ a, b (algebraMap K B a) = algebraMap K' B' (c a))
    (L : IntermediateField K B) [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ (L' : IntermediateField K' B') (_ : FiniteDimensional K' L') (_ : IsAbelianGalois K' L') (e : L ≃+* L'),
      (∀ u : L, ((e u : L') : B') = b u) ∧ ∀ u : L, Algebra.norm K' (e u) = c (Algebra.norm K u) := by
  let S : Subfield B' := L.toSubfield.map (b : B →+* B')
  have hS : ∀ z, z ∈ S ↔ b.symm z ∈ L := fun z => by
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : b.symm (b u) = u := b.symm_apply_apply u
      change b.symm (b u) ∈ L
      rw [this]; exact hu
    · intro h
      exact ⟨b.symm z, h, b.apply_symm_apply z⟩
  have hA : ∀ a, algebraMap K' B' a ∈ S := fun a => by
    rw [hS]
    have : b.symm (algebraMap K' B' a) = algebraMap K B (c.symm a) := by
      rw [RingEquiv.symm_apply_eq, hc, c.apply_symm_apply]
    rw [this]; exact L.algebraMap_mem _
  let L' : IntermediateField K' B' := S.toIntermediateField hA
  have hm : ∀ z, z ∈ L' ↔ b.symm z ∈ L := hS
  let e : L ≃+* L' :=
    { toFun := fun u => ⟨b u, (hm _).2 (by rw [b.symm_apply_apply]; exact u.2)⟩
      invFun := fun v => ⟨b.symm v, (hm _).1 v.2⟩
      left_inv := fun u => Subtype.ext (b.symm_apply_apply _)
      right_inv := fun v => Subtype.ext (b.apply_symm_apply _)
      map_mul' := fun u v => Subtype.ext (map_mul b _ _)
      map_add' := fun u v => Subtype.ext (map_add b _ _) }
  have he : (algebraMap K' L').comp (c : K →+* K') = (e : L →+* L').comp (algebraMap K L) :=
    RingHom.ext fun a => Subtype.ext (hc a).symm
  have h1 : FiniteDimensional K' L' := Module.Finite.of_equiv_equiv c e he
  have h2 : IsGalois K' L' := IsGalois.of_equiv_equiv (f := c) (g := e) he
  have hcj : ∀ (s : L' ≃ₐ[K'] L') (a : K), e.symm (s (e (algebraMap K L a))) = algebraMap K L a := fun s a => by
    have h0 : e (algebraMap K L a) = algebraMap K' L' (c a) := (RingHom.congr_fun he a).symm
    rw [h0, s.commutes, ← h0, e.symm_apply_apply]
  let cj : (L' ≃ₐ[K'] L') → (L ≃ₐ[K] L) := fun s =>
    AlgEquiv.ofRingEquiv (f := (e.trans s.toRingEquiv).trans e.symm) (hcj s)
  have h3 : IsMulCommutative (L' ≃ₐ[K'] L') := ⟨⟨fun s t => by
    ext1 v
    have h4 := IsMulCommutative.is_comm.comm (cj s) (cj t)
    have h5 := DFunLike.congr_fun h4 (e.symm v)
    have h7 : ∀ (r : L' ≃ₐ[K'] L') (u : L), cj r u = e.symm (r (e u)) := fun _ _ => rfl
    have h8 : cj s (cj t (e.symm v)) = cj t (cj s (e.symm v)) := h5
    have h6 : e.symm (s (t v)) = e.symm (t (s v)) := by
      simpa only [h7, e.apply_symm_apply] using h8
    exact e.symm.injective h6⟩⟩
  refine ⟨L', h1, { toIsGalois := h2, toIsMulCommutative := h3 }, e, fun _ => rfl, fun u => ?_⟩
  rw [Algebra.norm_eq_of_equiv_equiv c e he u, c.apply_symm_apply]

theorem fixes_iff_norm_transport (c : K ≃+* K') (b : B ≃+* B') (L : IntermediateField K B) (L' : IntermediateField K' B')
    (e : L ≃+* L') (he : ∀ u : L, ((e u : L') : B') = b u)
    (hn : ∀ u : L, Algebra.norm K' (e u) = c (Algebra.norm K u))
    (s : B → B) (s' : B' → B') (hs : ∀ z, b (s z) = s' (b z)) (t : K) (t' : K') (ht : c t = t') :
    ((∀ z ∈ L, s z = z) ↔ ∃ u : L, t = Algebra.norm K u) ↔
      ((∀ z ∈ L', s' z = z) ↔ ∃ u : L', t' = Algebra.norm K' u) := by
  refine iff_congr ⟨fun H z hz => ?_, fun H z hz => ?_⟩ ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := e.surjective ⟨z, hz⟩
    have hz' : z = b u := by rw [← he, hu]
    rw [hz', ← hs, H u u.2]
  · have h := H _ (e ⟨z, hz⟩).2
    have h2 : ((e ⟨z, hz⟩ : L') : B') = b z := he ⟨z, hz⟩
    rw [h2, ← hs] at h
    exact b.injective h
  · rintro ⟨u, hu⟩
    exact ⟨e u, by rw [hn, ← hu, ht]⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := e.surjective v
    exact ⟨u, c.injective (by rw [ht, hv, hn])⟩
end gen

section gen2
variable {K K' M M' : Type} [Field K] [Field K'] [Field M] [Field M']

theorem frk (f : K →+* M) (f' : K' →+* M') (c : K ≃+* K') (d : M ≃+* M') (h : ∀ a, d (f a) = f' (c a)) :
    (letI := f.toAlgebra; Module.finrank K M) = (letI := f'.toAlgebra; Module.finrank K' M') := by
  let := f.toAlgebra
  let := f'.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv c d (RingHom.ext fun a => (h a).symm)

theorem trc (f : K →+* M) (f' : K' →+* M') (c : K ≃+* K') (d : M ≃+* M') (h : ∀ a, d (f a) = f' (c a)) (a : M) :
    c (letI := f.toAlgebra; Algebra.trace K M a) = (letI := f'.toAlgebra; Algebra.trace K' M' (d a)) := by
  let := f.toAlgebra
  let := f'.toAlgebra
  have he : (algebraMap K' M').comp (c : K →+* K') = (d : M →+* M').comp (algebraMap K M) :=
    RingHom.ext fun a => (h a).symm
  change c (Algebra.trace K M a) = Algebra.trace K' M' (d a)
  rw [Algebra.trace_eq_of_equiv_equiv c d he a, c.apply_symm_apply]

theorem map_norm_of_compatible_ringEquiv (f : K →+* M) (f' : K' →+* M') (c : K ≃+* K') (d : M ≃+* M') (h : ∀ a, d (f a) = f' (c a)) (a : M) :
    c (letI := f.toAlgebra; Algebra.norm K a) = (letI := f'.toAlgebra; Algebra.norm K' (d a)) := by
  let := f.toAlgebra
  let := f'.toAlgebra
  have he : (algebraMap K' M').comp (c : K →+* K') = (d : M →+* M').comp (algebraMap K M) :=
    RingHom.ext fun a => (h a).symm
  change c (Algebra.norm K a) = Algebra.norm K' (d a)
  rw [Algebra.norm_eq_of_equiv_equiv c d he a, c.apply_symm_apply]
end gen2

variable {k k' : LocalLanglandsLocalField.LF} {x y : LocalCorrespondence.LF}

def toK (T : Tr k x) (T' : Tr k' y) (e : LocalCorrespondence.Ext x y) : LocalLanglandsLocalField.Ext k k' where
  f := (T'.c.symm : y.K →+* k'.K).comp (e.f.comp (T.c : k.K →+* x.K))
  cont := T'.c2.comp (e.cont.comp T.c1)
  b := (T.b.trans e.b).trans T'.b.symm
  comm a := by
    change T'.b.symm (e.b (T.b (algebraMap _ _ a))) = algebraMap _ _ (T'.c.symm (e.f (T.c a)))
    rw [T.comm, e.comm, RingEquiv.symm_apply_eq, T'.comm, T'.c.apply_symm_apply]

def toX (T : Tr k x) (T' : Tr k' y) (e : LocalLanglandsLocalField.Ext k k') : LocalCorrespondence.Ext x y where
  f := (T'.c : k'.K →+* y.K).comp (e.f.comp (T.c.symm : x.K →+* k.K))
  cont := T'.c1.comp (e.cont.comp T.c2)
  b := T.b.symm.trans (e.b.trans T'.b)
  comm a := by
    change T'.b (e.b (T.b.symm (algebraMap _ _ a))) = algebraMap _ _ (T'.c (e.f (T.c.symm a)))
    have h : T.b.symm (algebraMap _ _ a) = algebraMap _ _ (T.c.symm a) := by
      rw [RingEquiv.symm_apply_eq, T.comm, T.c.apply_symm_apply]
    rw [h, e.comm, T'.comm]

theorem image_iff_image_transport (T : Tr k x) (T' : Tr k' y) {e' : LocalLanglandsLocalField.Ext k k'} {e : LocalCorrespondence.Ext x y} (h : T.ExtensionCompatible T' e' e) (w' : k'.W) (w : k.W) :
    e'.Im w' w ↔ e.Im (T'.θ w') (T.θ w) := by
  constructor
  · intro H z
    obtain ⟨z, rfl⟩ := T.b.surjective z
    rw [← T.eq, ← h.2, ← h.2, H z, T'.eq]
  · intro H z
    apply T'.b.injective
    rw [h.2, T.eq, H (T.b z), ← h.2, T'.eq]

theorem isRes_transport_iff (T : Tr k x) (T' : Tr k' y) {e' : LocalLanglandsLocalField.Ext k k'} {e : LocalCorrespondence.Ext x y} (h : T.ExtensionCompatible T' e' e) {n : ℕ}
    (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD y n) : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsRes e' (T.wd V) (T'.wd U) ↔ LocalCorrespondence.WD.IsRes e V U := by
  constructor
  · rintro ⟨X, h1, h2⟩
    refine ⟨X, h1, fun w' w hi => ?_⟩
    obtain ⟨w', rfl⟩ := T'.θ.surjective w'
    obtain ⟨w, rfl⟩ := T.θ.surjective w
    exact h2 w' w ((image_iff_image_transport T T' h _ _).2 hi)
  · rintro ⟨X, h1, h2⟩
    exact ⟨X, h1, fun w' w hi => h2 _ _ ((image_iff_image_transport T T' h _ _).1 hi)⟩

theorem isInd_transport_iff (T : Tr k x) (T' : Tr k' y) {e' : LocalLanglandsLocalField.Ext k k'} {e : LocalCorrespondence.Ext x y} (h : T.ExtensionCompatible T' e' e)
    (hd : e'.deg = e.deg) {m n : ℕ} (V : LocalCorrespondence.WD y m) (U : LocalCorrespondence.WD x n) :
    LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsInd (fun _ : Unit => e') (fun _ => T'.wd V) (T.wd U) ↔ LocalCorrespondence.WD.IsInd (fun _ : Unit => e) (fun _ => V) U := by
  have hs : ∀ j : Unit → Matrix (Fin n) (Fin m) ℂ,
      (⨆ i, ⨆ w, LinearMap.range ((T.wd U).ρ w * j i).mulVecLin) = ⨆ i, ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin :=
    fun j => iSup_congr fun i => T.θ.surjective.iSup_comp fun w => LinearMap.range (U.ρ w * j i).mulVecLin
  constructor
  · rintro ⟨hn, j, h1, h2⟩
    refine ⟨hn.trans (by simp only [hd]), j, (hs j).symm.trans h1, fun i => ⟨(h2 i).1, fun w' w hi => ?_⟩⟩
    obtain ⟨w', rfl⟩ := T'.θ.surjective w'
    obtain ⟨w, rfl⟩ := T.θ.surjective w
    exact (h2 i).2 w' w ((image_iff_image_transport T T' h _ _).2 hi)
  · rintro ⟨hn, j, h1, h2⟩
    exact ⟨hn.trans (by simp only [hd]), j, (hs j).trans h1,
      fun i => ⟨(h2 i).1, fun w' w hi => (h2 i).2 _ _ ((image_iff_image_transport T T' h _ _).1 hi)⟩⟩

theorem units_surjective₂ (T : Tr k x) : Function.Surjective T.un := fun u =>
  ⟨Units.map (T.c.symm : x.K →* k.K) u, Units.ext (T.c.apply_symm_apply _)⟩
end ArtinClauseTransport
open ArtinClauseTransport

theorem tx : ExtensionTransport := by
  intro k k' x y T T'
  refine ⟨fun e => ⟨toK T T' e, fun a => T'.c.apply_symm_apply _, fun z => T'.b.apply_symm_apply _⟩,
    fun e' => ⟨toX T T' e', fun a => ?_, fun z => ?_⟩, fun e' e h => ?_⟩
  · change _ = T'.c (e'.f (T.c.symm (T.c a)))
    rw [T.c.symm_apply_apply]
  · change _ = T'.b (e'.b (T.b.symm (T.b z)))
    rw [T.b.symm_apply_apply]
  · have hd : e'.deg = e.deg := frk e'.f e.f T.c T'.c h.1
    exact ⟨hd, fun a => trc e'.f e.f T.c T'.c h.1 a, fun a => map_norm_of_compatible_ringEquiv e'.f e.f T.c T'.c h.1 a, image_iff_image_transport T T' h,
      fun n V U => isRes_transport_iff T T' h V U, fun m n V U => isInd_transport_iff T T' h hd V U⟩

theorem pa : ArtinMapTransport := by
  intro k x T a' a h
  have hu : ∀ w, ((a x (T.θ w) : x.Kˣ) : x.K) = T.c (a' k w) := fun w => by rw [← h w]; rfl
  have cs : ∀ z, T.b.symm (algebraMap x.K x.Kb z) = algebraMap k.K k.Kb (T.c.symm z) := fun z => by
    rw [RingEquiv.symm_apply_eq, T.comm, T.c.apply_symm_apply]
  constructor
  · rintro ⟨s, n, g⟩
    refine ⟨fun u => ?_, fun w => ?_, fun L _ _ w => ?_⟩
    · obtain ⟨v, rfl⟩ := units_surjective₂ T u
      obtain ⟨w, rfl⟩ := s v
      exact ⟨T.θ w, (h w).symm⟩
    · obtain ⟨w, rfl⟩ := T.θ.surjective w
      rw [hu, T.ab, n, T.deg, T.q]
    · obtain ⟨w, rfl⟩ := T.θ.surjective w
      obtain ⟨L', i1, i2, e, he, hn⟩ := key T.c.symm T.b.symm cs L
      refine (fixes_iff_norm_transport T.c.symm T.b.symm L L' e he hn (T.θ w).1.1 w.1.1 (fun z => ?_) _ (a' k w : k.K) ?_).2 (g L' w)
      · rw [RingEquiv.symm_apply_eq, T.eq, T.b.apply_symm_apply]
      · rw [hu, T.c.symm_apply_apply]
  · rintro ⟨s, n, g⟩
    refine ⟨fun u => ?_, fun w => ?_, fun L _ _ w => ?_⟩
    · obtain ⟨w, hw⟩ := s (T.un u)
      obtain ⟨w, rfl⟩ := T.θ.surjective w
      exact ⟨w, Units.ext (T.c.injective (by rw [← hu, hw]; rfl))⟩
    · rw [← T.ab, ← hu, n, T.deg, T.q]
    · obtain ⟨L', i1, i2, e, he, hn⟩ := key T.c T.b T.comm L
      exact (fixes_iff_norm_transport T.c T.b L L' e he hn w.1.1 (T.θ w).1.1 (T.eq w) _ _ (hu w).symm).2 (g L' (T.θ w))
end LocalFieldTransport
end
