import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {U : Subgroup F}

theorem gl_one : InO p U 1 := ⟨U.one_mem, fun V _ _ _ => V.one_mem⟩

theorem gl_mul {u v : F} (hu : InO p U u) (hv : InO p U v) : InO p U (u * v) := by
  obtain ⟨h1, h2⟩ := hu
  obtain ⟨k1, k2⟩ := hv
  exact ⟨U.mul_mem h1 k1, fun V a b c => V.mul_mem (h2 V a b c) (k2 V a b c)⟩

theorem gl_inv {u : F} (hu : InO p U u) : InO p U u⁻¹ := by
  obtain ⟨h1, h2⟩ := hu
  exact ⟨U.inv_mem h1, fun V a b c => V.inv_mem (h2 V a b c)⟩

variable [IsTopologicalGroup F]

theorem gl_conj [hN : U.Normal] {u : F} (hu : InO p U u) (f : F) : InO p U (f * u * f⁻¹) := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨hN.conj_mem u h1 f, fun V a b ⟨n, c⟩ => ?_⟩
  have hc : Continuous (MulAut.conjNormal f : U → U) :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  let κ : U →* U := (MulAut.conjNormal f : MulAut U).toMonoidHom
  have hs : Function.Surjective κ := (MulAut.conjNormal f : MulAut U).surjective
  exact h2 (V.comap κ) (a.comap _) (b.preimage hc) ⟨n, by rw [Subgroup.index_comap_of_surjective _ hs, c]⟩

theorem gl_mono {U1 : Subgroup F} (h : U ≤ U1) {u : F} (hu : InO p U u) : InO p U1 u := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨h h1, fun V a b ⟨n, c⟩ => ?_⟩
  have hc : Continuous (Subgroup.inclusion h : U → U1) := Continuous.subtype_mk continuous_subtype_val _
  refine h2 (V.comap (Subgroup.inclusion h)) (a.comap _) (b.preimage hc) ?_
  have h3 : (V.comap (Subgroup.inclusion h)).index ∣ p ^ n := by
    rw [Subgroup.index_comap, ← c]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 h3
  exact ⟨m, hm⟩

variable (p U) in
def gl_sub : Subgroup F where
  carrier := {u | InO p U u}
  one_mem' := gl_one
  mul_mem' := gl_mul
  inv_mem' := gl_inv

theorem gl_closed (hU : IsOpen (U : Set F)) : IsClosed (gl_sub p U : Set F) := by
  have h1 : (gl_sub p U : Set F) = Subtype.val '' ⋂ (V : Subgroup U) (_ : V.Normal) (_ : IsOpen (V : Set U))
      (_ : ∃ a : ℕ, V.index = p ^ a), (V : Set U) := by
    ext u
    simp only [Set.mem_image, Set.mem_iInter]
    exact ⟨fun ⟨h, k⟩ => ⟨⟨u, h⟩, k, rfl⟩, fun ⟨w, k, e⟩ => e ▸ ⟨w.2, k⟩⟩
  rw [h1]
  refine (U.isClosed_of_isOpen hU).isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  exact isClosed_iInter fun V => isClosed_iInter fun _ => isClosed_iInter fun h => isClosed_iInter fun _ =>
    V.isClosed_of_isOpen h

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
