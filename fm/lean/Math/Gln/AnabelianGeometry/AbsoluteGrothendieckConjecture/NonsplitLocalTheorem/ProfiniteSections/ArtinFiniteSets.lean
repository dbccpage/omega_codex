import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.FiniteOrbits

namespace AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections

variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Field L]

theorem exists_eqOn_finset_of_fixes_fixedField (Φ : G →* RingAut L) (hΦ : ∀ z : L, IsOpen {e : G | Φ e z = z}) (T : RingAut L)
    (hT : ∀ z : L, (∀ e : G, Φ e z = z) → T z = z) (B : Finset L) :
    ∃ e : G, ∀ z ∈ B, Φ e z = T z := by
  classical
  let S : Set L := ⋃ z ∈ (B : Set L), Set.range fun e : G => Φ e z
  have hSf : S.Finite := B.finite_toSet.biUnion fun z _ => finite_orbit_of_isOpen_stabilizer Φ hΦ z
  have hSg : ∀ s ∈ S, ∀ g : G, Φ g s ∈ S := by
    intro s hs g
    simp only [S, Set.mem_iUnion] at hs ⊢
    obtain ⟨z, hz, a, rfl⟩ := hs
    exact ⟨z, hz, g * a, ringAut_action_mul_apply Φ g a z⟩
  have hBS : ∀ z ∈ B, z ∈ S := fun z hz => Set.mem_biUnion (x := z) hz ⟨1, ringAut_action_one_apply Φ z⟩
  let N : Subgroup G :=
    { carrier := {e | ∀ s ∈ S, Φ e s = s}
      one_mem' := fun s _ => ringAut_action_one_apply Φ s
      mul_mem' := fun {a b} ha hb s hs => by
        rw [ringAut_action_mul_apply, hb s hs, ha s hs]
      inv_mem' := fun {a} ha s hs => by
        conv_lhs => rw [← ha s hs]
        exact ringAut_action_inv_apply Φ a s }
  have hNo : IsOpen (N : Set G) := by
    have he : (N : Set G) = ⋂ s ∈ S, {e : G | Φ e s = s} := by ext; simp [N]
    rw [he]
    exact hSf.isOpen_biInter fun s _ => hΦ s
  have hconj : ∀ n ∈ N, ∀ e : G, e⁻¹ * n * e ∈ N := by
    intro n hn e s hs
    rw [ringAut_action_mul_apply, ringAut_action_mul_apply, hn _ (hSg s hs e)]
    exact ringAut_action_inv_apply Φ e s
  have hNn : N.Normal := ⟨fun n hn g => by simpa using hconj n hn g⁻¹⟩
  let F : Subfield L :=
    { carrier := {x | ∀ n ∈ N, Φ n x = x}
      zero_mem' := fun n _ => map_zero (Φ n)
      one_mem' := fun n _ => map_one (Φ n)
      add_mem' := fun {x y} hx hy n hn => by rw [map_add, hx n hn, hy n hn]
      mul_mem' := fun {x y} hx hy n hn => by rw [map_mul, hx n hn, hy n hn]
      neg_mem' := fun {x} hx n hn => by rw [map_neg, hx n hn]
      inv_mem' := fun x hx n hn => by rw [map_inv₀, hx n hn] }
  have hpres : ∀ e : G, ∀ x ∈ F, Φ e x ∈ F := by
    intro e x hx n hn
    have h := hx _ (hconj n hn e)
    rw [ringAut_action_mul_apply, ringAut_action_mul_apply] at h
    calc Φ n (Φ e x) = Φ e (Φ e⁻¹ (Φ n (Φ e x))) := by
          rw [← ringAut_action_mul_apply Φ e e⁻¹, mul_inv_cancel, ringAut_action_one_apply]
      _ = Φ e x := by rw [h]
  have hTp : ∀ T' : RingAut L, (∀ z : L, (∀ e : G, Φ e z = z) → T' z = z) → ∀ x ∈ F, T' x ∈ F := by
    intro T' hT' x hx
    obtain ⟨e, he⟩ := exists_action_eq_of_fixes_fixed Φ hΦ T' hT' x
    rw [← he]
    exact hpres e x hx
  have hTs : ∀ z : L, (∀ e : G, Φ e z = z) → T.symm z = z := fun z hz => by
    rw [RingEquiv.symm_apply_eq]
    exact (hT z hz).symm
  let ρ' : G → RingAut F := fun e =>
    { toFun := fun x => ⟨Φ e x, hpres e x x.2⟩
      invFun := fun x => ⟨Φ e⁻¹ x, hpres e⁻¹ x x.2⟩
      left_inv := fun x => Subtype.ext (ringAut_action_inv_apply Φ e x)
      right_inv := fun x => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (map_mul (Φ e) (x : L) y)
      map_add' := fun x y => Subtype.ext (map_add (Φ e) (x : L) y) }
  let ρ : G →* RingAut F :=
    { toFun := ρ'
      map_one' := RingEquiv.ext fun x => Subtype.ext (ringAut_action_one_apply Φ x)
      map_mul' := fun a b => RingEquiv.ext fun x => Subtype.ext (ringAut_action_mul_apply Φ a b x) }
  have hNk : N ≤ ρ.ker := fun n hn => (MonoidHom.mem_ker).2 (RingEquiv.ext fun x => Subtype.ext (x.2 n hn))
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hNo
  let ρQ : G ⧸ N →* RingAut F := QuotientGroup.lift N ρ hNk
  let _ : MulSemiringAction (G ⧸ N) F := MulSemiringAction.compHom F ρQ
  have hsm : ∀ (e : G) (x : F), ((e : G ⧸ N) • x : F) = ρ e x := fun e x => by
    show ρQ (e : G ⧸ N) x = ρ e x
    rw [QuotientGroup.lift_mk]
  let Tr : F ≃+* F :=
    { toFun := fun x => ⟨T x, hTp T hT x x.2⟩
      invFun := fun x => ⟨T.symm x, hTp T.symm hTs x x.2⟩
      left_inv := fun x => Subtype.ext (T.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (T.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul T (x : L) y)
      map_add' := fun x y => Subtype.ext (map_add T (x : L) y) }
  let Ta : F ≃ₐ[FixedPoints.subfield (G ⧸ N) F] F := AlgEquiv.ofRingEquiv (f := Tr) (fun k => by
    refine Subtype.ext (hT _ fun e => ?_)
    have h := congrArg Subtype.val (k.2 (e : G ⧸ N))
    rw [hsm] at h
    exact h)
  obtain ⟨q, hq⟩ := FixedPoints.toAlgAut_surjective (G ⧸ N) F Ta
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨e, fun z hz => ?_⟩
  have hzF : z ∈ F := fun n hn => hn z (hBS z hz)
  have h := congrArg (fun f : F ≃ₐ[FixedPoints.subfield (G ⧸ N) F] F => (f ⟨z, hzF⟩ : L)) hq
  simp only [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply] at h
  rw [hsm] at h
  exact h

end AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
