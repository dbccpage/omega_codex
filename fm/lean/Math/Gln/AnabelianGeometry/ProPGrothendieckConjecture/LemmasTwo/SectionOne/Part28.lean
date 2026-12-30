import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] {S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P} {l : ℕ} {D : Type} [Group D] [TopologicalSpace D] [Pf D]
  {Y : LeafData₃ S (l + 2) D} {O : Subgroup P} {d : AbsoluteGenusZero.Cusp₂ S} {T : Finset (AbsoluteGenusZero.Cusp₂ S)} {ρ : O →* D}
variable (Y O d) in
def retractionKernelGenerators : Set O := {y : O | ∃ (c : AbsoluteGenusZero.Cusp₂ S) (t : _), y.1 = c.1 t ∧ Y.IsLeafCusp O c ∧ ¬ AbsoluteGenusZero.SameCuspClass O c d}
variable (Y O d T ρ) in
structure IsTransversalRetraction : Prop where
  tv : AbsoluteGenusZero.IsCuspTransversal O T
  dT : d ∈ T
  ct : Continuous ρ
  fx : ∀ j (y : O), y = AbsoluteGenusZero.gn O (Y.a j) → ρ y = Y.T.c (Y.z.succAbove j) (ofAdd Y.u.1)
  kl : ∀ b ∈ T, Y.IsLeafCusp O b → ¬ AbsoluteGenusZero.SameCuspClass O b d → ∀ y : O, y = AbsoluteGenusZero.gn O b → ρ y = 1
  tri : ∀ b ∈ T, b = d ∨ (∃ j, b = Y.a j) ∨ (Y.IsLeafCusp O b ∧ ¬ AbsoluteGenusZero.SameCuspClass O b d)
theorem exists_isTransversalRetraction (A : Y.LeafInLayer O) (hd : Y.IsLeafCusp O d) : ∃ (T : Finset (AbsoluteGenusZero.Cusp₂ S)) (ρ : O →* D), IsTransversalRetraction Y O d T ρ := by
  obtain ⟨G, K, -⟩ := AbsoluteGenusZero.layersGenusZero_holds p n P S O A.1
  obtain ⟨T₀, -, t₀, -⟩ := G.2
  obtain ⟨T, t, s⟩ := exists_transversal_superset t₀ (insert d (Finset.univ.image Y.a)) (by
    intro a ha b hb k
    rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
    · rw [ha, hb]
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      rw [ha] at k
      exact absurd k (hd j)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      rw [hb] at k
      exact absurd k.symm (hd j)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hb
      rw [A.2.2.2.1 j j' k])
  have dT : d ∈ T := s (Finset.mem_insert_self _ _)
  have aT : ∀ j, Y.a j ∈ T := fun j => s (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have ai : Injective Y.a := fun j j' e => A.2.2.2.1 j j' (by rw [e]; exact AbsoluteGenusZero.SameCuspClass.rfl)
  have te : ∀ a ∈ T, ∀ b ∈ T, AbsoluteGenusZero.SameCuspClass O a b → a = b := fun a ha b hb k => by
    obtain ⟨r, -, u⟩ := t a
    exact (u a ⟨ha, AbsoluteGenusZero.SameCuspClass.rfl⟩).trans (u b ⟨hb, k⟩).symm
  obtain ⟨ρ, ⟨ρc, ρv⟩, -⟩ := AbsoluteGenusZero.fp_holds p P D _ O _ (fun b : (T.erase d : Finset (AbsoluteGenusZero.Cusp₂ S)) => if h : ∃ j, b.1 = Y.a j then Y.T.c (Y.z.succAbove h.choose) (ofAdd Y.u.1) else 1)
    Y.T.pro (K.free T t d dT)
  refine ⟨T, ρ, t, dT, ρc, fun j y hy => ?_, fun b hb ob bd y hy => ?_, fun b hb => ?_⟩
  · have h : ∃ j', Y.a j = Y.a j' := ⟨j, rfl⟩
    refine (ρv ⟨Y.a j, Finset.mem_erase.2 ⟨fun e => hd j (by rw [e]; exact AbsoluteGenusZero.SameCuspClass.rfl), aT j⟩⟩ y hy).trans ?_
    show (if h : ∃ j', Y.a j = Y.a j' then Y.T.c (Y.z.succAbove h.choose) (ofAdd Y.u.1) else 1) = _
    rw [dif_pos h, ← ai h.choose_spec]
  · exact (ρv ⟨b, Finset.mem_erase.2 ⟨fun e => bd (by rw [e]; exact AbsoluteGenusZero.SameCuspClass.rfl), hb⟩⟩ y hy).trans (dif_neg fun ⟨j, e⟩ => ob j (by rw [show b = Y.a j from e]; exact AbsoluteGenusZero.SameCuspClass.rfl))
  · by_cases h1 : b = d
    · exact Or.inl h1
    by_cases h2 : ∃ j, b = Y.a j
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨fun j k => h2 ⟨j, te b hb _ (aT j) k⟩, fun k => h1 (te b hb d dT k)⟩)
theorem rho_eq_of_eq_i (A : Y.LeafInLayer O) (R : IsTransversalRetraction Y O d T ρ) (x : D) (y : O) (hy : y = Y.i x) : ρ y = x := by
  let i' : D →* O := Y.i.toMonoidHom.codRestrict O A.2.1
  have ic : Continuous i' := Y.i.continuous.subtype_mk _
  obtain rfl : y = i' x := Subtype.ext hy
  refine endomorphism_eq_id_of_fixes_marks (l := l) Y.T Y.z (ρ.comp i') (R.ct.comp ic) (fun k hk => ?_) x
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
  have h : ρ (i' (Y.T.c (Y.z.succAbove j) (ofAdd (Y.u.1 * (Y.u⁻¹ : ℤ_[p]ˣ))))) = Y.T.c (Y.z.succAbove j) (ofAdd (Y.u.1 * (Y.u⁻¹ : ℤ_[p]ˣ))) :=
    padic_one_parameter_eq_on_multiples (f := fun t => ρ (i' (Y.T.c (Y.z.succAbove j) (ofAdd t)))) (g := fun t => Y.T.c (Y.z.succAbove j) (ofAdd t))
      (R.ct.comp (ic.comp ((Y.T.c _).continuous.comp continuous_ofAdd))) ((Y.T.c _).continuous.comp continuous_ofAdd)
      (fun s t => by rw [ofAdd_add, map_mul, map_mul, map_mul]) (fun s t => by rw [ofAdd_add, map_mul]) (R.fx j _ (A.2.2.1 j).symm) _
  rw [Units.mul_inv] at h
  exact h
theorem eq_one_of_mem_retractionKernelGenerators (K : AbsoluteGenusZero.LayerProperties S O) (R : IsTransversalRetraction Y O d T ρ) (y : O) (hy : y ∈ retractionKernelGenerators Y O d) : ρ y = 1 := by
  obtain ⟨c, τ, hy, oc, cd⟩ := hy
  obtain ⟨b, ⟨bT, k⟩, -⟩ := R.tv c
  obtain ⟨g, gO, rfl⟩ := k
  have gb : AbsoluteGenusZero.SameCuspClass O (g • b) b := ⟨g, gO, rfl⟩
  have ob : Y.IsLeafCusp O b := fun j h => oc j (gb.trans h)
  have bd : ¬ AbsoluteGenusZero.SameCuspClass O b d := fun h => cd (gb.trans h)
  obtain ⟨k, gk, mem, -⟩ := K.cusp b
  have hy' : y.1 = g * b.1 τ * g⁻¹ := hy
  have bO : b.1 τ ∈ O := ((O.mul_mem_cancel_right (inv_mem gO)).trans (O.mul_mem_cancel_left gO)).1 (by rw [← hy']; exact y.2)
  obtain ⟨s, rfl⟩ := (mem _).1 bO
  have mm : ∀ s : ℤ_[p], b.1 ((p : ℤ_[p]) ^ k * s) ∈ O := fun s => (mem _).2 (dvd_mul_right _ s)
  have h : ρ ⟨b.1 ((p : ℤ_[p]) ^ k * (1 * s)), mm _⟩ = 1 :=
    padic_one_parameter_eq_on_multiples (f := fun s => ρ ⟨b.1 ((p : ℤ_[p]) ^ k * s), mm s⟩) (g := fun _ => (1 : D)) (R.ct.comp (((AbsoluteGenusZero.cusp_continuous b).comp (continuous_const_mul _)).subtype_mk _)) continuous_const
      (fun s t => by
        rw [← map_mul]
        exact congrArg ρ (Subtype.ext (show b.1 ((p : ℤ_[p]) ^ k * (s + t)) = b.1 ((p : ℤ_[p]) ^ k * s) * b.1 ((p : ℤ_[p]) ^ k * t) by rw [mul_add, AbsoluteGenusZero.cusp_map_add])))
      (fun _ _ => (one_mul 1).symm) (a := 1) (R.kl b bT ob bd _ (show b.1 ((p : ℤ_[p]) ^ k * 1) = AbsoluteGenusZero.gn O b by rw [gk, mul_one])) s
  have e : y = ⟨g, gO⟩ * ⟨b.1 ((p : ℤ_[p]) ^ k * (1 * s)), mm _⟩ * ⟨g, gO⟩⁻¹ := Subtype.ext (show y.1 = g * b.1 ((p : ℤ_[p]) ^ k * (1 * s)) * g⁻¹ by rw [hy', one_mul])
  rw [e, map_mul, map_mul, h, mul_one, map_inv, mul_inv_cancel]
theorem ker_rho_eq_closure (A : Y.LeafInLayer O) (R : IsTransversalRetraction Y O d T ρ) : (ρ.ker : Set O) = closure (Subgroup.closure (retractionKernelGenerators Y O d)) := by
  obtain ⟨G, K, -⟩ := AbsoluteGenusZero.layersGenusZero_holds p n P S O A.1
  let i' : D →* O := Y.i.toMonoidHom.codRestrict O A.2.1
  have ic : Continuous i' := Y.i.continuous.subtype_mk _
  refine Set.Subset.antisymm (fun y hy => ?_) (closure_minimal ((Subgroup.closure_le ρ.ker).2 fun y hy => MonoidHom.mem_ker.2 (eq_one_of_mem_retractionKernelGenerators K R y hy))
    (by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage R.ct))
  have st : ∀ g : O, ∀ y ∈ retractionKernelGenerators Y O d, g * y * g⁻¹ ∈ retractionKernelGenerators Y O d := by
    rintro g y ⟨c, τ, hy, oc, cd⟩
    have cc : AbsoluteGenusZero.SameCuspClass O c (g.1 • c) := ⟨g.1⁻¹, inv_mem g.2, (inv_smul_smul _ _).symm⟩
    exact ⟨g.1 • c, τ, show g.1 * y.1 * g.1⁻¹ = g.1 * c.1 τ * g.1⁻¹ by rw [hy], fun j h => oc j (cc.trans h), fun h => cd (cc.trans h)⟩
  have nG : (Subgroup.closure (retractionKernelGenerators Y O d)).Normal := ⟨fun y hy g =>
    (Subgroup.closure_le ((Subgroup.closure (retractionKernelGenerators Y O d)).comap (MulAut.conj g).toMonoidHom)).2 (fun z hz => Subgroup.subset_closure (st g z hz)) hy⟩
  have nN := Subgroup.is_normal_topologicalClosure (Subgroup.closure (retractionKernelGenerators Y O d))
  have hb : ∀ (b : (T.erase d : Finset (AbsoluteGenusZero.Cusp₂ S))) (z : O), z = AbsoluteGenusZero.gn O b.1 → z⁻¹ * (i'.comp ρ) z ∈ (Subgroup.closure (retractionKernelGenerators Y O d)).topologicalClosure := fun b z hz => by
    rcases R.tri b.1 (Finset.mem_erase.1 b.2).2 with e | ⟨j, e⟩ | ⟨ob, bd⟩
    · exact absurd e (Finset.mem_erase.1 b.2).1
    · have hz' : z.1 = AbsoluteGenusZero.gn O (Y.a j) := hz.trans (congrArg (AbsoluteGenusZero.gn O) e)
      have : (i'.comp ρ) z = z := Subtype.ext (show Y.i (ρ z) = z.1 by rw [R.fx j z hz', ← A.2.2.1 j, hz'])
      rw [this, inv_mul_cancel]
      exact one_mem _
    · obtain ⟨k, gk, -⟩ := K.cusp b.1
      rw [MonoidHom.comp_apply, R.kl b.1 (Finset.mem_erase.1 b.2).2 ob bd z hz, map_one, mul_one]
      exact inv_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨b.1, _, hz.trans gk, ob, bd⟩))
  have h := inv_mul_map_mem_normal_of_basis S.pro G.1 (K.free T R.tv d R.dT) (i'.comp ρ) (ic.comp R.ct) (Subgroup.closure (retractionKernelGenerators Y O d)).topologicalClosure (Subgroup.isClosed_topologicalClosure _) hb y
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hy, map_one, mul_one] at h
  exact inv_mem_iff.1 h
theorem rho_eq_one_of_kp (R : IsTransversalRetraction Y O d T ρ) (hk : (ρ.ker : Set O) = closure (Subgroup.closure (retractionKernelGenerators Y O d))) (β : AbsoluteGenusZero.CuspidalAut S) (kp : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses β O) (x y : O) (hy : y = β.1.1 x) (hx : ρ x = 1) : ρ y = 1 := by
  let b' : O →* O := (β.1.1.toMonoidHom.comp O.subtype).codRestrict O fun x => kp.mem x.2
  have bc : Continuous b' := (β.2.1.comp continuous_subtype_val).subtype_mk _
  have sub : closure (Subgroup.closure (retractionKernelGenerators Y O d) : Set O) ⊆ (ρ.comp b').ker := closure_minimal ((Subgroup.closure_le _).2 fun z hz => by
      obtain ⟨c, τ, hz, oc, cd⟩ := hz
      have m : b' z ∈ (ρ.ker : Set O) := by
        rw [hk]
        exact subset_closure (Subgroup.subset_closure ⟨β.1.2.2 c, β.1.2.1 * τ, show β.1.1 z.1 = _ by rw [hz, β.2.2.2], fun j h => oc j ((kp.2 c).symm.trans h), fun h => cd ((kp.2 c).symm.trans h)⟩)
      exact MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 m)) (by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage (R.ct.comp bc))
  obtain rfl : y = b' x := Subtype.ext hy
  have hx' : x ∈ (ρ.ker : Set O) := MonoidHom.mem_ker.2 hx
  rw [hk] at hx'
  exact MonoidHom.mem_ker.1 (sub hx')
theorem apply_i_rho_eq_of_ps (A : Y.LeafInLayer O) (K : AbsoluteGenusZero.LayerProperties S O) (R : IsTransversalRetraction Y O d T ρ) {e : AbsoluteGenusZero.Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]} (s : AbsoluteGenusZero.IsCuspCharacter O e ψ) (e0 : ∀ c, Y.IsLeafCusp O c → ¬ AbsoluteGenusZero.SameCuspClass O c d → e c = 0) (y : O) :
    ψ (Y.i (ρ y)) = ψ y := by
  let Ψ : O →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun y => ofAdd (ψ y.1)) fun x y => by rw [← ofAdd_add, ← s.2.1 _ x.2 _ y.2]; rfl
  have Ψc : Continuous Ψ := continuous_ofAdd.comp (continuousOn_iff_continuous_domRestrict.1 s.1)
  have sub : closure (Subgroup.closure (retractionKernelGenerators Y O d) : Set O) ⊆ Ψ.ker := closure_minimal ((Subgroup.closure_le _).2 fun z hz => by
      obtain ⟨c, τ, hz, oc, cd⟩ := hz
      obtain ⟨k, -, mem, val⟩ := K.cusp c
      obtain ⟨t, rfl⟩ := (mem τ).1 (by rw [← hz]; exact z.2)
      refine MonoidHom.mem_ker.2 ?_
      show ofAdd (ψ z.1) = 1
      rw [hz, val e ψ t s, e0 c oc cd, mul_zero]; rfl) (by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage Ψc)
  let w : O := ⟨Y.i (ρ y), A.2.1 _⟩
  have m : y⁻¹ * w ∈ (ρ.ker : Set O) := MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, rho_eq_of_eq_i A R (ρ y) w rfl, inv_mul_cancel])
  rw [ker_rho_eq_closure A R] at m
  have h' : ψ (y.1⁻¹ * Y.i (ρ y)) = 0 := MonoidHom.mem_ker.1 (sub m)
  rw [s.2.1 _ (inv_mem y.2) _ (A.2.1 _), s.inv y.2] at h'
  linear_combination h'
end ProPGrothendieck.MotivicMarkedExtensions
