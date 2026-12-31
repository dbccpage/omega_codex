import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.DescendedObstruction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalConstancy.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftOfKilledObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem loc_exact (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g]
    (hl : ∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0) : IsLoc ((uS O D.K n).map g).toLoc := by
  have := Rep.local_comp g (toLoc O D.K n)
  have h := (locs_le_ker_iff_isLoc (g.comp (toLoc O D.K n))).1 (fun c hc => by simpa using hl c hc)
  have e : (uL O D.K n).map (g.comp (toLoc O D.K n)) = ((uL O D.K n).map (toLoc O D.K n)).map g := rfl
  rw [e, map_toLoc] at h
  simpa using h

theorem wild_lift (S : D.K.Lev) (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (N : Ideal C)
    (Pc : Sol D.K n C) (hPc : IsLoc Pc.toLoc) (hPN : IsSol S (Pc.map (Ideal.Quotient.mk N)))
    (x₀ : D.K.G → El n C) (hx₀ : ∀ a, (x₀ a).map (Ideal.Quotient.mk N) = (Pc.x a).map (Ideal.Quotient.mk N))
    (w : WildPrime D.K) (hj : ∀ c : ElementCoordinate n, c.val (Pc.j w) ∈ maximalIdeal C) :
    ∃ y : D.K.G → El n C, IsLocallyConstant y ∧
      (∀ a b, ↑a ∈ (w.1.place.D) → ↑b ∈ w.1.place.D → y (a * b) = groupLaw₂ Pc.t (y a) (y b)) ∧
      (∀ a, ↑a ∈ w.1.place.D → (y a).map (Ideal.Quotient.mk N) = (x₀ a).map (Ideal.Quotient.mk N)) ∧
      (∀ a : Dec w.1, groupLaw₂ Pc.t (y a) (Pc.j w) = groupLaw₂ Pc.t (Pc.j w) (Pc.c w a)) ∧
      ∀ a : D.K.G, a ∈ Tors w.1 → Matrix.det (toMat Pc.t (y a).y) = 1 ∧ ∀ j, El.a Pc.t (y a) j = 1 := by
  classical
  have : CompactSpace D.K.G := isCompact_iff_compactSpace.1 D.K.K.isClosed.isCompact
  obtain ⟨u, hu⟩ := ArtinAllFieldsProofs.LocallyConstantExtension.isUnit_of_res Pc.t (ArtinAllFieldsProofs.LocallyConstantExtension.res_of_val hj)
  set J := Pc.j w with hJdef
  set Ji : El n C := (TriangularMonoid.of Pc.t).symm ↑u⁻¹ with hJi
  have hJJi : groupLaw₂ Pc.t J Ji = 1 := by
    have := u.mul_inv; rw [hu] at this; exact this
  have hJiJ : groupLaw₂ Pc.t Ji J = 1 := by
    have := u.inv_mul; rw [hu] at this; exact this
  have hc := hPc.comp w
  let ρ : Dec w.1 →* TriangularMonoid Pc.t :=
    { toFun := fun d => TriangularMonoid.of Pc.t (Pc.c w d), map_one' := hc.one, map_mul' := fun a b => hc.mul a b }
  have hρ : IsLocallyConstant ρ := (ArtinAllFieldsProofs.LocallyConstantExtension.lc_of_cont hc.cont).comp (TriangularMonoid.of Pc.t)
  obtain ⟨Y, hY, hYd⟩ := ArtinAllFieldsProofs.LocallyConstantExtension.exists_ext (Dec w.1) ρ hρ
    (fun m => groupLaw₂ Pc.t (groupLaw₂ Pc.t J ((TriangularMonoid.of Pc.t).symm m)) Ji) 1
  have hYv : ∀ a : Dec w.1, Y a = groupLaw₂ Pc.t (groupLaw₂ Pc.t J (Pc.c w a)) Ji := fun a => hYd a
  have memD : ∀ a : D.K.G, ↑a ∈ w.1.place.D → a ∈ Dec w.1 := fun a ha => Subgroup.mem_subgroupOf.2 ha
  refine ⟨Y, hY, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    have e1 : Y (a * b) = groupLaw₂ Pc.t (groupLaw₂ Pc.t J (Pc.c w (⟨a, memD a ha⟩ * ⟨b, memD b hb⟩))) Ji :=
      hYv (⟨a, memD a ha⟩ * ⟨b, memD b hb⟩)
    rw [e1, hYv ⟨a, memD a ha⟩, hYv ⟨b, memD b hb⟩, hc.mul]
    simp only [groupMul_assoc]
    rw [← groupMul_assoc Pc.t Ji J, hJiJ, one_groupMul]
  · intro a ha
    rw [hx₀, hYv ⟨a, memD a ha⟩]
    have hfr : groupLaw₂ (Ideal.Quotient.mk N ∘ Pc.t) ((Pc.x a).map (Ideal.Quotient.mk N)) (J.map (Ideal.Quotient.mk N)) =
        groupLaw₂ (Ideal.Quotient.mk N ∘ Pc.t) (J.map (Ideal.Quotient.mk N)) ((Pc.c w ⟨a, memD a ha⟩).map (Ideal.Quotient.mk N)) :=
      hPN.frame w ⟨a, memD a ha⟩
    rw [map_groupMul, map_groupMul, ← hfr, groupMul_assoc, ← map_groupMul, hJJi, El.map_one, groupMul_one]
  · intro a
    rw [hYv a, groupMul_assoc, hJiJ, groupMul_one]
  · intro a ha
    have hd : a ∈ Dec w.1 := ha.1
    obtain ⟨h1, h2⟩ := hPc.tors w ⟨a, hd⟩ ha
    rw [hYv ⟨a, hd⟩]
    have hdet : (toMat Pc.t J.y).det * (toMat Pc.t Ji.y).det = 1 := by
      rw [← Matrix.det_mul, ← toMat_orderMul, ← groupMul_y_eq_algebraMul, hJJi, El.one_y, toMat_one, Matrix.det_one]
    refine ⟨?_, fun j => ?_⟩
    · rw [groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, toMat_orderMul, toMat_orderMul, Matrix.det_mul, Matrix.det_mul, h1]
      linear_combination hdet
    · have ha' : J.a Pc.t j * Ji.a Pc.t j = 1 := by rw [← a_groupMul, hJJi, a_one]
      rw [a_groupMul, a_groupMul, h2 j]
      linear_combination ha'

theorem tame_lift (S : D.K.Lev) (hdeep : S.IsDeep) (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (N : Ideal C)
    (Pc : Sol D.K n C) (hPN : IsSol S (Pc.map (Ideal.Quotient.mk N)))
    (x₀ : D.K.G → El n C) (hx₀ : ∀ a, (x₀ a).map (Ideal.Quotient.mk N) = (Pc.x a).map (Ideal.Quotient.mk N))
    (w : TamePrime D.K) (hw : w.1 ∈ S.primes) (hp : (p : C) ∈ maximalIdeal C)
    (hx : ∀ a (c : ElementCoordinate n), c.val (Pc.x a) ∈ maximalIdeal C) :
    ∃ (y : D.K.G → El n C) (η' : Fin (n + 1) → C), IsLocallyConstant y ∧
      (∀ a b, ↑a ∈ w.1.place.D → ↑b ∈ w.1.place.D → y (a * b) = groupLaw₂ Pc.t (y a) (y b)) ∧
      (∀ a, ↑a ∈ w.1.place.D → (y a).map (Ideal.Quotient.mk N) = (x₀ a).map (Ideal.Quotient.mk N)) ∧
      (∀ k, Ideal.Quotient.mk N (η' k) = Ideal.Quotient.mk N (Pc.η w k)) ∧
      (y (tau w.1)).y = 1 + orderPolyShift Pc.t η' (y (frob w.1)).y := by
  classical
  by_cases hN : N = ⊤
  · have hs : Subsingleton (C ⧸ N) := Ideal.Quotient.subsingleton_iff.2 hN
    refine ⟨fun _ => 1, 0, IsLocallyConstant.const _, fun a b _ _ => (groupMul_one _ _).symm,
      fun a _ => El.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _) (funext fun _ => Subsingleton.elim _ _),
      fun k => Subsingleton.elim _ _, ?_⟩
    simp [orderPolyShift]
  have hcomp : CompactSpace D.K.G := isCompact_iff_compactSpace.1 D.K.K.isClosed.isCompact
  set f := Ideal.Quotient.mk N with hfdef
  set π := Ideal.Quotient.mk (maximalIdeal C) with hπdef
  have hNm : N ≤ maximalIdeal C := IsLocalRing.le_maximalIdeal hN
  have hres : ∀ a, Pc.x a - 1 ∈ el (maximalIdeal C) := fun a => ArtinAllFieldsProofs.LocallyConstantExtension.res_of_val (hx a)
  have hπ : ∀ a, (Pc.x a).map π = 1 := fun a => res_iff.1 (hres a)
  have hπy : ∀ a, (Pc.x a).y.map π = 1 := fun a => by rw [← El.map_y, hπ a, El.one_y]
  have d : Deep w.1 := (hdeep _ (S.mem_primes.1 hw)).resolve_left w.2
  set Yφ := Pc.x (frob w.1) with hYφ
  set Yτ : El n C := ⟨1 + orderPolyShift Pc.t (Pc.η w) Yφ.y, (Pc.x (tau w.1)).e⟩ with hYτ
  have hch : (Pc.x (tau w.1)).y.map f = 1 + orderPolyShift (f ∘ Pc.t) (f ∘ Pc.η w) (Yφ.y.map f) := hPN.chart w
  have hη0 : Pc.η w 0 ∈ maximalIdeal C := ArtinAllFieldsProofs.LocallyConstantExtension.chart_constCoeff_mem_maximalIdeal Pc.t hNm (Pc.η w) (hπy _) (hπy _) hch
  have hYτr : Yτ - 1 ∈ el (maximalIdeal C) := by
    rw [res_iff]
    refine El.ext ?_ ?_
    · rw [El.map_y, El.one_y]
      show (1 + orderPolyShift Pc.t (Pc.η w) Yφ.y).map π = 1
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, map_orderPolyShift, hπy, ArtinAllFieldsProofs.LocallyConstantExtension.orderPolyShift_one]
      have h0 : π (Pc.η w 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hη0
      simp [h0]
    · have h := congrArg El.e (hπ (tau w.1))
      exact h
  have hYφr : Yφ - 1 ∈ el (maximalIdeal C) := hres _
  have hcomm : groupLaw₂ Pc.t Yτ Yφ = groupLaw₂ Pc.t Yφ Yτ := by
    refine groupLaw_comm_of_mem_adjoin Pc.t Yφ.y ?_ (Algebra.self_mem_adjoin_singleton _ _)
    show Ot.of Pc.t (1 + orderPolyShift Pc.t (Pc.η w) Yφ.y) ∈ _
    simp only [orderPolyShift, map_add, map_sum, map_smul, Ot.of_opow, map_sub, Ot.of_one]
    exact add_mem (one_mem _) (Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
      (pow_mem (sub_mem (Algebra.self_mem_adjoin_singleton _ _) (one_mem _)) _) _)
  obtain ⟨K, hK⟩ := ArtinAllFieldsProofs.LocallyConstantExtension.exists_pow_eq_bot (C := C)
  have hK1 : maximalIdeal C ^ (K + 1) = ⊥ := le_bot_iff.1 (hK ▸ Ideal.pow_le_pow_right (Nat.le_succ K))
  have oτ : TriangularMonoid.of Pc.t Yτ ^ (p ^ (K + 1)) = 1 := ArtinAllFieldsProofs.LocallyConstantExtension.gpow_prime_pow_eq_one_of_residually_trivial Pc.t hp hK1 hYτr
  have oφ : TriangularMonoid.of Pc.t Yφ ^ (p ^ (K + 1)) = 1 := ArtinAllFieldsProofs.LocallyConstantExtension.gpow_prime_pow_eq_one_of_residually_trivial Pc.t hp hK1 hYφr
  obtain ⟨χ, hχ, hχτ, hχφ⟩ := ArtinAllFieldsProofs.LocallyConstantExtension.exists_locallyConstant_hom_of_commute (TriangularMonoid.of Pc.t Yτ) (TriangularMonoid.of Pc.t Yφ) hcomm K oτ oφ
  obtain ⟨fc, hfτ, hfφ, -⟩ := Marked.IsDeep.exists_coords (K := D.K.K) d.marked
  have memD : ∀ a : D.K.G, ↑a ∈ w.1.place.D → a ∈ Dec w.1 := fun a ha => Subgroup.mem_subgroupOf.2 ha
  let ι : Dec w.1 →* ↥(w.1.place.D ⊓ (D.K.K : Subgroup (𝔾 p))) :=
    { toFun := fun a => ⟨((a : D.K.G) : 𝔾 p), Subgroup.mem_subgroupOf.1 a.2, (a : D.K.G).2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hιc : Continuous ι := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  let ρ : Dec w.1 →* TriangularMonoid Pc.t := χ.comp (fc.toMonoidHom.comp ι)
  have hρ : IsLocallyConstant ρ := hχ.comp_continuous (fc.continuous.comp hιc)
  obtain ⟨Y, hY, hYd⟩ := ArtinAllFieldsProofs.LocallyConstantExtension.exists_ext (Dec w.1) ρ hρ (fun m => (TriangularMonoid.of Pc.t).symm m) 1
  have hτD : tau w.1 ∈ Dec w.1 := tau_mem w.2
  have hφD : frob w.1 ∈ Dec w.1 := frob_mem w.1
  have hYτv : Y (tau w.1) = Yτ := by
    have e : Y (tau w.1) = (TriangularMonoid.of Pc.t).symm (χ (fc (ι ⟨tau w.1, hτD⟩))) := hYd ⟨tau w.1, hτD⟩
    rw [e, hfτ _ rfl, hχτ]; rfl
  have hYφv : Y (frob w.1) = Yφ := by
    have e : Y (frob w.1) = (TriangularMonoid.of Pc.t).symm (χ (fc (ι ⟨frob w.1, hφD⟩))) := hYd ⟨frob w.1, hφD⟩
    rw [e, hfφ _ rfl, hχφ]; rfl
  refine ⟨Y, Pc.η w, hY, ?_, ?_, fun k => rfl, ?_⟩
  · intro a b ha hb
    have e1 : Y (a * b) = (TriangularMonoid.of Pc.t).symm (ρ (⟨a, memD a ha⟩ * ⟨b, memD b hb⟩)) :=
      hYd (⟨a, memD a ha⟩ * ⟨b, memD b hb⟩)
    have e2 : Y a = (TriangularMonoid.of Pc.t).symm (ρ ⟨a, memD a ha⟩) := hYd ⟨a, memD a ha⟩
    have e3 : Y b = (TriangularMonoid.of Pc.t).symm (ρ ⟨b, memD b hb⟩) := hYd ⟨b, memD b hb⟩
    rw [e1, e2, e3, map_mul]
    rfl
  · intro a ha
    rw [hx₀]
    let Z := ↥(w.1.place.D ⊓ (D.K.K : Subgroup (𝔾 p)))
    let F1 : Z → El n (C ⧸ N) := fun z => ((TriangularMonoid.of Pc.t).symm (χ (fc z))).map f
    let F2 : Z → El n (C ⧸ N) := fun z => (Pc.x ⟨(z : 𝔾 p), z.2.2⟩).map f
    have hF1m : ∀ z z', F1 (z * z') = groupLaw₂ (f ∘ Pc.t) (F1 z) (F1 z') := fun z z' => by
      show ((TriangularMonoid.of Pc.t).symm (χ (fc (z * z')))).map f = _
      rw [map_mul, map_mul]
      exact map_groupMul Pc.t f _ _
    have hF2m : ∀ z z', F2 (z * z') = groupLaw₂ (f ∘ Pc.t) (F2 z) (F2 z') := fun z z' =>
      hPN.rep.mul ⟨(z : 𝔾 p), z.2.2⟩ ⟨(z' : 𝔾 p), z'.2.2⟩
    have hFOneAtOne : F1 1 = 1 := by
      show ((TriangularMonoid.of Pc.t).symm (χ (fc 1))).map f = 1
      rw [map_one, map_one]; exact El.map_one f
    have hFTwoAtOne : F2 1 = 1 := hPN.rep.one
    let E : Subgroup Z :=
      { carrier := {z | F1 z = F2 z}
        one_mem' := by show F1 1 = F2 1; rw [hFOneAtOne, hFTwoAtOne]
        mul_mem' := fun {z z'} hz hz' => by
          show F1 (z * z') = F2 (z * z')
          rw [hF1m, hF2m, show F1 z = F2 z from hz, show F1 z' = F2 z' from hz']
        inv_mem' := fun {z} hz => by
          have hz : F1 z = F2 z := hz
          show F1 z⁻¹ = F2 z⁻¹
          have a1 : groupLaw₂ (f ∘ Pc.t) (F1 z⁻¹) (F1 z) = 1 := by rw [← hF1m, inv_mul_cancel, hFOneAtOne]
          have a2 : groupLaw₂ (f ∘ Pc.t) (F2 z) (F2 z⁻¹) = 1 := by rw [← hF2m, mul_inv_cancel, hFTwoAtOne]
          calc F1 z⁻¹ = groupLaw₂ (f ∘ Pc.t) (F1 z⁻¹) (groupLaw₂ (f ∘ Pc.t) (F2 z) (F2 z⁻¹)) := by rw [a2, groupMul_one]
            _ = groupLaw₂ (f ∘ Pc.t) (groupLaw₂ (f ∘ Pc.t) (F1 z⁻¹) (F1 z)) (F2 z⁻¹) := by rw [← groupMul_assoc, hz]
            _ = F2 z⁻¹ := by rw [a1, one_groupMul] }
    have hFOneLocConst : IsLocallyConstant F1 := (hχ.comp_continuous fc.continuous).comp (fun m => ((TriangularMonoid.of Pc.t).symm m).map f)
    have hFTwoLocConst : IsLocallyConstant F2 := by
      have : Nontrivial (C ⧸ N) := Ideal.Quotient.nontrivial_iff.2 hN
      have : IsLocalRing (C ⧸ N) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
      have h2 : IsLocallyConstant (Pc.map f).x := ArtinAllFieldsProofs.LocallyConstantExtension.lc_of_cont hPN.rep.cont
      exact h2.comp_continuous (Continuous.subtype_mk continuous_subtype_val _)
    have hEc : IsClosed (E : Set Z) := by
      have := (hFOneLocConst.comp₂ hFTwoLocConst (fun u v => u = v)).isClosed_fiber True
      convert this using 1
      ext z
      simp [E]
    let H : Subgroup (𝔾 p) := E.map (w.1.place.D ⊓ (D.K.K : Subgroup (𝔾 p))).subtype
    have hHc : IsClosed (H : Set (𝔾 p)) := by
      rw [Subgroup.coe_map]
      exact (hEc.isCompact.image continuous_subtype_val).isClosed
    have hτH : (tau w.1 : 𝔾 p) ∈ H := by
      refine ⟨⟨(tau w.1 : 𝔾 p), Subgroup.mem_subgroupOf.1 hτD, (tau w.1).2⟩, ?_, rfl⟩
      show F1 _ = F2 _
      show ((TriangularMonoid.of Pc.t).symm (χ (fc _))).map f = (Pc.x (tau w.1)).map f
      rw [hfτ _ rfl, hχτ]
      refine El.ext ?_ rfl
      show (1 + orderPolyShift Pc.t (Pc.η w) Yφ.y).map f = (Pc.x (tau w.1)).y.map f
      rw [hch, ← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, map_orderPolyShift]
    have hφH : (frob w.1 : 𝔾 p) ∈ H := by
      refine ⟨⟨(frob w.1 : 𝔾 p), Subgroup.mem_subgroupOf.1 hφD, (frob w.1).2⟩, ?_, rfl⟩
      show ((TriangularMonoid.of Pc.t).symm (χ (fc _))).map f = (Pc.x (frob w.1)).map f
      rw [hfφ _ rfl, hχφ]
      rfl
    obtain ⟨z, hzE, hz⟩ := d.marked.toIsOver.D_le hHc hτH hφH ⟨ha, a.2⟩
    have e2 : Y a = (TriangularMonoid.of Pc.t).symm (ρ ⟨a, memD a ha⟩) := hYd ⟨a, memD a ha⟩
    rw [e2]
    have hz' : z = ⟨(a : 𝔾 p), ha, a.2⟩ := Subtype.ext hz
    have h12 : F1 z = F2 z := hzE
    rw [hz'] at h12
    exact h12
  · rw [hYτv, hYφv]

end ArtinAllFieldsProofs.LiftOfKilledObstruction
