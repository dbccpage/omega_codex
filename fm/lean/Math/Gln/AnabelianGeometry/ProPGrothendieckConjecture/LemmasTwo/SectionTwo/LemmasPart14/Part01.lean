import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module
theorem injective_of_mem_span_of_jointly_injective {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H] {d : ℕ} (T : Fin d → H →ₗ[k] V) (inj : Function.Injective fun v : Fin d → H => ∑ i, T i (v i)) :
    ∀ S ∈ Submodule.span k (Set.range T), S ≠ 0 → Function.Injective S := fun S m n => by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 m
  refine (injective_iff_map_eq_zero _).2 fun l o => by_contra fun l0 => n (Finset.sum_eq_zero fun i _ => ?_)
  have := congrFun (@inj (fun i => c i • l) 0 (by simpa using o)) i
  rw [(smul_eq_zero.1 this).resolve_right l0, zero_smul]
variable {p : ℕ} [Fact p.Prime] {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : P →* E} {π : E →* (Ω ≃ₐ[K] Ω)}
theorem cyclic_layer_parts_of_jointly_injective_maps (jc : Continuous j) (ji : Function.Injective j) (πk : π.ker = j.range) {I : Set (Set P)} (hI : ∀ e, ∀ y ∈ ⋃₀ I, ∃ z ∈ ⋃₀ I, j z = e * j y * e⁻¹) (lm : LayerCohomologyPowerIsMotivic p I j π)
    (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H) (lc : IsLocallyConstant ψ)
    (hΓ : ∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ I} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x)
    (hη : ∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) (h0 : H ≠ ⊥) :
    ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω') (ε : _) (d : ℕ) (T : Fin d → H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C),
      (Function.Injective fun v : Fin d → H => ∑ i, T i (v i)) ∧ AbsoluteGenusZero.IsCurveMotiveRealization C (fun e : Γ => π e) η (Subfield.closure (Set.range ψ)) ε (Set.range T) := by
  have je : Topology.IsEmbedding j := (jc.isClosedEmbedding ji).isEmbedding
  have ko : IsOpen (ψ.ker : Set O) := lc.isOpen_fiber 1
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  have := ψ.ker.quotient_finite_of_isOpen ko
  let ι : ψ.ker →* P := O.toSubgroup.subtype.comp ψ.ker.subtype
  have ie : Topology.IsOpenEmbedding ι := O.isOpen.isOpenEmbedding_subtypeVal.comp ko.isOpenEmbedding_subtypeVal
  let U : OpenSubgroup P := ⟨ι.range, ie.isOpen_range⟩
  let φ : ψ.ker → U := fun y => ⟨ι y, y, rfl⟩
  have φc : Continuous φ := ie.continuous.subtype_mk _
  choose φ' hφ using fun x : U => (x.2 : ∃ y, ι y = x.1)
  have φ'c : Continuous φ' := ie.isEmbedding.continuous_iff.2 (by
    rw [show ι ∘ φ' = Subtype.val from funext hφ]
    exact continuous_subtype_val)
  have φφ : ∀ x, φ (φ' x) = x := fun x => Subtype.ext (hφ x)
  have φ'φ : ∀ y, φ' (φ y) = y := fun y => ie.injective (hφ _)
  have φ'm : ∀ x y, φ' (x * y) = φ' x * φ' y := fun x y => ie.injective (by rw [map_mul, hφ, hφ, hφ]; rfl)
  have φm : ∀ x y, φ (x * y) = φ x * φ y := fun x y => Subtype.ext (map_mul ι x y)
  have cj : ∀ (y : O) (z : ψ.ker), j (ι (MulAut.conjNormal y z)) = j y.1 * j (ι z) * (j y.1)⁻¹ := fun y z => by simp [ι, MulAut.conjNormal_apply]
  let S : Set U := {x | x.1 ∈ ⋃₀ I}
  have nj : j.range.Normal := πk ▸ MonoidHom.normal_ker π
  have fi : U.toSubgroup.index ≠ 0 := by
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    exact Subgroup.index_ne_zero_of_finite
  let N : Subgroup E :=
    { carrier := {e | ∀ x : U, ∃ y : U, j y = e * j x * e⁻¹}
      mul_mem' := fun {a b} ha hb x => by
        obtain ⟨y, hy⟩ := hb x
        obtain ⟨z, hz⟩ := ha y
        exact ⟨z, by rw [hz, hy]; simp [mul_assoc]⟩
      one_mem' := fun x => ⟨x, by simp⟩
      inv_mem' := fun {a} ha x => by
        obtain ⟨y, o, w⟩ := lm_inv j ji nj U.toSubgroup fi a (fun x m => let ⟨y, w⟩ := ha ⟨x, m⟩; ⟨y.1, y.2, w⟩) x.1 x.2
        exact ⟨⟨y, o⟩, w⟩ }
  have hN : ∀ e, e ∈ N ↔ ∀ x : U, ∃ y : U, j y = e * j x * e⁻¹ := fun _ => Iff.rfl
  let Δ : Subgroup N := (U.toSubgroup.map j).subgroupOf N
  have hΔ : ∀ e : N, e ∈ Δ ↔ ∃ x : U, j x = e.1 := fun e => ⟨fun ⟨x, m, w⟩ => ⟨⟨x, m⟩, w⟩, fun ⟨x, w⟩ => ⟨x.1, x.2, w⟩⟩
  have : Δ.Normal := ⟨fun n hn g => by
    obtain ⟨x, w⟩ := (hΔ n).1 hn
    obtain ⟨y, o⟩ := g.2 x
    exact (hΔ _).2 ⟨y, by rw [o, w]; rfl⟩⟩
  obtain ⟨ρ₁, hρ₁⟩ := exists_conj_representation_span_hc (p := p) (j.comp U.toSubgroup.subtype) (je.comp .subtypeVal) (S := S) (S' := S) (MonoidHom.id U) (Set.bijOn_id _) N fun e x => by
    obtain ⟨y, w⟩ := e.2 x
    exact ⟨y, w, fun m => let ⟨z, a, b⟩ := hI e.1 x.1 m; (congrArg (· ∈ ⋃₀ I) (ji (b.trans w.symm))).mp a⟩
  let Hh : Submodule ℂ_[p] (U → ℂ_[p]) := Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)
  let F : (Fin 1 → Hh) ≃ₗ[ℂ_[p]] Hh := LinearEquiv.funUnique (Fin 1) ℂ_[p] Hh
  let τ : N →* End ℂ_[p] Hh := F.conjRingEquiv.toMonoidHom.comp ρ₁
  have hτ : ∀ (e : N) (l : Hh) (x y : U), j y = e * j x * e.1⁻¹ → (τ e l).1 y = l.1 x := fun e l x y w => hρ₁ e (F.symm l) x y w
  have τ1 : ∀ n ∈ Δ, τ n = 1 := fun n hn => by
    obtain ⟨x₀, w⟩ := (hΔ n).1 hn
    refine LinearMap.ext fun l => Subtype.ext (funext fun y => ?_)
    exact (hτ n l (x₀⁻¹ * y * x₀⁻¹⁻¹) y (by rw [← w]; simp [mul_assoc])).trans (hc_apply_conj (mem_hc_of_mem_span l) _ _)
  let ηh : N ⧸ Δ →* End ℂ_[p] Hh := QuotientGroup.lift Δ τ τ1
  let ϖh : N ⧸ Δ →* (Ω ≃ₐ[K] Ω) := QuotientGroup.lift Δ (π.comp N.subtype) fun n hn => by
    obtain ⟨x, w⟩ := (hΔ n).1 hn
    show π n.1 = 1
    rw [← w]
    exact πk.ge ⟨_, rfl⟩
  have hinc : ∀ l ∈ H, l ∘ φ' ∈ Hh := fun l m => Submodule.subset_span ⟨((hH l).1 m).1.1.comp φ'c, fun x y => by
    simp only [Function.comp, φ'm, ((hH l).1 m).1.2.1], fun x o => ((hH l).1 m).1.2.2 _ (by
    show ι (φ' x) ∈ ⋃₀ I
    rw [hφ]
    exact o)⟩
  let inc : H →ₗ[ℂ_[p]] Hh := (LinearMap.funLeft ℂ_[p] ℂ_[p] φ').restrict hinc
  have hi : ∀ (l : H) x, (inc l).1 x = l.1 (φ' x) := fun _ _ => rfl
  obtain ⟨l₀, m₀, n₀⟩ := (Submodule.ne_bot_iff _).1 h0
  have i₀ : inc ⟨l₀, m₀⟩ ≠ 0 := fun z => n₀ (funext fun y => by
    have := congrFun (congrArg Subtype.val z) (φ y)
    rwa [hi, φ'φ] at this)
  obtain ⟨Ω', _, _, _, r, C, ε, d, T, ⟨σ, a, ρ, h1, h2, h3, h4, h5, h6⟩, inj⟩ := lm U N Δ Hh (fun q => ϖh q) ηh hN hΔ (congrArg SetLike.coe (Submodule.span_eq (padicComplexHomsSubmodule p S))) (fun e => rfl)
    (fun e l x y w => hτ e l x y w) (fun z => i₀ (Subtype.ext ((Submodule.mem_bot _).1 (z.le (inc ⟨l₀, m₀⟩).2))))
  have ΓN : Γ ≤ N := fun e m x => by
    obtain ⟨y, a, b⟩ := (hΓ e).1 m (φ' x).1
    refine ⟨φ ⟨y, b.trans (φ' x).2⟩, ?_⟩
    rw [← hφ x]
    exact a
  let f : Γ →* N ⧸ Δ := (QuotientGroup.mk' Δ).comp (Subgroup.inclusion ΓN)
  have fc : Continuous f := QuotientGroup.continuous_mk.comp (Continuous.subtype_mk continuous_subtype_val fun e => ΓN e.2)
  have ON : ∀ y : O, j y ∈ N := fun y x => ⟨φ (MulAut.conjNormal y (φ' x)), by rw [← hφ x]; exact cj y _⟩
  let g₀ : O →* N := (j.comp O.toSubgroup.subtype).codRestrict N ON
  let gD : O →* N ⧸ Δ := (QuotientGroup.mk' Δ).comp g₀
  have g1 : ∀ y, ψ y = 1 → gD y = 1 := fun y m => (QuotientGroup.eq_one_iff _).2 ((hΔ _).2 ⟨φ ⟨y, m⟩, rfl⟩)
  have cmm : ∀ (e : Γ) y, Commute (f e) (gD y) := fun e y => by
    obtain ⟨y', a, b⟩ := (hΓ _).1 (inv_mem e.2) y
    refine QuotientGroup.eq.2 ((hΔ _).2 ⟨φ ⟨y⁻¹ * y', by rw [MonoidHom.mem_ker, map_mul, b, ← map_mul, inv_mul_cancel, map_one]⟩, ?_⟩)
    show j (y⁻¹ * y' : O).1 = (e.1 * j y.1)⁻¹ * (j y.1 * e.1)
    rw [Subgroup.coe_mul, map_mul, a]
    simp [mul_assoc]
  obtain ⟨ε', s1, s2, s3, s4, s5⟩ := lm_lin T ε ηh ρ ψ gD (Subfield.closure (Set.range ψ)) inj h4 h6 (fun e => (h2 e).2.1) (fun e i => (h2 e).2.2 (T i) ⟨i, rfl⟩) g1 fun y => Subfield.subset_closure ⟨y, rfl⟩
  have fx1 : ∀ (l : H) (y : O), ψ y • ηh (gD y) (inc l) = inc l := fun l y => Subtype.ext (funext fun x => by
    have w := hτ (g₀ y) (inc l) (φ (MulAut.conjNormal y⁻¹ (φ' x))) x (by
      show j x.1 = j y.1 * j (ι (MulAut.conjNormal y⁻¹ (φ' x))) * (j y.1)⁻¹
      rw [cj, hφ]
      simp [mul_assoc])
    show ψ y * (τ (g₀ y) (inc l)).1 x = l.1 (φ' x)
    rw [w, hi, φ'φ, ((hH _).1 l.2).2, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul])
  have fx2 : ∀ x : Hh, (∀ y, ψ y • ηh (gD y) x = x) → ∃ l : H, inc l = x := fun x h => by
    have xm := mem_hc_of_mem_span x
    refine ⟨⟨x.1 ∘ φ, (hH _).2 ⟨⟨xm.1.comp φc, fun a b => by simp only [Function.comp, φm, xm.2.1], fun a o => xm.2.2 _ o⟩, fun d z => ?_⟩⟩, Subtype.ext (funext fun y => congrArg x.1 (φφ y))⟩
    have w := hτ (g₀ d) x (φ z) (φ (MulAut.conjNormal d z)) (cj d z)
    have := congrFun (congrArg Subtype.val (h d)) (φ (MulAut.conjNormal d z))
    exact this.symm.trans (congrArg (ψ d * ·) w)
  have iw : ∀ (e : Γ) (l : H), inc (η e l) = ηh (f e) (inc l) := fun e l => Subtype.ext (funext fun y => by
    obtain ⟨x, w⟩ := (inv_mem (ΓN e.2)) y
    have w' : j y = e.1 * j x * e.1⁻¹ := by rw [w]; simp [mul_assoc]
    refine Eq.trans ?_ (hτ (Subgroup.inclusion ΓN e) (inc l) x y w').symm
    exact hη e l (φ' x) (φ' y) (by
      show j (ι (φ' y)) = e.1 * j (ι (φ' x)) * e.1⁻¹
      rw [hφ, hφ]
      exact w'))
  have dp : 0 < d := by
    by_contra hd
    obtain rfl : d = 0 := by omega
    refine h5 (LinearMap.range_eq_bot.1 ?_)
    rw [h6]
    simp
  refine ⟨Ω', _, _, ‹_›, r, C, ε', d, fun i => T i ∘ₗ inc, fun v w o => funext fun i => Subtype.ext (funext fun y => by
    have := congrFun (congrArg Subtype.val (congrFun (@inj (fun i => inc (v i)) (fun i => inc (w i)) o) i)) (φ y)
    rwa [hi, hi, φ'φ] at this), σ.comp f, fun e => a (f e), fun e => ρ (f e), fun i => ⟨(h1 i).1, fun z m => ⟨((h1 i).2 z m).1.preimage fc, fun e e' => ?_⟩⟩,
    fun e => ⟨(h2 (f e)).1, s3 _ (cmm e), ?_⟩, Submodule.span_le.2 ?_ s1, s2, fun z => ?_, le_antisymm (fun w hw => ?_) (iSup₂_le ?_)⟩
  · show a (f (e' * e)) i z = a (f e') (σ (f e) i) (a (f e) i z)
    rw [map_mul]
    exact ((h1 i).2 z m).2 _ _
  · rintro _ ⟨i, rfl⟩
    refine LinearMap.ext fun l => ?_
    show T i (inc (η e l)) = ρ (f e) (T i (inc l))
    rw [iw]
    exact LinearMap.congr_fun ((h2 (f e)).2.2 (T i) ⟨i, rfl⟩) _
  · rintro _ ⟨y, rfl⟩
    refine mul_mem_span_correspondences (h2 (gD y)).1 (fun c => ?_) _ h3
    show π (j y.1) c = c
    rw [show π (j y.1) = 1 from πk.ge ⟨_, rfl⟩]
    rfl
  · have key := s5 ⟨0, dp⟩ _ (fx1 ⟨l₀, m₀⟩)
    rw [z, LinearMap.zero_apply] at key
    have := @inj (Pi.single ⟨0, dp⟩ (inc ⟨l₀, m₀⟩)) 0 (by
      simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
      rw [Finset.sum_eq_single ⟨0, dp⟩ (fun b _ o => by rw [Pi.single_eq_of_ne o, map_zero]) (fun o => (o (Finset.mem_univ _)).elim), Pi.single_eq_same]
      exact key.symm)
    exact i₀ (by simpa using congrFun this ⟨0, dp⟩)
  · obtain ⟨v, hv, rfl⟩ := s4 w hw
    refine sum_mem fun i _ => ?_
    obtain ⟨l, e⟩ := fx2 (v i) (hv i)
    exact Submodule.mem_iSup_of_mem (T i ∘ₗ inc) (Submodule.mem_iSup_of_mem ⟨i, rfl⟩ ⟨l, by rw [← e]; rfl⟩)
  · rintro _ ⟨i, rfl⟩ _ ⟨l, rfl⟩
    exact ⟨_, s5 i (inc l) (fx1 l)⟩
theorem metabelianQuotients_of₂ : MotivesForAllParts := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ _ lx ι O ψ Γ H η lc hΓ hH hη h0
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨L, _, _, _, m, C, ε, d, T, inj, mo⟩ := cyclic_layer_parts_of_jointly_injective_maps X.j.continuous X.inj (Subgroup.ext fun e => X.ex e) (fun e y m => lm_cusp X e y m) lx O ψ Γ H η lc hΓ hH hη h0
  obtain ⟨F, _, _, _, J, jc, jv, ex⟩ := exists_constant_extension_trdeg_one (K := L) ι
  obtain ⟨D, hD⟩ : ∃ D : Fin m → IntermediateField (PadicAlgCl p) F, ∀ i, D i = IntermediateField.adjoin _ (J '' C i) := ⟨_, fun _ => rfl⟩
  have cv : ∀ i, Cv (C i) ∅ := by
    obtain ⟨_, _, _, h, -⟩ := mo
    exact fun i => (h i).1
  have dv : ∀ i, Cv (D i) ∅ := fun i => by rw [hD]; exact jv _ (cv i)
  choose r rc rs re rb using fun i => homsConstantFieldExtension_of completeCurveMapsFreeValues_holds p Ω L F ι J (C i) (D i) jc (cv i) (dv i) (hD i)
  choose Φ hΦ using fun i => exists_linearEquiv_span_of_bijOn (r i) (rs i) (rb i)
  refine ⟨F, _, _, ‹_›, m, D, _, _, ?_, fun Γ' _ _ _ f π' fc po pe =>
    mo_conj_image_constantExtension ι J r (LinearEquiv.piCongrRight Φ) hD dv rc rs re (fun l i x => hΦ i (l i) x) ex (.refl _ _) mo f π' (η.comp f) fc po pe fun _ _ => rfl⟩
  rw [← Set.range_comp]
  refine injective_of_mem_span_of_jointly_injective _ fun v w o => inj ((LinearEquiv.piCongrRight Φ).injective ?_)
  beta_reduce
  rw [map_sum, map_sum]
  exact o
theorem metabelianQuotients_holds₃ : MotivesForAllParts := metabelianQuotients_of₂
end ProPGrothendieck.MotivicMarkedExtensions.G
