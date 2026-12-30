import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedBaseChange.Monomials
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch Der
variable {p : ℕ} [Fact p.Prime]

theorem univ_withZero {J B : Type} [SmallCategory J] [CommGroup B] (Y N : Cx p (J × SingleObj (WithZero B))) (hY : ∀ j x, act Y j 0 x = 0)
    (hN : ∀ j x, act N j 0 x = 0) : Univ (sc J WithZero.coeMonoidHom) (Y.comap (sc J WithZero.coeMonoidHom)) Y N fun _ x => x := by
  let γ := withZero (el p (B := B))
  have e (b : B) : γ b = el p b := rfl
  have e0 : γ 0 = 0 := rfl
  have sp : Spans γ := fun Q a b c => el_additive_induction a b fun x => c x
  have lin (Y : Cx p (J × SingleObj (WithZero B))) (h : ∀ j x, act Y j 0 x = 0) : IsLin Y γ := fun j => by
    obtain ⟨m, k⟩ := isLinear_basisElement (Y.comap (sc J WithZero.coeMonoidHom)) j
    exact ⟨m, WithZero.recZeroCoe (fun x => (h _ x).trans (m.zero_smul x).symm) k⟩
  refine IsDer.univ (fun j => ?_) sp (.comap ..) (fun j => ?_) (lin N hN) <;> obtain ⟨m, k⟩ := lin Y hY j
  · rw [show al p (γ.comp WithZero.coeMonoidHom) = .id _ from ringHom_ext_basisElement (al_el_eq_apply p _)]
    exact ⟨m, m, LinearMap.id (M := At Y j), fun b => k b, k, fun _ => rfl, @IsBase.mk _ _ _ _ _ _ _ _ m _ m _ (fun g => ⟨g, fun _ => rfl⟩) fun _ => id,
      (Indep.of_flat (X := At Y j) (.id _)).pieces⟩
  · let m' := Module.compHom (At Y j) (al p γ)
    have : ∀ a : ZModMonoidAlgebra p (WithZero B), (1 - el p 0) * a = (1 - el p 0) * mp p WithZero.coeMonoidHom (al p γ a) :=
      el_additive_induction (by simp) (by simp +contextual [mul_add]) (WithZero.recZeroCoe (by simp [e0, sub_mul, ← map_mul]) (by simp [e]))
    exact ⟨m', m, semi (al p γ) (.id (At Y j)) fun _ _ => rfl, fun b x => (k b x).trans (congrArg (· • x) (al_el_eq_apply p γ b).symm), k, fun _ => rfl, sp.isBase_id _,
      (Indep.of_flat (flat_of_idem (sp.surj _ fun b => ⟨_, al_el_eq_apply p γ b⟩) fun a z => ⟨1 - el p 0, by simp [e0], by simp [this a, z]⟩)).pieces⟩

theorem patchable_mono {ι κ : Type} {P D : ι → Type} [∀ i, CommRing (P i)] [∀ i, IsLocalRing (P i)] [∀ i, Algebra (ZMod p) (P i)]
    [∀ i, PerfectRing (P i) p] [∀ i, CommGroup (D i)] [∀ i, Finite (D i)] [Field κ] [Algebra (ZMod p) κ] [PerfectRing κ p]
    (pg : ∀ i, IsPGroup p (D i)) {s : ℕ} (t : Fin s → ∀ i, D i) (gen : ∀ i, Subgroup.closure (Set.range (t · i)) = ⊤)
    (ξ : (∀ i, MonoidAlgebra (P i) (D i)) →+* κ) (u : Fin s → ∀ i, (P i)ˣ)
    (h : ∀ j, ξ (fun i => .single (t j i) 1) = ξ fun i => .single 1 (u j i : P i)) : Patchable p (fun i => mono (D i) (P i)) (Units.coeHom κ) ξ := by
  obtain ⟨U, ov⟩ := (exists_over ξ).imp fun _ => over_of
  have val (b : ∀ i, D i × (P i)ˣ) : ∃ g, (ξ fun i => mono _ _ (b i)) = Units.coeHom κ g :=
    ⟨(ξ.toMonoidHom.comp (.piMap fun _ => mono _ _)).toHomUnits b, rfl⟩
  refine patchable_of ov val (fun S s1 s2 a => ?_) spans_units fun M _ => ⟨indep_pi (fun i => index_le p (gen i)) ov val, RelativelyPerfectCondition.units.indep (flat_subring _)⟩
  have un (c : ∀ i, P i) (k : ∀ᶠ i in U, IsUnit (c i)) : (fun i => .single 1 (c i)) ∈ S :=
    let ⟨w, k⟩ := Filter.skolem.1 k
    s1 (fun i => (1, w i)) _ (k.mono (by simp +contextual))
  have con (c : ∀ i, P i) : (fun i => .single 1 (c i)) ∈ S :=
    (Ultrafilter.eventually_or.1 (.of_forall fun i => IsLocalRing.isUnit_or_isUnit_one_sub_self (c i))).elim (un c) fun k => by
      simpa [Pi.sub_def, MonoidAlgebra.one_def] using sub_mem S.one_mem (un _ k)
  choose c r e using fun i => Der.exists_const (gen i) (fun j => (u j i).val) (a i)
  convert add_mem (sum_mem (t := .univ) fun j _ => s2 _ (sub_mem (s1 (fun i => (t j i, 1)) _ (.of_forall fun _ => rfl)) (con (u j ·)))
    (by simp [h]) (r · j)) (con c)
  funext i; simp [e]

theorem projective_const {ι k P D : Type} [Field k] [CommRing P] [IsLocalRing P] [CommGroup D] [Finite D]
    (ξ : (ι → MonoidAlgebra k D) →+* MonoidAlgebra P D) (φ : (ι → k) →+* P) (h : ∀ t (x : ι → k), ξ (fun i => .single t (x i)) = .single t (φ x))
    (M : ι → DGModule (MonoidAlgebra k D)) (proj : ∀ i, Module.Projective (MonoidAlgebra k D) (M i)) :
    Module.Projective (MonoidAlgebra P D) (Patched ξ M) :=
  let ⟨_, ov⟩ := exists_over_const ξ φ h
  have (n : ℤ) (i : ι) : Module.Projective (MonoidAlgebra k D) ((M i).isDG.piece n) := .of_split (Submodule.subtype _)
    (((M i).isDG.part n).codRestrict _ ((M i).isDG.part_mem n)) (LinearMap.ext fun x => Subtype.ext ((M i).isDG.part_self x.2))
  have (n : ℤ) := projective_base ov fun i => (M i).isDG.piece n
  inferInstanceAs (Module.Projective _ (Π₀ n : ℤ, Base (∀ i, (M i).isDG.piece n) ξ))

theorem patchable_const {ι k P D : Type} [Field k] [Algebra (ZMod p) k] [PerfectRing k p] [CommRing P] [IsLocalRing P] [Algebra (ZMod p) P]
    [PerfectRing P p] [CommGroup D] [Finite D] (ξ : (ι → MonoidAlgebra k D) →+* MonoidAlgebra P D) (φ : (ι → k) →+* P)
    (h : ∀ t (x : ι → k), ξ (fun i => .single t (x i)) = .single t (φ x)) : Patchable p (fun _ => mono D k) (mono D P) ξ := by
  obtain ⟨U, ov⟩ := exists_over_const ξ φ h
  have val (b : ι → D × kˣ) : ∃ g, (ξ fun i => mono _ _ (b i)) = mono D P g :=
    let ⟨t, u, e⟩ := exists_const_fst U b
    ⟨(t, Units.map φ.toMonoidHom u), (ov _ _ e).trans (h _ _)⟩
  refine patchable_of (β := fun _ => mono D k) ov val (fun S s1 _ a => ?_) spans_mono fun M pr => ⟨?a, ?b⟩
  case a => exact indep_const ov val mono_inj fun i => M i
  case b =>
    have := projective_const ξ φ h M pr
    have := indep_mono (p := p) (X := Patched ξ M) (RingHom.id (MonoidAlgebra P D))
    rwa [RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_id, MonoidHom.id_comp] at this
  have := Fintype.ofFinite D
  rw [pi_eq_sum a]
  refine sum_mem fun t _ => ?_
  have un (c : ι → k) (e : ∀ᶠ i in U, IsUnit (c i)) : (fun i => .single t (c i)) ∈ S :=
    let ⟨w, e⟩ := Filter.skolem.1 e
    s1 (fun i => (t, w i)) _ (e.mono (by simp +contextual))
  refine (Ultrafilter.eventually_or.1 (.of_forall fun i => IsLocalRing.isUnit_or_isUnit_one_sub_self ((a i).coeff t))).elim (un _) fun e => ?_
  simpa [Pi.sub_def] using sub_mem (un 1 (by simp)) (un _ e)

end ArtinAllFields.SphereSpectrum.Pat
