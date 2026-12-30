import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Primitivity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Levels

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Fam.Tr
open IsLocalRing Filter Topology
open Iwasawa hiding twist
variable {p : ℕ} [hp : Fact p.Prime] {G H O A A₁ U : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing O] [PComplete p O]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁]
  [CommRing U] [IsLocalRing U] [IsNoetherianRing U] [PComplete p U] [IsAdicComplete (maximalIdeal U) U] {E : Edge p G} {E' : Edge p H}

theorem cl_lift {K : Subgroup (𝔾 p)} {S} (f : K →* A) (one : ∀ g, f g - 1 ∈ maximalIdeal A)
    (c : ∀ n : ℕ, ∀ᶠ g in 𝓝 1, f g - f 1 ∈ maximalIdeal A ^ n) (u : Z.UnrOut S f) :
    ∃ F : Cl K S →* Aˣ, (∀ g, ¬ IsUnit ((F g).1 - 1)) ∧ ∀ g, F (toCl K S g) = f g := by
  have ker : (toCl K S).toMonoidHom.ker ≤ f.toHomUnits.ker := fun g (h : toCl K S g = 1) => Units.ext <|
      (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun n => by
    obtain ⟨Q, _, q, s, e⟩ : ∃ (Q : Type) (_ : CommGroup Q) (q : K →* Q), Function.Surjective q ∧ ∀ g, q g = 1 ↔ f g - 1 ∈ maximalIdeal A ^ n :=
      ⟨_, inferInstance, ((Ideal.Quotient.mk (maximalIdeal A ^ n)).toMonoidHom.comp f).toHomUnits.rangeRestrict, MonoidHom.rangeRestrict_surjective _,
        fun g => Subtype.ext_iff.trans (Units.ext_iff.trans Ideal.Quotient.eq)⟩
    let _ : TopologicalSpace Q := ⊥
    have : DiscreteTopology Q := ⟨rfl⟩
    obtain ⟨F, k⟩ := Cl.exists_lift (S := S) (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, n, s.forall.2 fun b => by
        rw [← map_pow]; exact (e _).2 (f.map_pow b _ ▸ NormRelations.pow_sub_mem p (one b) n)⟩)
      ⟨q, continuous_of_continuousAt_one q (tendsto_nhds_of_eventually_eq (by simpa only [map_one, e] using c n))⟩
      fun w h g i => (e _).2 (by simp [u w h g i])
    simpa [SModEq.sub_mem] using (e g).1 ((k g).symm.trans (h ▸ map_one F))
  obtain ⟨F, e⟩ : ∃ F : Cl K S →* Aˣ, ∀ g, F (toCl K S g) = f.toHomUnits g :=
    ⟨_, (toCl K S).toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (toCl_surjective K S)) ⟨_, ker⟩⟩
  exact ⟨F, (toCl_surjective K S).forall.2 fun g => by rw [e]; exact one g, fun g => congrArg Units.val (e g)⟩

def oW (C : Coef p) : C.O →+* C.WW := (((algebraMap ℂ_[p] (Ultra ℂ_[p])).comp (algebraMap _ _)).comp C.O.subtype).codRestrict _ fun o =>
  C.mem_ultralimitRing.2 ⟨_, fun _ => Coef.Oc_le_Br ⟨o, o.2, rfl⟩, .const _⟩

structure FinPt {C : Coef p} (e : O →+* C.O) (y : Pt p (Iwasawa C.WW G)) (f : Iwasawa O G →+* PadicAlgCl p) : Prop where
  cst : ∀ w : C.WW, y.x (algebraMap _ _ w) = w.1
  ofO : ∀ o, f (algebraMap _ _ o) = (e o).1
  mem : ∀ a, f a ∈ y.C.O
  fin : ∃ n : ℕ, ∀ g, f (of O g) ^ p ^ n = 1
  ext : ∀ a, y.x (mapCoeff G ((oW C).comp e) a) = algebraMap ℂ_[p] _ (f a)

theorem exists_eval {O' W W' : Type} [CommRing O'] [CommRing W] [CommRing W'] (a : O →+* O') (b : O' →+* W') (c : O →+* W) (d : W →+* W')
    (h : d.comp c = b.comp a) (χ : G →* O') (k : ∀ᶠ g in 𝓝 1, χ g = 1) : ∃ (f : Iwasawa O G →+* O') (y : Iwasawa W G →+* W'),
    (∀ o, f (algebraMap _ _ o) = a o) ∧ (∀ w, y (algebraMap _ _ w) = d w) ∧ (∀ g, y (of W g) = b (χ g)) ∧ (∀ x, y (mapCoeff G c x) = b (f x)) ∧
      ∃ n : ℕ, ∀ g, f (of O g) ^ p ^ n = 1 := by
  have o := χ.toHomUnits.ker.isOpen_of_mem_nhds (show ∀ᶠ g in 𝓝 1, χ.toHomUnits g = 1 from k.mono fun _ h => Units.ext h)
  have hχ := AdicCont.of_isOpen_ker ⊥ o
  refine ⟨eval a ⊥ _ hχ, eval d ⊥ _ (hχ.map b Ideal.map_bot.le), by simp, by simp, by simp, fun x => ?_,
    (IsFiniteZpModule.exists_pow_mem (p := p) ⟨_, o⟩).imp fun n m g => ?_⟩
  · rw [eval_mapCoeff, h, map_eval a b ⊥ ⊥ Ideal.map_bot.le]
  · rw [eval_of]; exact (χ.map_pow g _).symm.trans (congrArg Units.val (m g))

theorem isLocalHom_aux (y : Iwasawa A₁ G →+* A) (d : A₁ →+* A) [IsLocalHom d] (e : ∀ w, y (algebraMap _ _ w) = d w) {n : ℕ}
    (h : ∀ g, y (of _ g) ^ p ^ n = 1) : IsLocalHom y := ⟨fun a u => by
  have p0 : (p : ResidueField A) = 0 := (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p _)
  have := (CharP.charP_iff_prime_eq_zero hp.1).2 p0
  have : ((residue A).comp d).comp (aug A₁ G).toRingHom = (residue A).comp y := ringHom_ext' (p := p) ⊥ p0 (by simp) (by simp [e]) fun g =>
    (iterateFrobenius _ p n).injective (by simpa [iterateFrobenius_def] using congrArg (residue A) (h g).symm)
  exact (isUnit_iff (p := p) a).2 (.of_map ((residue A).comp d) _ ((congrArg IsUnit (RingHom.congr_fun this a)).mpr (u.map (residue A))))⟩

theorem eq_ev {ι : A →+* Ultra ℂ_[p]} (hι : IsPoint ι) (x : Iwasawa A G →+* Ultra ℂ_[p]) {ξ : Chars G ℂ_[p]} (k : ∀ᶠ g in 𝓝 1, (ξ g).1 = 1)
    (e : ∀ w, x (algebraMap _ _ w) = ι w) (h : ∀ g, x (of A g) = algebraMap ℂ_[p] _ (ξ g)) (a) : x a = ev ι a ξ :=
  RingHom.congr_fun (ringHom_ext (p := p) ⊥ (F := x)
    (F' := .mk' ⟨⟨(ev ι · ξ), by simpa using ev_algebraMap (p := p) ι 1 ξ⟩, (hι.ev_mul (p := p) · · ξ)⟩ (hι.ev_add (p := p) · · ξ))
    (AdicCont.of_isOpen_ker ⊥ (Subgroup.isOpen_of_mem_nhds _ (k.mono fun g k => MonoidHom.mem_ker.2 <| Units.ext ((h g).trans (by rw [k]; exact map_one _)))))
    (fun w => (e w).trans (ev_algebraMap (p := p) ι w ξ).symm) fun g => (h g).trans (ev_of (p := p) ι g ξ).symm) a

variable (G) in
theorem dense_finPt {C : Coef p} (e : O →+* C.O) : Dense fun x => ∃ (y : Pt p (Iwasawa C.WW G)) (f : _), y.x = x ∧ FinPt e y f := fun a z =>
    C.isPoint_ultralimitRing.eq_zero (p := p) (C := ℂ_[p]) Subtype.val_injective 1 fun ξ fin => by
  obtain ⟨C', le, m⟩ := ((eventually_ge_atTop C).and (NormRelations.eventually_mem_integers_of_isOfFinOrder fin)).exists
  obtain ⟨N, N0, pw⟩ := NormRelations.pow_eq fin
  have : DiscreteTopology (Polynomial.nthRootsFinset N (1 : ℂ_[p])) := Finite.instDiscreteTopology
  have lc : ∀ᶠ g in 𝓝 1, (ξ g).1 = 1 := by
    simpa using ((IsLocallyConstant.iff_continuous _).2 ((Units.continuous_val.comp ξ.continuous).subtype_mk
      (p := (· ∈ Polynomial.nthRootsFinset N 1)) fun g => (Polynomial.mem_nthRootsFinset N0 _).2 (pw g))).eventually_eq 1
  choose b hb eb using fun g => Subring.mem_map.1 (m g)
  have inj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  have one : ∀ g, (ξ g).1 = 1 → b g = 1 := fun g h => inj (by rw [eb, h, map_one])
  obtain ⟨f, y, fO, yW, yG, ext, n, pw⟩ := exists_eval (p := p) ((Subring.inclusion (Coef.O_mono le)).comp e) (oW C') ((oW C).comp e) (Coef.inclusionUltralimitRing le) rfl
    ⟨⟨fun g => ⟨b g, hb g⟩, Subtype.ext (one 1 (by simp))⟩, fun g h => Subtype.ext (show b (g * h) = b g * b h from
      inj (by simp only [map_mul, eb, Units.val_mul]))⟩ (lc.mono fun g h => Subtype.ext (one g h))
  have := isLocalHom_aux (p := p) y _ yW (n := n) fun g => by rw [← mapCoeff_of (f := (oW C).comp e), ext, ← RingHom.map_pow, pw, RingHom.map_one]
  rw [one_mul, ← eq_ev C.isPoint_ultralimitRing (Pt.x ⟨C', y⟩) lc (fun w => congrArg Subtype.val (yW w)) fun g => by rw [← eb]; exact congrArg Subtype.val (yG g)]
  exact z _ ⟨⟨C', y⟩, C'.O.subtype.comp f, rfl, fun w => congrArg Subtype.val (yW w), fun o => congrArg Subtype.val (fO o), fun a => (f a).2,
    ⟨n, fun g => congrArg Subtype.val (pw g)⟩, fun a => congrArg Subtype.val (ext a)⟩

variable (p) in
theorem exists_extend [IsLocalRing O] (i : O →+* A₁) (k : A₁ →+* A) [IsLocalHom k] (a : Iwasawa O G →+* A) [IsLocalHom a]
    (e : ∀ o, a (algebraMap _ _ o) = k (i o)) (mp : (p : A) ∈ maximalIdeal A) :
    ∃ b : Iwasawa A₁ G →+* A, IsLocalHom b ∧ (∀ w, b (algebraMap _ _ w) = k w) ∧ a = b.comp (mapCoeff G i) := by
  have one : ∀ g, a (of O g) - 1 ∈ maximalIdeal A := fun g u => by
    simpa using (IsUnit.of_map a (of O g - 1) (by simpa using u)).map (aug O G)
  let b := eval k _ (a.toMonoidHom.comp (of O)).toHomUnits (.of_sub_one_mem mp one)
  refine ⟨b, ⟨fun x u => ?_⟩, by simp [b], ringHom_ext' _ mp one (by simp [b, e]) (by simp [b])⟩
  have : ((residue A).comp k).comp (aug A₁ G).toRingHom = (residue A).comp b :=
    ringHom_ext' (p := p) ⊥ ((residue_eq_zero_iff _).2 mp) (by simp) (by simp [b]) fun g => .symm (by
      simpa [b, sub_eq_zero] using (residue_eq_zero_iff _).2 (one g))
  exact (isUnit_iff (p := p) x).2 (.of_map ((residue A).comp k) _ ((congrArg IsUnit (RingHom.congr_fun this x)).mpr (u.map (residue A))))

theorem map_mem {φ} (h : E.IsHom E' φ) (j : A₁ →+* A) [IsLocalHom j] : E.𝕀 A₁ ≤ (E'.𝕀 A).comap (Edge.map h j) :=
  Ideal.map_le_iff_le_comap.2 fun a m => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (h.I_le j m)

theorem spec_spec (i : U →+* A₁) (j : A₁ →+* A) (k : U →+* A) [IsLocalHom i] [IsLocalHom j] [IsLocalHom k] (e : k = j.comp i) (Θ) :
    E.spec j (E.spec i Θ) = E.spec k Θ := by subst e; exact Edge.map_map i E.isHom_id E.isHom_id j E.isHom_id Θ

theorem spec_twist (j : A₁ →+* A) [IsLocalHom j] {η : G →* A₁ˣ} {η' : G →* Aˣ} (h h') (e : ∀ g, j (η g) = η' g) :
    (E.spec j).comp (E.twist η h) = (E.twist η' h').comp (E.spec j) := by
  refine Bdry.hom_ext (E.𝕀 A) (fun a m => map_mem E.isHom_id j
    ((Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem _ m)).1 (E.twist_sub_mem η h _))) fun a => ?_
  have mp := PComplete.mem_maximalIdeal p A
  have := isAdicComplete G _ mp
  have key (u : Iwasawa A₁ G ≃ₐ[A₁] Iwasawa A₁ G) (v : Iwasawa A G ≃ₐ[A] Iwasawa A G) (k : ∀ g, mapCoeff G j (u (of _ g)) = v (of _ g)) :
      mapCoeff G j (u a) = v (mapCoeff G j a) := v.symm_apply_eq.1 <| .symm <| RingHom.congr_fun
    (ringHom_ext' (F := mapCoeff G j) (F' := v.symm.toAlgHom.toRingHom.comp ((mapCoeff G j).comp u.toAlgHom.toRingHom)) _ (natCast_mem_adicIdeal G mp)
      (by simpa using of_sub_one_mem_adicIdeal (G := G) (maximalIdeal A)) (by simp) (by simp [k])) a
  simp only [RingHom.comp_apply, Edge.twist_algebraMap, Edge.map_algebraMap, push_id]
  exact congrArg _ (key _ _ (by simp [e]))

theorem sim_spec {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [PComplete p R] [IsAdicComplete (maximalIdeal R) R]
    {φ} {h : E.IsHom E' φ} (b : A₁ →+* A) {i : R →+* A₁} {k : R →+* A} {β : U →+* A₁} {j : U →+* A}
    [IsLocalHom b] [IsLocalHom i] [IsLocalHom k] [IsLocalHom β] [IsLocalHom j] {η : G →* A₁ˣ} {η' : G →* Aˣ} {hη hη'} {F : Bool → E.𝔸 R} {Θ : Bool → E'.𝔸 U}
    (s : Sim E' (fun t => (Edge.map h (.id A₁)).comp ((E.twist η hη).comp (E.spec i)) (F t)) fun t => E'.spec β (Θ t))
    (ek : k = b.comp i) (ej : j = b.comp β) (e : ∀ g, b (η g) = η' g) :
    Sim E' (fun t => (Edge.map h (.id A)).comp ((E.twist η' hη').comp (E.spec k)) (F t)) fun t => E'.spec j (Θ t) := by
  refine (congrArg₂ (Sim E') (funext fun t => ?_) (funext fun t => spec_spec β b j ej _)).mp (s.map E'.isHom_id b)
  simp only [RingHom.comp_apply]
  rw [← spec_spec i b k ek, ← RingHom.comp_apply (E.twist η' hη'), ← spec_twist b hη hη' e, RingHom.comp_apply, ← Edge.spec_map]

variable {D : Setting p} [IsIso D.B] {V : Values D.B D.basic} {V₁ : Values D.B .one} {S Z 𝓛 : Set (Place p)} [hS : Fact (IsLevel D.K.toSubgroup S)] {C : Coef p}

theorem through_induce {F : (edge D.B (RotationKernelField D) S).𝔸 A₁} (h : Through D Z 𝓛 (down D.B (rotationKernelField_le D) (subset_refl S) (.id _) F))
    (j : A₁ →+* A) [IsLocalHom j] (ψ hψ) : Through D Z 𝓛 (induce D.B j (rotationKernelField_le D) ψ hψ F) := ((through_spec j).2 h).congr <| by
  rw [induce, down, down, Edge.spec_map, RingHom.comp_apply, RingHom.comp_apply, ← RingHom.map_sub, ← Ideal.mem_comap]
  exact map_mem _ _ (Edge.twist_sub_mem _ _ _ _)

variable (D C) in
def Induced (π : ℕ → ArtinSoluble.Z.Form) (ψ : Cl (RotationKernelField D).toSubgroup (pPlaces p) → Ultra ℂ_[p]) : Prop :=
  ∃ (χ : Chars (Cl (RotationKernelField D).toSubgroup (pPlaces p)) ℂ_[p]) (χ' k : _), (∀ g, ψ g = algebraMap ℂ_[p] _ (χ g)) ∧ IsLift D.B (tw 1 χ) χ' k ∧
    (∀ g, |k g| ≤ D.basic.top) ∧ ∀ᶠ m in NatHyperfilter, (π m).IsInd (twist D.B (triv D.B (RotationKernelField D) C m) (χ' m))

variable (X : Forms D.B D.basic D.K U) (β : U →+* A) (i : C.WW →+* A) (ψ : Cl (RotationKernelField D).toSubgroup (pPlaces p) →* Aˣ)

structure IsAxis : Prop where
  one : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal A
  dense : Dense fun x => (∃ y : Pt p A, y.x = x) ∧ x.comp β ∈ X.pts ∧ x.comp i = C.WW.subtype ∧ Induced D C (X.π (x.comp β)) fun g => x (ψ g)

end ArtinSoluble.L.Fam.Tr
