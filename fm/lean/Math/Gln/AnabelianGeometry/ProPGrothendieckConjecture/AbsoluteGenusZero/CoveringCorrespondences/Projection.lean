import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CoveringGroupConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.CosetSums

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField Module Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
theorem v0_pi : ∃ π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p, ∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c) := by
  have : Normal k (Qb p) := .tower_top_of_normal ℚ_[p] k _
  let f : GaloisGroupOverLine k u → padicAbsGaloisGroup p := fun γ => ((γ.restrictScalars k).restrictNormal (Qb p)).restrictScalars ℚ_[p]
  have e : ∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (f γ c) := fun γ c => ((γ.restrictScalars k).restrictNormal_commutes (Qb p) c).symm
  exact ⟨.mk' f fun a b => AlgEquiv.ext fun c => (algebraMap _ F).injective (by rw [AlgEquiv.mul_apply, ← e, ← e, ← e, AlgEquiv.mul_apply]), e⟩
variable [IsAlgClosed F] (h : IsCyclicCoveringOfLine y π d m)
include h
theorem exists_proj_eq_and_fixes (σ : padicAbsGaloisGroup p) (s : ∀ c ∈ k, σ c = c) : ∃ γ, π γ = σ ∧ γ y = y := by
  have : Algebra.IsAlgebraic (Qb p)⟮u⟯ F := ⟨fun z => (h.alg.1 z).tower_top_of_subalgebra_le (A := k⟮u⟯.toSubalgebra) (B := ((Qb p)⟮u⟯.restrictScalars k).toSubalgebra)
    (adjoin_simple_le_iff.2 (mem_adjoin_simple_self (Qb p) u))⟩
  have : IsAlgClosure (Qb p)⟮u⟯ F := ⟨inferInstance, inferInstance⟩
  let e := (RatFunc.algEquivOfTranscendental u h.tr).toRingEquiv
  let t : RatFunc (Qb p) ≃+* RatFunc (Qb p) := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)
  let A : RingAut F := IsAlgClosure.equivOfEquiv F F (e.symm.trans (t.trans e))
  have q : ∀ P : (Qb p)[X], algebraMap _ F (e (algebraMap _ _ P)) = aeval u P := fun P => by
    rw [show e _ = _ from RatFunc.algEquivOfTranscendental_algebraMap u h.tr P, ← aeval_algebraMap_apply]; rfl
  have a : ∀ P : (Qb p)[X], A (aeval u P) = aeval u (P.map σ.toRingEquiv.toRingHom) := fun P => by
    rw [← q, ← q, IsAlgClosure.equivOfEquiv_algebraMap, RingEquiv.trans_apply, e.symm_apply_apply, RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  have b : ∀ c, A (algebraMap _ F c) = algebraMap _ F (σ c) := fun c => by simpa using a (C c)
  let γ : GaloisGroupOverLine k u := { A with
    commutes' := fun z => ringAut_eq_of_mem_adjoin (k' := k) A 1 {u} (fun _ o => o ▸ by simpa using a X) (fun c => (b c).trans (congrArg _ (s c c.2))) z z.2 }
  obtain ⟨n, o, -⟩ := h.pw γ
  refine ⟨(d ^ n)⁻¹ * γ, ?_, (d ^ n).symm_apply_eq.2 o⟩
  rw [map_mul, map_inv, map_pow, h.2.2.2.2.1, one_pow, inv_one, one_mul]
  exact AlgEquiv.ext fun c => (algebraMap _ F).injective ((h.2.2.2.1 γ c).symm.trans (b c))
theorem v0_act : ∃ T : GaloisGroupOverLine k u →* End ℚ_[p] (PadicH1OfSubfield p (Qb p)⟮u, y⟯), (∀ (γ : GaloisGroupOverLine k u) l l', CarriesFunctionTo γ l.1 l'.1 ↔ l' = T γ l) ∧ ∀ γ, Commute (T γ) (T d) := by
  choose r c _ e n v using h.cj
  let f : GaloisGroupOverLine k u → End ℚ_[p] (PadicH1OfSubfield p (Qb p)⟮u, y⟯) := fun γ => (LinearMap.funLeft ℚ_[p] ℚ_[p] (r γ)).restrict fun l o =>
    have a := h1_mem.1 o
    h1_mem.2 ⟨a.1.comp (c γ), fun s t => (congrArg l (map_mul _ s t)).trans (a.2.1 _ _), fun s o => a.2.2 _ (n γ s o)⟩
  have i : ∀ δ : GaloisGroupOverLine k u, (∀ z ∈ (Qb p)⟮u, y⟯, δ z = z) → f δ = 1 := fun δ o => LinearMap.ext fun l => Subtype.ext (funext fun s => by
    let w : Ge (Qb p)⟮u, y⟯ := ⟨{ δ.toRingEquiv with commutes' := fun z => o z.1 z.2 }, algEquiv_mem_geometricGroup_of_isAlgClosed _ _⟩
    have t := congrArg l.1 (show w * r δ s = s * w from Subtype.ext (AlgEquiv.ext (e δ s)))
    rwa [(h1_mem.1 l.2).2.1, (h1_mem.1 l.2).2.1, add_comm, add_right_cancel_iff] at t)
  let T : GaloisGroupOverLine k u →* End ℚ_[p] (PadicH1OfSubfield p (Qb p)⟮u, y⟯) :=
    { toFun := f
      map_one' := i 1 fun _ _ => rfl
      map_mul' := fun a b => LinearMap.ext fun l => Subtype.ext (funext fun s => congrArg l.1 (show r (a * b) s = r b (r a s) from
        Subtype.ext (AlgEquiv.ext fun z => (a * b).injective (by rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, e])))) }
  refine ⟨T, fun γ l l' => (v γ _ _ _).trans ⟨fun o => Subtype.ext o, congrArg Subtype.val⟩, fun γ => ?_⟩
  have t : T ((d * γ)⁻¹ * (γ * d)) = 1 := i _ fun z o => (d * γ).symm_apply_eq.2 (ringAut_eq_of_mem_adjoin (γ * d).toRingEquiv (d * γ).toRingEquiv _ ?_ (fun c => ?_) z o)
  · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← mul_inv_cancel_left (d * γ) (γ * d), map_mul, t, mul_one]
  · obtain ⟨-, -, a, ha⟩ := h.pw γ
    obtain ⟨-, -, b, hb⟩ := h.pw d
    rintro _ (rfl | rfl)
    · exact (coveringGroup_apply_coordinate _).trans (coveringGroup_apply_coordinate _).symm
    · show γ (d _) = d (γ _)
      rw [ha, hb, map_mul, map_mul, coveringGroup_apply_algebraMap, coveringGroup_apply_algebraMap, ha, hb, mul_left_comm]
  · exact ((h.2.2.2.1 _ c).trans (by rw [map_mul, map_mul, h.2.2.2.2.1, one_mul, mul_one])).trans (h.2.2.2.1 _ c).symm
omit h
theorem v0_holds : V0 := by
  intro p _ F _ _ _ k u y
  refine ⟨v0_pi, fun π d m h => ⟨exists_proj_eq_and_fixes h, ?_⟩⟩
  obtain ⟨T, a, c⟩ := v0_act h
  let W := LinearMap.range (T (d ^ p ^ m) - 1)
  have s : ∀ γ, ∀ x ∈ W, T γ x ∈ W := by
    rintro γ _ ⟨x, rfl⟩
    exact ⟨T γ x, (LinearMap.congr_fun ((map_pow T d _ ▸ (c γ).pow_right (p ^ m)).sub_right (.one_right _)).eq x).symm⟩
  refine ⟨W, inferInstance, inferInstance, (Submodule.subtype _) ∘ₗ W.subtype,
    { toFun := fun γ => (T γ).restrict (s γ)
      map_one' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_one T) x.1)
      map_mul' := fun γ δ => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_mul T γ δ) x.1) },
    Subtype.val_injective.comp Subtype.val_injective, fun γ l => (a γ l.1 _).2 rfl, fun l => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨_, x, rfl⟩, rfl⟩
    exact ⟨x, _, (a _ x _).2 rfl, rfl⟩
  · rintro ⟨x, x', o, rfl⟩
    obtain rfl := (a _ _ _).1 o
    exact ⟨⟨_, x, rfl⟩, rfl⟩
theorem v0_of (_ge : GermsNatural) : V0 := v0_holds
end ProPGrothendieck.AbsoluteGenusZero.N
