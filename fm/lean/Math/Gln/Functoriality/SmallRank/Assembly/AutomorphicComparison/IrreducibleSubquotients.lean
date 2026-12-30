import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.GlobalStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicComparison
open SymplecticTransfer
variable {H X X' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
theorem rightTranslate_rightTranslate₂ {Z : Type} (a h : H) (f : H → Z) : rt a (rt h f) = rt (a * h) f := by
  funext g; simp [rt, mul_assoc]
theorem rt_one {Z : Type} (f : H → Z) : rt 1 f = f := by funext g; simp [rt]
def rtR (H X : Type) [Group H] [AddCommGroup X] [Module ℂ X] : Representation ℂ H (H → X) where
  toFun h := { toFun := rt h, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => rt_one f
  map_mul' a h := LinearMap.ext fun f => (rightTranslate_rightTranslate₂ a h f).symm
def invariantSubrepresentation (A : Submodule ℂ (H → X)) (h : IsRightInvariantSpace A) : Rp H :=
  ⟨A, (rtR H X).subrepresentation A fun g f hf => h g f hf⟩
theorem invariantSubrepresentation_val {A : Submodule ℂ (H → X)} (h : IsRightInvariantSpace A) (g : H) (f : A) :
    ((invariantSubrepresentation A h).π g f : A).1 = rt g f.1 := rfl
theorem quo_of {A : Submodule ℂ (H → X)} (h : IsRightInvariantSpace A) {ρ : Rp H} (p : A →ₗ[ℂ] ρ.Y)
    (hs : Function.Surjective p) (he : ∀ g f, p ((invariantSubrepresentation A h).π g f) = ρ.π g (p f)) : Quo A ρ := by
  obtain ⟨T, hT⟩ := LinearMap.exists_extend p
  have e : ∀ f : A, T f.1 = p f := fun f => LinearMap.congr_fun hT f
  refine ⟨T, eq_top_iff.2 fun y _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, rfl⟩ := hs y; exact ⟨f.1, f.2, e f⟩
  · exact (e ((invariantSubrepresentation A h).π g ⟨f, hf⟩)).trans ((he g ⟨f, hf⟩).trans (congrArg _ (e ⟨f, hf⟩).symm))
theorem Quo.comp {P : Submodule ℂ (H → X)} {A : Submodule ℂ (H → X')} {ρ : Rp H} (q : Quo A ρ)
    (S : (H → X) →ₗ[ℂ] (H → X')) (hS : P.map S = A) (he : ∀ g, ∀ f ∈ P, S (rt g f) = rt g (S f)) :
    Quo P ρ := by
  obtain ⟨T, h1, h2⟩ := q
  refine ⟨T.comp S, by rw [Submodule.map_comp, hS, h1], fun g f hf => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [he g f hf, h2 g _ (hS ▸ Submodule.mem_map_of_mem hf)]
theorem rightInvariant_map {P : Submodule ℂ (H → X)} (hP : IsRightInvariantSpace P) (S : (H → X) →ₗ[ℂ] (H → X'))
    (he : ∀ g, ∀ f ∈ P, S (rt g f) = rt g (S f)) : IsRightInvariantSpace (P.map S) := by
  rintro g _ ⟨f, hf, rfl⟩
  exact ⟨rt g f, hP g f hf, he g f hf⟩
variable [TopologicalSpace H] [IsTopologicalGroup H]
def stab {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) (y : V) : Subgroup H where
  carrier := {h | π h y = y}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul]; simp
theorem smooth_quo {τ ρ : Rp H} (h : Smooth τ.π) (p : τ.Y →ₗ[ℂ] ρ.Y) (hs : Function.Surjective p)
    (he : ∀ g f, p (τ.π g f) = ρ.π g (p f)) : Smooth ρ.π := fun y => by
  obtain ⟨x, rfl⟩ := hs y
  refine Subgroup.isOpen_mono (H₁ := stab τ.π x) (H₂ := stab ρ.π (p x)) (fun g hg => ?_) (h x)
  show ρ.π g (p x) = p x
  rw [← he, show τ.π g x = x from hg]
theorem smooth_sub {A : Submodule ℂ (H → X)} (h : IsRightInvariantSpace A) (hs : ∀ f ∈ A, FSmooth f) :
    Smooth (invariantSubrepresentation A h).π := fun f => by
  have := hs f.1 f.2
  unfold FSmooth at this
  convert this using 1
  ext g
  exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
theorem good_sub {A : Submodule ℂ (H → X)} (h : IsRightInvariantSpace A) (hs : ∀ f ∈ A, FSmooth f) (h0 : A ≠ ⊥)
    (hi : ∀ I ≤ A, IsRightInvariantSpace I → I = ⊥ ∨ I = A) : (invariantSubrepresentation A h).Good := by
  refine ⟨smooth_sub h hs, Submodule.nontrivial_iff_ne_bot.2 h0, fun W hW => ?_⟩
  let W' : Submodule ℂ A := W
  rcases hi (W'.map A.subtype) (Submodule.map_subtype_le _ _) (by
    rintro g _ ⟨f, hf, rfl⟩; exact ⟨_, hW g f hf, rfl⟩) with e | e
  · exact .inl (Submodule.map_injective_of_injective A.injective_subtype (e.trans (Submodule.map_bot _).symm))
  · exact .inr (Submodule.map_injective_of_injective A.injective_subtype
      (e.trans (Submodule.map_subtype_top A).symm))
theorem quo_self {A : Submodule ℂ (H → X)} (h : IsRightInvariantSpace A) : Quo A (invariantSubrepresentation A h) :=
  quo_of h (ρ := invariantSubrepresentation A h) LinearMap.id Function.surjective_id fun _ _ => rfl
theorem irr_quot (τ : Rp H) (hs : Smooth τ.π) (x : τ.Y) (hx : x ≠ 0)
    (hg : ∀ W : Submodule ℂ τ.Y, (∀ h, ∀ y ∈ W, τ.π h y ∈ W) → x ∈ W → W = ⊤) :
    ∃ (ρ : Rp H) (p : τ.Y →ₗ[ℂ] ρ.Y), ρ.Good ∧ Function.Surjective p ∧
      ∀ g f, p (τ.π g f) = ρ.π g (p f) := by
  obtain ⟨C, -, hC⟩ := zorn_le_nonempty₀
    {C : Submodule ℂ τ.Y | (∀ h, ∀ y ∈ C, τ.π h y ∈ C) ∧ x ∉ C} (fun c hc hch y hy => by
      refine ⟨sSup c, ⟨fun h z hz => ?_, fun hz => ?_⟩, fun z hz => le_sSup hz⟩
      · obtain ⟨D, hD, hz⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hch.directedOn).1 hz
        exact le_sSup hD ((hc hD).1 h z hz)
      · obtain ⟨D, hD, hz⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hch.directedOn).1 hz
        exact (hc hD).2 hz) ⊥ ⟨by simp, by simpa using hx⟩
  let ρ : Rp H := ⟨τ.Y ⧸ C, τ.π.quotient C fun g y hy => hC.1.1 g y hy⟩
  have he : ∀ g f, C.mkQ (τ.π g f) = ρ.π g (C.mkQ f) := fun _ _ => rfl
  refine ⟨ρ, C.mkQ, ⟨smooth_quo (ρ := ρ) hs C.mkQ C.mkQ_surjective he, ?_, fun W hW => ?_⟩,
    C.mkQ_surjective, he⟩
  · exact Submodule.Quotient.nontrivial_iff.2 fun e => hC.1.2 (e ▸ trivial)
  · let W' : Submodule ℂ (τ.Y ⧸ C) := W
    have hi : ∀ h, ∀ y ∈ W'.comap C.mkQ, τ.π h y ∈ W'.comap C.mkQ := fun h y hy => hW h _ hy
    have em : (W'.comap C.mkQ).map C.mkQ = W' := Submodule.map_comap_eq_of_surjective C.mkQ_surjective _
    by_cases hxW : x ∈ W'.comap C.mkQ
    · right; show W' = ⊤
      rw [← em, hg _ hi hxW, Submodule.map_top, Submodule.range_mkQ]
    · left; show W' = ⊥
      have := hC.2 (y := W'.comap C.mkQ) ⟨hi, hxW⟩ (C.le_comap_mkQ W')
      rw [← em, eq_bot_iff]
      exact (Submodule.map_mono this).trans (Submodule.mkQ_map_self C).le
theorem common {P : Submodule ℂ (H → X)} {Q : Submodule ℂ (H → X')} (hP : IsRightInvariantSpace P)
    (hQ : ∀ f ∈ Q, FSmooth f) (S : (H → X) →ₗ[ℂ] (H → X')) (hS : ∀ f ∈ P, S f ∈ Q)
    (he : ∀ g, ∀ f ∈ P, S (rt g f) = rt g (S f)) (h0 : ∃ f ∈ P, S f ≠ 0) :
    ∃ ρ : Rp H, ρ.Good ∧ IsSubquotientRep P ρ ∧ IsSubquotientRep Q ρ := by
  obtain ⟨f, hf, h0⟩ := h0
  let A : Submodule ℂ (H → X) := Submodule.span ℂ (Set.range fun g => rt g f)
  have hAP : A ≤ P := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hP g f hf)
  have hA : IsRightInvariantSpace A := fun h y hy => by
    have : A ≤ A.comap (rtR H X h) := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨h * g, (rightTranslate_rightTranslate₂ h g f).symm⟩)
    exact this hy
  have he' : ∀ g, ∀ y ∈ A, S (rt g y) = rt g (S y) := fun g y hy => he g y (hAP hy)
  have hB : IsRightInvariantSpace (A.map S) := rightInvariant_map hA S he'
  have hBQ : A.map S ≤ Q := by rintro _ ⟨y, hy, rfl⟩; exact hS y (hAP hy)
  have hfA : f ∈ A := Submodule.subset_span ⟨1, rt_one f⟩
  obtain ⟨ρ, p, g, hp, hq⟩ := irr_quot (invariantSubrepresentation _ hB) (smooth_sub hB fun y hy => hQ y (hBQ hy))
    (⟨S f, f, hfA, rfl⟩ : A.map S) (fun e => h0 (congrArg Subtype.val e)) fun W hW hx => by
      let W' : Submodule ℂ (A.map S) := W
      have : A ≤ (W'.map (A.map S).subtype).comap S := Submodule.span_le.2 (by
        rintro _ ⟨g, rfl⟩; exact ⟨_, hW g _ hx, (he g f hf).symm⟩)
      refine eq_top_iff.2 ?_
      rintro ⟨_, y, hy, rfl⟩ -
      obtain ⟨w, hw, e⟩ := this hy
      exact (Subtype.ext e : w = ⟨S y, y, hy, rfl⟩) ▸ hw
  have q := quo_of hB p hp hq
  exact ⟨ρ, g, ⟨A, hAP, hA, q.comp S rfl he'⟩, _, hBQ, hB, q⟩
theorem fs_add {f g : H → X} (a : FSmooth f) (b : FSmooth g) : FSmooth (f + g) :=
  Subgroup.isOpen_mono (H₁ := stab (rtR H X) f ⊓ stab (rtR H X) g) (H₂ := stab (rtR H X) (f + g))
    (fun h hh => by
      show rtR H X h (f + g) = f + g
      rw [map_add, show rtR H X h f = f from hh.1, show rtR H X h g = g from hh.2]) (a.inter b)
theorem fs_smul (c : ℂ) {f : H → X} (a : FSmooth f) : FSmooth (c • f) :=
  Subgroup.isOpen_mono (H₁ := stab (rtR H X) f) (H₂ := stab (rtR H X) (c • f))
    (fun h hh => by
      show rtR H X h (c • f) = c • f
      rw [map_smul, show rtR H X h f = f from hh]) a
theorem fs_zero : FSmooth (0 : H → X) := by
  have : {h : H | rt h (0 : H → X) = 0} = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  unfold FSmooth; rw [this]; exact isOpen_univ
theorem smooth_rightTranslate (h : H) {f : H → X} (a : FSmooth f) : FSmooth (rt h f) := by
  have : {k : H | rt k (rt h f) = rt h f} = (fun k => h⁻¹ * k * h) ⁻¹' {k | rt k f = f} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro e
      have := congrArg (rt h⁻¹) e
      simpa [rightTranslate_rightTranslate₂, rt_one, mul_assoc] using this
    · intro e
      conv_rhs => rw [← e]
      simp [rightTranslate_rightTranslate₂, mul_assoc]
  unfold FSmooth; rw [this]
  exact a.preimage (by fun_prop)
end AutomorphicComparison
