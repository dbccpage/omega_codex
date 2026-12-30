import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.GraphClasses
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.RootOfUnityPart
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalFrobenius

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open NumberField Filter Matrix Weights
open Weights.NoNodes (eventually_iff_exists_nat)

namespace Coinvariants
variable {K : Type} [Field K] [NumberField K] {X : Extension K} {ℓ : ℕ} [Fact ℓ.Prime]

omit [NumberField K] in
theorem of_invariant {Y : X.Level} (V : Y.Layer ℓ) (f : Y.H1 ℓ) (hf : f ≠ 0)
    (h : ∀ (r : Y.R) x, f.1 (MulAut.conjNormal r x) = f.1 x) : HasCoinvariants V.ρ := by
  obtain ⟨a, rfl⟩ := V.basis.equivFun.symm.surjective f
  have key (a x) : (V.basis.equivFun.symm a).1 x = a ⬝ᵥ fun i => (V.basis i).1 x := by
    simp [dotProduct]
  refine ⟨a, fun h => hf (by rw [h, map_zero]), Y.surjective.forall.2 fun r =>
    V.basis.equivFun.symm.injective (Subtype.ext (funext fun x => ?_))⟩
  rw [← h r x, key, key, V.conj, dotProduct_mulVec]

theorem of_keeps (hX : X.IsClosedSurface) {Γ : Cut X.Δ} (hΓ : X.Keeps Γ) (R : Γ.IsRigid) (ℓ : ℕ)
    [Fact ℓ.Prime] : ∃ (Y : X.Level) (V : Y.Layer ℓ), HasCoinvariants V.ρ := by
  obtain ⟨U, χ, hc, hmul, ⟨x, hx, h0⟩, hinv⟩ := GraphClasses.exists_invariant_character hΓ R ℓ
  obtain ⟨Y, rfl⟩ := X.exists_level U
  obtain ⟨V⟩ := hX.isHyperbolic.nonempty_layer Y ℓ
  let j (y : Y.proj.ker) : X.Δ := ⟨y.1.1, (Y.mem_ker_proj _).1 y.2⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ⟨Y, V, of_invariant V ⟨fun y => χ (j y), continuous_subtype_val.comp (hc.comp hj),
      fun y z => congrArg Subtype.val (hmul (j y) (j z) y.1.2),
      by simp [Extension.cuspidal, hX.cuspGroups]⟩
    (fun h => h0 (Subtype.ext (congrArg (·.1 ⟨⟨x, hx⟩, (Y.mem_ker_proj _).2 x.2⟩) h)))
    fun r y => congrArg Subtype.val (hinv r r.2 (j y) y.1.2)⟩

theorem isHodgeTate_of_weights (hX : X.cuspGroups = ∅) (hW : ∀ᶠ v in cofinite, X.WeightsAt v) :
    X.IsHodgeTate := by
  obtain ⟨N, hN, hW⟩ := eventually_iff_exists_nat.1 hW
  filter_upwards [N.primeFactors.eventually_cofinite_notMem] with p hp i
  rw [Extension.HodgeTateAt, ← hX]
  intro Y V ι
  by_cases h0 : V.N = 0
  · have : IsEmpty (Fin V.N) := h0 ▸ inferInstance
    exact Subsingleton.elim _ _
  obtain ⟨ι, rfl⟩ := Embedding.exists_factorization ι
  obtain ⟨v, hpv, hv⟩ := DeRham.exists_place (ι.comp Y.τ.symm.toRingHom)
  refine (hW v (fun hNv => ?_) p Y V _ (fun x hx => by simpa using hv x hx) h0).1
  obtain ⟨a, b, hab⟩ := (i.out.coprime_iff_not_dvd.2 fun h =>
    hp (Nat.mem_primeFactors.2 ⟨i.out, h, hN⟩)).cast (R := 𝓞 K)
  exact v.asIdeal.one_notMem (hab ▸ add_mem (Ideal.mul_mem_left _ a hpv) (Ideal.mul_mem_left _ b hNv))

theorem rootPart_eq_bot_of_surjective {k : Type} [Field k] {M N : ℕ} {A : Matrix (Fin M) (Fin M) k}
    {B : Matrix (Fin N) (Fin N) k} {q : (Fin M → k) →ₗ[k] Fin N → k} (hq : Function.Surjective q)
    (h : ∀ x, q (A *ᵥ x) = B *ᵥ q x) (hA : rootPart A = ⊥) : rootPart B = ⊥ := by
  have hpow (n : ℕ) (x) : q (A ^ n *ᵥ x) = B ^ n *ᵥ q x := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', ← mulVec_mulVec, h, ih]
  simp only [GoodPlaces.rootPart_eq_bot_iff, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← mulVec_surjective_iff_isUnit] at hA ⊢
  exact fun n hn => (hq.comp (hA n hn)).forall.2 fun x => ⟨q x, by simp [sub_mulVec, hpow]⟩

end Coinvariants

open Coinvariants in
theorem nondegenerateOfCoinvariants_of (fillings : FillingsExist) (rigid : Rigidity)
    (kept : KeptOfDegenerate) : NondegenerateOfCoinvariants := by
  intro K _ _ X ℓ _ hX hW h0 Y₀ V₀
  obtain ⟨Y, X', hY, ⟨F⟩, hX'⟩ := fillings K X hX Y₀.R
  obtain ⟨N, hN, hW⟩ := eventually_iff_exists_nat.1 hW
  have hW' : ∀ᶠ w in cofinite, X'.WeightsAt w := eventually_iff_exists_nat.2 ⟨N, hN, fun w hw =>
    (fillingsInherit K X hX Y X' F).weights w ⟨w.under (𝓞 K), hW _ (by simpa using hw), ⟨rfl⟩⟩⟩
  have h : X'.Nondegenerate ℓ := by
    by_contra h
    obtain ⟨_, Γ, -, hΓ, -⟩ :=
      kept _ X' ℓ hX'.isHyperbolic (isHodgeTate_of_weights F.cuspGroups hW') hW' h
    obtain ⟨Z, V, hV⟩ := of_keeps hX' hΓ (rigid _ Γ) ℓ
    exact h0 _ (Filling.pullbackLayer F V) hV
  obtain ⟨V⟩ := hX.nonempty_layer Y ℓ
  obtain ⟨σ, hσ⟩ := h _ (Filling.topLayer F V)
  obtain ⟨r, rfl⟩ := Y.surjective σ
  obtain ⟨q, hq, -, -, hρ⟩ := V₀.exists_surjection V hY
  exact ⟨_, rootPart_eq_bot_of_surjective hq (hρ r) hσ⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
