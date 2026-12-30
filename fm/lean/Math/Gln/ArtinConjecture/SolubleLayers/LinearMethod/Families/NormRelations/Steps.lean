import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Levels
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TowerIdentities

noncomputable section
namespace ArtinSoluble.L.Fam.LevelDescent₂
open IsLocalRing Filter
open Z (Form IsFieldSeq)

variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {V : Values B W} {K L L₁ : LimitField p} {S T : Set (Place p)}

theorem descend {P : ∀ S [Fact (IsLevel L.toSubgroup S)], Prop} [hS : Fact (IsLevel L.toSubgroup S)] [hT : Fact (IsLevel L.toSubgroup T)] (le : S ⊆ T) (top : P T)
    (step : ∀ U U' [Fact (IsLevel L.toSubgroup U)] [Fact (IsLevel L.toSubgroup U')], S ⊆ U → ∀ w ∈ T, w ∉ U → U' = U ∪ w.prime L → P U' → P U) : P S := by
  obtain ⟨n, v, r⟩ := hT.1.1.exists_reps
  suffices ∀ (s : Finset (Fin n)) U [Fact (IsLevel L.toSubgroup U)], S ⊆ U → U ⊆ T → (∀ i ∉ s, v i ∈ U) → P U from this .univ S subset_rfl le (by simp)
  intro s
  induction s using Finset.induction with intro U hU a b c
  | empty =>
    obtain rfl := b.antisymm fun w m => let ⟨i, g, hg, e⟩ := r.surj w m; e ▸ hU.1.stable g hg _ (c i (by simp))
    exact top
  | insert i s _ ih =>
    by_cases m : v i ∈ U
    · exact ih U a b fun j h => (em (j = i)).elim (· ▸ m) fun e => c j (by simp [h, e])
    have := Fact.mk (hU.1.union (Place.isPrimeSet_prime _ (v i)))
    exact step U _ a _ (r.mem i) m rfl (ih _ (a.trans Set.subset_union_left) (Set.union_subset b fun _ ⟨g, hg, e⟩ => e ▸ hT.1.stable g hg _ (r.mem i))
      fun j h => (em (j = i)).elim (fun e => .inr (e ▸ Place.mem_prime_self _ _)) fun e => .inl (c j (by simp [h, e])))

theorem isConj {π π₁ π₂ : ℕ → Form} (f : IsFieldSeq K.toSubgroup fun m => (π m).G) (f₁ : IsFieldSeq L₁.toSubgroup fun m => (π₁ m).G)
    (f₂ : IsFieldSeq L.toSubgroup fun m => (π₂ m).G) {s} (hs : ofSeq p s ∈ K) (k : ∀ g, ofSeq p s * g * (ofSeq p s)⁻¹ ∈ L.toSubgroup ↔ g ∈ L₁.toSubgroup) :
    ∀ᶠ m in NatHyperfilter, (π m).IsBC (π₂ m) → (π m).IsBC (π₁ m) → (π₁ m).IsConj (s m) (π₂ m) := by
  have : ∀ᶠ m in NatHyperfilter, ∀ g, s m * g * (s m)⁻¹ ∈ (π₂ m).G ↔ g ∈ (π₁ m).G := Z.los fun t => by
    have e := (f₂ (s * t * s⁻¹)).symm.trans (.trans (by simpa using k (ofSeq p t)) (f₁ t))
    exact ((Z.los_eventually_imp e.1).and (Z.los_eventually_imp e.2)).mono fun _ h => ⟨h.1, h.2⟩
  filter_upwards [(f s).1 hs, this] with m ha hn h₂ h₁
  refine ⟨hn, ?_⟩
  filter_upwards [h₁.frob, Z.PartialLFunctionIdentity.ae_smul h₂.frob] with v ⟨b, hb, eb⟩ h
  obtain ⟨c, hc, ec⟩ := h (s m)
  rw [eb, ec, Z.PartialLFunctionIdentity.resDeg_smul hn, Z.resDeg_conj fun g => (mul_mem_cancel_right (inv_mem ha)).trans (mul_mem_cancel_left ha)]
  exact Z.ofRoots_pow_congr (by rw [← hb, ← hc, Form.place_smul₄ ha]) (h₁.deg_ne_zero v)

variable {A : Type} [CommRing A] [IsLocalRing A] [IsDomain A] [PComplete p A]

theorem exists_char (mu : ∃ ζ : A, IsPrimitiveRoot ζ p) (g : IsGaloisExt L.toSubgroup L₁) (deg : L₁.toSubgroup.relIndex L = p) (u : UnramOutside L L₁ S) :
    ∃ η : Cl L.toSubgroup S →* Aˣ, (∀ (i : ℕ) g, ((η ^ i) g : A) - 1 ∈ maximalIdeal A) ∧ ∀ g, η (toCl _ S g) = 1 ↔ g.1 ∈ L₁ := by
  obtain ⟨ζ, hζ⟩ := mu
  have c := Z.comap_clSub g deg u
  have e : Cl L.toSubgroup S ⧸ (Z.clSub L L₁ S).toSubgroup ≃* rootsOfUnity p A := mulEquivOfPrimeCardEq (p := p)
    ((Subgroup.index_comap_of_surjective (f := (toCl _ S).toMonoidHom) _ (toCl_surjective _ _)).symm.trans (c ▸ deg)) hζ.card_rootsOfUnity
  have := Iwasawa.charP_residueField A (Fact.out : p.Prime)
  have m (z : rootsOfUnity p A) : z.1.1 - 1 ∈ maximalIdeal A := (residue_eq_zero_iff _).1 (eq_zero_of_pow_eq_zero (n := p) (by
    rw [map_sub, sub_pow_char, ← map_pow, (mem_rootsOfUnity' _ _).1 z.2]; simp))
  exact ⟨(Subgroup.subtype _).comp (e.toMonoidHom.comp (QuotientGroup.mk' _)), fun i g => m (e g ^ i), fun g => .trans (by simp) (SetLike.ext_iff.1 c g)⟩

end ArtinSoluble.L.Fam.LevelDescent₂
