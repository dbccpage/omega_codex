import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.FiniteSubalgebras
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble ArtinSoluble.CA IsLocalRing RankInduction₂ Gal Sh.SolutionCorrespondence
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W Λ Λ' : Type} [CommRing W] [IsScal p W] [CommRing Λ] [IsCNL Λ] {S : F.Lev}
  (𝔣 : RankInduction₂.Frame W n S) (𝔫 : Sh.Num F)

namespace FiniteHeckeLoci
inductive IsWt : TCo F n → Prop
  | w : IsWt (.par .w)
  | δ (v : WildPrime F) (g : Dec v.1) (i) : g.1.1 ∈ v.1.place.I → IsWt (.par (.δ v g i))
  | η (v i) : IsWt (.η v i)

variable [Algebra (OO W) Λ] (g : 𝕋 (OO W) F n →ₐ[OO W] Λ) [lo : IsLocalHom g] (rel : rel₀ (OO W) n S ≤ RingHom.ker g)
include 𝔣 rel

theorem eig_δ (v : WildPrime F) (a : Dec v.1) (i) : ((MC.eig 𝔣 g.toRingHom).δ i (S.loc v.1.place a.1) : Λ) - 1 = g (Ser.X _ (.par (.δ v a i))) := by
  rw [eig_datum]
  exact sub_eq_of_eq_add' (((RingHom.sub_mem_ker_iff g).1 (rel (𝔣.δ v a i))).trans ((map_add g _ _).trans (by rw [map_one])))

theorem exists_vars : ∃ (σ : Type) (_ : Finite σ) (j : Ser (OO W) σ →ₐ[OO W] 𝕋 (OO W) F n), (∀ k, ∃ a, j (Ser.X _ k) = Ser.X _ a ∧ IsWt a) ∧
    ∀ a, IsWt a → ∃ r, g (j r) = g (Ser.X _ a) := by
  have : IsLocalHom g.toRingHom := ⟨lo.1⟩
  obtain ⟨t, ht⟩ := exists_gens (fun a : Σ v : WildPrime F, {a : Dec v.1 // a.1.1 ∈ v.1.place.I} => S.loc a.1.1.place a.2.1.1) (Sh.SolutionCorrespondence.p_mem g.toRingHom)
  let var : Option ((t ⊕ Sh.Tame S) × Fin (n + 1)) → TCo F n
    | none => .par .w | some (.inl a, i) => .par (.δ a.1.1 a.1.2.1 i) | some (.inr v, i) => .η ⟨v.1.1, v.2⟩ i
  obtain ⟨j, hj⟩ := AnalyticLocalRing.ex (O := OO W) (fun k => Ser.X (OO W) (var k)) fun _ => Ser.X_mem _
  refine ⟨_, inferInstance, j, fun k => ⟨_, hj k, ?_⟩, ?_⟩
  · obtain _ | ⟨a | v, i⟩ := k
    exacts [.w, .δ _ _ _ a.1.2.2, .η ..]
  rintro _ (_ | ⟨v, a, i, m⟩ | ⟨v, i⟩)
  · exact ⟨_, congrArg g (hj none)⟩
  · have := RankInduction₂.Rep.isCompleteNoetherianLocal_series_of_finite (O := OO W) (σ := Option ((t ⊕ Sh.Tame S) × Fin (n + 1)))
    have : IsLocalHom (g.comp j).toRingHom := ⟨(RankInduction₂.Rep.local_comp g j).1⟩
    obtain ⟨r, e⟩ := ht (g.comp j).toRingHom ((Units.coeHom _).comp ((MC.eig 𝔣 g.toRingHom).δ i)) ((eig_small 𝔣 _).δ i)
      (fun a m => ⟨Ser.X _ (some (.inl ⟨a, m⟩, i)) + 1, by
        rw [map_add, map_one]; exact add_eq_of_eq_sub ((congrArg g (hj _)).trans (eig_δ 𝔣 g rel _ _ i).symm)⟩) ⟨v, a, m⟩
    exact ⟨r - 1, by simp only [map_sub, map_one]; exact (congrArg (· - 1) e).trans (eig_δ 𝔣 g rel v a i)⟩
  · by_cases m : v.1 ∈ S.primes
    · exact ⟨_, congrArg g (hj (some (.inr ⟨⟨v, m⟩, v.2⟩, i)))⟩
    · exact ⟨0, (map_zero (g.comp j)).trans (((rel₀_le_ker g).1 rel).2 v m i).symm⟩

theorem weights_subset {X : Set Λ} (h : ∀ a, IsWt a → g (Ser.X _ a) ∈ X) : (MC.eig 𝔣 g.toRingHom).weights ⊆ X := by
  rintro _ (⟨v, i, rfl⟩ | ⟨w, hw, a, m, i, rfl⟩)
  · rw [eig_datum]; exact Set.mem_of_eq_of_mem (congrArg g (𝔣.η v i)) (h _ (.η ..))
  have k := F.mover_mem w
  have wi : Wild (F.prime w) := by rwa [Wild, ← F.mover_smul, Place.smul_mem_pPlaces]
  have mI : F.mover w * a * (F.mover w)⁻¹ ∈ (F.prime w).place.I := by
    rw [← F.mover_smul, Place.Aux.mem_I_smul]; simpa [mul_assoc] using m.1
  rw [← S.loc_smul k, F.mover_smul]
  exact Set.mem_of_eq_of_mem (eig_δ 𝔣 g rel ⟨_, wi⟩ ⟨⟨_, mul_mem (mul_mem k m.2) (inv_mem k)⟩, Place.I_le_D _ mI⟩ i) (h _ (.δ _ _ _ mI))

theorem X_mem (B : Subring Λ) (h : ∀ a, IsWt a → g (Ser.X _ a) ∈ B) (val : (MC.eig 𝔣 g.toRingHom).values ⊆ B) : ∀ a, g (Ser.X _ a) ∈ B
  | .par .w => h _ .w
  | .η .. => h _ (.η ..)
  | .par (.δ v a i) => by
    rw [← eig_δ 𝔣 g rel]
    have : S.part {v | Wild v.1} (S.loc v.1.place a.1) = S.loc v.1.place a.1 := S.ext_proj fun u => by
      rw [S.proj_part]; split_ifs with w; rfl
      rw [S.loc_place, S.proj_incl_of_ne fun e => w (show Wild u.1 from e ▸ v.2)]
    exact sub_mem (val (.inl (.inr ⟨i, S.loc v.1.place a.1, by rw [this]⟩))) (one_mem _)
  | .a v i => by
    refine a_mem ((uT (OO W) F n).map g) (v := v) B (fun i => ?_) i
    rw [← RankInduction₂.Fr.map_rev g.toRingHom (P := uT _ F n) fun _ => rfl]
    by_cases m : v.1 ∈ S.primes
    · have := val (.inl (.inl ⟨⟨⟨v, m⟩, v.2⟩, i, rfl⟩))
      rw [eig_datum] at this
      have := B.mul_mem (pow_mem (neg_mem B.one_mem) (i.1 + 1)) (Set.mem_of_eq_of_mem (congrArg g (𝔣.s ⟨⟨v, m⟩, v.2⟩ i)).symm this)
      rwa [map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at this
    · exact val (.inr ⟨v, m, _, eig_coeff 𝔣 _ v _⟩)

omit 𝔣 rel in
theorem finite_quot {A T : Type} [CommRing A] [IsNoetherianRing A] [CommRing T] [Algebra A Λ] (j : A →+* T) (g : T →+* Λ) (e : ∀ a, g (j a) = algebraMap A Λ a)
    (B : Subalgebra A Λ) [Module.Finite A B] (h : ∀ r, g r ∈ B) :
    IsNoetherianRing (T ⧸ RingHom.ker g) ∧ ∀ 𝔮 ≥ RingHom.ker g, 𝔮.IsPrime → (𝔮.comap j).IsMaximal → 𝔮.IsMaximal := by
  let _ := j.toAlgebra
  let G : T →ₐ[A] Λ := ⟨g, e⟩
  have : Module.Finite A (T ⧸ RingHom.ker g) := .of_injective (M := T ⧸ RingHom.ker G)
    ((Ideal.kerLiftAlg G).codRestrict B (Ideal.Quotient.mk_surjective.forall.2 h)).toLinearMap fun _ _ e => Ideal.kerLiftAlg_injective G (congrArg Subtype.val e)
  refine ⟨.of_finite A _, fun 𝔮 l _ m => ?_⟩
  have : Module.Finite A (T ⧸ 𝔮) := .of_surjective (Ideal.Quotient.factorₐ A l).toLinearMap (Ideal.Quotient.factor_surjective l)
  refine (Ideal.bot_quotient_isMaximal_iff _).1 (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) _ ?_)
  rw [← 𝔮.mk_ker] at m; exact m

theorem finite [IsDomain Λ] [Algebra ℤ_[p] Λ] (dp : S.IsDeep) (r : 𝔫.MultiplicityLowerBound (MC.eig 𝔣 g.toRingHom) ⊥) : IsNoetherianRing (𝕋 (OO W) F n ⧸ RingHom.ker g.toRingHom) ∧
    ∀ 𝔮 ≥ RingHom.ker g.toRingHom, 𝔮.IsPrime → ↑p ∈ 𝔮 → (∀ a, IsWt a → Ser.X _ a ∈ 𝔮) → 𝔮.IsMaximal := by
  obtain ⟨σ, _, j, hj, rg⟩ := exists_vars 𝔣 g rel
  have := RankInduction₂.Rep.isCompleteNoetherianLocal_series_of_finite (O := OO W) (σ := σ)
  have : IsLocalHom g.toRingHom := ⟨lo.1⟩
  let _ := (g.comp j).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (g.comp j)
  have : IsLocalHom (algebraMap (Ser (OO W) σ) Λ) := ⟨(RankInduction₂.Rep.local_comp g j).1⟩
  have fin := 𝔫.finite_values (A := Ser (OO W) σ) dp (Sh.SolutionCorrespondence.p_mem g.toRingHom) (eig_small 𝔣 _) (.inl rfl)
    ((Nat.choose_pos (Nat.zero_le _)).trans_le (r ⊥ (.inl rfl) 0)).ne' (weights_subset 𝔣 g rel rg)
  set B := Algebra.adjoin (Ser (OO W) σ) (MC.eig 𝔣 g.toRingHom).values
  refine (finite_quot j.toRingHom g.toRingHom (fun _ => rfl) B (ser_mem g B (X_mem 𝔣 g rel B.toSubring
    (fun a w => B.range_subset (rg a w)) Algebra.subset_adjoin))).imp_right fun h 𝔮 l q hp x => h 𝔮 l q (ser_max (p := p) ?_ fun k => ?_)
  · rwa [Ideal.mem_comap, map_natCast]
  · obtain ⟨a, e, w⟩ := hj k
    exact Set.mem_of_eq_of_mem (s := 𝔮) e (x a w)
end FiniteHeckeLoci

variable [IsDomain Λ] [Algebra ℤ_[p] Λ] (g : 𝕋 (OO W) F n →+* Λ) [lo : IsLocalHom g] (dp : S.IsDeep)
include dp

theorem isNoetherianRing_quotient_ker_of_rich (rel : rel₀ (OO W) n S ≤ RingHom.ker g) (r : 𝔫.MultiplicityLowerBound (MC.eig 𝔣 g) ⊥) : IsNoetherianRing (𝕋 (OO W) F n ⧸ RingHom.ker g) :=
  letI := (g.comp (algebraMap (OO W) _)).toAlgebra
  (FiniteHeckeLoci.finite 𝔣 𝔫 ⟨g, fun _ => rfl⟩ (lo := ⟨lo.1⟩) rel dp r).1

theorem mult_le [IsNoetherianRing (𝕋 (OO W) F n ⧸ RingHom.ker g)] [CommRing Λ'] [IsCNL Λ'] [IsDomain Λ'] [Algebra ℤ_[p] Λ'] (g' : 𝕋 (OO W) F n →+* Λ') [IsLocalHom g']
    (le : RingHom.ker g ≤ RingHom.ker g') {𝒜} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (V k) : 𝔫.mult 𝒜 V (MC.eig 𝔣 g) ⊥ k ≤ 𝔫.mult 𝒜 V (MC.eig 𝔣 g') ⊥ k := by
  obtain ⟨A, _, _, q, _, su, e⟩ := FiniteHeckeLoci.exists_quot (RingHom.ker_ne_top g)
  let _ := ((q.comp (algebraMap (OO W) _)).comp (padicIntHom p _)).toAlgebra
  have key {B : Type} [CommRing B] [IsCNL B] [IsDomain B] [Algebra ℤ_[p] B] (f : A →+* B) [IsLocalHom f] :
      𝔫.mult 𝒜 V (MC.eig 𝔣 (f.comp q)) ⊥ k = 𝔫.mult 𝒜 V (MC.eig 𝔣 q) (.comap f ⊥) k :=
    𝔫.mult_map dp (Sh.SolutionCorrespondence.p_mem q) (eig_small 𝔣 q) h𝒜 f (by rw [eig_map]; exact ⟨fun _ _ => rfl, rfl, rfl⟩)
      (fun v _ _ => by rw [← eig_map]; rfl) ⊥ (eig_small 𝔣 _)
  obtain ⟨f, _, rfl⟩ := FiniteHeckeLoci.exists_factor su g e.le
  obtain ⟨f', _, rfl⟩ := FiniteHeckeLoci.exists_factor su g' (e.le.trans le)
  rw [key, key]
  exact 𝔫.mult_mono dp (Sh.SolutionCorrespondence.p_mem q) (eig_small 𝔣 q) h𝒜 (su.forall.2 le) le_rfl

end ArtinAllFields.EF.ParallelLoci
