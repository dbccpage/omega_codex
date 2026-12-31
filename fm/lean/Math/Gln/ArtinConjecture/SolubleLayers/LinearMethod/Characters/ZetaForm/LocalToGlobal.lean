import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalGenerator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.DeterminantMap
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.DeterminantForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.GroupDeterminant
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterZetaForm
open ArtinSoluble.C ArtinSoluble.C.Mix ArtinSoluble.C.Zeta ArtinSoluble.C.Zeta.Flip Filter Topology Ultra Iwasawa
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
open Join (lam)

theorem mem_cocycleFam_ofChar_iff {G A : Type} [Group G] [TopologicalSpace G] [CommRing A] (χ : G →* Aˣ) (h : G → A) :
    (fun g _ => h g) ∈ (MatRep.ofChar χ).cocycleFam A ∅ A ↔ (∀ a b, h (a * b) = h a + χ a * h b) ∧ IsCont A h := by
  have k : ∀ g (x : A), (MatRep.ofChar χ).tensor A g (fun _ => x) = fun _ => χ g * x := fun g x => by rw [Gal.ArtinFormalism.tensor_one, MatRep.ofChar_apply]; rfl
  exact ⟨fun c => ⟨fun a b => congrFun ((c.mul a b).trans (congrArg _ (k a _))) (), c.cont.apply ()⟩,
    fun c => ⟨fun a b => by rw [k, c.1]; rfl, .pi fun _ => c.2, fun _ h => h.elim⟩⟩

section
variable {F : PField p} [FiniteDimensional ℚ_[p] F] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {A : Rec.Ab F 𝒢}
  (inc : 𝒢 →ₜ* Cl K.toSubgroup T) {χ : Z.Twist K} {φ : Rec.Char p (Cl K.toSubgroup T)}

theorem ev_lam (hT : IsLevel K T) (hχ : IsPt T χ) (e : ∀ x, φ (toCl _ T x) = χ x) (x) :
    Mix.ev T W χ (lam p W inc x) = algebraMap ℂ_[p] _ (at₀ (φ.comp inc) x : ℂ_[p]) := by
  have k : ∀ x, ‖(φ x).1 - 1‖ < 1 ∧ Mix.ev T W χ (of W x) = Mix.emb (φ x).1 := (toCl_surjective _ _).forall.2 fun x => e x ▸ ⟨hχ.pro x, hχ.ev_of hT x⟩
  generalize Mix.ev T W χ = E at k
  let _ := (Z.ofZp p).toAlgebra
  have n : ∀ a : ℤ_[p], ‖Z.ofZp p a‖ = ‖a‖ := fun a => (norm_const _).trans (norm_algebraMap' ℂ_[p] (a : ℚ_[p]))
  have : FaithfulSMul ℤ_[p] (𝕌 p) := (faithfulSMul_iff_algebraMap_injective _ _).2 (AddMonoidHomClass.isometry_of_norm _ n).injective
  have : Mix.Coef p ℤ_[p] := ⟨inferInstance, fun a => (n a).trans_le a.2, fun a h => (n a).trans_lt (PadicInt.mem_nonunits.1 h), fun _ => rfl⟩
  have : CA.IsCNL ℤ_[p] := {}
  obtain ⟨F, -, -, h⟩ := PointsOnArcs.exists_pt ℤ_[p] (φ.comp inc) fun _ => (k _).1
  exact DFunLike.congr_fun ((h ⟨E.toRingHom.comp (lam p W inc), fun a => show E (lam p W inc _) = Z.ofZp p a by rw [← Mix.Coef.zp (W := W)]; simp [lam]⟩
    fun g => (congrArg E (Join.lam_of inc g)).trans (k _).2).trans (h (.comp ⟨Mix.emb, fun _ => rfl⟩ (at₀ (φ.comp inc))) fun g => congrArg Mix.emb (at₀_of _ g)).symm) x

variable [IsFiniteZpModule p (Cl K.toSubgroup T)]

variable (W) in
include W in
theorem exists_cocycle (hT : IsLevel K T) (hχ : IsPt T χ) (e : ∀ x, φ (toCl _ T x) = χ x) {h} (c : IsUniversalCharCocycle A h) :
    ∃ H, Rec.IsCocycle F (A.toGal (φ.comp inc)) H ∧ ∀ g : F.fixingSubgroup, H g = at₀ (φ.comp inc) (h g) := by
  obtain ⟨H, k⟩ : ∃ H : PadicAbsoluteGaloisGroup₂ p → ℂ_[p], ∀ g : F.fixingSubgroup, H g = at₀ (φ.comp inc) (h g) := ⟨_, Subtype.val_injective.extend_apply (fun g => (at₀ (φ.comp inc) (h g) : ℂ_[p])) 0⟩
  obtain ⟨c1, c2⟩ := (mem_cocycleFam_ofChar_iff _ _).1 c
  refine ⟨H, ⟨fun a ha b hb => (k (⟨a, ha⟩ * ⟨b, hb⟩)).trans ?_, continuousOn_iff_continuous_restrict.2 ((algebraMap_isometry ℂ_[p] (𝕌 p)).comp_continuous_iff.1 ?_)⟩, k⟩
  · rw [c1, k ⟨a, ha⟩, k ⟨b, hb⟩, Rec.Ab.toGal, dif_pos ha, ← at₀_of]
    simp only [PadicComplex.coe_eq, map_add, map_mul]; rfl
  · exact (Join.continuous_pt (Mix.ev T W χ).toRingHom (hχ.norm_le hT) (fun _ => hχ.norm_lt hT) (c2.localHom (lam p W inc))).congr
      fun g => (ev_lam inc hT hχ e _).trans (congrArg _ (k g).symm)

theorem exists_factor (hT : IsLevel K T) {v} {A : Rec.Ab (P.F v) 𝒢} (hi : ∀ s, inc (A.gal s) = toCl _ T (P.loc v s)) {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} (hd : P.IsDets d)
    {d₀} (h₀ : IsDet₀ A d₀) : ∃ c, IsUnit c ∧ ∀ g, d v g = c * lam p W inc (d₀ g) := by
  obtain ⟨c, e⟩ := DetMap.dets_eq hT hd A hi h₀
  exact ⟨c, c.isUnit, congrFun e⟩
end

section
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] {a : V → ℕ}

theorem exists_multi (a : V → ℕ) (R : Type) [CommRing R] : ∃ M : MultilinearMap R (fun i : Σ v, Fin (a v) => Fin (a i.1) → R) R,
    ∀ y : ∀ i : Σ v, Fin (a v), Fin (a i.1) → R, ∏ v, (Matrix.of fun i j : Fin (a v) => y ⟨v, i⟩ j).det = M y :=
  ⟨(MultilinearMap.mkPiAlgebra R V R).compMultilinearMap fun v => (Matrix.detRowAlternating (n := Fin (a v))).toMultilinearMap, fun _ => rfl⟩

theorem app_prod {G : Type} (y : ∀ v, Fin (a v) → G → R) (c : (Σ v, Fin (a v)) → G →₀ R) :
    Gal.app (fun x => ∏ v, (Matrix.of fun i j => y v j (x ⟨v, i⟩)).det) c = ∏ v, (Matrix.of fun i j => Gal.val (c ⟨v, i⟩) (y v j)).det := by
  obtain ⟨M, e⟩ := exists_multi a R
  have := M.map_sum_finset (fun i g => c i g • fun j => y i.1 j g) fun i => (c i).support
  simp only [MultilinearMap.map_smul_univ] at this
  simp only [← e, Finset.sum_apply] at this
  exact this.symm

theorem swap_prod {G : Type} (y : ∀ v, Fin (a v) → G → R) (x : (Σ v, Fin (a v)) → G) {k l : Σ v, Fin (a v)} (n : k ≠ l) (e : k.1 = l.1) :
    ∏ v, (Matrix.of fun i j => y v j (x (Equiv.swap k l ⟨v, i⟩))).det = -∏ v, (Matrix.of fun i j => y v j (x ⟨v, i⟩)).det := by
  obtain ⟨⟨v, k⟩, w, l⟩ := k, l
  obtain rfl : v = w := e
  rw [Fintype.prod_eq_mul_prod_compl v, Fintype.prod_eq_mul_prod_compl v, ← neg_mul]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun w h => congrArg Matrix.det (funext₂ fun i j => congrArg (y w j ∘ x) (Equiv.swap_apply_of_ne_of_ne ?_ ?_)))
  · simp only [sigma_mk_injective.swap_apply]
    exact Matrix.detRowAlternating.map_swap (fun i j => y v j (x ⟨v, i⟩)) (mt (congrArg _) n)
  all_goals simp_all
end

theorem exists_form {σ : Type} [Fintype σ] (θ : σ → Iwasawa W (Cl K.toSubgroup T)) (h : σ → ∀ v, Fin (P.a v) → P.G v → Iwasawa W (Cl K.toSubgroup T))
    (mul : ∀ l v j a b, h l v j (a * b) = h l v j a + of W (toCl _ T (P.loc v a)) * h l v j b) (cont : ∀ l v j, IsCont (Iwasawa W (Cl K.toSubgroup T)) (h l v j)) :
    ∃ F, P.IsForm F ∧ ∀ (f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] 𝕌 p) c,
      Gal.app (f ∘ F) (P.glue c) = ∑ l, f (θ l) * ∏ v, (Matrix.of fun i j => Gal.val (c v i) fun g => f (h l v j g)).det := by
  have : ∀ v, ∃ r : 𝔾 p → P.G v, ∀ s : P.G v, r (B.dec (P.g v) s) = s := fun v =>
    Function.Injective.hasLeftInverse (f := fun s : P.G v => B.dec (P.g v) s) fun a b e => Subtype.ext (B.toZ.dec_injective 1 (by simpa [B.dec_apply, B.dec₀_eq] using e))
  choose r hr using this
  refine ⟨fun x => ∑ l, θ l * ∏ v, (Matrix.of fun i j => h l v j (r v (x ⟨v, i⟩))).det, ⟨fun x i => (mem_cocycleFam_ofChar_iff _ _).2 ?_, fun x i j n e => ?_⟩, fun f c => ?_⟩
  · obtain ⟨M, e⟩ := exists_multi P.a (Iwasawa W (Cl K.toSubgroup T))
    have : ∀ l, ∃ m : (Fin (P.a i.1) → Iwasawa W (Cl K.toSubgroup T)) →ₗ[Iwasawa W (Cl K.toSubgroup T)] Iwasawa W (Cl K.toSubgroup T), ∀ g,
        ∏ v, (Matrix.of fun k j => h l v j (Function.update x i g ⟨v, k⟩)).det = m fun j => h l i.1 j g := fun l =>
      ⟨M.toLinearMap (fun k j => h l k.1 j (x k)) i, fun g => (e fun k j => h l k.1 j (Function.update x i g k)).trans
        (congrArg M (funext (Function.apply_update (fun (k : P.EmbeddingIndex) (g : P.G k.1) j => h l k.1 j g) x i g)))⟩
    choose m hm using this
    simp only [Places.tup, hr, hm]
    refine ⟨fun a b => ?_, .sum _ fun l _ => (IsCont.const _).mul (.map (.pi (cont l _)) (m l))⟩
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, ← mul_add, ← smul_eq_mul (Units.val _), ← (m l).map_smul, ← (m l).map_add]
    exact congrArg (θ l * m l ·) (funext fun j => mul l _ j a b)
  · simp only [Function.comp, fun l => swap_prod (fun v j g => h l v j (r v g)) (P.tup x) n e, mul_neg, Finset.sum_neg_distrib]
  · have k := fun l => app_prod (fun v j g => f (h l v j (r v g))) (P.glue c)
    simp only [Places.glue, Gal.val, Finsupp.linearCombination_mapDomain, Function.comp_def, hr] at k
    simp only [Gal.val, ← k]
    simp only [Gal.app, Function.comp, map_sum, map_mul, Finset.mul_sum, map_prod, f.map_det]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ => mul_left_comm ..

end ArtinSoluble.L.CharacterCase.CharacterZetaForm
