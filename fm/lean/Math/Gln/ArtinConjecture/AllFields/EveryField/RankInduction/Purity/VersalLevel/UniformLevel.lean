import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalPoints
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
open ArtinSoluble ArtinSoluble.CA Gal Filter Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {B k ι : Type} [CommRing B] [IsCNL B] [Field k] [Fintype ι] [DecidableEq ι] {S : D.K.Lev}

variable (A) in
structure Fit (ρ : MatRep D.K.G ι k) : Prop where
  plain : Plain ρ
  wild : ∀ v, Wild v → ∃ g ∈ Dec v, (ρ g - 1).det ≠ 0
  reg : ∀ v : D.K.Prime, v.place ∈ A.set → (ρ (frob v) - 1).det ≠ 0

theorem Fit.dual {ρ : MatRep D.K.G ι k} (h : Fit A ρ) : Fit A ρ.dual := by
  have d {g} (n : (ρ g - 1).det ≠ 0) : (ρ.dual g - 1).det ≠ 0 := by
    rw [show ρ g - 1 = (ρ.dual g - 1)ᵀ * -ρ g by simp [sub_mul, ← map_mul], det_mul, det_transpose] at n
    exact left_ne_zero_of_mul n
  obtain ⟨g, a, e, c, fr⟩ := h.plain.free
  refine ⟨⟨Submodule.eq_top_iff'.2 fun m => ?_, g⁻¹, a, by simp [e], by simpa using c, fr⟩, fun v w => (h.wild v w).imp fun _ => .imp_right d, fun v a => d (h.reg v a)⟩
  refine (Submodule.span_le (p := .comap (transposeLinearEquiv ι ι k k).toLinearMap (.span k (ρ.dual '' {g | D.K.ε g = 1})))).2 ?_ (h.plain.spans.ge (Submodule.mem_top (x := mᵀ)))
  rintro _ ⟨g, e, rfl⟩
  exact Submodule.subset_span ⟨g⁻¹, by simpa using e, by simp⟩

theorem Fit.inv {ρ : MatRep D.K.G ι k} (h : Fit A ρ) {v : D.K.Prime} (w : Wild v) : localInv ρ.lin v.place = ⊥ :=
  let ⟨g, m, n⟩ := h.wild v w
  (Submodule.eq_bot_iff _).2 fun x e => eq_zero_of_mulVec_eq_zero n (by rw [sub_mulVec, one_mulVec, sub_eq_zero]; exact e g m)

theorem uniform {ρ : MatRep D.K.G ι B} (hρ : ρ.IsRep B S.set) (pro : ∀ g : D.K.G, ↑g ∈ EisensteinLadder.pKer S → ρ g = 1) (lv : D.IsLevel A.set S) (hS : S.L1)
    (p0 : (p : B) = 0) {Φ : Ideal B → Prop} (anti : Antitone Φ)
    (H : ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k] [Algebra B k], Φ (RingHom.ker (algebraMap B k)) → Fit A (ρ.base k)) :
    ∀ᶠ T in far A, ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k] [Algebra B k], Φ (RingHom.ker (algebraMap B k)) →
      IsVersal B T (ρ.base k) {g | ∃ v ∈ S.primes, g ∈ Dec v} := by
  suffices ∀ I : Ideal B, ∀ᶠ T in far A, ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k] [Algebra B k], Φ (RingHom.ker (algebraMap B k)) →
    I ≤ RingHom.ker (algebraMap B k) → IsVersal B T (ρ.base k) {g | ∃ v ∈ S.primes, g ∈ Dec v} from (this ⊥).mono fun T h k _ _ _ _ a => h k a bot_le
  refine IsNoetherian.induction fun (I : Ideal B) ih => ?_
  replace ih (a) (n : a ∉ I) := ih (I ⊔ Ideal.span {a}) (left_lt_sup.2 (by rwa [Ideal.span_singleton_le_iff_mem]))
  simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem] at ih
  by_cases g : Φ I
  swap; exact .of_forall fun T k _ _ _ _ a l => (g (anti l a)).elim
  by_cases q : I.IsPrime
  swap
  · obtain rfl | ⟨a, na, b, nb, m⟩ := Ideal.not_isPrime_iff.1 q
    · exact .of_forall fun T k _ _ _ _ _ l => (RingHom.ker_ne_top _ (top_unique l)).elim
    filter_upwards [ih a na, ih b nb] with T ha hb k _ _ _ _ g l
    exact ((RingHom.ker_isPrime (algebraMap B k)).mem_or_mem (l m)).elim (ha k g ⟨l, ·⟩) (hb k g ⟨l, ·⟩)
  have : IsCNL (B ⧸ I) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap B (B ⧸ I)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have : CharP (B ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using congrArg (Ideal.Quotient.mk I) p0)
  obtain ⟨K, _, _, _, _, _, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra B K) (_ : Algebra (B ⧸ I) K) (_ : IsScalarTower B (B ⧸ I) K),
      Function.Injective (algebraMap (B ⧸ I) K) := ⟨AlgebraicClosure (FractionRing (B ⧸ I)), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (algebraMap (FractionRing (B ⧸ I)) _).injective.comp (IsFractionRing.injective (B ⧸ I) _)⟩
  have := charP_of_injective_algebraMap inj p
  have f := H K (by rwa [IsScalarTower.algebraMap_eq B (B ⧸ I), RingHom.ker_comp_of_injective _ inj, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])
  obtain ⟨S', v, le, lv', -⟩ := ((far_versal (hρ.base K) (fun g m => by simp [pro g m]) f.plain lv hS (fun v w => ⟨f.inv w, f.dual.inv w⟩) f.reg).and
    ((far_ge lv).and far_isLevel)).exists
  replace hρ : ρ.IsRep B S'.set := hρ.mono le
  have ext (k : Type) [Field k] [CharP k p] [Algebra B k] [Algebra (B ⧸ I) k] [IsScalarTower B (B ⧸ I) k] {Z} :
      IsVersal (B ⧸ I) S' ((ρ.base (B ⧸ I)).base k) Z ↔ IsVersal B S' (ρ.base k) Z := by
    rw [show (ρ.base (B ⧸ I)).base k = ρ.base k by ext g i j; exact (IsScalarTower.algebraMap_apply B (B ⧸ I) k (ρ g i j)).symm]
    exact isVersal_extend (hρ.base k) _
  obtain ⟨s, n, sp⟩ := versal_generic (hρ.localHom (algebraMap B (B ⧸ I))) inj ((ext K).2 v)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  filter_upwards [ih s (Ideal.Quotient.eq_zero_iff_mem.not.1 n), far_ge lv', far_isLevel] with T h le' lv k _ _ _ _ g l
  by_cases z : algebraMap B k s = 0
  · exact h k g ⟨l, z⟩
  let := (Ideal.Quotient.lift I (algebraMap B k) l).toAlgebra
  have : IsScalarTower B (B ⧸ I) k := .of_algebraMap_eq fun _ => rfl
  have new (w) (a : w ∈ T) (b : w ∉ S') : w ∈ A.set := (lv.1.mem w a).resolve_left fun m => b (S'.isLevel.pPlaces_subset m)
  exact versal_level (hρ.base k) ⟨le', fun w a b => A.isDeep (new w a b) _⟩
    (fun v a b => (H k g).reg v (new _ (T.mem_primes.1 a) (S'.mem_primes.not.1 b))) ((ext k).1 (sp k z))

end ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
