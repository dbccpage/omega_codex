import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.FreeModels

namespace ArtinSoluble.R.ModelComparison₂
open Function ArtinSoluble.Cech Matrix

variable {S a b c a' b' c' d e k d' e' k' : Type} [CommRing S] [Fintype a] [Fintype b] [Fintype c] [Fintype a'] [Fintype b']
  [Fintype c'] [Fintype d] [Fintype e] [Fintype k] [Fintype d'] [Fintype e'] {v : S} {f : Fin 5 → S}

theorem lift_of_points {R M : Type} [CommRing R] [Algebra R S] [IsDomain S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] {Γ : Submonoid S} (hM : ∀ t ∈ Γ, Bijective fun x : M => t • x) (A : Matrix c b R) (φ : Matrix e b R)
    (N : Matrix e d R) (B : Matrix k e R) (h0 : ∀ x : d → R, mvec B (mvec N x) = 0)
    (h1 : ∀ (M : Type) [AddCommGroup M] [Module R M] (x : b → M), mvec A x = 0 → mvec B (mvec φ x) = 0)
    (h : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → Surjective (mvec (M := y.asIdeal.ResidueField) A) ∧
      ∀ z : e → y.asIdeal.ResidueField, mvec B z = 0 → ∃ x w, mvec φ x + mvec N w = z ∧ mvec A x = 0)
    (z : e → M) (hz : mvec B z = 0) : ∃ x w, mvec φ x + mvec N w = z ∧ mvec A x = 0 := by
  obtain ⟨U, hU⟩ := exists_eq_mul (B := A) (A := 0 - B * φ) fun M _ _ x hx => by
    rw [sub_mv, matVec_mul, h1 M x hx, zero_mv, sub_zero]
  have u : ∀ {M : Type} [AddCommGroup M] [Module R M] (x : b → M), mvec U (mvec A x) = -mvec B (mvec φ x) := fun x => by
    rw [← matVec_mul, ← hU, sub_mv, matVec_mul, zero_mv, zero_sub]
  have n : ∀ {M : Type} [AddCommGroup M] [Module R M] (x : b ⊕ d → M), mvec (fromRows (fromCols A 0) (fromCols φ N)) x =
      Sum.elim (mvec A (x ∘ .inl)) (mvec φ (x ∘ .inl) + mvec N (x ∘ .inr)) := fun x => by
    rw [mv_fromRows, mv_fromCols, mv_fromCols, zero_mv, add_zero]
  have := exact_of_points hM (N := fromRows (fromCols A 0) (fromCols φ N)) (D := fromCols U B)
    (fun x => by rw [n, mv_fromCols, Sum.elim_comp_inl, Sum.elim_comp_inr, u, mv_add, h0]; abel) (fun y hy z hz => ?_) (Sum.elim 0 z) (by simp [mv_fromCols, hz])
  · obtain ⟨x, hx⟩ := this
    rw [n, Sum.elim_eq_iff] at hx
    exact ⟨_, _, hx.symm⟩
  obtain ⟨x₀, h₀⟩ := (h y hy).1 (z ∘ .inl)
  rw [mv_fromCols, ← h₀, u, neg_add_eq_sub, ← mv_sub] at hz
  obtain ⟨x, w, e, hx⟩ := (h y hy).2 _ hz
  exact ⟨Sum.elim (x₀ + x) w, by rw [n]; simp [mv_add, add_assoc, e, hx, h₀]⟩

variable {P : ThreeTermMatrixComplex v a b c} {P' : ThreeTermMatrixComplex v a' b' c'} {T : ThreeTermMatrixComplex v d e k} {T' : ThreeTermMatrixComplex v d' e' k'} {Θ : Face → c → Prop}
  {Θ' : Face → c' → Prop} {X X' Y Y' : Cube S Face}

theorem mem_supp_false {M : Type} [AddCommGroup M] [Module S M] {x : k' → M} : x ∈ supp S (fun _ => False) M ↔ x = 0 :=
  ⟨fun h => funext fun i => h i id, fun h i _ => congrFun h i⟩

theorem mem_pre_false {M : Type} [AddCommGroup M] [Module S M] {x} : x ∈ T'.pre (fun _ => False) M ↔ mvec T'.D1 x = 0 :=
  mem_supp_false (S := S)

theorem Cmp.c1_eq {Θ} (C : Cmp f T' Θ X) {I x y} : C.c1 I x = C.c1 I y ↔ ∃ z, mvec T'.D0 z = x.1 - y.1 := by
  rw [← sub_eq_zero, ← LinearMap.map_sub]; exact C.ker I _

theorem exists_descend {A B E F : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] [AddCommGroup E]
    [Module S E] [AddCommGroup F] [Module S F] (φ : A →ₗ[S] E) (N : B →ₗ[S] E) (π : A →ₗ[S] F) (Z : Submodule S E)
    (hs : ∀ z : Z, ∃ x w, φ x + N w = z.1) (hk : ∀ x, (∃ w, N w = φ x) → π x = 0) :
    ∃ c : Z →ₗ[S] F, ∀ (z : Z) x w, φ x + N w = z.1 → c z = π x := by
  choose s t h using hs
  have key : ∀ (z : Z) x w, φ x + N w = z.1 → π (s z) = π x := fun z x w e => by
    rw [← sub_eq_zero, ← map_sub]
    exact hk _ ⟨w - t z, by rw [map_sub, map_sub]; linear_combination (norm := abel) e - h z⟩
  exact ⟨⟨⟨fun z => π (s z), fun x y => (key _ (s x + s y) (t x + t y) (by
    rw [map_add, map_add, add_add_add_comm, h, h]; rfl)).trans (map_add ..)⟩,
    fun r x => (key _ (r • s x) (r • t x) (by rw [map_smul, map_smul, ← smul_add, h]; rfl)).trans (map_smul ..)⟩, key⟩

theorem Cmp.exists_quot (C : Cmp f P Θ X) (φ : P.Hom T) (π : Map X Y) (hπ : ∀ I, Surjective ((π.app I).f 1))
    (triv : ∀ I n, n ≠ 1 → Subsingleton ((Y.obj I).X n)) (h2 : ∀ I, ∀ y ∈ supp S (Θ I) (OnFace v f I), mvec φ.φ2 y = 0)
    (inj : ∀ I (x : d → OnFace v f I), mvec T.D0 x = 0 → x = 0) (onto : ∀ I, Surjective (mvec (M := OnFace v f I) T.D1))
    (hs : ∀ I z, mvec T.D1 z = 0 → ∃ (x : P.pre (Θ I) (OnFace v f I)) (w : _), mvec φ.φ1 x.1 + mvec T.D0 w = z)
    (hk : ∀ I x, (π.app I).f 1 (C.c1 I x) = 0 ↔ ∃ w, mvec T.D0 w = mvec φ.φ1 x.1) :
    ∃ E : Cmp f T (fun _ _ => False) Y, C.Over E φ π := by
  have ex : ∀ I, ∃ c : T.pre (fun _ => False) (OnFace v f I) →ₗ[S] (Y.obj I).X 1,
      ∀ (z : T.pre (fun _ => False) (OnFace v f I)) (x : P.pre (Θ I) (OnFace v f I)) w,
        mvec φ.φ1 x.1 + mvec T.D0 w = z.1 → c z = (π.app I).f 1 (C.c1 I x) := fun I =>
    exists_descend (matVecLin _ φ.φ1 ∘ₗ (P.pre (Θ I) (OnFace v f I)).subtype) (matVecLin _ T.D0) ((π.app I).f 1 ∘ₗ C.c1 I) _
      (fun z => hs I z.1 (mem_pre_false.1 z.2)) fun x => (hk I x).2
  choose c1 hc using ex
  have t2 := fun I => triv I 2 (by decide)
  have e1 : ∀ I x, ∃ x', c1 I x' = (π.app I).f 1 (C.c1 I x) ∧ x'.1 = mvec φ.φ1 x.1 := fun I x =>
    ⟨⟨mvec φ.φ1 x.1, mem_pre_false.2 ((φ.comm1 (onFace_kill v f I) _).trans (h2 I _ x.2))⟩, hc I _ x 0 (by simp), rfl⟩
  refine ⟨⟨fun _ _ => id, c1, fun _ => 0, fun I n h _ => triv I n h, fun I _ => (t2 I).elim _ _, fun {I J} h z z' e => ?_,
    fun _ _ _ _ => (t2 _).elim _ _, inj, fun I z => ?_, fun I y => ?_, fun I => ⟨fun x y _ => Subtype.ext
      ((mem_supp_false.1 x.2).trans (mem_supp_false.1 y.2).symm), fun _ => ⟨0, (t2 I).elim _ _⟩⟩,
    fun I y => (onto I y).imp fun _ h k _ => congrFun h k⟩, e1, fun I x => ⟨0, (t2 I).elim _ _, (h2 I _ x.2).symm⟩⟩
  · obtain ⟨x, w, hx⟩ := hs I z.1 (mem_pre_false.1 z.2)
    have m : (fun k => locRes _ f h (x.1 k)) ∈ P.pre (Θ J) (OnFace v f J) := fun k hk =>
      (map_matVec (locRes _ f h) P.D1 x.1 k).symm.trans ((congrArg _ (x.2 k fun H => hk (C.mono h k H))).trans (map_zero _))
    rw [hc I z x w hx, π.nat, C.res1 h x ⟨_, m⟩ fun _ => rfl]
    refine (hc J z' _ (fun k => locRes _ f h (w k)) (funext fun k => ?_)).symm
    rw [e, ← hx]; simp only [mulVec_comp₂, Pi.add_apply, map_add]
  · obtain ⟨x, w, hx⟩ := hs I z.1 (mem_pre_false.1 z.2)
    rw [hc I z x w hx, hk, ← hx]
    exact ⟨fun ⟨y, h⟩ => ⟨y + w, by rw [mv_add, h]⟩, fun ⟨y, h⟩ => ⟨y - w, by rw [mv_sub, h, add_sub_cancel_right]⟩⟩
  · obtain ⟨x, rfl⟩ := (hπ I).comp (C.surj1 I) y
    exact (e1 I x).imp fun _ h => h.1

theorem Cmp.Over.quot {C : Cmp f P Θ X} {C' : Cmp f P' Θ' X'} {E : Cmp f T (fun _ _ => False) Y}
    {E' : Cmp f T' (fun _ _ => False) Y'} {α ψ φ π φ' π'} (o : C.Over C' α ψ) (l : C.Over E φ π) (l' : C'.Over E' φ' π')
    (β : T.Hom T') (χ : Map Y Y') (hπ : ∀ I, Surjective ((π.app I).f 1))
    (sq : ∀ I x, (χ.app I).f 1 ((π.app I).f 1 x) = (π'.app I).f 1 ((ψ.app I).f 1 x))
    (H : ∀ I, ∀ x ∈ P.pre (Θ I) (OnFace v f I), ∃ w, mvec T'.D0 w = mvec β.φ1 (mvec φ.φ1 x) - mvec φ'.φ1 (mvec α.φ1 x)) :
    E.Over E' β χ := by
  refine ⟨fun I z => ⟨⟨mvec β.φ1 z.1, mem_pre_false.2 (by
    rw [β.comm1 (onFace_kill v f I), mem_pre_false.1 z.2, mv_zero])⟩, ?_, rfl⟩, fun I x => ?_⟩
  · obtain ⟨x, hx⟩ := (hπ I).comp (C.surj1 I) (E.c1 I z)
    obtain ⟨y, h1, h2⟩ := l.e1 I x
    obtain ⟨x', h3, h4⟩ := o.e1 I x
    obtain ⟨y', h5, h6⟩ := l'.e1 I x'
    obtain ⟨w, hw⟩ := E.c1_eq.1 (h1.trans hx).symm
    obtain ⟨w', hw'⟩ := H I _ x.2
    rw [← hx, Function.comp_apply, sq, ← h3, ← h5, E'.c1_eq]
    exact ⟨mvec β.φ0 w + w', by rw [mv_add, β.comm0 (onFace_kill v f I), hw, hw', h6, h4, mv_sub, h2, sub_add_sub_cancel]⟩
  · obtain rfl : x = 0 := Subtype.ext (mem_supp_false.1 x.2)
    exact ⟨0, by simp only [LinearMap.map_zero], (mv_zero _).symm⟩

end ArtinSoluble.R.ModelComparison₂
