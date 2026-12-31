import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.EtaleExtensions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Branch
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open Polynomial IsLocalRing TensorProduct LocalRingUniversalProperty
variable {T U B L R κ K : Type} [CommRing T] [CommRing U] [CommRing B] [CommRing L] [CommRing R] [Field κ] [Field K] {ρ : B →+* κ}

theorem ribbon_of {w : B} {Q : ℕ → Ideal B} {P : Ideal B} (q : P.IsPrime) (an : Antitone Q) (pw : ∀ m, w ^ m ∈ Q m) (le : Q 1 ≤ P)
    (gen : ∀ m, P ≤ sat (Q m ⊔ .span {w}) P) (ne : ∀ m, w ^ m ∉ sat (Q (m + 1)) P) : RibbonAt w Q P := by
  have an' : Antitone fun m => sat (Q m) P := fun _ _ l => sat_sat q ((an l).trans (le_sat q))
  have key {m n} (l : m ≤ n) {x} (i k) (l' : i + k ≤ m) (h : w ^ i * x ∈ sat (Q m) P) : ∃ u ∉ P, ∃ s, u * x - w ^ k * s ∈ Q n := by
    induction k with
    | zero => exact ⟨1, q.one_notMem, x, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu, s, e⟩ := ih (by omega)
      have : s * w ^ (i + k) ∈ sat (Q m) P := of_eq (sub_mem (Ideal.mul_mem_left _ u h) (Ideal.mul_mem_left _ (w ^ i) (le_sat q (an l e))))
      obtain ⟨v, hv, t, e'⟩ := (sat_sup q).1 (gen n (by_contra fun hs : s ∉ P => ne (i + k) (an' l' (sat_cancel q hs this))))
      exact ⟨_, q.mul_notMem hv hu, t, of_eq (add_mem (Ideal.mul_mem_left _ v e) (Ideal.mul_mem_left _ (w ^ k) e'))⟩
  refine ⟨q, (Ideal.eq_top_iff_one _).2 (le_sat q (by simpa using pw 0)), le_antisymm (sat_le q le le_rfl) ?_, an', fun m x => ⟨fun h => ?_, fun h => ?_⟩,
    fun _ _ _ => sat_cancel q, fun m x h => ?_⟩
  · simpa only [sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem (Q 1)).2 (pow_one w ▸ pw 1))] using gen 1
  · obtain ⟨u, hu, s, e⟩ := key (x := x) (le_refl (m + 1)) 1 m (by omega) (by rwa [pow_one])
    exact (mem_sat q).2 ⟨u, hu, of_eq (add_mem (an m.le_succ e) (Ideal.mul_mem_left _ s (pw m)))⟩
  · obtain ⟨u, hu, s, e⟩ := key (x := x) (m.le_add_right 1) 0 m (by omega) (by rwa [pow_zero, one_mul])
    exact (mem_sat q).2 ⟨u, hu, of_eq (add_mem (Ideal.mul_mem_left _ w e) (Ideal.mul_mem_left _ s (pw (m + 1))))⟩
  · obtain ⟨u, hu, s, e⟩ := (sat_sup q).1 (gen m (sat_le q le le_rfl h))
    exact ⟨u, hu, s, le_sat q e⟩

theorem noeth_mod (I : Ideal B) [h : IsNoetherianRing (B ⧸ I)] : IsNoetherian B (B ⧸ I) :=
  have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  (LinearMap.isNoetherian_iff_of_bijective (σ := Ideal.Quotient.mk I) ⟨AddHom.id (B ⧸ I), fun _ _ => rfl⟩ Function.bijective_id).2 h

theorem noeth_inf (I J : Ideal B) [IsNoetherianRing (B ⧸ I)] [IsNoetherianRing (B ⧸ J)] : IsNoetherianRing (B ⧸ I ⊓ J) := by
  have := noeth_mod I
  have := noeth_mod J
  rw [show I ⊓ J = LinearMap.ker (I.mkQ.prod J.mkQ) by simp]
  exact isNoetherian_of_tower B (isNoetherian_of_linearEquiv (I.mkQ.prod J.mkQ).quotKerEquivRange.symm)

theorem noeth_of_nil {M I F : Ideal B} (h : M.IsMaximal) {k : ℕ} (l : M ^ k ≤ I) (fg : F.FG) (l' : F ≤ M) (g : M ≤ I ⊔ F) : IsNoetherianRing (B ⧸ I) :=
  .of_prime fun P q => by
    have q' := q.comap (Ideal.Quotient.mk I)
    rw [← P.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, ← h.eq_of_le q'.ne_top (q'.le_of_pow_le (l.trans (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)))),
      ← (Ideal.map_mono l').antisymm (by simpa [Ideal.map_sup] using Ideal.map_mono (f := Ideal.Quotient.mk I) g)]
    exact fg.map _

theorem le_pow {M N : Ideal B} (h : M.IsMaximal) [IsNoetherianRing (B ⧸ N)] (le : ∀ (I : Ideal B) (k : ℕ), M ^ k ≤ I → IsNoetherianRing (B ⧸ I) → N ≤ I) (k : ℕ) :
    N ≤ M ^ k := by
  have l1 : N ≤ M := le M 1 (by simp) (noeth_of_nil (k := 1) h (by simp) Submodule.fg_bot bot_le le_sup_left)
  have l2 : N ≤ M ^ 2 := fun x hx => by_contra fun n => by
    obtain ⟨I, l, mx⟩ := zorn_le_nonempty₀ {I : Ideal B | x ∉ I} (fun c s ch y m => ⟨sSup c, fun k =>
      have ⟨_, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨y, m⟩ ch.directedOn).1 k; s a b, fun _ => le_sSup⟩) _ n
    refine mx.1 (le I 2 l (noeth_of_nil (F := .span {x}) h l (Submodule.fg_span_singleton x) ((Ideal.span_singleton_le_iff_mem _).2 (l1 hx)) fun y hy => ?_) hx)
    by_cases c : x ∈ I ⊔ .span {y}
    · obtain ⟨s, e⟩ := mem_sup.1 c
      have sq {s} (m : s ∈ M) : y * s ∈ I := l (pow_two M ▸ Ideal.mul_mem_mul hy m)
      obtain ⟨a, i, hi, k⟩ := h.exists_inv (x := s) fun m => mx.1 (of_eq (add_mem e (sq m)))
      exact mem_sup.2 ⟨a, of_eq (sub_mem (sq hi) (I.mul_mem_left a e)) (by linear_combination -y * k)⟩
    · exact Ideal.mem_sup_left (mx.2 c le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  obtain ⟨F, fg, e⟩ : ∃ F : Ideal B, F.FG ∧ N ⊔ F = M := by
    classical
    obtain ⟨s, e⟩ : (M.map (Ideal.Quotient.mk N)).FG := IsNoetherian.noetherian _
    obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 ((Set.subset_univ (s : Set (B ⧸ N))).trans (Set.image_univ_of_surjective Ideal.Quotient.mk_surjective).ge)
    rw [Finset.coe_image, ← Ideal.map_span] at e
    exact ⟨.span s, ⟨s, rfl⟩, by simpa only [Ideal.comap_map_quotientMk, sup_eq_right.2 l1] using congrArg (Ideal.comap (Ideal.Quotient.mk N)) e⟩
  refine le _ k le_rfl (noeth_of_nil h le_rfl fg (le_sup_right.trans e.le) ?_)
  induction k with
  | zero => simp
  | succ k ih =>
    refine e.ge.trans (sup_le (l2.trans ?_) le_sup_right)
    rw [pow_two, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (by rw [Ideal.sup_mul]; exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_left) _)

theorem root_iff [IsDomain L] (g : T →+* L) {a b y} (ne : g b ≠ 0) (e : g b * y = g a) (Q : T[X]) : Q.eval₂ g y = 0 ↔ g ((Q.scaleRoots b).eval a) = 0 := by
  rw [← eval₂_at_apply, ← e, scaleRoots_eval₂_mul, mul_eq_zero, or_iff_right (pow_ne_zero _ ne)]

variable [Algebra T B]

theorem Et.branch [CharZero κ] [IsDomain L] {x} (et : Et T ρ x) {f : T →+* U} {Y 𝔭 : Ideal U} (q : Y.IsPrime) {γ : U →+* L} (germ : IsGerm Y 𝔭 γ) {w I}
    (ribbonData : IsRibbon w I (Y.comap f)) (_ : IsNoetherianRing (T ⧸ ⨅ m, I m)) {y} {g : T →+* K} {μ} (hy : ∀ Q : T[X], Q.eval₂ (γ.comp f) y = 0 ↔ Q.eval₂ g μ = 0)
    (un : ∀ Q : T[X], IsUnit (aeval x Q) → IsUnit (Q.eval₂ (γ.comp f) y)) (fr : ∀ z, ∃ a, ∃ b ∉ Y.comap f, g b * z = g a)
    (h₁ : ∀ Q : T[X], Q.eval₂ g μ = 0 → Tests ρ (.span {algebraMap T B w}) (aeval x Q))
    (h₂ : ∀ m, ∀ r ∉ I m, ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (ψ : B →+* R) (σ : K →+* ResidueField R),
      (residue R).comp (ψ.comp (algebraMap T B)) = σ.comp g ∧ residue R (ψ x) = σ μ ∧ I m ≤ RingHom.ker (ψ.comp (algebraMap T B)) ∧ ψ (algebraMap T B r) ≠ 0) :
    ∃ (N : Ideal B) (π : B ⧸ N →+* L), IsBranch w I f Y 𝔭 γ π ∧ π (Ideal.Quotient.mk N x) = y ∧ (∀ k : ℕ, N ≤ RingHom.ker ρ ^ k) ∧
      ∀ r ∈ ⨅ m, I m, algebraMap T (B ⧸ N) r = 0 := by
  have := et.ess
  have := et.unram
  have := et.res.isLocal
  replace h₂ (m r) (n : r ∉ I m) : ∃ J : Ideal B, (I m).map (algebraMap T B) ≤ J ∧ ∀ Q : T[X], aeval x Q * algebraMap T B r ∈ J → Q.eval₂ g μ = 0 := by
    obtain ⟨R, _, _, ψ, σ, a, b, c, d⟩ := h₂ m r n
    refine ⟨RingHom.ker ψ, Ideal.map_le_iff_le_comap.2 c, fun Q k => by_contra fun n => d ((IsUnit.mul_right_eq_zero ?_).1 ((ψ.map_mul ..).symm.trans k))⟩
    rwa [← residue_ne_zero_iff_isUnit, aeval_def, hom_eval₂, hom_eval₂, a, b, ← hom_eval₂, _root_.map_ne_zero]
  have ker (Q : T[X]) (z : aeval x Q = 0) : Q.eval₂ (γ.comp f) y = 0 :=
    have ⟨J, _, h⟩ := h₂ 1 1 fun m => ribbonData.prime.one_notMem (ribbonData.one.le m); (hy Q).2 (h Q (by simp [z]))
  obtain ⟨π, hπ⟩ : ∃ π : B →+* L, ∀ Q : T[X], π (aeval x Q) = Q.eval₂ (γ.comp f) y :=
    BranchToFlatRibbon.extend (aeval (R := T) x).toRingHom (eval₂RingHom (γ.comp f) y) ker fun z => have ⟨Q, P, u, e⟩ := et.frac z; ⟨Q, P, un Q u, e⟩
  have πc (r) : π (algebraMap T B r) = γ (f r) := by simpa using hπ (C r)
  have π0 {r} (m : r ∈ Y.comap f) : algebraMap T B r ∈ RingHom.ker π := (πc r).trans (germ.zero m)
  have pr := RingHom.ker_isPrime π
  have H (J : Ideal B) (_ : IsNoetherianRing (B ⧸ J)) : RingHom.ker π ≤ J ⊔ .span {algebraMap T B w} := fun z (m : π z = 0) => by
    have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective (le_sup_left (a := J) (b := .span {algebraMap T B w})))
    obtain ⟨Q, P, u, e⟩ := et.frac z
    rw [← Ideal.unit_mul_mem_iff_mem _ u, e]
    exact et.res.test fun R _ _ _ ψ σ a b => h₁ P (by rw [← hy, ← hπ, ← e, map_mul, m, mul_zero]) R ψ σ a fun z m => b z (Ideal.mem_sup_right m)
  have no (J : Ideal B) (l : ∀ r, (∀ m, r ∈ I m) → algebraMap T B r ∈ J) : IsNoetherianRing (B ⧸ J) :=
    noeth_of_ess (⨅ m, I m) fun r m => Ideal.Quotient.eq_zero_iff_mem.2 (l r (Ideal.mem_iInf.1 m))
  obtain ⟨G, rb, mem⟩ : ∃ G, IsRibbon (algebraMap T B w) G (RingHom.ker π) ∧ ∀ m r, r ∈ I m ↔ algebraMap T B r ∈ G m := by
    have mem (m r) : r ∈ I m ↔ algebraMap T B r ∈ sat ((I m).map (algebraMap T B)) (RingHom.ker π) := ⟨fun h => le_sat pr (Ideal.mem_map_of_mem _ h), fun h => by
      obtain ⟨u, hu, h⟩ := (mem_sat pr).1 h
      by_contra n
      obtain ⟨⟨J, l, k⟩, Q, P, un, e⟩ := And.intro (h₂ m r n) (et.frac u)
      rw [← Ideal.unit_mul_mem_iff_mem _ un, e, RingHom.mem_ker, hπ, hy] at hu
      exact hu (k P (by rw [← e, mul_assoc]; exact J.mul_mem_left _ (l h)))⟩
    exact ⟨_, ribbon_of (Q := fun m => (I m).map (algebraMap T B)) pr (fun _ _ l => Ideal.map_mono (ribbonData.anti l))
      (fun m => by rw [← map_pow]; exact Ideal.mem_map_of_mem _ (BranchToFlatRibbon.w_pow ribbonData m))
      (Ideal.map_le_iff_le_comap.2 fun r m => π0 (ribbonData.one.le m)) (fun m => (H _ (no _ fun r h => Ideal.mem_map_of_mem _ (h m))).trans (le_sat pr))
      fun m h => ribbonData.prime.one_notMem (ribbonData.one.le ((ribbonData.pow_mul m 1 1).1 ((mem _ _).2 (by simpa using h)))), mem⟩
  obtain ⟨N, hN⟩ : ∃ N : Ideal B, ∀ z, z ∈ N ↔ ∀ m, z ∈ G m := ⟨_, fun _ => Ideal.mem_iInf⟩
  have nN := no N fun r h => (hN _).2 fun m => (mem m r).1 (h m)
  have reg {z} (h : algebraMap T B w * z ∈ N) : z ∈ N := (hN _).2 fun m => (rb.mul m z).1 ((hN _).1 h _)
  have dec {J} (l : J ≤ N) (n : IsNoetherianRing (B ⧸ J)) (m) {z} (h : z ∈ G m) : ∃ s, z - algebraMap T B w ^ m * s ∈ J := by
    induction m generalizing z with
    | zero => exact ⟨z, by simp⟩
    | succ m ih =>
      obtain ⟨s, e⟩ := mem_sup.1 (H J n (rb.one.le (rb.anti (Nat.le_add_left 1 m) h)))
      exact (ih ((rb.mul m s).1 (of_eq (sub_mem h ((hN _).1 (l e) _))))).imp fun t k => of_eq (add_mem e (J.mul_mem_left (algebraMap T B w) k))
  have dv (m z) : z ∈ G m ↔ algebraMap T (B ⧸ N) w ^ m ∣ Ideal.Quotient.mk N z :=
    ⟨fun h => (dec le_rfl nN m h).elim fun s e => ⟨Ideal.Quotient.mk N s, Ideal.Quotient.eq.2 e⟩, fun ⟨s, e⟩ => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right s _ (BranchToFlatRibbon.w_pow rb m))).1 ((hN _).1 (Ideal.Quotient.eq.1 e) m)⟩
  refine ⟨N, Ideal.Quotient.lift N π fun z h => rb.one.le ((hN z).1 h 1), ⟨inferInstance, q, germ, πc, Ideal.Quotient.mk_surjective.forall.2 fun z => ?_,
    .of_right_eq_zero_of_smul (Ideal.Quotient.mk_surjective.forall.2 fun z h => ?_), fun m r => (mem m r).trans (dv m _), Ideal.Quotient.mk_surjective.forall.2 fun z => ?_⟩,
    show π x = y by simpa using hπ X, et.res.max ▸ le_pow (maximalIdeal.isMaximal B) fun J k l _ z h => ?_,
    fun r h => Ideal.Quotient.eq_zero_iff_mem.2 ((hN _).2 fun m => (mem m r).1 (Ideal.mem_iInf.1 h m))⟩
  · have := dv 1 z; rw [pow_one, rb.one] at this; exact this
  · rw [Algebra.smul_def] at h
    exact Ideal.Quotient.eq_zero_iff_mem.2 (reg (Ideal.Quotient.eq_zero_iff_mem.1 h))
  · obtain ⟨Q, P, u, e⟩ := et.frac z
    have n : Q.eval₂ g μ ≠ 0 := mt (hy Q).2 (un Q u).ne_zero
    obtain ⟨a, b, hb, k⟩ := fr (P.eval₂ g μ / Q.eval₂ g μ)
    have := (hπ _).trans ((hy (C b * P - C a * Q)).2 (by simp [← k, mul_assoc, n]))
    simp only [map_sub, map_mul, aeval_C, ← e] at this
    refine ⟨b, fun h => hb (ribbonData.one.le h), a, ?_⟩
    rw [Algebra.smul_def, map_mul]
    exact show π (algebraMap T B b) * π z = π (algebraMap T B a) from (u.map π).mul_left_cancel (by linear_combination this)
  · obtain ⟨s, e⟩ := dec inf_le_left (noeth_inf N J) k ((hN z).1 h k)
    exact (Submodule.sub_mem_iff_left _ (J.mul_mem_right s (l (Ideal.pow_mem_pow (le_maximalIdeal pr.ne_top (π0 (BranchToFlatRibbon.w_mem ribbonData))) k)))).1 e.2

variable (T) in
def Rigid (ρ : B →+* κ) (Q : Ideal B) : Prop := ∀ (R : Type) [CommRing R] [Algebra T R] (f g : B →ₐ[T] R), (∀ x ∈ Q, f x = 0) → (∀ x ∈ Q, g x = 0) →
  (∀ x, ρ x ≠ 0 → IsUnit (f x)) → (∀ x, (g x - f x) ^ 2 = 0) → ∀ x, f x = g x

theorem Rigid.field [CharZero κ] {Q : Ideal B} (h : Rigid T ρ Q) (l : ∀ x ∈ Q, ρ x = 0) [Algebra.EssFiniteType T (B ⧸ Q)] (N : Ideal T) [IsNoetherianRing (T ⧸ N)]
    (z : ∀ r ∈ N, algebraMap T B r = 0) (t : ∀ r, ρ (algebraMap T B r) = 0 → Tests ρ Q (algebraMap T B r)) : RingHom.ker ρ ≤ sat Q (RingHom.ker ρ) := by
  let ε := Ideal.Quotient.lift Q ρ l
  have := RingHom.ker_isPrime ε
  obtain ⟨D, _, _, _, _, _, _⟩ : ∃ (D : Type) (_ : CommRing D) (_ : Algebra T D) (_ : Algebra (B ⧸ Q) D), IsScalarTower T (B ⧸ Q) D ∧ Algebra.EssFiniteType T D ∧
    IsLocalization.AtPrime D (RingHom.ker ε) := ⟨Localization.AtPrime (RingHom.ker ε), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨σ, res, hσ⟩ := exists_res ε D
  let i : B →ₐ[T] D := (IsScalarTower.toAlgHom T (B ⧸ Q) D).comp (Ideal.Quotient.mkₐ T Q)
  have σi (x) : σ (i x) = ρ x := hσ _
  have i0 {x} (m : x ∈ Q) : i x = 0 := (congrArg (algebraMap _ D) (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans (map_zero _)
  have : IsNoetherianRing D := noeth_of_ess N fun r m => by rw [← i.commutes, z r m, map_zero]
  have : Algebra.FormallyUnramified T D := unram_of fun R _ _ f g n => RingHom.congr_fun (f := f.toRingHom) (g := g.toRingHom) <|
    IsLocalization.ringHom_ext (RingHom.ker ε).primeCompl <| RingHom.ext <| Ideal.Quotient.mk_surjective.forall.2 <|
      h R (f.comp i) (g.comp i) (fun x m => by simp [i0 m]) (fun x m => by simp [i0 m]) (fun x n => ((res (i x)).2 (by rwa [σi])).map f) fun _ => n _
  have : RingHom.ker σ ≤ ⊥ := (res.le_map (T := T)).trans <| Ideal.map_le_iff_le_comap.2 fun r m => Ideal.mem_comap.2 <| res.test fun R _ _ _ ψ τ a _ => by
    rw [← i.commutes]
    exact t r (by rwa [← σi, i.commutes]) R (ψ.comp i) τ (fun x => (a _).trans (congrArg τ (σi x))) fun x m => by simp [i0 m]
  intro x m
  obtain ⟨⟨u, hu⟩, e⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker ε).primeCompl D (Ideal.Quotient.mk Q x)).1 (this ((σi x).trans m))
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact Ideal.subset_span ⟨u, hu, Ideal.Quotient.eq_zero_iff_mem.1 e⟩

theorem rigid [Algebra.EssFiniteType T B] [Algebra.FormallyUnramified T B] (R : Type) [CommRing R] [Algebra T R] (f g : B →ₐ[T] R) (n : ∀ x, (g x - f x) ^ 2 = 0) :
    ∀ x, f x = g x := by
  let I : Ideal R := .span ((fun x => g x - f x) '' Algebra.EssFiniteType.finset T B)
  obtain ⟨k, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := ⊥) (Ideal.span_le.2 (Set.image_subset_iff.2 fun x _ => ⟨2, n x⟩)) (Submodule.fg_span (Set.toFinite _))
  exact AlgHom.congr_fun (Algebra.FormallyUnramified.ext I ⟨k, le_bot_iff.1 l⟩ (AlgHom.congr_fun (Algebra.EssFiniteType.algHom_ext _
    (f := (Ideal.Quotient.mkₐ T I).comp f) (g := (Ideal.Quotient.mkₐ T I).comp g) fun x m => (Ideal.Quotient.eq.2 (Ideal.subset_span ⟨x, m, rfl⟩ : g x - f x ∈ I)).symm)))

open Algebra.TensorProduct (includeRight includeLeft productMap) in
theorem meets {E : Type} [CommRing E] [Algebra T E] [Algebra.EssFiniteType T B] [Algebra.FormallyUnramified T B] [IsLocalRing R] [IsDomain R] [CharZero (ResidueField R)]
    (N : Ideal T) (_ : IsNoetherianRing (T ⧸ N)) (z : ∀ r ∈ N, algebraMap T B r = 0) (ψ : B →+* R) (g : E →+* R) (c : ∀ r, ψ (algebraMap T B r) = g (algebraMap T E r))
    {w} {P : ℕ → Ideal E} (an : Antitone P) (pw : ∀ m, w ^ m ∈ P m) (fl : ∀ m, P 1 ≤ sat (P m ⊔ .span {w}) (RingHom.ker ((residue R).comp g)))
    (w0 : g w ≠ 0) (w1 : residue R (g w) = 0) (dv : ∀ m, ∀ r ∈ P m, g w ^ m ∣ g r) (_ : Algebra.FiniteType T (E ⧸ P 1)) (rg : Rigid T ((residue R).comp g) (P 1))
    (t : ∀ (S : Type) [CommRing S] [IsLocalRing S] [IsArtinianRing S] (ψ' : B →+* S) (g' : E →+* S) (σ : ResidueField R →+* ResidueField S),
      (∀ r, ψ' (algebraMap T B r) = g' (algebraMap T E r)) → (∀ x, residue S (ψ' x) = σ (residue R (ψ x))) → (∀ x, residue S (g' x) = σ (residue R (g x))) →
      P 1 ≤ RingHom.ker g' → ∀ r, residue R (g (algebraMap T E r)) = 0 → ψ' (algebraMap T B r) = 0)
    (δ : K →+* ResidueField R) (a : B →+* K) (b : E →+* K) (ha : ∀ x, δ (a x) = residue R (ψ x)) (hb : ∀ x, δ (b x) = residue R (g x)) :
    letI i := (includeRight (R := T) (A := B) (B := E)).toRingHom
    ∃ φ : B ⊗[T] E →+* K, (∀ x, φ (x ⊗ₜ 1) = a x) ∧ (∀ r, φ (i r) = b r) ∧ RibbonAt (i w) (fun m => (P m).map i) (RingHom.ker φ) := by
  set i := (includeRight (R := T) (A := B) (B := E)).toRingHom
  have ic (r) : i (algebraMap T E r) = algebraMap T _ r := AlgHom.commutes ..
  have ex {R : Type} [CommRing R] (ψ : B →+* R) (g : E →+* R) (c : ∀ r, ψ (algebraMap T B r) = g (algebraMap T E r)) :
      ∃ φ : B ⊗[T] E →+* R, (∀ x, φ (x ⊗ₜ 1) = ψ x) ∧ ∀ r, φ (i r) = g r := by
    let := (g.comp (algebraMap T E)).toAlgebra
    exact ⟨(productMap (⟨ψ, c⟩ : B →ₐ[T] R) ⟨g, fun _ => rfl⟩).toRingHom, by simp, by simp [i]⟩
  have ext {R : Type} [CommRing R] (f g : B ⊗[T] E →+* R) (a : ∀ x, f (x ⊗ₜ 1) = g (x ⊗ₜ 1)) (b : ∀ r, f (i r) = g (i r)) : f = g :=
    Algebra.TensorProduct.ringHom_ext (RingHom.ext a) (RingHom.ext b)
  obtain ⟨φ, φ1, φ2⟩ := ex a b fun r => δ.injective (by rw [ha, hb, c])
  obtain ⟨Ψ, Ψ1, Ψ2⟩ := ex ψ g c
  refine ⟨φ, φ1, φ2, ?_⟩
  rw [← RingHom.ker_comp_of_injective φ δ.injective, ext (δ.comp φ) ((residue R).comp Ψ) (by simp [φ1, Ψ1, ha]) (by simp [φ2, Ψ2, hb])]
  have q := RingHom.ker_isPrime ((residue R).comp Ψ)
  have dv' (m) {x} (h : x ∈ (P m).map i) : g w ^ m ∣ Ψ x := Ideal.mem_span_singleton.1 <|
    (Ideal.map_le_iff_le_comap (K := (Ideal.span {g w ^ m}).comap Ψ)).2 (fun r h => Ideal.mem_span_singleton.2 ((dv m r h).trans (Ψ2 r).symm.dvd)) h
  have le (x) (h : x ∈ (P 1).map i) : (residue R).comp Ψ x = 0 := by
    have := _root_.map_dvd (residue R) (dv' 1 h)
    rwa [pow_one, w1, zero_dvd_iff] at this
  have z' (r) (m : r ∈ N) : algebraMap T (B ⊗[T] E) r = 0 := by simp [z r m]
  have : Algebra.EssFiniteType T (B ⊗[T] (E ⧸ P 1)) := .comp T B _
  have : Algebra.EssFiniteType T (B ⊗[T] E ⧸ (P 1).map i) :=
    (Algebra.EssFiniteType.iff_of_algEquiv (Algebra.TensorProduct.tensorQuotientEquiv (R := T) T E B (P 1))).1 this
  have rg' : Rigid T ((residue R).comp Ψ) ((P 1).map i) := fun S _ _ f f' k k' u n => RingHom.congr_fun <| ext f.toRingHom f'.toRingHom
    (rigid S (f.comp includeLeft) (f'.comp includeLeft) fun _ => n _)
    (rg S (f.comp includeRight) (f'.comp includeRight) (fun x m => k _ (Ideal.mem_map_of_mem i m)) (fun x m => k' _ (Ideal.mem_map_of_mem i m))
      (fun x h => u (i x) (by rwa [RingHom.comp_apply, Ψ2])) fun _ => n _)
  have F := rg'.field le N z' fun r h S _ _ _ χ σ e k => t S (χ.comp Algebra.TensorProduct.includeLeftRingHom) (χ.comp i) σ (fun r => congrArg χ (ic r).symm)
    (fun x => by rw [← Ψ1]; exact e _) (fun x => by rw [← Ψ2]; exact e _) (fun x m => k _ (Ideal.mem_map_of_mem i m)) r (by rwa [← Ψ2, ic])
  refine ribbon_of q (fun _ _ l => Ideal.map_mono (an l)) (fun m => by rw [← map_pow]; exact Ideal.mem_map_of_mem _ (pw m)) le
    (fun m => F.trans (sat_sat q (Ideal.map_le_iff_le_comap.2 fun r h => ?_))) fun m h => ?_
  · obtain ⟨u, hu, s, e⟩ := (sat_sup (RingHom.ker_isPrime _)).1 (fl m h)
    exact (sat_sup q).2 ⟨i u, by rwa [RingHom.mem_ker, RingHom.comp_apply, Ψ2], i s, by simpa only [map_sub, map_mul] using Ideal.mem_map_of_mem i e⟩
  · obtain ⟨u, hu, h⟩ := (mem_sat q).1 h
    have := dv' _ h
    rw [map_mul, map_pow, Ψ2, pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ w0)] at this
    exact hu (zero_dvd_iff.1 (w1 ▸ _root_.map_dvd (residue R) this))
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
