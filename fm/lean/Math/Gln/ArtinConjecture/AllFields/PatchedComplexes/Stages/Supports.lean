import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stage
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open ArtinSoluble Filter Fld.Lev ArtinAllFields.Cx
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n m : ℕ} {𝒮 : Set (S.Fam N)}

section
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {A A' : Set (Pos K)}
  {δ δ' : Fin N → (Af K)ˣ →* Rˣ}

variable (N A A') in
def Agree : Prop := ∀ I : Pos K, (∀ v, I v ⊆ .range N) → (I ∈ A ↔ I ∈ A')

theorem sys_congr (h : ∀ k x, δ k (Cx.part S x) = δ' k (Cx.part S x)) (a : Agree N A A') : X.ord S δ A R = X.ord S δ' A' R := by
  have w : X.wt S δ = X.wt S δ' := Finset.prod_congr rfl fun k _ => MonoidHom.ext fun t => by simp [h]
  have : X.Allows (N := N) A = X.Allows A' := funext₂ fun F g => by simp only [Side.Allows, a _ (EndAndLeviPositions.pos_subset X F g)]
  simp only [Side.ord, Side.sys, Side.ps, Side.principalSeriesAt, Side.alive, w, this]

theorem ord_congr (h : ∀ k x, δ k (Cx.part S x) = δ' k (Cx.part S x)) (a : Agree N A A') (c) : ord X S δ A c = ord X S δ' A' c := by
  have key : ∀ (Ψ Ψ' : OrdinaryCoefficientSystem N K R R) (g : Ch.IsDifferentialGraded R Ψ.Ch) (g' : Ch.IsDifferentialGraded R Ψ'.Ch), Ψ = Ψ' →
      (⟨g.cx, fun T la => g.toHom g (X.zeta T c la Ψ), fun v k => g.toHom g (hecke v k Ψ)⟩ : StChains K R) =
        ⟨g'.cx, fun T la => g'.toHom g' (X.zeta T c la Ψ'), fun v k => g'.toHom g' (hecke v k Ψ')⟩ := by rintro _ _ _ _ rfl; rfl
  unfold ord ordinaryZetaOperator ordinaryHeckeOperator
  exact key _ _ _ _ (sys_congr h a)

theorem cnt_le_iff (v : Pl K) {a b : Finset (Fin N)} (e : b.card = a.card) :
    (∀ i, X.cnt v (a.map Fin.valEmbedding) i ≤ X.cnt v (b.map Fin.valEmbedding) i) ↔ ∀ i,
      (v ∉ X.P → (a.filter (· ≤ i)).card ≤ (b.filter (· ≤ i)).card) ∧ (v ∈ X.P → (a.filter (i ≤ ·)).card ≤ (b.filter (i ≤ ·)).card) := by
  by_cases hv : v ∈ X.P <;> simp [Side.cnt, hv, Finset.filter_map, Function.comp_def]
  · refine ⟨fun h i => h i, fun h i => if l : i < N then h ⟨i, l⟩ else ?_⟩
    simp [show ∀ j : Fin N, ¬ i ≤ j.1 by omega]
  · refine ⟨fun h i => by simpa using h (i + 1), fun h => ?_⟩
    rintro (_ | i)
    · simp
    by_cases l : i < N
    · simpa [Fin.le_def] using h ⟨i, l⟩
    · simp [show ∀ j : Fin N, j.1 ≤ i by omega, e]

theorem mem_fam (e : ℕ → Bool) (T : Finset ℕ) :
    ∀ N, T ∩ .range N ∈ (fam (!e ·) N).std ↔ ∃ m < N, 0 < m ∧ (m ∈ T ↔ e m) ∧ ∀ i < m, i ∉ T ↔ e m
  | 0 | 1 => by simp [fam]
  | n + 2 => by
    rw [Nat.exists_lt_succ_right, ← mem_fam e T (n + 1), fam]
    refine or_congr (iff_of_eq (congrArg (· ∈ (fam (!e ·) (n + 1)).std) (by ext; simp))) ?_
    cases e (n + 1) <;> simp [endType, Finset.ext_iff] <;> grind

end

variable (𝒮 m) in
theorem isSupp_supp : (F.side m).IsSupp (S.st m) (supp 𝒮 m) :=
  fun _ ⟨J, m, I₀, e, s⟩ _ s' => ⟨J, m, I₀, e, EndAndLeviPositions.spec_trans s s'⟩

variable (S N) in
def famOf (I : Pos (F.StageField m)) : S.Fam N := fun v => {i | i.1 ∈ I (v.1.st m)}

theorem famOf_spec {I : Pos (F.StageField m)} (h : ∀ v, I v ⊆ .range N) (v : S.primes) : I (v.1.st m) = (famOf S N I v).map Fin.valEmbedding := by
  ext i
  simp only [famOf, Finset.mem_map, Finset.mem_filter_univ]
  exact ⟨fun k => ⟨⟨i, Finset.mem_range.1 (h _ k)⟩, k, rfl⟩, by rintro ⟨_, k, rfl⟩; exact k⟩

variable (S N) in
theorem spec_iff_below : ∀ᶠ m in NatHyperfilter, ∀ {I I' : Pos (F.StageField m)} {J J' : S.Fam N}, (∀ v : S.primes, I (v.1.st m) = (J v).map Fin.valEmbedding) →
    (∀ v : S.primes, I' (v.1.st m) = (J' v).map Fin.valEmbedding) → ((F.side m).Spec (S.st m) I I' ↔ S.Below J' J) := by
  filter_upwards [S.bijOn_st, eventually_all.2 fun v : S.primes => v.1.st_spec] with m b s I I' J J' e e'
  rw [Side.Spec, b.forall]
  refine (Subtype.forall' (p := (· ∈ S.primes))).trans (forall_congr' fun v => ?_)
  rw [e, e', Finset.card_map, Finset.card_map, eq_comm, ← (s v).2.1]
  exact and_congr_right (cnt_le_iff _)

theorem mem_supp (h : S.IsSupport 𝒮) : ∀ᶠ m in NatHyperfilter, ∀ I : Pos (F.StageField m), (∀ v, I v ⊆ .range N) → (I ∈ supp 𝒮 m ↔ famOf S N I ∈ 𝒮) :=
  (spec_iff_below S N).mono fun _ k I b => ⟨fun ⟨J, m, _, e, s⟩ => h _ J ((k e (famOf_spec b)).1 s) m,
    fun m => ⟨_, m, I, famOf_spec b, fun _ _ => ⟨rfl, fun _ => le_rfl⟩⟩⟩

variable (S N) in
theorem agree_ends (e : ℕ → Bool) : ∀ᶠ m in NatHyperfilter, Agree N (supp (S.ends e N) m) ((F.side m).allow (S.st m) (fam (!e ·) N)) := by
  filter_upwards [mem_supp (CyclicPatchedModules.isSupport_ends (S := S) (N := N) e), spec_iff_below S N, S.bijOn_st] with m mem sp bij I b
  have bd : ∀ T, (F.side m).HasType (S.st m) I T → ∃ J : Finset (Fin N), J.map Fin.valEmbedding = T := fun T t => by
    obtain ⟨u, hu, -, -, P, -⟩ := EndAndLeviPositions.sides (F.side m) (S.isLev_st m)
    have z : (F.side m).cnt u (I u) N = 0 := by simpa [Side.cnt, P, Finset.subset_iff] using b u
    exact ⟨T.attachFin (by simpa [Side.cnt, P] using ((t u hu).2 N).trans z.le), Finset.map_valEmbedding_attachFin _⟩
  have ty := fun J : Finset (Fin N) => sp (I := fun _ => J.map Fin.valEmbedding) (J := fun _ => J) (fun _ => rfl) (famOf_spec b)
  have st : ∀ J : Finset (Fin N), IsStd (S.st m) I (J.map Fin.valEmbedding) ↔ ∀ v, famOf S N I v = J := fun J => by
    rw [IsStd, bij.forall]
    exact (Subtype.forall' (p := (· ∈ S.primes))).trans (forall_congr' fun v => by rw [famOf_spec b v, Finset.map_inj])
  have fm : ∀ J : Finset (Fin N), J.map Fin.valEmbedding ∈ (fam (!e ·) N).std ↔
      ∃ m : Fin N, 0 < m.1 ∧ (m ∈ J ↔ e m) ∧ ∀ i < m, i ∉ J ↔ e m := fun J => by
    rw [← Finset.inter_eq_left.2 (show J.map Fin.valEmbedding ⊆ .range N by simp [Finset.subset_iff]), mem_fam]
    simp only [← Finset.mem_map' (Fin.valEmbedding (n := N)) (s := J)]
    exact ⟨fun ⟨m, l, a, b, c⟩ => ⟨⟨m, l⟩, a, b, fun i => c i⟩, fun ⟨m, a, b, c⟩ => ⟨m, m.2, a, b, fun i l => c ⟨i, l.trans m.2⟩ l⟩⟩
  refine (mem I b).trans (and_congr ⟨fun ⟨J, h⟩ => ⟨_, (isProper_fam _ _).2.ge trivial, (ty J).2 h⟩, fun ⟨T, _, t⟩ => ?_⟩
    ⟨fun h T s => ?_, fun h J s => (fm J).1 (h _ ((st J).2 s))⟩)
  · obtain ⟨J, rfl⟩ := bd T t; exact ⟨J, (ty J).1 t⟩
  · obtain ⟨J, rfl⟩ := bd T (EndAndLeviPositions.std_type s); exact (fm J).2 (h J ((st J).1 s))

theorem agree_raise (le : S ≤ T) (h : S.IsSupport 𝒮) : ∀ᶠ m in NatHyperfilter, Agree N (supp (raise T 𝒮) m) (supp 𝒮 m) := by
  filter_upwards [mem_supp h, mem_supp (CyclicPatchedModules.isSupport_raise le h)] with m a b I k
  rw [a I k, b I k]
  refine ⟨fun ⟨J, hJ, e⟩ => ?_, fun h => ⟨_, h, fun v w e => by simp only [famOf, e]⟩⟩
  rwa [show famOf S N I = J from funext fun v => e ⟨v, T.mem_primes.2 (le (S.mem_primes.1 v.2))⟩ v rfl]

theorem agree_ignores (h : S.IsSupport 𝒮) {v} (ig : S.Ignores 𝒮 v) :
    ∀ᶠ m in NatHyperfilter, ∃ A, (F.side m).IsSupp (S.st m \ {v.1.st m}) A ∧ Agree N (supp 𝒮 m) A := by
  filter_upwards [mem_supp h, S.bijOn_st] with m mem bij
  refine ⟨{I | ∃ I₀ ∈ supp 𝒮 m, (∀ w, I₀ w ⊆ .range N) ∧ (F.side m).Spec (S.st m \ {v.1.st m}) I₀ I},
    fun _ ⟨I₀, a, b, s⟩ _ s' => ⟨I₀, a, b, EndAndLeviPositions.spec_trans s s'⟩, fun I b => ⟨fun k => ⟨I, k, b, fun _ _ => ⟨rfl, fun _ => le_rfl⟩⟩, ?_⟩⟩
  rintro ⟨I₀, k, b₀, s⟩
  refine (mem I b).2 (ig _ ((mem (fun w => if w = v.1.st m then I₀ w else I w) fun w => ?_).1 (isSupp_supp _ _ _ k _ fun w hw => ?_)) _
    fun w ne => ?_)
  · split_ifs; exacts [b₀ w, b w]
  · split_ifs with e; exacts [⟨rfl, fun _ => le_rfl⟩, s w ⟨hw, e⟩]
  · simp only [famOf, if_neg fun e => ne (Subtype.ext (bij.injOn w.2 v.2 e))]

end ArtinAllFields.Pat
