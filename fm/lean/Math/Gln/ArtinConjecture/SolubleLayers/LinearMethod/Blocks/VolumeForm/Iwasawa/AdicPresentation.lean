import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Iwasawa.DemushkinFiniteRing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs
namespace ArtinSoluble.L.Blk.IwAux
open Function Demushkin Filter Topology
variable {G Λ k M : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [IsNoetherianRing Λ] [Fintype k] [AddCommGroup M] [Module Λ M]
  {χ : G → Λ} {r : k → Λ} {u : G → k → Λ}

variable (χ r u M) in
structure Sols : Prop where
  sol : ∀ h : G → M, Coc χ h → ∃ a, dot r a = 0 ∧ h = fun g => dot (u g) a
  cocycleOfRelation : ∀ a : k → M, dot r a = 0 → Coc χ fun g => dot (u g) a
  inj : ∀ a : k → M, dot r a = 0 → (∀ g, dot (u g) a = 0) → a = 0

variable (Λ M) in
abbrev pw (n : ℕ) : Submodule Λ M := Ring.jacobson Λ ^ n • ⊤
variable (Λ) in
lemma krull [Module.Finite Λ M] {x y : M} (h : ∀ n, (pw Λ M n).mkQ x = (pw Λ M n).mkQ y) : x = y :=
  sub_eq_zero.1 ((Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := M) (Ring.jacobson Λ) Ideal.jacobson_bot.ge).le
    ((Submodule.mem_iInf _).2 fun n => (Submodule.Quotient.eq _).1 (h n)))

lemma cont_iff {h : G → M} : (∀ a b, h (a * b) = h a + χ a • h b) ∧ IsCont Λ h ↔
    ∃ (N : Submodule Λ M) (c : G → N), Module.Finite Λ N ∧ h = N.subtype ∘ c ∧ ∀ n, Coc χ ((pw Λ N n).mkQ ∘ c) := by
  have e {N : Submodule Λ M} {n} {x y : N} : (pw Λ N n).mkQ x = (pw Λ N n).mkQ y ↔ x.1 - y ∈ Ring.jacobson Λ ^ n • N :=
    (Submodule.Quotient.eq _).trans (Submodule.mem_smul_top_iff ..)
  constructor
  · rintro ⟨c, N, fg, m, k⟩
    exact ⟨N, fun g => ⟨_, m g⟩, Module.Finite.iff_fg.2 fg, rfl, fun n => ⟨fun a b => congrArg (pw Λ N n).mkQ (Subtype.ext (c a b)),
      (IsLocallyConstant.iff_eventually_eq _).2 fun g => (k n g).mono fun _ h => e.2 h⟩⟩
  rintro ⟨N, c, fg, rfl, k⟩
  exact ⟨fun a b => congrArg Subtype.val (krull Λ (y := c a + χ a • c b) fun n => (k n).1 a b), N, Module.Finite.iff_fg.1 fg, fun g => (c g).2,
    fun n g => ((k n).2.eventually_eq g).mono fun _ h => e.1 h⟩

theorem span_top (H : ∀ (M : Type) [AddCommGroup M] [Module Λ M] (n), Sols (M ⧸ pw Λ M n) χ r u) : Submodule.span Λ (insert r (.range u)) = ⊤ := by
  classical
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun Λ k)).2 fun i => ?_
  have all (N : Submodule Λ (k → Λ)) (hr : r ∈ N) (hu : ∀ g, u g ∈ N) : Pi.single i 1 ∈ N := by
    refine (Submodule.Quotient.mk_eq_zero N).1 (krull Λ fun n => ?_)
    have z {v} (m : v ∈ N) : dot v (fun i => (pw Λ _ n).mkQ (N.mkQ (Pi.single i 1))) = 0 := by
      rw [← map_dot, ← map_dot, dot, ← pi_eq_sum_univ', N.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 m, map_zero]
    exact congrFun ((H _ n).inj _ (z hr) fun g => z (hu g)) i
  rw [Pi.basisFun_apply]; exact all _ (Submodule.subset_span (.inl rfl)) fun g => Submodule.subset_span (.inr ⟨g, rfl⟩)

theorem bijOn (H : ∀ (M : Type) [AddCommGroup M] [Module Λ M] (n), Sols (M ⧸ pw Λ M n) χ r u) :
    Set.BijOn (fun (a : k → M) g => dot (u g) a) {a | dot r a = 0} {h | (∀ a b, h (a * b) = h a + χ a • h b) ∧ IsCont Λ h} := by
  classical
  have ex (i) : ∃ x : G →₀ Λ, ∀ {M : Type} [AddCommGroup M] [Module Λ M] (a : k → M), dot r a = 0 →
      Finsupp.linearCombination Λ (fun g => dot (u g) a) x = a i := by
    obtain ⟨c, y, m, e⟩ := Submodule.mem_span_insert.1 (Submodule.eq_top_iff'.1 (span_top H) (Pi.single i 1))
    obtain ⟨x, rfl⟩ := (Finsupp.range_linearCombination Λ).ge m
    refine ⟨x, fun a (z : Fintype.linearCombination Λ a r = 0) => (Finsupp.apply_linearCombination Λ (Fintype.linearCombination Λ a) u x).symm.trans ?_⟩
    simpa [z] using congrArg (Fintype.linearCombination Λ a) e.symm
  choose x hx using ex
  refine ⟨fun a (z : _ = _) => (cont_iff (χ := χ) (h := fun g => dot (u g) a)).2 ?_, fun a z b y e => funext fun i => by rw [← hx i a z, ← hx i b y]; exact congrArg (Finsupp.linearCombination Λ · _) e, fun h c₀ => ?_⟩
  · obtain ⟨N, a, fg, rfl⟩ : ∃ (N : Submodule Λ M) (b : k → N), Module.Finite Λ N ∧ a = fun i => N.subtype (b i) :=
      ⟨.span Λ (.range a), fun i => ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩, .span_of_finite _ (Set.finite_range a), rfl⟩
    simp only [← map_dot] at z ⊢
    refine ⟨N, fun g => dot (u g) a, fg, rfl, fun n => ?_⟩
    simp only [comp_def, map_dot]; exact (H N n).cocycleOfRelation _ (by rw [← map_dot, show dot r a = 0 from Subtype.ext z, map_zero])
  obtain ⟨N, h, _, rfl, c⟩ := cont_iff.1 c₀
  choose a z e using fun n => (H N n).sol _ (c n)
  obtain ⟨b, hb⟩ : ∃ b : k → N, ∀ n v, (pw Λ N n).mkQ (dot (Λ := Λ) v b) = dot v (a n) :=
    ⟨fun i => Finsupp.linearCombination Λ h (x i), fun n v => by simp only [map_dot, Finsupp.apply_linearCombination, e, hx _ _ (z n)]⟩
  exact ⟨fun i => N.subtype (b i), (map_dot ..).symm.trans (congrArg N.subtype (krull Λ (y := 0) fun n => (hb n r).trans (z n))),
    funext fun g => (map_dot ..).symm.trans (congrArg N.subtype (krull Λ fun n => (hb n _).trans (congrFun (e n) g).symm))⟩

theorem presents {χ : G →* Λˣ} {l : Type} [Fintype l] (q : l ≃ k)
    (H : ∀ (M : Type) [AddCommGroup M] [Module Λ M] (n), Sols (M ⧸ pw Λ M n) (fun g => (χ g).1) r u) :
    Presents ((MatRep.ofChar χ).cocycleFam Λ ∅) (.of fun (_ : Unit) i => r (q i)) fun g => .of fun _ i => u g (q i) := by
  intro M _ m m' t
  obtain rfl : m = m' := Module.ext' _ _ fun a x => by
    have e := t.1 a 1 x
    rwa [smul_eq_mul, mul_one, m.one_smul] at e
  have b := bijOn (M := M) H
  have e (v : k → Λ) (a : l → M) : mvec (.of fun (_ : Unit) i => v (q i)) a = fun _ => dot v (a ∘ q.symm) := by ext; simp [mvec, dot, ← q.sum_comp]
  have act (g x) : (MatRep.ofChar χ).tensor M g x = (χ g).1 • x := by
    change mvec (MatRep.ofChar χ g) x = _; ext; simp [mvec, MatRep.ofChar, MatRep.twist, Units.smul_def]
  simp only [e]
  refine ⟨fun a z => ?_, fun a z a' z' e => q.symm.surjective.injective_comp_right
    (b.injOn (congrFun z ()) (congrFun z' ()) (funext fun g => congrFun₂ e g ())), fun h c => ?_⟩
  · have c := b.mapsTo (congrFun z ())
    exact ⟨fun x y => by rw [act]; exact funext fun _ => c.1 x y, c.2.map (LinearMap.pi fun _ : Unit => .id), by simp⟩
  obtain ⟨a, z, e⟩ := b.surjOn (a := (h · ())) ⟨fun x y => by simpa [act] using congrFun (c.mul x y) (), c.cont.map (LinearMap.proj ())⟩
  exact ⟨a ∘ q, by simpa [comp_def, funext_iff] using z, funext₂ fun g _ => by simpa [comp_def] using congrFun e g⟩
end ArtinSoluble.L.Blk.IwAux
