import Gln.GaussianModel.Arakelov.GradedModules.SieveApproximation

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open QuaternionForms (Gauge)
open scoped ENNReal

section
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r m : ℕ} {x : 𝒜.Axes r} {a b : G} {S T : 𝒜.Mod Λ} {W : Set G}

structure Stable (𝒦 : Set (𝒜.Mod Λ)) : Prop where
  pi {ι : Type} [Finite ι] {U : ι → 𝒜.Mod Λ} : (∀ i, U i ∈ 𝒦) → Mod.pi U ∈ 𝒦
  twist {U} (e : G) : U ∈ 𝒦 → U.twist e ∈ 𝒦
  sub {U V} (φ : Hom U V) : (∀ a, Injective (φ a)) → V ∈ 𝒦 → U ∈ 𝒦
  quot {U V} (φ : Hom U V) : (∀ a, Surjective (φ a)) → U ∈ 𝒦 → V ∈ 𝒦

namespace Stable
variable {𝒦 : Set (𝒜.Mod Λ)} (h : Stable 𝒦) (k : T ∈ 𝒦)
include h k

theorem mod (I : T.Sub) : I.mod ∈ 𝒦 := h.sub I.incl (I.short · |>.injective) k

theorem quotient (I : T.Sub) : I.quot ∈ 𝒦 := h.quot I.proj (I.short · |>.surjective) k

theorem prod (j : S ∈ 𝒦) : T.prod S ∈ 𝒦 := h.quot (.prod (.eval (cond · T S) true) (.eval (cond · T S) false))
  (fun _ z => ⟨fun | true => z.1 | false => z.2, rfl⟩) (h.pi (Bool.forall_bool.2 ⟨j, k⟩))

theorem chains : x.chains m T ∈ 𝒦 := h.sub (V := .pi fun V : Finset (Fin (r + 1)) => T.twist (#V • m • x.unit))
  ⟨fun _ => .pi fun V => T.act _ _ 1 ∘ₗ .proj V, fun _ _ _ _ => funext fun _ => (T.act_one_act (add_comm ..) _).trans (T.act_act_one (add_comm ..) _).symm⟩
  (fun _ _ _ e => funext fun V => (T.bijective_act_one (add_comm ..)).1 (congrFun e V)) (h.pi fun _ => h.twist _ k)

end Stable

variable (μ : Gauge Λ) {f : A}

variable (T a b f) in
abbrev rank := μ (T.act a b f).range ⊥

theorem sum_le_pow {f : Finset (Fin r) → ℝ≥0∞} {ε} (h : ∀ V, f V ≤ ε) : ∑ V, f V ≤ 2 ^ r * ε := by simpa using sum_le_card_nsmul univ f ε (by simpa)

theorem rank_one : rank a a T μ 1 = T.length μ a := congrArg (μ · ⊥) (LinearMap.range_eq_top.2 (T.bijective_act_one rfl).2)

theorem rank_mod (I : T.Sub) : rank a b I.mod μ f = μ ((I a).map (T.act a b f)) ⊥ := by
  rw [rank, ← μ.map_eq (I b).injective_subtype, ← LinearMap.range_comp, Submodule.map_bot]; exact congrArg (μ · ⊥) (LinearMap.range_domRestrict (I a) (T.act a b f))

theorem rank_mod_le (I : T.Sub) : rank a b I.mod μ f ≤ rank a b T μ f := (rank_mod ..).trans_le (μ.mono_left LinearMap.map_le_range)

theorem rank_quot (I : T.Sub) : rank a b I.quot μ f ≤ μ (T.act a b f).range (I b) :=
  μ.le_of_onto (I b).mkQ (by rintro _ ⟨⟨z⟩, rfl⟩; exact ⟨_, ⟨z, rfl⟩, rfl⟩) (by simp)

theorem rank_prod : rank a b (S.prod T) μ f = rank a b S μ f + rank a b T μ f := by simp [← μ.prod, rank]

theorem rank_chains : rank a b (x.chains m T) μ f ≤ ∑ V, rank (x.jump m a V) (x.jump m b V) T μ f :=
  (μ.pi ..).le.trans' (μ.mono (fun _ ⟨z, e⟩ V _ => ⟨z V, congrFun e V⟩) (by simp))

theorem short_map {I : S.Sub} {J : T.Sub} (φ : S.Hom T) (l : I.map φ ≤ J) (onto : J a ≤ I.map φ a) :
    Short (Sub.inclusion (inf_le_left (b := φ.ker))) (J.lift (φ.comp I.incl) fun a m => l a ⟨_, m.2, rfl⟩) a :=
  ⟨Submodule.inclusion_injective inf_le_left, fun z => ⟨fun e => ⟨⟨z, z.2, congrArg Subtype.val e⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ Subtype.ext y.2.2⟩,
    fun z => have ⟨y, k, e⟩ := onto z.2; ⟨⟨y, k⟩, Subtype.ext e⟩⟩

variable (x m) in
structure IsKernel (φ : S.Hom T) (B : S.Sub) (a : G) : Prop where
  injective : Injective (x.raise m S a) ∧ Injective (x.raise m T a)
  vanishes (k) : x.Vanishes m S k a ∧ x.Vanishes m T k a
  link : ∀ z ∈ x.term m S 1 a, x.chainMap m φ a z = 0 → (∀ V, x.diff m S a z V ∈ B _) → ∀ j, z {j} ∈ B _

theorem exists_cokernel (φ : S.Hom T) {B : S.Sub} (le : B ≤ φ.ker) {W' : Set G} (h : ∀ a ∈ W', IsKernel m x φ B a) (sub : ∀ a ∈ W, ∀ V, x.from a V ∈ W')
    (s : (x.cycles m S 1).mod.Regular x W) (t : (x.cycles m T 1).mod.Regular x W) (u : (x.term m B.mod 1).mod.Regular x W) (v : (x.cycles m B.mod 2).mod.Regular x W) :
    ∃ I ≥ φ.range, I.quot.Regular x W ∧ ∀ μ : Gauge Λ, ∀ a ∈ W',
      μ ⊤ (φ a).range + μ (x.term m B.mod 1 a) ⊥ = μ (φ a).ker ⊥ + (μ ⊤ (I a) + μ (x.cycles m B.mod 2 a) ⊥) := by
  let ι := x.chainMap m B.incl
  let f := x.chainMap m φ
  let K := (x.term m B.mod 1).map ι
  let Z := (x.cycles m B.mod 2).map ι
  let D := x.term m S 1 ⊓ Z.comap (x.diff m S)
  have inj (a) : Injective (ι a) := fun _ _ e => funext fun U => Subtype.ext (congrFun e U)
  have fι (a z) : f a (ι a z) = 0 := funext fun V => le _ (z V).2
  have reg {I : Mod.Sub _} (k : I.mod.Regular x W) : (I.map ι).mod.Regular x W :=
    (Regular.map ι le_rfl (fun _ _ _ => le_rfl) k).1 (regular_zero fun a => subsingleton_of_forall_eq 0 fun z => Subtype.ext (inj a z.2.2))
  have zd : x.cycles m S 1 ≤ D := fun a z k => ⟨k.1, LinearMap.ker_le_comap _ k.2⟩
  have dz : D ⊓ (x.diff m S).ker = x.cycles m S 1 := le_antisymm (inf_le_inf_right _ inf_le_left) (le_inf zd inf_le_right)
  have into : D.map (x.diff m S) ≤ Z := fun _ => Submodule.map_le_iff_le_comap.2 inf_le_right
  have onto (a) (i : a ∈ W') : Z a ≤ D.map (x.diff m S) a := by
    rintro _ ⟨z, k, rfl⟩
    obtain ⟨y, t, e⟩ := ((h a i).vanishes 1).1 _ (chainMap_cycles B.incl k)
    exact ⟨y, ⟨t, z, k, e.symm⟩, e⟩
  have kd : K ≤ D ⊓ f.ker := by rintro a _ ⟨z, k, rfl⟩; exact ⟨⟨chainMap_mem _ k, _, diff_mem k, (diff_chainMap ..).symm⟩, fι ..⟩
  have dk (a) (i : a ∈ W') : (D ⊓ f.ker) a ≤ K a := fun z ⟨⟨t, y, _, e⟩, k⟩ => exists_lift B.incl t fun V c => by
    obtain ⟨j, rfl⟩ := card_eq_one.1 c
    exact ⟨⟨_, (h a i).link z t k (fun V => e ▸ (y V).2) j⟩, rfl⟩
  have fd : D.map f ≤ x.cycles m T 1 := by rintro a _ ⟨z, ⟨t, y, -, e⟩, rfl⟩; exact ⟨chainMap_mem _ t, (diff_chainMap ..).trans (e ▸ fι ..)⟩
  have rd : D.mod.Regular x W := .middle (fun a i V => short_map _ into (onto _ (sub a i V))) (dz ▸ s) (reg v)
  have rf := (Regular.map f le_rfl (fun _ _ _ => le_rfl) rd).1 <| (Regular.congr (Sub.inclusion kd) fun a i V =>
    ⟨Submodule.inclusion_injective (kd _), fun z => ⟨⟨z, dk _ (sub a i V) z.2⟩, rfl⟩⟩).1 (reg u)
  have range {U : 𝒜.Mod Λ} {a} (k : x.Vanishes m U 0 a) : (x.raise m U a).range = x.cycles m U 1 a := le_antisymm (fun _ ⟨z, e⟩ => e ▸ raise_mem z) fun _ => k.raise
  let I := (D.map f).comap (x.raise m T)
  refine ⟨I, by rintro a _ ⟨z, rfl⟩; exact ⟨_, zd a (raise_mem z), (raise_map ..).symm⟩, ?_, fun μ a i => ?_⟩
  · refine (Regular.congr (I.desc (((D.map f).comap (x.cycles m T 1).incl).proj.comp (x.toCycles m T)) fun a z k => (Submodule.Quotient.mk_eq_zero _ (x := x.toCycles m T a z)).2 k) fun a i V =>
      ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩).2 (t.layer rf fd)
    · rintro ⟨z⟩ e; exact (Submodule.Quotient.mk_eq_zero (I _)).2 ((Submodule.Quotient.mk_eq_zero _ (x := x.toCycles m T _ z)).1 e :)
    · rintro ⟨z, k⟩; obtain ⟨y, rfl⟩ := ((h _ (sub a i V)).vanishes 0).2.raise k; exact ⟨I.proj _ y, rfl⟩
  obtain ⟨⟨i₁, i₂⟩, van, -⟩ := h a i
  have comm : x.raise m T a ∘ₗ φ a = f a ∘ₗ x.raise m S a := LinearMap.ext (raise_map φ)
  have e₁ : μ ⊤ (φ a).range = μ ⊤ (I a) + μ (D a) (x.cycles m S 1 a ⊔ (f a).ker) := by
    rw [← μ.map_eq i₂, ← LinearMap.range_comp, comm, LinearMap.range_comp, Submodule.map_top, ← μ.map_map, Sub.comap_obj, ← μ.range_left,
      range (van 0).1, range (van 0).2]
    exact (μ.add_of_le (fd a) (Submodule.map_mono (zd a))).symm
  have e₂ : μ (x.term m B.mod 1 a) ⊥ = μ (D a ⊓ (f a).ker) (x.cycles m S 1 a) + μ (φ a).ker ⊥ := by
    rw [← μ.map_eq (inj a), ← μ.map_eq i₁, ← (φ a).ker_comp_of_ker_eq_bot (LinearMap.ker_eq_bot.2 i₂), comm, LinearMap.ker_comp, Submodule.map_comap_eq,
      range (van 0).1, Submodule.map_bot, Submodule.map_bot]
    have := μ.inf_right (D a ⊓ (f a).ker) (x.cycles m S 1 a) ⊥
    rw [inf_bot_eq, inf_right_comm, inf_eq_right.2 (zd a)] at this
    exact (congrArg (μ · ⊥) ((kd a).antisymm (dk a i))).trans this
  have e₃ : μ (x.cycles m B.mod 2 a) ⊥ = μ (D a ⊓ (f a).ker) (x.cycles m S 1 a) + μ (D a) (x.cycles m S 1 a ⊔ (f a).ker) := by
    rw [sup_comm, ← μ.self_inf (D a), ← inf_sup_assoc_of_le _ (zd a), ← μ.sup_left, sup_eq_right.2 inf_le_left, ← dz, Sub.inf_obj D, μ.self_inf, ← μ.map_eq (inj a),
      Submodule.map_bot]
    exact (congrArg (μ · ⊥) ((onto a i).antisymm (into a))).trans (μ.map_bot ..)
  rw [e₁, e₂, e₃]; ring
end

theorem exists_two (r c w : ℕ) : ∃ n C : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r} {S T : 𝒜.Mod Λ} (φ : S.Hom T),
    x.IsHereditary c n → S.Regular x (x.ball n) → T.Regular x (x.ball n) → ∃ P Q : 𝒜.Mod Λ,
    (∀ μ : Gauge Λ, ∀ a ∈ x.ball w, μ ⊤ (φ a).range + P.length μ a = μ (φ a).ker ⊥ + Q.length μ a) ∧ ∀ U ∈ [P, Q], U.Regular x (x.ball w) ∧
    (∀ 𝒦, Stable 𝒦 → S ∈ 𝒦 → T ∈ 𝒦 → U ∈ 𝒦) ∧ ∀ (μ : Gauge Λ) a e f, rank (a - e) a U μ f ≤
      C * ⨆ b ∈ x.near n {a}, μ ((φ (b - e)).ker.map (S.act _ b f)) ⊥ + μ (T.act (b - e) b f).range (φ b).range := by
  obtain ⟨p, _⟩ : ∃ p : ℕ, p = w + r + 1 + c := ⟨_, rfl⟩
  obtain ⟨m, _⟩ : ∃ m : ℕ, m = p + w + slack r c := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (r + 1) * m := ⟨_, rfl⟩
  obtain ⟨h, _⟩ : ∃ h : ℕ, h = p + M + m := ⟨_, rfl⟩
  obtain ⟨t, _, n, -, zone⟩ := exists_zone r c p h (-w) (by omega)
  have pos : 0 < m := by omega
  have : (M : ℤ) = (r + 1) * m := mod_cast hM
  have mul {i} (u : 1 ≤ i) : m ≤ i * m ∧ (i ≤ r + 1 → i * m ≤ M) ∧ (i ≤ r + 2 → i * m ≤ M + m) := ⟨by nlinarith, fun _ => by nlinarith, fun _ => by nlinarith⟩
  refine ⟨n + h, 1 + 2 ^ (r + 1), fun {G A Λ _ _ _ 𝒜 x S T} φ H s u => ?_⟩
  obtain ⟨Z, F, -⟩ := zone H s (by omega)
  obtain ⟨-, F', -⟩ := zone H u (by omega)
  let C := whole x p h t S ⊓ (Sieve.within x p h ⊥).comap (φ.cofree _)
  have le : C ≤ whole x p h t S := fun _ _ k => (Sieve.has_inf.1 k).1
  let B := C.sub ⊓ φ.ker
  have bij {a} (i) := F.bijective (a := a) le (inf_le_left (b := φ.ker)) i <| le_inf le_rfl fun z ⟨P, ψ, y, k, e⟩ => (F' a i).1 <| by
    rw [← φ.toCofree, ← e, map_zero]
    exact cofree_eq_zero fun b j f _ => (((φ.cofree _).forget.comp ψ).comm a b f y).symm.trans ((Sieve.has_inf.1 k).2.2 b (have := Z.le; climb j 0) _)
  have reg : B.mod.Regular x (x.window p (h - c - r - 1)) := (Regular.congr _ fun _ i V => have := card_le V; bij (move i #V)).2 (C.regular_image Z)
  have sub (a) (i : a ∈ x.ball w) (V) : x.from a V ∈ x.window (-w) (p - c) := have := card_le V; move i #V
  have van {U : 𝒜.Mod Λ} (u : U.Regular x (x.ball (n + h))) {a} (i : a ∈ x.window (-w) (p - c)) (k) : x.Vanishes m U k a := vanishes u pos fun q _ => move i q
  have cyc {U : 𝒜.Mod Λ} (u) := regular_cycles (T := U) (k := 1) u (fun a (i : a ∈ x.ball w) k o _ => have := mul o; move i (k * m : ℕ) (by module))
    fun a i V k _ => van u (sub a i V) k
  have r₁ : (x.term m B.mod 1).mod.Regular x (x.ball w) := regular_term reg fun a i => move i m (by module)
  have r₂ : (x.cycles m B.mod 2).mod.Regular x (x.ball w) := regular_cycles reg (fun a i k o _ => have := @mul k (by omega); move i (k * m : ℕ) (by module))
    fun a i V k o => (lt_or_ge r k).elim vanishes_top fun _ => (Vanishes.congr _ fun j _ _ => have := @mul j (by omega)
      bij (move (sub a i V) (j * m : ℕ) (by module))).2 (C.vanishes_two Z (by omega) (widen (sub a i V)) o)
  obtain ⟨I, ge, r₃, eq⟩ := exists_cokernel φ (B := B) inf_le_right (fun a i =>
    ⟨⟨injective_raise s pos fun q _ => move i q, injective_raise u pos fun q _ => move i q⟩, fun k => ⟨van s i k, van u i k⟩, fun z o k d j =>
      ⟨Sieve.link Z _ _ _ pos (by omega) i (g := x.chainMap m (S.toCofree _) a z) (fun V => (em (#V = 1)).elim
        (fun e => (F _ (move i m (by simp [e]))).2.ge ⟨_, rfl⟩) fun e => Set.mem_of_eq_of_mem (chainMap_mem _ o V e) (Submodule.zero_mem _))
        (fun V => by rw [chainMap_apply, φ.toCofree, show φ _ (z V) = 0 from congrFun k V, map_zero]; exact zero_mem _)
        (fun V => by rw [diff_chainMap]; exact (d V).1) j, congrFun k _⟩⟩) sub (cyc s) (cyc u) r₁ r₂
  have kb : B ≤ φ.ker := inf_le_right
  clear bij; clear_value B
  refine ⟨(x.term m B.mod 1).mod, I.quot.prod (x.cycles m B.mod 2).mod, fun μ a i => ?_, ?_⟩
  · rw [(short_prod ..).length, Sub.length_mod, Sub.length_mod, Sub.length_quot, eq μ a (widen i)]
  have key (μ : Gauge Λ) (a e f) (J : (x.chains m B.mod).Sub) : rank (a - e) a J.mod μ f ≤
      2 ^ (r + 1) * ⨆ b ∈ x.near (n + h) {a}, μ ((φ (b - e)).ker.map (S.act _ b f)) ⊥ + μ (T.act (b - e) b f).range (φ b).range := by
    refine (rank_mod_le ..).trans ((rank_chains μ).trans (sum_le_pow fun V => ?_))
    have : #V * m ≤ M := by grw [card_le V, hM]
    rw [rank_mod, show x.jump m (a - e) V = x.jump m a V - e from sub_add_eq_add_sub ..]
    exact le_iSup₂_of_le (x.jump m a V) (mem_near (Set.mem_singleton a) (#V * m : ℕ) (by module)) (le_add_right (μ.mono_left (Submodule.map_mono (kb _))))
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; push_cast; simp only [one_add_mul]
  exact ⟨⟨r₁, fun _ k s _ => k.mod (k.chains (k.mod s _)) _, fun _ _ _ _ => le_add_left (key ..)⟩, r₃.prod r₂,
    fun _ k s t => k.prod (k.quotient t _) (k.mod (k.chains (k.mod s _)) _), fun μ a _ _ => (rank_prod μ).trans_le (add_le_add
      (le_iSup₂_of_le a (mem_near (Set.mem_singleton a) 0) (le_add_left ((rank_quot ..).trans (μ.anti_right (ge a))))) (key ..))⟩

end Arakelov.Layers.Inner
