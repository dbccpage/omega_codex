import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.MinimalComplexes
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz
noncomputable section
namespace ArtinAllFields.EF.Sh.FiniteFreeModel
open CategoryTheory IsLocalRing _root_.ArtinAllFields.OperatorCalculus
variable {A : Type} [CommRing A] {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {i j : ℤ} {r : ℕ}

theorem rank_id {f : Y ⟶ Y'} (h : RankAt (.id A) f i r) : ∃ (s : Y.X i ⟶ .of A (Fin r → A)) (t : _ ⟶ Y'.X i), RieszCalculus.CongruentModHomotopy f (s ≫ t) := by
  obtain ⟨a, b, s, t, e⟩ := Mod.rank_one Function.surjective_id h
  rw [Mod.Sm, show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul] at e
  exact ⟨s, t, a, b, sub_eq_zero.1 e⟩

theorem rank_one (h : RankAt (.id A) (𝟙 Y) j r) (e : i = j - 1) : ∃ (a : Y.X j →ₗ[A] Y.X i) (b : Y.X (j + 1) →ₗ[A] Y.X j)
    (s : Y.X j →ₗ[A] Fin r → A) (t : (Fin r → A) →ₗ[A] Y.X j), ∀ y, y - (Y.d i j).hom (a y) - b ((Y.d j _).hom y) = t (s y) := by
  subst e
  obtain ⟨s, t, a, b, e⟩ := rank_id h
  exact ⟨a.hom, b.hom, s.hom, t.hom, fun y => congr(($e).hom y)⟩

variable (Y i) in
structure Top where
  Q : ModuleCat.{0} A
  ff : Module.Free A Q ∧ Module.Finite A Q
  e : Module.End A (Y.X i × Q)
  idem : ∀ v, e (e v) = e v
  fix : ∀ k y, e ((Y.d k i).hom y, 0) = ((Y.d k i).hom y, 0)
  cyc : ∃ ι : Q →ₗ[A] Y.X (i + 1), ∀ v, (Y.d i _).hom (e v).1 = ι (e v).2

def Link (S : Top Y i) (T : Top Y j) : Prop := ∃ (D : Y.X i × S.Q →ₗ[A] Y.X j × T.Q) (σ : Y.X j × T.Q →ₗ[A] Y.X i × S.Q),
  (∀ y, D (y, 0) = ((Y.d i j).hom y, 0)) ∧ (∀ v, D (σ v) = T.e v) ∧ (∀ v, T.e (D v) = D v) ∧ ∀ v, S.e v = v - σ (D v)

theorem step (h : RankAt (.id A) (𝟙 Y) (i + 1) r) (T : Top Y (i + 1)) : ∃ S : Top Y i, Link S T := by
  obtain ⟨a, b, s, t, h⟩ := rank_one (i := i) h (by simp)
  obtain ⟨ι, hι⟩ := T.cyc
  obtain ⟨_, _⟩ := T.ff
  obtain ⟨τ, hτ⟩ : ∃ τ : (Fin r → A) × T.Q →ₗ[A] _, ∀ v, τ v = T.e (t v.1 + b (ι v.2), v.2) :=
    ⟨T.e ∘ₗ (t.coprod (b ∘ₗ ι)).prod (.snd _ _ _), fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Y.X i × (Fin r → A) × T.Q →ₗ[A] Y.X (i + 1) × T.Q, ∀ v, D v = ((Y.d i (i + 1)).hom v.1, 0) + τ v.2 :=
    ⟨((Y.d i (i + 1)).hom.prod 0).coprod τ, fun _ => rfl⟩
  obtain ⟨σ, Dσ⟩ : ∃ σ : Y.X (i + 1) × T.Q →ₗ[A] _, ∀ v, D (σ v) = T.e v := ⟨(a ∘ₗ .fst _ _ _).prod (s.prodMap .id) ∘ₗ T.e, fun v => by
    rw [hD, hτ, ← T.fix, ← map_add, ← T.idem v]
    congr 1; simp [← h, hι]⟩
  have eD (v) : T.e (D v) = D v := by rw [hD, map_add, T.fix, hτ, T.idem]
  have dd (k y) : (Y.d i (i + 1)).hom ((Y.d k i).hom y) = 0 := congr($(Y.d_comp_d k i _).hom y)
  refine ⟨⟨.of A ((Fin r → A) × T.Q), ⟨inferInstance, inferInstance⟩, .id - σ ∘ₗ D, fun v => by simp [Dσ, eD],
    fun k y => by simp [hD, dd, Prod.mk_zero_zero], -(.fst _ _ _ ∘ₗ τ), fun v => ?_⟩, D, σ, by simp [hD], Dσ, eD, fun _ => rfl⟩
  have : D (v - σ (D v)) = 0 := by simp [Dσ, eD]
  rw [hD] at this
  exact eq_neg_of_add_eq_zero_left congr(($this).1)

def down {S : ℤ → Type 1} (b : ℤ) (z : ∀ i > b, S i) (s : ∀ i, S (i + 1) → S i) (i : ℤ) : S i :=
  if h : i > b then z i h else s i (down b z s (i + 1))
termination_by (b + 1 - i).toNat

def htpy {f : Y ⟶ Y} (h : ∀ i j, Y.X j →ₗ[A] Y.X i)
    (e : ∀ i j k, i + 1 = j → j + 1 = k → ∀ y, (f.f j).hom y = h j k ((Y.d j k).hom y) + (Y.d i j).hom (h i j y) + y) : Homotopy f (𝟙 Y) :=
  ⟨fun i j => if j + 1 = i then ModuleCat.ofHom (h j i) else 0, fun _ _ k => if_neg k, fun j => by
    rw [dNext_eq (i' := j + 1) _ rfl, prevD_eq (j' := j - 1) _ (by simp)]
    ext y; simpa using e (j - 1) j _ (by simp) rfl y⟩

theorem parts {M N P Q : ModuleCat.{0} A} (f : M × N →ₗ[A] P × Q) :
    ∃ (a : M →ₗ[A] P) (b : N →ₗ[A] P) (c : M →ₗ[A] Q) (d : N →ₗ[A] Q), ∀ u v, f (u, v) = (a u + b v, c u - d v) :=
  ⟨.fst _ _ _ ∘ₗ f ∘ₗ .inl _ _ _, .fst _ _ _ ∘ₗ f ∘ₗ .inr _ _ _, .snd _ _ _ ∘ₗ f ∘ₗ .inl _ _ _, -(.snd _ _ _ ∘ₗ f ∘ₗ .inr _ _ _),
    fun u v => by simpa [Prod.ext_iff] using f.map_add (u, 0) (0, v)⟩

theorem exists_free (h : ∀ i, ∃ r, RankAt (.id A) (𝟙 Y) i r) {b : ℤ} (bd : ∀ i > b, Subsingleton (Y.X i)) : ∃ P : ArtinAllFields.OperatorCalculus.Cx A,
    (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) ∧ (∃ b, ∀ i > b, Subsingleton (P.X i)) ∧ Nonempty (HomotopyEquiv P Y) := by
  obtain ⟨S, top, l⟩ : ∃ S : ∀ i, Top Y i, (∀ i > b, Subsingleton (S i).Q) ∧ ∀ i j, i + 1 = j → Link (S i) (S j) := by
    choose s hs using fun i => step (h (i + 1)).choose_spec
    have k (i) (hi : i > b) : ∃ T : Top Y i, Subsingleton T.Q :=
      have := bd i hi
      ⟨⟨.of A (Fin 0 → A), ⟨inferInstance, inferInstance⟩, 0, fun _ => rfl, fun _ _ => Subsingleton.elim _ _, 0, by simp⟩,
        (inferInstance : Subsingleton (Fin 0 → A))⟩
    choose z hz using k
    have top (i) (hi : i > b) : Subsingleton (down b z s i).Q := by rw [down, dif_pos hi]; exact hz i hi
    refine ⟨_, top, ?_⟩
    rintro i _ rfl
    by_cases hi : i > b
    · have := bd i hi; have := top i hi; have := bd (i + 1) (by omega); have := top (i + 1) (by omega)
      refine ⟨0, 0, ?_, ?_, ?_, ?_⟩ <;> exact fun _ => Subsingleton.elim _ _
    · rw [down, dif_neg hi]; exact hs _ _
  choose! D σ Dy Dσ eD σD using l
  choose d₀ ι c₀ δ hD using fun i j => parts (D i j)
  choose H m π K hσ using fun i j => parts (σ i j)
  replace hD {i j} (e : i + 1 = j) (u v) : D i j (u, v) = ((Y.d i j).hom u + ι i j v, -δ i j v) := by
    simpa [Dy i j e, hD i j 0] using (D i j).map_add (u, 0) (0, v)
  have key {i j k} (j' k' i') (a : i + 1 = j) (b : j + 1 = k) (e : j = j') (e' : k = k') (e'' : i = i') (y q) :
      δ j k (δ i j q) = 0 ∧ (Y.d j' k').hom (ι i j' q) = ι j k' (δ i j q) ∧ δ i j (π i j' y) = π j k' ((Y.d j' k').hom y) ∧
      π i j' (ι i j' q) = -K i j (δ i j q) + δ (i - 1) i (-K _ i q) + q ∧
      ι i j' (π i j' y) = -H j' k' ((Y.d j' k').hom y) + (Y.d i' j').hom (-H i' j' y) + y := by
    subst e e' e''
    have h₁ : D j k (D i j (0, q)) = 0 := by rw [← eD i j a, σD j k b, map_sub, Dσ j k b, eD j k b, sub_self]
    have h₂ := (Dσ i j a (y, 0)).trans (σD j k b _)
    have h₃ := (Dσ _ i (sub_add_cancel i 1) (0, q)).trans (σD i j a _)
    simp only [hD a, hD b, hD (sub_add_cancel i 1), hσ, map_zero, map_neg, map_sub, zero_add, add_zero, neg_zero, Prod.mk_sub_mk, Prod.mk_eq_zero,
      Prod.mk.injEq] at h₁ h₂ h₃ ⊢
    exact ⟨by simpa using h₁.2, by linear_combination (norm := abel) h₁.1, by linear_combination (norm := abel) -h₂.2,
      by linear_combination (norm := abel) h₃.2, by linear_combination (norm := abel) h₂.1⟩
  have ex {M N : ModuleCat.{0} A} {f g : M ⟶ N} (h : ∀ y, f.hom y = g.hom y) : f = g := ModuleCat.hom_ext (LinearMap.ext h)
  have k {i j} (e : i + 1 = j) := key (i := i - 1) (j := j - 1) (k := j + 1 - 1) i j _ (by omega) (by omega) (by omega) (by omega) rfl
  refine ⟨⟨fun i => (S (i - 1)).Q, fun i j => if i + 1 = j then ModuleCat.ofHom (δ _ _) else 0, fun _ _ h => if_neg h, ?_⟩, fun i => (S _).ff,
    ⟨b + 1, fun i h => top _ (by omega)⟩, ⟨⟨⟨fun i => ModuleCat.ofHom (ι _ i), ?_⟩, ⟨fun i => ModuleCat.ofHom (π _ i), ?_⟩,
      htpy (fun i j => -K (i - 1) (j - 1)) ?_, htpy (fun i j => -H i j) ?_⟩⟩⟩
  · rintro i j _ (a : i + 1 = j) rfl
    rw [if_pos a, if_pos rfl]; exact ex fun q => (k a 0 q).1
  · rintro i j (a : i + 1 = j)
    simp only [if_pos a]; exact ex fun q => (k a 0 q).2.1
  · rintro i j (a : i + 1 = j)
    simp only [if_pos a]; exact ex fun y => (k a y 0).2.2.1
  · intro i j l a b q
    obtain rfl : i = j - 1 := by omega
    simp only [if_pos a, if_pos b]; exact (k b 0 q).2.2.2.1
  · intro i j l a b y
    obtain rfl : i = j - 1 := by omega
    exact (k b y 0).2.2.2.2

open Polynomial in
theorem exists_monic {M : Type} [AddCommGroup M] [Module A M] [IsNoetherian A M] (L : A[X] →ₗ[A] M) : ∃ Q : A[X], Q.Monic ∧ L Q = 0 := by
  obtain ⟨n, h⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› ⟨fun n => (degreeLT A n).map L, fun _ _ h => Submodule.map_mono (degreeLT_mono h)⟩
  obtain ⟨q, m, e⟩ := (h _ n.le_succ).ge ⟨X ^ n, mem_degreeLT.2 ((degree_X_pow_le n).trans_lt (Nat.cast_lt.2 n.lt_succ_self)), rfl⟩
  exact ⟨_, monic_X_pow_sub (mem_degreeLT.1 m), by rw [map_sub, e, sub_self]⟩

variable [IsLocalRing A]

theorem finrank_le [Module.Finite A (Y.X i)] (m : ArtinAllFields.OperatorCalculus.Minimal Y) (h : RankAt (.id A) (𝟙 Y) i r) : Module.finrank A (Y.X i) ≤ r := by
  obtain ⟨a, b, s, t, h⟩ := rank_one h rfl
  have : LinearMap.range t = ⊤ := top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun y _ =>
    Submodule.mem_sup.2 ⟨_, ⟨s y, rfl⟩, _, add_mem (m _ _ ⟨a y, rfl⟩) (Mod.Sm.map (m _ _ ⟨y, rfl⟩) b), by rw [← h]; abel⟩)
  have k := t.finrank_range_le
  rw [this] at k; simpa using k

theorem exists_outer {M N : ModuleCat.{0} A} [Module.Finite A M] [Module.Free A M] [Module.Free A N] (d : M →ₗ[A] N) :
    ∃ h : N →ₗ[A] M, (∀ y, h (d (h y)) = h y) ∧ ∀ y, Mod.Sm (maximalIdeal A) (d (y - h (d y))) := by
  obtain ⟨P, _, π, hπ⟩ : ∃ (P : ModuleCat.{0} A) (_ : IsNoetherian A P) (π : M →ₗ[A] P), ∀ y, π y = 0 → ∀ l : M →ₗ[A] A, l y ∈ maximalIdeal A := by
    let b := Module.finBasis A M
    have : IsSimpleModule A (A ⧸ maximalIdeal A) := isSimpleModule_iff_isCoatom.2 (maximalIdeal.isMaximal A).out
    refine ⟨.of A (Fin (Module.finrank A M) → A ⧸ maximalIdeal A), inferInstance, .pi fun k => (maximalIdeal A).mkQ ∘ₗ b.coord k, fun y e l => ?_⟩
    rw [← b.sum_repr y, map_sum]
    exact sum_mem fun k _ => by rw [map_smul]; exact Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun e k))
  obtain ⟨_, ⟨h, e, rfl⟩, mx⟩ := (set_has_maximal_iff_noetherian.2 ‹_›)
    {P | ∃ h : N →ₗ[A] M, (∀ y, h (d (h y)) = h y) ∧ LinearMap.range (π ∘ₗ h) = P} ⟨_, 0, by simp, rfl⟩
  refine ⟨h, e, fun y => ?_⟩
  have z : h (d (y - h (d y))) = 0 := by simp [e]
  generalize y - h (d y) = y at z
  let b := Module.Free.chooseBasis A N
  rw [← b.linearCombination_repr (d y), Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (fun u => ?_) trivial
  obtain ⟨l, hl⟩ : ∃ l : N →ₗ[A] A, l (d y) = 1 := u.exists_left_inv.elim fun c h => ⟨c • b.coord k, h⟩
  refine mx _ ⟨h + (l - l ∘ₗ d ∘ₗ h).smulRight y, fun n => by simp [e, z, hl], rfl⟩ (lt_of_le_not_ge ?_ fun le => ?_)
  · rintro _ ⟨n, rfl⟩
    exact ⟨d (h n), by simp [e]⟩
  · obtain ⟨n, k⟩ := @le (π y) ⟨d y, by simp [z, hl]⟩
    simpa [e, z, hl] using hπ (y - h n) (by simp [← k]) ((l - l ∘ₗ d ∘ₗ h) ∘ₗ d)

open HomologicalComplex in
theorem exists_min (P : ArtinAllFields.OperatorCalculus.Cx A) [∀ i, Module.Free A (P.X i)] [∀ i, Module.Finite A (P.X i)] :
    ∃ Q : ArtinAllFields.OperatorCalculus.Cx A, ArtinAllFields.OperatorCalculus.Minimal Q ∧ (∀ i, Module.Free A (Q.X i) ∧ Module.Finite A (Q.X i)) ∧ Nonempty (HomotopyEquiv Q P) := by
  choose h e sm using fun i j => exists_outer (P.d j i).hom
  have dd (i j k y) : (P.d j k).hom ((P.d i j).hom y) = 0 := congr($(P.d_comp_d i j k).hom y)
  obtain ⟨w, hw, wf⟩ : ∃ w : P ⟶ P, (Mod.ho A).map w = 𝟙 _ ∧
      ∀ i y, (w.f i).hom y = y - (h (i + 1) i ((P.d _ _).hom y) + (P.d _ _).hom (h i (i - 1) y)) :=
    ⟨𝟙 P - Mod.bd fun i j => ModuleCat.ofHom (h i j), by simp, by simp [Mod.bd_f]⟩
  have cube : w ≫ w ≫ w = w ≫ w := hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun y => by simp [wf, dd, e])
  obtain ⟨Q, a, b, ab, ba⟩ := IsIdempotentComplete.idempotents_split P (w ≫ w) (by simp [cube])
  refine ⟨Q, fun i j => ?_, fun i => Mod.free_of_retract (a.f i) (b.f i) congr($(ab).f i),
    ⟨⟨a, b, .ofEq ab, HomotopyCategory.homotopyOfEq _ _ (by simp [ba, hw])⟩⟩⟩
  by_cases r : i + 1 = j
  swap
  · simp [Q.shape i j r]
  subst r
  have : Q.d i (i + 1) = (a ≫ w ≫ w).f i ≫ P.d i (i + 1) ≫ b.f _ := by
    rw [← b.comm, ← comp_f_assoc, ← ba, reassoc_of% ab, ab, id_f, Category.id_comp]
  have k (y) : Mod.Sm (maximalIdeal A) ((P.d i (i + 1)).hom ((w.f i).hom y)) := by simpa [wf, dd] using sm (i + 1) i y
  rw [this]
  rintro _ ⟨y, rfl⟩
  exact (k _).map (b.f _).hom

end ArtinAllFields.EF.Sh.FiniteFreeModel
