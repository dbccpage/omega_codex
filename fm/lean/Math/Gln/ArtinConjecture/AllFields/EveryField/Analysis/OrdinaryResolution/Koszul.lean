import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
noncomputable section
namespace ArtinAllFields.EF.An.OrdinaryResolution
open CategoryTheory Sh CochainComplex KosBC Function
variable {R G ι : Type} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι] {c : ι → R} {l : List ι} {u v : R} {a : ι}

section
variable {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] (T : (ι → ℕ) → Module.End R M) {x : M} {Q : Submodule R M}

structure IsPow : Prop where
  zero : ∀ x, T 0 x = x
  add : ∀ n m x, T (n + m) x = T m (T n x)

variable (c l) in
def rel : Submodule R M := ⨆ a ∈ l, LinearMap.range (c a • (T (Pi.single a 1) - 1))

structure Graded (Y : (ι → ℕ) → Submodule R M) : Prop extends IsPow T where
  mem : ∀ {n x} m, x ∈ Y n → T m x ∈ Y (n + m)
  cut : ∀ a k, ∃ C : Module.End R M, ∀ {n x}, x ∈ Y n → C x = if n a < k then x else 0
  far : ∀ x, ∃ n, T n x ∈ ⨆ m, Y m

variable {T}

theorem rel_le : rel c l T ≤ Q ↔ ∀ a ∈ l, ∀ x, c a • (T (Pi.single a 1) x - x) ∈ Q := iSup₂_le_iff.trans (forall₂_congr fun _ _ => Set.range_subset_iff)

theorem mem_cons : x ∈ rel c (a :: l) T ↔ ∃ y, x - c a • (T (Pi.single a 1) y - y) ∈ rel c l T := by
  rw [show rel c (a :: l) T = LinearMap.range (c a • (T (Pi.single a 1) - 1)) ⊔ rel c l T by simp [rel, iSup_or, iSup_sup_eq]]
  simp [Submodule.mem_sup, ← eq_sub_iff_add_eq']

theorem mem_one (h : a ∈ l) (x) : T (Pi.single a 1) x - x ∈ rel 1 l T := by simpa using (rel_le (c := 1) (T := T)).1 le_rfl a h x

theorem rel_smul (d : ∀ a, c a ∣ u) (h : x ∈ rel 1 l T) : u • x ∈ rel c l T := (rel_le (Q := (rel c l T).comap (u • LinearMap.id (R := R) (M := M)))).2 (fun a m x => by
  obtain ⟨k, e⟩ := d a
  simpa [e, mul_smul, smul_sub] using (rel_le (c := c) (T := T)).1 le_rfl a m (k • x)) h

theorem IsPow.comm (h : IsPow T) (n m x) : T n (T m x) = T m (T n x) := by rw [← h.add, add_comm, h.add]

theorem IsPow.sub_mem (h : IsPow T) (k : ∀ a n, T (Pi.single a 1) (T n x) - T n x ∈ Q) (n) : T n x - x ∈ Q := by
  let S : AddSubmonoid (ι → ℕ) := ⟨⟨{n | ∀ m, T n (T m x) - T m x ∈ Q}, fun {n _} a b m => by simpa [h.add] using Q.add_mem (b (m + n)) (a m)⟩, by simp [h.zero]⟩
  have : n ∈ S := pi_eq_sum_univ' n ▸ S.sum_mem fun a _ => S.nsmul_mem (k a) _
  simpa only [h.zero] using this 0

namespace Graded
open Filter
variable {Y : (ι → ℕ) → Submodule R M} (h : Graded T Y)
include h

theorem ev (x) : ∀ᶠ n in atTop, T n x ∈ ⨆ m, Y m := eventually_atTop.2 <| (h.far x).imp fun n k m le => by
  obtain ⟨m, rfl⟩ := exists_add_of_le le
  rw [h.add]
  exact (iSup_le fun n _ k => le_iSup Y _ (h.mem m k) : iSup Y ≤ (iSup Y).comap (T m)) k

theorem reg (na : a ∉ l) (m : T (Pi.single a 1) x - x ∈ rel c l T) : ∃ n, T n x ∈ rel 1 l T := by
  choose C hC using h.cut a
  have cm (k n) {x} (m : x ∈ ⨆ m, Y m) : C (k + n a) (T n x) = T n (C k x) :=
    (iSup_le fun m x k => by simp [hC _ k, hC _ (h.mem n k), apply_ite (T n)] : iSup Y ≤ LinearMap.eqLocus (C (k + n a) ∘ₗ T n) (T n ∘ₗ C k)) m
  have lim {x} (m : x ∈ ⨆ m, Y m) : ∀ᶠ k in atTop, C k x = x := by
    induction m using Submodule.iSup_induction' with
    | mem n x m => exact (eventually_gt_atTop (n a)).mono fun k l => by rw [hC _ m, if_pos l]
    | zero => simp
    | add _ _ _ _ a b => exact (a.and b).mono fun _ h => by simp [h]
  let Q : Submodule R M := ⟨⟨⟨{x | ∀ᶠ n in atTop, ∀ k, C k (T n x) ∈ rel 1 l T}, fun a b => (Eventually.and a b).mono fun _ h k => by simpa using add_mem (h.1 k) (h.2 k)⟩, by simp⟩,
    fun r _ a => Eventually.mono a fun _ h k => by simpa using Submodule.smul_mem _ r (h k)⟩
  have le : rel c l T ≤ Q := rel_le.2 fun b m x => Q.smul_mem _ <| (h.ev x).mono fun n e k => by
    have := cm k (Pi.single b 1) e
    rw [Pi.single_eq_of_ne' (ne_of_mem_of_not_mem m na), add_zero] at this
    rw [map_sub, map_sub, h.comm, this]; exact mem_one m _
  obtain ⟨n, e, q⟩ := ((h.ev x).and (le m)).exists
  obtain ⟨k, z⟩ := (lim e).exists
  refine ⟨n, z ▸ ?_⟩
  clear z
  induction k with
  | zero => rw [show C 0 (T n x) = 0 from (iSup_le fun m x k => hC _ k : iSup Y ≤ LinearMap.ker (C 0)) e]; exact zero_mem _
  | succ k ih =>
    convert _root_.sub_mem ((rel_le (Q := (rel 1 l T).comap (T (Pi.single a 1)))).2
      (fun b m x => by simpa [h.comm (Pi.single a 1) (Pi.single b 1)] using mem_one (T := T) m (T (Pi.single a 1) x)) ih |> Submodule.mem_comap.1) (q (k + 1))
    simp [← cm _ _ e, h.comm n]

theorem ker (Φ : M →ₗ[R] P) (inv : ∀ n x, Φ (T n x) = Φ x) (inj : ∀ n, ∀ x ∈ Y n, Φ x = 0 → ∃ m, u • T m x = 0) (all : ∀ a, a ∈ l) (z : Φ x = 0) :
    u • x ∈ rel 1 l T := by
  have q (n x) : (rel 1 l T).mkQ (T n x) = (rel 1 l T).mkQ x := (Submodule.Quotient.eq _).2 (h.sub_mem (fun a _ => mem_one (all a) _) n)
  rw [← (rel 1 l T).ker_mkQ]
  generalize (rel 1 l T).mkQ = π at q
  have key {x} (m : x ∈ ⨆ m, Y m) : ∃ n, ∃ y ∈ Y n, Φ y = Φ x ∧ π y = π x := by
    induction m using Submodule.iSup_induction' with
    | mem n x m => exact ⟨n, x, m, rfl, rfl⟩
    | zero => exact ⟨0, 0, zero_mem _, rfl, rfl⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨n, x, a, e⟩, m, y, b, f⟩ := And.intro a b
      exact ⟨_, T m x + T n y, add_mem (h.mem m a) (add_comm m n ▸ h.mem n b), by simp [inv, q, e, f]⟩
  obtain ⟨n, y, m, e, f⟩ := key (h.far x).choose_spec
  obtain ⟨m, k⟩ := inj n y m (by rw [e, inv, z])
  simpa [q, f] using congrArg π k
end Graded
end

theorem dd (C : RepCochainComplex R G) (i j k x) : (C.d j k).hom ((C.d i j).hom x) = 0 := ap (C.d_comp_d i j k) x
theorem df {C D : RepCochainComplex R G} (f : C ⟶ D) (i j x) : (D.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) := ap (f.comm i j) x

def Kills {C : RepCochainComplex R G} (f : C ⟶ C) : Prop := ∀ i x, (C.d (i + 1) (i + 1 + 1)).hom x = 0 → ∃ y, (C.d i _).hom y = (f.f _).hom x

theorem kills (Z : Kos ι (Rep.{0} R G)) (m : a ∈ l) : Kills (((Kos.cones l).obj Z).U a) := by
  have k {C : RepCochainComplex R G} (f : C ⟶ C) : Kills (mappingCone.map f f f f rfl) := fun i => (E f _).surjective.forall.2 fun x z => ⟨E f _ (x.2, 0), by
    rw [d_E, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at z
    simp [d_E, map_E, eq_neg_of_add_eq_zero_left z.2]⟩
  have t {X Y : Kos ι (Rep.{0} R G)} (e : X ≅ Y) (h : Kills (Y.U a)) : Kills (X.U a) := fun i x z => by
    obtain ⟨y, k⟩ := h i ((e.hom.1.f _).hom x) (by rw [df, z, map_zero])
    have : e.hom.1 ≫ Y.U a ≫ e.inv.1 = X.U a := by rw [e.inv.2, ← Category.assoc, show e.hom.1 ≫ e.inv.1 = 𝟙 _ from congrArg Subtype.val e.hom_inv_id, Category.id_comp]
    exact ⟨(e.inv.1.f _).hom y, by rw [df, k, ← this]; rfl⟩
  exact t ((PatchedBaseChange.cones_perm (List.perm_cons_erase m)).some.app Z) (k _)

variable {M P : Rep.{0} R G} {T : (ι → ℕ) → Module.End R M}

variable (c l v T) in
structure Inv (C : RepCochainComplex R G) (U : ι → (C ⟶ C)) (S : ∀ i, (ι → ℕ) → Module.End R (C.X i)) (π : ∀ i, C.X i ⟶ M) : Prop where
  pow : ∀ i, IsPow (S i)
  op : ∀ i a x, ((U a).f i).hom x = c a • (S i (Pi.single a 1) x - x)
  bij : ∀ i, i = 0 → Bijective (π i).hom
  map : ∀ i n x, (π i).hom (S i n x) = T n ((π i).hom x)
  d : ∀ i n x, (C.d i (i + 1)).hom (S i n x) = S _ n ((C.d _ _).hom x)
  bd : ∀ i, i + 1 = 0 → ∀ x, (∃ y, (C.d i (i + 1)).hom y = x) ↔ (π _).hom x ∈ rel c l T
  ex : ∀ i, i + 1 ≠ 0 → ∀ x, (C.d (i + 1) (i + 1 + 1)).hom x = 0 → ∃ n y, (C.d i _).hom y = v • S _ n x

theorem Inv.cone {C U S π} (h : Inv c l v T C U S π) (cm : ∀ b, U a ≫ U b = U b ≫ U a)
    (reg : ∀ x, c a • (T (Pi.single a 1) x - x) ∈ rel c l T → ∃ n, v • T n x ∈ rel c l T) (top : ∀ i > 0, Subsingleton (C.X i)) :
    ∃ S π, Inv c (a :: l) (v * v) T (mappingCone (U a)) (fun b => mappingCone.map _ _ _ _ (cm b)) S π := by
  obtain ⟨S', s⟩ : ∃ S' : ∀ i, (ι → ℕ) → Module.End R ((mappingCone (U a)).X i), ∀ i n x, S' i n (E (U a) i x) = E (U a) i (S _ n x.1, S _ n x.2) :=
    ⟨fun i n => (E (U a) i).conj ((S _ n).prodMap (S _ n)), by simp⟩
  obtain ⟨π', e⟩ : ∃ π' : ∀ i, (mappingCone (U a)).X i ⟶ M, ∀ i x, (π' i).hom (E (U a) i x) = (π i).hom x.2 :=
    ⟨fun i => (mappingCone.snd _).v i i (add_zero i) ≫ π i, fun i x => congrArg (π i).hom <| (map_add ((mappingCone.snd (U a)).v i i (add_zero i)).hom _ _).trans <|
      (congrArg₂ (· + ·) (ap (mappingCone.inl_v_snd_v (U a) (i + 1) i (by omega)) x.1) (ap (mappingCone.inr_f_snd_v (U a) i) x.2)).trans (zero_add x.2)⟩
  have o (i) := (E (U a) i).surjective
  have us (i n x) : ((U a).f i).hom (S i n x) = S i n (((U a).f i).hom x) := by simp [h.op, (h.pow i).comm n]
  refine ⟨S', π', fun i => ⟨(o i).forall.2 (by simp [s, (h.pow _).zero]), fun n m => (o i).forall.2 (by simp [s, (h.pow _).add])⟩,
    fun i b => (o i).forall.2 fun x => ?_, fun i z => ?_, fun i n => (o i).forall.2 (by simp [s, e, h.map]), fun i n => (o i).forall.2 (by simp [s, d_E, h.d, us]),
    fun i z => (o _).forall.2 fun x => ?_, fun i ne => (o _).forall.2 fun x z => ?_⟩
  · rw [map_E, s, ← map_sub, ← map_smul, h.op, h.op]; rfl
  · have := top (i + 1) (by omega)
    exact ⟨(o i).forall₂.2 fun x y k => congrArg _ (Prod.ext (this.elim _ _) ((h.bij i z).1 (by rwa [e, e] at k))), (h.bij i z).2.forall.2 fun x => ⟨_, e i (0, x)⟩⟩
  · have := top (i + 1 + 1) (by omega)
    rw [(o i).exists, Prod.exists, mem_cons, (h.bij _ z).2.exists]
    refine exists_congr fun y => ?_
    rw [e, ← h.map, ← map_sub, ← map_smul, ← h.op, ← map_sub, ← h.bd i z]
    simp [d_E, Prod.ext_iff, eq_sub_iff_add_eq', eq_iff_true_of_subsingleton]
  rw [d_E, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero, neg_eq_zero, add_eq_zero_iff_eq_neg] at z
  obtain ⟨n, y, k⟩ : ∃ n y, (C.d (i + 1) _).hom y = v • S _ n x.1 := by
    by_cases i0 : i + 1 + 1 = 0
    · simp only [h.bd _ i0, map_smul, h.map]
      refine reg _ ?_
      rw [← h.map, ← map_sub, ← map_smul, ← h.op, ← h.bd _ i0, z.2]; exact ⟨_, map_neg _ _⟩
    · exact h.ex _ i0 _ z.1
  obtain ⟨m, w, j⟩ := h.ex i ne (v • S _ n x.2 + ((U a).f _).hom y) (by simp [df, k, us, h.d, z.2])
  refine ⟨n + m, E (U a) i (-(v • S _ m y), w), ?_⟩
  rw [d_E, s, ← map_smul (E (U a) _)]
  exact congrArg _ (by simp [h.d, k, j, us, mul_smul, (h.pow _).add])

theorem exists_inv {Y} (h : Graded T Y) (d : ∀ a, c a ∣ u) (O : ι → (M ⟶ M)) (hO : ∀ a x, (O a).hom x = c a • (T (Pi.single a 1) x - x)) (cm) (nd : l.Nodup) :
    ∀ Z, Z = (Kos.cones l).obj ⟨one.obj M, fun a => one.map (O a), cm⟩ → (∀ i > 0, Subsingleton (Z.C.X i)) ∧ ∃ S π, Inv c l ((u * u) ^ 2 ^ l.length) T Z.C Z.U S π := by
  rintro _ rfl
  induction l with
  | nil =>
    have k (i) : ∃ (S : (ι → ℕ) → Module.End R ((one.obj M).X i)) (π : (one.obj M).X i ⟶ M), IsPow S ∧ (∀ a x, ((one.map (O a)).f i).hom x = c a • (S (Pi.single a 1) x - x)) ∧
        (i = 0 → Bijective π.hom) ∧ ∀ n x, π.hom (S n x) = T n (π.hom x) := by
      obtain rfl | n := eq_or_ne i 0
      · exact ⟨T, 𝟙 M, h.1, fun a x => (ap (one_map (O a)) x).trans (hO a x), fun _ => bijective_id, fun _ _ => rfl⟩
      · exact ⟨fun _ => 1, 0, ⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => (subsingleton M n).elim _ _, n.elim, fun n _ => (T n).map_zero.symm⟩
    choose S π a b e f using k
    have this (v : R) : Inv c [] v T (one.obj M) (fun a => one.map (O a)) S π := ⟨a, b, e, f, fun i n _ => (S _ n).map_zero.symm, fun i z x => by
      rw [show rel c [] T = ⊥ by simp [rel], Submodule.mem_bot, map_eq_zero_iff _ (e _ z).1]; exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩,
      fun i n _ _ => ⟨0, 0, (subsingleton M n).elim _ _⟩⟩
    exact ⟨fun i h => subsingleton M h.ne', S, π, this _⟩
  | cons a l ih =>
    obtain ⟨top, S, π, k⟩ := ih nd.of_cons
    refine ⟨fun i h => ?_, ?_⟩
    · have := top i h; have := top (i + 1) (by omega); exact (E (((Kos.cones l).obj ⟨_, _, cm⟩).U a) i).surjective.subsingleton
    rw [List.length_cons, pow_succ, pow_mul, sq]
    refine k.cone (Kos.comm _ a) (fun x m => ?_) top
    obtain ⟨n, e⟩ := h.reg (x := c a • x) (c := c) nd.notMem (by rwa [map_smul, ← smul_sub])
    obtain ⟨r, q⟩ := exists_eq_mul_left_of_dvd ((mul_dvd_mul_left u (d a)).pow (n := 2 ^ l.length) (by simp))
    exact ⟨n, by simpa only [q, mul_smul, map_smul] using Submodule.smul_mem _ r (rel_smul d e)⟩

theorem qIsog {Y} (h : Graded T Y) (d : ∀ a, c a ∣ u) (O : ι → (M ⟶ M)) (hO : ∀ a x, (O a).hom x = c a • (T (Pi.single a 1) x - x)) (Φ : M ⟶ P)
    (inv : ∀ n x, Φ.hom (T n x) = Φ.hom x) (inj : ∀ n, ∀ x ∈ Y n, Φ.hom x = 0 → ∃ m, u • T m x = 0) (onto : ∀ y, ∃ x, Φ.hom x = u • y) :
    ∃ f : kos.obj (.of (one.obj M) fun a => one.map (O a)) ⟶ one.obj P, IsIsogenyQuasiIsoUpToScalar (u * (u * (u * u) ^ 2 ^ Fintype.card ι)) f := by
  have cm (a b) : one.map (O a) ≫ one.map (O b) = one.map (O b) ≫ one.map (O a) := by
    simp only [← Functor.map_comp]; congr 1; ext x
    change (O b).hom ((O a).hom x) = (O a).hom ((O b).hom x)
    simp only [hO, map_smul, map_sub, h.comm (Pi.single a 1) (Pi.single b 1)]; module
  rw [show Kos.of (one.obj M) (fun a => one.map (O a)) = ⟨_, _, cm⟩ by simp only [Kos.of, if_pos cm]]
  have all (a : ι) : a ∈ Finset.univ.toList := by simp
  have k := exists_inv h d O hO cm (Finset.nodup_toList .univ) _ rfl
  have kl (a) := kills ⟨_, _, cm⟩ (all a)
  change ∃ f : ((Kos.cones Finset.univ.toList).obj ⟨_, _, cm⟩).C ⟶ _, IsIsogenyQuasiIsoUpToScalar _ f
  generalize (Kos.cones Finset.univ.toList).obj (⟨_, _, cm⟩ : Kos ι (Rep.{0} R G)) = Z at k kl
  rw [Finset.length_toList, Finset.card_univ] at k
  generalize (u * u) ^ 2 ^ Fintype.card ι = v at k
  obtain ⟨top, S, π, k⟩ := k
  have z (i j) (e : i + 1 = j) (z : j = 0) : Z.C.d i j ≫ π j ≫ Φ = 0 := by
    subst e; ext x
    exact (rel_le (Q := LinearMap.ker Φ.hom.toLinearMap)).2 (by simp [inv]) ((k.bd i z _).1 ⟨x, rfl⟩)
  obtain ⟨f, e⟩ : ∃ f : Z.C ⟶ one.obj P, ∀ i, i = 0 → (∀ x, (f.f i).hom x = 0 → Φ.hom ((π i).hom x) = 0) ∧ ∀ y, ∃ x, (f.f i).hom x = u • y := by
    refine ⟨HomologicalComplex.mkHomToSingle (π 0 ≫ Φ) fun i e => z i 0 e rfl, ?_⟩
    rintro _ rfl
    rw [HomologicalComplex.mkHomToSingle_f]
    exact ⟨fun _ => id, fun y => (k.bij 0 rfl).2.exists.1 (onto y)⟩
  have ex (i x) (cl : (Z.C.d (i + 1) (i + 1 + 1)).hom x = 0) (z : (f.f _).hom x = 0) : u • u • v • x ∈ LinearMap.range (Z.C.d i _).hom.toLinearMap := by
    by_cases i0 : i + 1 = 0
    · refine (k.bd i i0 _).2 ?_
      rw [map_smul, map_smul]
      exact rel_smul d (h.ker Φ.hom.toLinearMap inv inj all ((e _ i0).1 _ (by rw [map_smul, z, smul_zero])))
    generalize hB : LinearMap.range (Z.C.d i (i + 1)).hom.toLinearMap = B
    obtain ⟨n, m⟩ : ∃ n, v • S _ n x ∈ B := hB ▸ k.ex i i0 x cl
    have : S _ n (u • v • x) - u • v • x ∈ B := (k.pow _).sub_mem (fun a n => by
      obtain ⟨r, q⟩ := d a
      simpa [← hB, q, k.op, mul_smul, smul_sub, smul_comm _ (c a)] using kl a i (S _ n (r • v • x)) (by simp [k.d, cl])) n
    exact B.smul_mem _ (by simpa using B.sub_mem (B.smul_mem u m) this)
  refine ⟨f, fun i x y cl z => ?_⟩
  simp only [mul_smul]
  by_cases i0 : i = 0
  · obtain ⟨a, q⟩ := (e i i0).2 (u • v • y)
    exact ⟨a, 0, (top _ (by omega)).elim _ _, by rw [q, map_zero, add_zero]⟩
  · obtain ⟨a, q⟩ := ex i x cl z
    exact ⟨a, 0, q.symm, (subsingleton P i0).elim _ _⟩

end ArtinAllFields.EF.An.OrdinaryResolution
