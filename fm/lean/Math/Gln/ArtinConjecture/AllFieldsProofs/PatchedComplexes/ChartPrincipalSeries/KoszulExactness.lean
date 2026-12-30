import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartPrincipalSeriesMap
open CategoryTheory Limits CochainComplex _root_.ArtinAllFields.EF.Sh

variable {R G : Type} [CommRing R] [Group G]

section
variable {V W : Rep.{0} R G}
@[simp] theorem add_ap (f f' : V ⟶ W) (x : V) : (f + f').hom x = f.hom x + f'.hom x := rfl
@[simp] theorem sub_ap (f f' : V ⟶ W) (x : V) : (f - f').hom x = f.hom x - f'.hom x := rfl
@[simp] theorem neg_ap (f : V ⟶ W) (x : V) : (-f).hom x = -f.hom x := rfl
@[simp] theorem id_ap (x : V) : (𝟙 V : V ⟶ V).hom x = x := rfl
@[simp] theorem zero_ap (x : V) : (0 : V ⟶ W).hom x = 0 := rfl
@[simp] theorem smul_ap (r : R) (f : V ⟶ W) (x : V) : (r • f).hom x = r • f.hom x := rfl

theorem eq_zero_of_isZero (h : IsZero V) (x : V) : x = 0 := by
  have := congrArg (fun φ : V ⟶ V => φ.hom x) (h.eq_of_src (𝟙 V) 0)
  simpa using this

theorem ext_ap {f g : V ⟶ W} (h : ∀ x, f.hom x = g.hom x) : f = g := by ext x; exact h x

theorem ap_eq {f g : V ⟶ W} (h : f = g) (x : V) : f.hom x = g.hom x := by rw [h]
end

def Kill (u : R) (C : RepCochainComplex R G) (i : ℤ) : Prop :=
  ∀ x : C.X (i + 1), (C.d (i + 1) (i + 1 + 1)).hom x = 0 → ∃ a : C.X i, u • x = (C.d i (i + 1)).hom a

theorem Kill.mul {u : R} {C : RepCochainComplex R G} {i : ℤ} (h : Kill u C i) (w : R) : Kill (w * u) C i := fun x hx => by
  obtain ⟨a, e⟩ := h x hx
  exact ⟨w • a, by rw [mul_smul, e, map_smul]⟩

theorem Kill.of_isZero {u : R} {C : RepCochainComplex R G} {i : ℤ} (h : IsZero (C.X (i + 1))) : Kill u C i := fun x _ =>
  ⟨0, by rw [eq_zero_of_isZero h x, smul_zero, map_zero]⟩

section cone
variable {C : RepCochainComplex R G} (φ : C ⟶ C)

theorem cone_split (i : ℤ) (x : (mappingCone φ).X i) : x =
    ((mappingCone.inl φ).v (i + 1) i (by omega)).hom (((mappingCone.fst φ).1.v i (i + 1) rfl).hom x) +
      ((mappingCone.inr φ).f i).hom (((mappingCone.snd φ).v i i (add_zero i)).hom x) := by
  have := ap_eq (mappingCone.id_X φ i (i + 1) rfl) x
  simpa using this.symm

theorem cone_fst_d (i : ℤ) (x : (mappingCone φ).X i) :
    ((mappingCone.fst φ).1.v (i + 1) (i + 1 + 1) rfl).hom (((mappingCone φ).d i (i + 1)).hom x) =
      -(C.d (i + 1) (i + 1 + 1)).hom (((mappingCone.fst φ).1.v i (i + 1) rfl).hom x) := by
  have := ap_eq (mappingCone.d_fst_v φ i (i + 1) (i + 1 + 1) rfl rfl) x
  simpa using this

theorem cone_snd_d (i : ℤ) (x : (mappingCone φ).X i) :
    ((mappingCone.snd φ).v (i + 1) (i + 1) (add_zero _)).hom (((mappingCone φ).d i (i + 1)).hom x) =
      (φ.f (i + 1)).hom (((mappingCone.fst φ).1.v i (i + 1) rfl).hom x) +
        (C.d i (i + 1)).hom (((mappingCone.snd φ).v i i (add_zero i)).hom x) := by
  have := ap_eq (mappingCone.d_snd_v φ i (i + 1) rfl) x
  simpa using this

theorem cone_d_inl (i : ℤ) (a : C.X (i + 1)) :
    ((mappingCone φ).d i (i + 1)).hom (((mappingCone.inl φ).v (i + 1) i (by omega)).hom a) =
      ((mappingCone.inr φ).f (i + 1)).hom ((φ.f (i + 1)).hom a) -
        ((mappingCone.inl φ).v (i + 1 + 1) (i + 1) (by omega)).hom ((C.d (i + 1) (i + 1 + 1)).hom a) := by
  have := ap_eq (mappingCone.inl_v_d φ (i + 1) i (i + 1 + 1) (by omega) (by omega)) a
  simpa using this

theorem cone_d_inr (i : ℤ) (b : C.X i) :
    ((mappingCone φ).d i (i + 1)).hom (((mappingCone.inr φ).f i).hom b) =
      ((mappingCone.inr φ).f (i + 1)).hom ((C.d i (i + 1)).hom b) := by
  have := ap_eq (mappingCone.inr_f_d φ i (i + 1)) b
  simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] using this

theorem cone_snd_inr (i : ℤ) (b : C.X i) :
    ((mappingCone.snd φ).v i i (add_zero i)).hom (((mappingCone.inr φ).f i).hom b) = b := by
  have := ap_eq (mappingCone.inr_f_snd_v φ i) b
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id] at this
  exact this.trans rfl

theorem phi_d (i : ℤ) (a : C.X i) : (φ.f (i + 1)).hom ((C.d i (i + 1)).hom a) = (C.d i (i + 1)).hom ((φ.f i).hom a) := by
  have := ap_eq (φ.comm i (i + 1)) a
  simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] using this.symm

theorem cone_kill {v v' : R} {i : ℤ}
    (h1 : ∀ a : C.X (i + 1 + 1), (C.d (i + 1 + 1) (i + 1 + 1 + 1)).hom a = 0 →
      (∃ b : C.X (i + 1), (φ.f (i + 1 + 1)).hom a = (C.d (i + 1) (i + 1 + 1)).hom b) →
      ∃ a' : C.X (i + 1), v • a = (C.d (i + 1) (i + 1 + 1)).hom a')
    (h2 : Kill v' C i) : Kill (v' * v) (mappingCone φ) i := by
  intro x hx
  set a := ((mappingCone.fst φ).1.v (i + 1) (i + 1 + 1) rfl).hom x with ha
  set b := ((mappingCone.snd φ).v (i + 1) (i + 1) (add_zero _)).hom x with hb
  have e1 := cone_fst_d φ (i + 1) x
  have e2 := cone_snd_d φ (i + 1) x
  rw [hx, map_zero, ← ha, eq_comm, neg_eq_zero] at e1
  rw [hx, map_zero, ← ha, ← hb] at e2
  obtain ⟨a', ea'⟩ := h1 a e1 ⟨-b, by rw [map_neg, eq_neg_iff_add_eq_zero, e2]⟩
  set b'' := v • b + (φ.f (i + 1)).hom a'
  have db : (C.d (i + 1) (i + 1 + 1)).hom b'' = 0 := by
    simp only [b'', map_add, map_smul, ← phi_d, ← ea', ← smul_add, add_comm _ ((φ.f _).hom a)]
    rw [← e2, smul_zero]
  obtain ⟨b3, e3⟩ := h2 b'' db
  refine ⟨-(v' • ((mappingCone.inl φ).v (i + 1) i (by omega)).hom a') + ((mappingCone.inr φ).f i).hom b3, ?_⟩
  rw [map_add, map_neg, map_smul, cone_d_inl, cone_d_inr, ← e3, ← ea', cone_split φ (i + 1) x, ← ha, ← hb]
  simp only [b'', map_add, map_smul, smul_add, smul_sub, mul_smul]
  abel
end cone

section kos
variable {κ : Type} (Z : Kos κ (Rep.{0} R G))

def J (s : Finset κ) : Submodule R (Z.C.X 0) := Submodule.span R (⋃ b ∈ s, Set.range ((Z.U b).f 0).hom)

theorem J_mono {s t : Finset κ} (h : s ⊆ t) : J Z s ≤ J Z t :=
  Submodule.span_mono (Set.biUnion_subset_biUnion_left (by exact_mod_cast h))

theorem mem_J_of {s : Finset κ} {b : κ} (hb : b ∈ s) (y : Z.C.X 0) : ((Z.U b).f 0).hom y ∈ J Z s :=
  Submodule.subset_span (Set.mem_biUnion hb ⟨y, rfl⟩)

theorem J_insert (k : κ) (s : Finset κ) (y : Z.C.X 0) :
    y ∈ J Z (insert k s) ↔ ∃ y₁ ∈ J Z s, ∃ w, y = y₁ + ((Z.U k).f 0).hom w := by
  constructor
  · intro h
    have : J Z (insert k s) ≤ J Z s ⊔ LinearMap.range (((Z.U k).f 0).hom : Z.C.X 0 →ₗ[R] Z.C.X 0) := by
      refine Submodule.span_le.2 ?_
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.union_subset_iff, Set.iUnion_subset_iff]
      refine ⟨?_, fun b hb => ?_⟩
      · rintro _ ⟨w, rfl⟩; exact Submodule.mem_sup_right ⟨w, rfl⟩
      · rintro _ ⟨w, rfl⟩; exact Submodule.mem_sup_left (mem_J_of Z hb w)
    obtain ⟨y₁, h₁, y₂, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨y₁, h₁, w, rfl⟩
  · rintro ⟨y₁, h₁, w, rfl⟩
    exact add_mem (J_mono Z (Finset.subset_insert _ _) h₁) (mem_J_of Z (Finset.mem_insert_self _ _) w)

def r : ∀ l : List κ, ((Kos.cones l).obj Z).C.X 0 ⟶ Z.C.X 0
  | [] => 𝟙 _
  | k :: l => (mappingCone.snd (((Kos.cones l).obj Z).U k)).v 0 0 (add_zero 0) ≫ r l

theorem isZero_cone_X {C : RepCochainComplex R G} (φ : C ⟶ C) (i : ℤ) (h1 : IsZero (C.X (i + 1))) (h2 : IsZero (C.X i)) :
    IsZero ((mappingCone φ).X i) := by
  rw [IsZero.iff_id_eq_zero, ← mappingCone.id_X φ i (i + 1) rfl, h1.eq_of_tgt ((mappingCone.fst φ).1.v i (i + 1) rfl) 0,
    h2.eq_of_tgt ((mappingCone.snd φ).v i i (add_zero i)) 0]
  simp

variable (hz : ∀ i ≠ 0, IsZero (Z.C.X i))
include hz

theorem pos_zero : ∀ (l : List κ) (i : ℤ), 0 < i → IsZero (((Kos.cones l).obj Z).C.X i)
  | [], i, h => hz i (by omega)
  | k :: l, i, h => isZero_cone_X _ i (pos_zero l (i + 1) (by omega)) (pos_zero l i h)

omit hz in
theorem r_incl : ∀ l : List κ, (Z.incl l).f 0 ≫ r Z l = 𝟙 _
  | [] => by show HomologicalComplex.Hom.f (𝟙 Z.C) 0 ≫ 𝟙 _ = 𝟙 _; simp
  | k :: l => by
    show ((Z.incl l).f 0 ≫ (mappingCone.inr (((Kos.cones l).obj Z).U k)).f 0) ≫
      ((mappingCone.snd (((Kos.cones l).obj Z).U k)).v 0 0 (add_zero 0) ≫ r Z l) = 𝟙 _
    rw [Category.assoc, mappingCone.inr_f_snd_v_assoc, r_incl l]

theorem incl_r : ∀ l : List κ, r Z l ≫ (Z.incl l).f 0 = 𝟙 _
  | [] => by show 𝟙 _ ≫ HomologicalComplex.Hom.f (𝟙 Z.C) 0 = 𝟙 _; simp
  | k :: l => by
    show ((mappingCone.snd (((Kos.cones l).obj Z).U k)).v 0 0 (add_zero 0) ≫ r Z l) ≫
      ((Z.incl l).f 0 ≫ (mappingCone.inr (((Kos.cones l).obj Z).U k)).f 0) = 𝟙 ((mappingCone (((Kos.cones l).obj Z).U k)).X 0)
    rw [Category.assoc, reassoc_of% (incl_r l)]
    have e := mappingCone.id_X (((Kos.cones l).obj Z).U k) 0 1 rfl
    rw [(pos_zero Z hz l 1 one_pos).eq_of_tgt ((mappingCone.fst _).1.v 0 1 rfl) 0, zero_comp, zero_add] at e
    exact e

omit hz in
theorem r_U : ∀ (l : List κ) (a : κ), (((Kos.cones l).obj Z).U a).f 0 ≫ r Z l = r Z l ≫ (Z.U a).f 0
  | [], a => by show (Z.U a).f 0 ≫ 𝟙 _ = 𝟙 _ ≫ (Z.U a).f 0; simp
  | k :: l, a => by
    show (mappingCone.map _ _ _ _ ((((Kos.cones l).obj Z)).comm k a)).f 0 ≫
      ((mappingCone.snd (((Kos.cones l).obj Z).U k)).v 0 0 (add_zero 0) ≫ r Z l) =
      ((mappingCone.snd (((Kos.cones l).obj Z).U k)).v 0 0 (add_zero 0) ≫ r Z l) ≫ (Z.U a).f 0
    rw [PatchedBaseChange.map_snd_assoc, r_U l a, Category.assoc]

theorem incl_U (l : List κ) (a : κ) : (Z.U a).f 0 ≫ (Z.incl l).f 0 = (Z.incl l).f 0 ≫ (((Kos.cones l).obj Z).U a).f 0 := by
  calc (Z.U a).f 0 ≫ (Z.incl l).f 0 = (Z.incl l).f 0 ≫ r Z l ≫ (Z.U a).f 0 ≫ (Z.incl l).f 0 := by
        rw [reassoc_of% (r_incl Z l)]
    _ = (Z.incl l).f 0 ≫ (((Kos.cones l).obj Z).U a).f 0 ≫ r Z l ≫ (Z.incl l).f 0 := by
        rw [← reassoc_of% (r_U Z l a)]
    _ = _ := by rw [incl_r Z hz l, Category.comp_id]

theorem range_iff : ∀ (l : List κ) (x : ((Kos.cones l).obj Z).C.X 0),
    (∃ z : ((Kos.cones l).obj Z).C.X (-1), x = (((Kos.cones l).obj Z).C.d (-1) 0).hom z) ↔ (r Z l).hom x ∈ J Z l.toFinset
  | [], x => by
    have : J Z ([] : List κ).toFinset = ⊥ := by simp [J]
    rw [this, Submodule.mem_bot]
    show (∃ z : Z.C.X (-1), x = (Z.C.d (-1) 0).hom z) ↔ x = 0
    constructor
    · rintro ⟨z, rfl⟩; rw [eq_zero_of_isZero (hz (-1) (by omega)) z, map_zero]; rfl
    · rintro rfl; exact ⟨0, (map_zero _).symm⟩
  | k :: l, x => by
    set K := (Kos.cones l).obj Z
    set φ := K.U k
    have hK1 := pos_zero Z hz l 1 one_pos
    rw [List.toFinset_cons, J_insert]
    change (∃ z : (mappingCone φ).X (-1), x = ((mappingCone φ).d (-1) 0).hom z) ↔
      ∃ y₁ ∈ J Z l.toFinset, ∃ w, (r Z l).hom (((mappingCone.snd φ).v 0 0 (add_zero 0)).hom x) = y₁ + ((Z.U k).f 0).hom w
    constructor
    · rintro ⟨z, rfl⟩
      have e : ((mappingCone.snd φ).v 0 0 (add_zero 0)).hom (((mappingCone φ).d (-1) 0).hom z) =
          (φ.f 0).hom (((mappingCone.fst φ).1.v (-1) 0 (by norm_num)).hom z) +
            (K.C.d (-1) 0).hom (((mappingCone.snd φ).v (-1) (-1) (add_zero _)).hom z) := cone_snd_d φ (-1) z
      have eU := ap_eq (r_U Z l k) (((mappingCone.fst φ).1.v (-1) 0 (by norm_num)).hom z)
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at eU
      refine ⟨(r Z l).hom ((K.C.d (-1) 0).hom (((mappingCone.snd φ).v (-1) (-1) (add_zero _)).hom z)),
        (range_iff l _).1 ⟨_, rfl⟩, (r Z l).hom (((mappingCone.fst φ).1.v (-1) 0 (by norm_num)).hom z), ?_⟩
      rw [e, map_add, ← eU, add_comm]
    · rintro ⟨y₁, h₁, w, e⟩
      have ri := ap_eq (r_incl Z l) y₁
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at ri
      obtain ⟨z₁, ez₁⟩ := (range_iff l ((Z.incl l).f 0 |>.hom y₁)).2 (by rw [ri]; exact h₁)
      have xs := cone_split φ 0 x
      rw [eq_zero_of_isZero hK1 (((mappingCone.fst φ).1.v 0 (0 + 1) rfl).hom x), map_zero, zero_add] at xs
      have ir := ap_eq (incl_r Z hz l) (((mappingCone.snd φ).v 0 0 (add_zero 0)).hom x)
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at ir
      rw [e, map_add] at ir
      have iU := ap_eq (incl_U Z hz l k) w
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at iU
      have dl : ((mappingCone φ).d (-1) 0).hom (((mappingCone.inl φ).v 0 (-1) (by norm_num)).hom (((Z.incl l).f 0).hom w)) =
          ((mappingCone.inr φ).f 0).hom ((φ.f 0).hom (((Z.incl l).f 0).hom w)) -
            ((mappingCone.inl φ).v 1 0 (by norm_num)).hom ((K.C.d 0 1).hom (((Z.incl l).f 0).hom w)) :=
        cone_d_inl φ (-1) _
      rw [eq_zero_of_isZero hK1 ((K.C.d 0 1).hom _), map_zero, sub_zero] at dl
      have dr : ((mappingCone φ).d (-1) 0).hom (((mappingCone.inr φ).f (-1)).hom z₁) =
          ((mappingCone.inr φ).f 0).hom ((K.C.d (-1) 0).hom z₁) := cone_d_inr φ (-1) z₁
      refine ⟨((mappingCone.inl φ).v 0 (-1) (by norm_num)).hom (((Z.incl l).f 0).hom w) + ((mappingCone.inr φ).f (-1)).hom z₁, ?_⟩
      rw [map_add, dl, dr, ← map_add, ← iU, ← ez₁, add_comm, ir]
      exact xs

theorem kill_neg (u : R) (reg : ∀ (s : Finset κ) (k : κ), k ∉ s → ∀ y : Z.C.X 0, ((Z.U k).f 0).hom y ∈ J Z s → u • y ∈ J Z s) :
    ∀ (l : List κ), l.Nodup → ∀ i : ℤ, i + 1 < 0 → Kill (u ^ (2 ^ l.length - 1)) ((Kos.cones l).obj Z).C i
  | [], _, i, hi => Kill.of_isZero (hz _ (by omega))
  | k :: l, hl, i, hi => by
    have hk : k ∉ l := (List.nodup_cons.1 hl).1
    have IH := kill_neg u reg l (List.nodup_cons.1 hl).2
    set K := (Kos.cones l).obj Z
    have e : 2 ^ (k :: l).length - 1 = (2 ^ l.length - 1) + (2 ^ l.length - 1 + 1) := by
      have := Nat.one_le_two_pow (n := l.length)
      simp only [List.length_cons, pow_succ]
      omega
    rw [e, pow_add]
    refine cone_kill (K.U k) ?_ (IH i hi)
    intro a ha hb
    by_cases h : i + 1 + 1 < 0
    · obtain ⟨a', e'⟩ := IH (i + 1) h a ha
      exact ⟨u • a', by rw [pow_succ', mul_smul, e', map_smul]⟩
    · obtain rfl : i = -2 := by omega
      obtain ⟨b, eb⟩ := hb
      have h1 : (r Z l).hom (((K.U k).f 0).hom a) ∈ J Z l.toFinset := (range_iff Z hz l _).1 ⟨b, eb⟩
      have eU := ap_eq (r_U Z l k) a
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at eU
      rw [eU] at h1
      have h2 := reg _ k (by simpa using hk) _ h1
      obtain ⟨z, ez⟩ := (range_iff Z hz l (u • a)).2 (by rw [map_smul]; exact h2)
      exact ⟨u ^ (2 ^ l.length - 1) • z, by rw [pow_succ, mul_smul, ez, map_smul]; rfl⟩

theorem koszul_exists_quasiIsogeny [Fintype κ] {W : Rep.{0} R G} (π : Z.C.X 0 ⟶ W) (hπ : ∀ a, (Z.U a).f 0 ≫ π = 0) (u : R)
    (reg : ∀ (s : Finset κ) (k : κ), k ∉ s → ∀ y : Z.C.X 0, ((Z.U k).f 0).hom y ∈ J Z s → u • y ∈ J Z s)
    (inj : ∀ y, π.hom y = 0 → u • y ∈ J Z Finset.univ) (surj : ∀ w, ∃ y, u • w = π.hom y) :
    ∃ f : kos.obj Z ⟶ one.obj W, IsIsogenyQuasiIsoUpToScalar (u ^ 2 ^ Fintype.card κ) f := by
  set L := (Finset.univ : Finset κ).toList
  have hL : L.Nodup := Finset.nodup_toList _
  have hLf : L.toFinset = Finset.univ := by simp [L]
  have hlen : L.length = Fintype.card κ := Finset.length_toList _
  set K := (Kos.cones L).obj Z
  change ∃ f : K.C ⟶ one.obj W, IsIsogenyQuasiIsoUpToScalar (u ^ 2 ^ Fintype.card κ) f
  have πJ : ∀ y ∈ J Z Finset.univ, π.hom y = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => π.hom y = 0) ?_ (map_zero _) (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero])
      (fun c _ _ a => by rw [map_smul, a, smul_zero]) hy
    rintro _ hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨b, _, w, rfl⟩ := hx
    have := ap_eq (hπ b) w
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, zero_ap] using this
  have hd : ∀ i, (ComplexShape.up ℤ).Rel i 0 → K.C.d i 0 ≫ (r Z L ≫ π) = 0 := by
    intro i hi
    obtain rfl : i = -1 := by simp only [ComplexShape.up_Rel] at hi; omega
    ext x
    simp only [Rep.hom_comp]
    refine (πJ _ ?_).trans rfl
    rw [← hLf]
    exact (range_iff Z hz L _).1 ⟨x, rfl⟩
  let f : K.C ⟶ one.obj W := HomologicalComplex.mkHomToSingle (r Z L ≫ π) hd
  have hf0 : f.f 0 = (r Z L ≫ π) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W).inv :=
    HomologicalComplex.mkHomToSingle_f _ _
  have zW : ∀ i, i ≠ 0 → ∀ y : (one.obj W).X i, y = 0 := fun i hi y =>
    eq_zero_of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 W i hi) y
  set e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W
  have ehi : ∀ y, e.inv.hom (e.hom.hom y) = y := fun y => by
    have := ap_eq e.hom_inv_id y
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] using this
  have eih : ∀ w, e.hom.hom (e.inv.hom w) = w := fun w => by
    have := ap_eq e.inv_hom_id w
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] using this
  have pw : u ^ 2 ^ Fintype.card κ = u ^ (2 ^ L.length - 1) * u := by
    rw [← pow_succ, hlen]; congr 1; have := Nat.one_le_two_pow (n := Fintype.card κ); omega
  refine ⟨f, ?_⟩
  intro i x y hx hy
  rcases lt_trichotomy (i + 1) 0 with h | h | h
  · obtain ⟨a, ea⟩ := kill_neg Z hz u reg L hL i h x hx
    refine ⟨u • a, 0, ?_, (zW i (by omega) _).trans (zW i (by omega) _).symm⟩
    rw [pw, mul_comm, mul_smul, ea, map_smul]
  · obtain rfl : i = -1 := by omega
    rw [zW (-1) (by omega) y, map_zero] at hy
    have hy' : ((r Z L ≫ π) ≫ e.inv).hom x = 0 := by rw [← hf0]; exact hy
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hy'
    have hπx : π.hom ((r Z L).hom x) = 0 := by
      have := congrArg e.hom.hom hy'
      rwa [eih, map_zero] at this
    have hux := inj _ hπx
    rw [← map_smul, ← hLf] at hux
    obtain ⟨z, ez⟩ := (range_iff Z hz L (u • x)).2 hux
    refine ⟨u ^ (2 ^ L.length - 1) • z, 0, ?_, (zW (-1) (by omega) _).trans (zW (-1) (by omega) _).symm⟩
    rw [pw, mul_smul, map_smul]
    exact congrArg _ ez
  · by_cases h0 : i = 0
    · subst h0
      obtain ⟨y₀, ey₀⟩ := surj (e.hom.hom y)
      have hK1 := pos_zero Z hz L 1 one_pos
      refine ⟨u ^ (2 ^ L.length - 1) • ((Z.incl L).f 0).hom y₀, 0, ?_, ?_⟩
      · exact (eq_zero_of_isZero hK1 _).trans (eq_zero_of_isZero hK1 _).symm
      · rw [map_zero, add_zero, map_smul, hf0]
        simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
        have ri := ap_eq (r_incl Z L) y₀
        simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] at ri
        rw [ri, ← ey₀, map_smul, ehi, ← mul_smul, ← pw]
    · have hK := pos_zero Z hz L (i + 1) h
      refine ⟨0, 0, (eq_zero_of_isZero hK _).trans (eq_zero_of_isZero hK _).symm, ?_⟩
      exact (zW i h0 _).trans (zW i h0 _).symm
end kos

section one
variable {κ : Type} {V W : Rep.{0} R G}

def S (U : κ → (V ⟶ V)) (s : Finset κ) : Submodule R V := Submodule.span R (⋃ b ∈ s, Set.range (U b).hom)

theorem koszul_of_module_exists_quasiIsogeny [Fintype κ] (U : κ → (V ⟶ V)) (comm : ∀ a b, U a ≫ U b = U b ≫ U a) (π : V ⟶ W)
    (hπ : ∀ a, U a ≫ π = 0) (u : R)
    (reg : ∀ (s : Finset κ) (k : κ), k ∉ s → ∀ y : V, (U k).hom y ∈ S U s → u • y ∈ S U s)
    (inj : ∀ y, π.hom y = 0 → u • y ∈ S U Finset.univ) (surj : ∀ w, ∃ y, u • w = π.hom y) :
    ∃ f : kos.obj (Kos.of (one.obj V) fun a => one.map (U a)) ⟶ one.obj W, IsIsogenyQuasiIsoUpToScalar (u ^ 2 ^ Fintype.card κ) f := by
  set Z := Kos.of (one.obj V) fun a => one.map (U a)
  have hZU : Z.U = fun a => one.map (U a) := by
    simp only [Z, Kos.of]
    rw [if_pos fun i j => by rw [← Functor.map_comp, ← Functor.map_comp, comm]]
  have hz : ∀ i ≠ 0, IsZero (Z.C.X i) := fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V i hi
  let e : Z.C.X 0 ≅ V := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V
  have ehi : ∀ y, e.inv.hom (e.hom.hom y) = y := fun y => by
    have := ap_eq e.hom_inv_id y
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] using this
  have eih : ∀ w, e.hom.hom (e.inv.hom w) = w := fun w => by
    have := ap_eq e.inv_hom_id w
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] using this
  have hU0 : ∀ a y, ((Z.U a).f 0).hom y = e.inv.hom ((U a).hom (e.hom.hom y)) := fun a y => by
    rw [hZU]
    exact ap_eq (HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 (U a)) y
  have hJ : ∀ s y, y ∈ J Z s ↔ e.hom.hom y ∈ S U s := by
    intro s y
    have hm : Submodule.map (e.hom.hom : Z.C.X 0 →ₗ[R] V) (J Z s) = S U s := by
      rw [J, Submodule.map_span]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_range, exists_prop]
      constructor
      · rintro ⟨_, ⟨b, hb, y, rfl⟩, rfl⟩
        exact ⟨b, hb, e.hom.hom y, by simp [hU0, eih]⟩
      · rintro ⟨b, hb, v, rfl⟩
        exact ⟨_, ⟨b, hb, e.inv.hom v, rfl⟩, by simp [hU0, eih]⟩
    rw [← hm]
    constructor
    · intro h; exact Submodule.mem_map_of_mem h
    · rintro ⟨y', hy', e'⟩
      have : y' = y := by
        have := congrArg e.inv.hom e'
        simpa [ehi] using this
      exact this ▸ hy'
  obtain ⟨f, hf⟩ := koszul_exists_quasiIsogeny Z hz (e.hom ≫ π) (fun a => ext_ap fun y => by
      have := ap_eq (hπ a) (e.hom.hom y)
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, zero_ap] at this ⊢
      rw [hU0, eih]; exact this) u
    (fun s k hk y h => by
      rw [hJ] at h ⊢
      rw [hU0, eih] at h
      rw [map_smul]; exact reg s k hk _ h)
    (fun y h => by
      rw [hJ, map_smul]
      exact inj _ (by simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] using h))
    (fun w => by
      obtain ⟨y, hy⟩ := surj w
      exact ⟨e.inv.hom y, by simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, eih]; exact hy⟩)
  exact ⟨f, hf⟩
end one

theorem QIsog.mul {V V' : RepCochainComplex R G} {f : V ⟶ V'} {v : R} (h : IsIsogenyQuasiIsoUpToScalar v f) (w : R) : IsIsogenyQuasiIsoUpToScalar (w * v) f := by
  intro i x y hx hy
  obtain ⟨a, b, e1, e2⟩ := h i x y hx hy
  exact ⟨w • a, w • b, by rw [mul_smul, e1, map_smul], by rw [mul_smul, e2, smul_add, map_smul, map_smul]⟩
end ArtinAllFieldsProofs.ChartPrincipalSeriesMap
