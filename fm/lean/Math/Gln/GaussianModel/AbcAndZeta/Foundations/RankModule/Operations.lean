import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Defs

namespace ValuedModule.Sub

open Matrix

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ ν J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype J]
  {A A' : M.Sub ι} {B B' : M.Sub κ} {U V : M.Sub Unit} {t : Matrix κ ι R}

section Membership

@[ext] theorem ext (h : ∀ x, x ∈ A ↔ x ∈ A') : A = A' := SetLike.ext h

theorem le_def : A ≤ A' ↔ ∀ x ∈ A, x ∈ A' := Iff.rfl

instance : AddSubgroupClass (M.Sub ι) (ι → M.Carrier) where
  add_mem {A} := (points A).add_mem
  zero_mem A := (points A).zero_mem
  neg_mem {A} := (points A).neg_mem

theorem mem_hom : t ∈ A.hom B ↔ ∀ x ∈ A, t.onTuples M.Carrier x ∈ B := Iff.rfl

@[simp] theorem mem_inf {x} : x ∈ A ⊓ A' ↔ x ∈ A ∧ x ∈ A' := mem_infComap.trans (by simp)

theorem mem_sup {x} : x ∈ A ⊔ A' ↔ ∃ y ∈ A, ∃ z ∈ A', y + z = x := mem_mapSup.trans (by simp)

@[simp] theorem mem_pi {μ : J → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι}
    {A : ∀ j, M.Sub (μ j)} {x} :
    x ∈ pi e A ↔ ∀ j, x ∘ e ∘ .mk j ∈ A j := by
  classical
  choose inclusion projection using (exists_pi e A).choose_spec
  refine ⟨fun hx j => by simpa using projection j x hx, fun hx => ?_⟩
  rw [← onTuples_one (R := R) x, onTuples_eq_sum_onTuples_submatrix e]
  exact sum_mem fun j _ => inclusion j _ (hx j)

@[simp] theorem mem_directSum {x} :
    x ∈ A.directSum B ↔ x ∘ Sum.inl ∈ A ∧ x ∘ Sum.inr ∈ B := mem_pi.trans Bool.forall_bool

@[simp] theorem mem_toSubmodule {w} : w ∈ U.toSubmodule ↔ (fun _ => w) ∈ U := Iff.rfl

theorem mem_iff_toSubmodule {x : Unit → M.Carrier} : x ∈ U ↔ x () ∈ U.toSubmodule := Iff.rfl

@[simp] theorem mem_box {U : ι → M.Sub Unit} {x} : x ∈ box U ↔ ∀ i, x i ∈ (U i).toSubmodule :=
  mem_pi

@[simp] theorem mem_pow {x} : x ∈ U.pow ι ↔ ∀ i, x i ∈ U.toSubmodule := mem_box

theorem toSubmodule_le_toSubmodule : U.toSubmodule ≤ V.toSubmodule ↔ U ≤ V :=
  ⟨fun hUV x hx => hUV (x := x ()) hx, fun hUV _ hw => hUV hw⟩

theorem toSubmodule_sup (U V : M.Sub Unit) :
    (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
  ext
  simp [mem_sup, Submodule.mem_sup, (Equiv.funUnique Unit M.Carrier).symm.surjective.exists,
    funext_iff]
  rfl

theorem toSubmodule_inf (U V : M.Sub Unit) :
    (U ⊓ V).toSubmodule = U.toSubmodule ⊓ V.toSubmodule := Submodule.ext fun _ => mem_inf

instance [IsEmpty ι] : Subsingleton (M.Sub ι) :=
  ⟨fun _ _ => ext fun x => by simp [Subsingleton.elim x 0]⟩

end Membership

attribute [local simp] mem_hom mem_mapSup mem_sup onTuples_mul onTuples_neg
  onTuples_smul onTuples_fromCols
  onTuples_fromRows Sum.exists_fun_iff_exists_elim Sum.forall_fun_iff_forall_elim
    Sum.elim_eq_zero_iff

section Relative

variable {C : M.Sub μ}

theorem one_mem_hom_iff_le [DecidableEq ι] : 1 ∈ A.hom A' ↔ A ≤ A' := by simp [le_def]

theorem mul_mem_hom {s : Matrix μ κ R} (hs : s ∈ B.hom C) (ht : t ∈ A.hom B) : s * t ∈ A.hom C :=
  fun x hx => onTuples_mul s t x ▸ hs _ (ht x hx)

@[gcongr] theorem hom_mono (hA : A' ≤ A) (hB : B ≤ B') : A.hom B ≤ A'.hom B' :=
  fun _ ht x hx => hB (ht x (hA hx))

theorem mem_mapSup_hom {s} : s ∈ (A.mapSup t B).hom C ↔ s * t ∈ A.hom C ∧ s ∈ B.hom C := by
  simp only [hom, Submodule.copy_eq, mapSup, M.mem_mapSup]

theorem mem_hom_infComap_iff {s} : s ∈ C.hom (A.infComap t B) ↔ s ∈ C.hom A ∧ t * s ∈ C.hom B := by
  simp only [hom, Submodule.copy_eq, infComap, M.mem_infComap]

theorem mapSup_le_iff : A.mapSup t B ≤ B' ↔ t ∈ A.hom B' ∧ B ≤ B' := by
  classical simp only [← one_mem_hom_iff_le, mem_mapSup_hom, Matrix.one_mul]

theorem le_infComap_iff : A' ≤ A.infComap t B ↔ A' ≤ A ∧ t ∈ A'.hom B := by
    simp [le_def, forall_and]

theorem mem_hom_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : t ∈ A.hom (A.mapSup t B) :=
  (mapSup_le_iff.1 le_rfl).1

theorem right_le_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : B ≤ A.mapSup t B :=
  (mapSup_le_iff.1 le_rfl).2

theorem infComap_le_left (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.infComap t B ≤ A :=
  (le_infComap_iff.1 le_rfl).1

theorem mem_hom_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    t ∈ (A.infComap t B).hom B :=
  (le_infComap_iff.1 le_rfl).2

theorem mapSup_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.mapSup t B = A.mapSup t' B :=
  eq_of_forall_ge_iff fun C => by
    simpa only [mapSup_le_iff, sub_add_cancel] using
      and_congr_left fun le => (A.hom C).add_mem_iff_right (y := t') (hom_mono le_rfl le h)

theorem mapSup_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.mapSup (c • t) B = A.mapSup t B :=
  eq_of_forall_ge_iff fun _ => by simp only [mapSup_le_iff, Submodule.smul_mem_iff_of_isUnit _ hc]

theorem infComap_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.infComap (c • t) B = A.infComap t B :=
  eq_of_forall_le_iff fun _ => by simp only [le_infComap_iff, Submodule.smul_mem_iff_of_isUnit _ hc]

theorem infComap_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.infComap t B = A.infComap t' B :=
  eq_of_forall_le_iff fun C => by
    simpa only [le_infComap_iff, sub_add_cancel] using
      and_congr_right fun le => (C.hom B).add_mem_iff_right (y := t') (hom_mono le le_rfl h)

@[gcongr] theorem mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : A.mapSup t B ≤ A'.mapSup t B' :=
  mapSup_le_iff.2 ⟨hom_mono hA le_rfl (mem_hom_mapSup A' t B'), hB.trans (right_le_mapSup A' t B')⟩

@[gcongr] theorem infComap_mono (hA : A ≤ A') (hB : B ≤ B') :
    A.infComap t B ≤ A'.infComap t B' :=
  le_infComap_iff.2 ⟨(infComap_le_left ..).trans hA, hom_mono le_rfl hB (mem_hom_infComap A t B)⟩

theorem mapSup_sup (A : M.Sub ι) (t : Matrix κ ι R) (B B' : M.Sub κ) :
    A.mapSup t B ⊔ B' = A.mapSup t (B ⊔ B') := by
  simp [Sub.ext_iff, add_assoc]

theorem mapSup_mapSup {s : Matrix μ κ R} (h : s ∈ B.hom C) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.mapSup t B).mapSup s C = A.mapSup (s * t) C :=
  eq_of_forall_ge_iff fun _ => by
    simpa only [mapSup_le_iff, mem_mapSup_hom] using
      and_congr_left fun le => and_iff_left (hom_mono le_rfl le h)

@[simp] theorem mapSup_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.mapSup (1 : Matrix ι ι R) A' = A ⊔ A' := by
  simp [Sub.ext_iff]

@[simp] theorem infComap_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.infComap (1 : Matrix ι ι R) A' = A ⊓ A' := by
  simp [Sub.ext_iff]

@[simp] theorem infComap_zero (A : M.Sub ι) (B : M.Sub κ) :
    A.infComap (0 : Matrix κ ι R) B = A := by
  simp [Sub.ext_iff]

theorem mapSup_infComap {s : Matrix μ κ R} (h : s ∈ B.hom C) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.mapSup t B).infComap s C = (A.infComap (s * t) C).mapSup t B := by
  ext y
  simp only [mem_infComap, mem_mapSup, onTuples_mul]
  constructor
  · rintro ⟨⟨x, hx, z, hz, rfl⟩, mem⟩
    exact ⟨x, ⟨hx, by simpa [add_mem_cancel_right (h z hz)] using mem⟩, z, hz, rfl⟩
  · rintro ⟨x, ⟨hx, mem⟩, z, hz, rfl⟩
    exact ⟨⟨x, hx, z, hz, rfl⟩, by simpa using add_mem mem (h z hz)⟩

end Relative

variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

@[simp] theorem mem_bot {x} : x ∈ (⊥ : M.Sub ι) ↔ x = 0 :=
  SetLike.ext_iff.1 (points_eq_bot fun U t => mem_hom_iff_mapsTo_points.2 <|
    hom_mono bot_le le_rfl (mem_hom_infComap ⊥ t U)) x

@[simp] theorem mem_top (x) : x ∈ (⊤ : M.Sub ι) :=
  (points_eq_top fun X s => mem_hom_iff_mapsTo_points.2 <|
    hom_mono le_rfl le_top (mem_hom_mapSup X s ⊤)).ge trivial

theorem mem_map {y} : y ∈ A.map t ↔ ∃ x ∈ A, t.onTuples M.Carrier x = y :=
  mem_mapSup.trans (by simp)

theorem mem_map_of_mem {x} (hx : x ∈ A) : t.onTuples M.Carrier x ∈ A.map t := mem_map.2 ⟨x, hx, rfl⟩

@[simp] theorem mem_infKer {x} : x ∈ A.infKer t ↔ x ∈ A ∧ t.onTuples M.Carrier x = 0 :=
  mem_infComap.trans (by simp)

@[simp] theorem mem_comap {x} : x ∈ B.comap t ↔ t.onTuples M.Carrier x ∈ B :=
  mem_infComap.trans (by simp)

theorem mem_map_selectionMatrix {f : κ → ι} {y} :
    y ∈ A.map (selectionMatrix R f) ↔ ∃ x ∈ A, x ∘ f = y := by
  simp [mem_map]

theorem mem_finset_inf {I : Type*} {s : Finset I} {A : I → M.Sub ι} {x} :
    x ∈ s.inf A ↔ ∀ j ∈ s, x ∈ A j := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem toSubmodule_bot : (⊥ : M.Sub Unit).toSubmodule = ⊥ := by
  simp [SetLike.ext_iff, funext_iff]

attribute [local simp] mem_map

section Map

theorem mapSup_eq (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.mapSup t B = A.map t ⊔ B := by
  rw [map, mapSup_sup, bot_sup_eq]

theorem mapSup_bot (A : M.Sub ι) (t : Matrix κ ι R) : A.mapSup t ⊥ = A.map t := rfl

@[gcongr] theorem map_mono (t : Matrix κ ι R) (h : A ≤ A') : A.map t ≤ A'.map t :=
  mapSup_mono h le_rfl

theorem map_le_iff_forall_onTuples_mem : A.map t ≤ B ↔ ∀ x ∈ A, t.onTuples M.Carrier x ∈ B := by
  simp [le_def]

@[simp] theorem map_bot (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ :=
  bot_unique (map_le_iff_forall_onTuples_mem.2 (by simp))

theorem map_inf_le (t : Matrix κ ι R) (A A' : M.Sub ι) : (A ⊓ A').map t ≤ A.map t ⊓ A'.map t :=
  le_inf (map_mono t inf_le_left) (map_mono t inf_le_right)

theorem map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map s = A.map (s * t) := by
  simp [Sub.ext_iff]

@[simp] theorem map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]

@[simp] theorem map_zero (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ :=
  bot_unique (map_le_iff_forall_onTuples_mem.2 (by simp))

theorem map_smul_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t :=
  map_le_iff_forall_onTuples_mem.2 (Submodule.smul_mem _ c (mem_hom_mapSup A t ⊥))

theorem map_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := mapSup_smul_of_isUnit hc ..

theorem map_top_of_mul_eq_one [DecidableEq κ] {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_unique fun y _ => mem_map.2
    ⟨s.onTuples M.Carrier y, mem_top _, by rw [← onTuples_mul, h, onTuples_one]⟩

end Map

section Preimage

@[gcongr] theorem infKer_mono (hA : A ≤ A') : A.infKer t ≤ A'.infKer t := infComap_mono hA le_rfl

theorem infComap_eq_inf_comap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    A.infComap t B = A ⊓ B.comap t := by
  simp [Sub.ext_iff]

theorem map_le_iff_le_comap : A.map t ≤ B ↔ A ≤ B.comap t := by
  simp [le_def]

theorem gc_map_comap (t : Matrix κ ι R) : GaloisConnection (map (M := M) t) (comap t) :=
  fun _ _ => map_le_iff_le_comap

@[gcongr] theorem comap_mono (t : Matrix κ ι R) (h : B ≤ B') : B.comap t ≤ B'.comap t :=
  infComap_mono le_rfl h

theorem comap_inf (t : Matrix κ ι R) (B B' : M.Sub κ) :
    (B ⊓ B').comap t = B.comap t ⊓ B'.comap t := (gc_map_comap t).u_inf

@[simp] theorem comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := (gc_map_comap t).u_top

@[simp] theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]

end Preimage

end ValuedModule.Sub
