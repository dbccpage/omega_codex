import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.RelativeExactness
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FamilyDefs
noncomputable section
open scoped Classical
open CategoryTheory Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open Ch
open ArtinSoluble.Z.K hiding ExactAt cob
variable {p : ℕ} [Fact p.Prime] {k G W M N : Type} [CommRing k] [Group G] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

structure LabelSetObject (a : G →* Equiv.Perm W) where
  S : Set W

instance (a : G →* Equiv.Perm W) : SmallCategory (LabelSetObject a) where
  Hom i j := {γ // Set.MapsTo (a γ) i.S j.S}
  id _ := ⟨1, fun _ => by simp⟩
  comp φ ψ := ⟨ψ.1 * φ.1, by rw [map_mul]; exact ψ.2.comp φ.2⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm

abbrev LabelSetObject.pr (a : G →* Equiv.Perm W) : LabelSetObject a ⥤ SingleObj G := ⟨fun _ => .star G, fun φ => φ.1, fun _ => rfl, fun _ _ => rfl⟩
abbrev LabelSetObject.top (a : G →* Equiv.Perm W) : SingleObj G ⥤ LabelSetObject a := ⟨fun _ => ⟨.univ⟩, fun γ => ⟨γ, fun _ _ => trivial⟩, fun _ => rfl, fun _ _ => rfl⟩

variable (M) in
def allIf (P : Prop) : AddSubgroup M := if P then ⊤ else ⊥

@[simp] theorem mem_allIf {P} {m : M} : m ∈ allIf M P ↔ P ∨ m = 0 := by by_cases h : P <;> simp [allIf, h]
theorem allIf_map {P Q : Prop} (f : M →+ N) (h : P → Q) {m} (k : m ∈ allIf M P) : f m ∈ allIf N Q :=
  mem_allIf.2 ((mem_allIf.1 k).imp h (by simp +contextual))
theorem allIf_mono {P Q : Prop} (h : P → Q) : allIf M P ≤ allIf M Q := fun _ => allIf_map (.id M) h

variable [Mean p M] [Mean p N]

theorem allIf_pair (P Q) : MeanPair p (allIf M P : Set M) (allIf M Q) := by
  have : MeanClosed p (allIf M P : Set M) := ⟨fun v h => mem_allIf.2 ((mem_allIf.1 (h 0)).imp_right (mean_eq_zero 0))⟩
  by_cases h : Q
  exacts [.top this fun _ _ => mem_allIf.2 (.inl h), .bot this (by simp [h])]

variable (p) in
structure CarrierData.Means (X : CarrierData k G W M N) : Prop where
  ρ : ∀ γ, IsMean p (X.ρ γ)
  σ : ∀ γ, IsMean p (X.σ γ)
  car : ∀ S, MeanClosed p (X.car S : Set N)

variable {X : CarrierData k G W M N} (h : X.Means p) (f : Prop)

omit [Fact p.Prime] [Mean p M] [Mean p N] in
theorem CarrierData.labels_map_mv_eq_univ_iff (γ s) : lab (List.map (X.mv γ) s) = .univ ↔ lab s = .univ := by
  rw [X.labels_map_mv_eq_image, ← Equiv.eq_preimage_iff_image_eq, Set.preimage_univ]

namespace CarrierData.Means

abbrev fam : Fam p (G × W) fun _ : LabelSetObject X.act => M where
  act φ := X.mv φ.1
  act_id _ := congrFun X.mv_one
  act_comp _ _ _ := (X.mv_mv _ _ _).symm
  map φ := (X.ρ φ.1).toAddMonoidHom
  map_id _ := LinearMap.congr_fun X.ρ.map_one
  map_comp _ _ := LinearMap.congr_fun (X.ρ.map_mul _ _)
  isMean _ := h.ρ _
  sub j s := allIf M (lab s ⊆ j.S)
  null _ s := allIf M (f ∧ lab s ≠ .univ)
  sub_anti _ _ _ _ l := allIf_mono (labels_mono l).trans
  null_anti _ _ _ _ l := allIf_mono (.imp_right (mt (Set.eq_univ_of_subset (labels_mono l))))
  sub_act φ _ _ _ := allIf_map _ fun l => by rw [X.labels_map_mv_eq_image]; exact (φ.2.mono_left l).image_subset
  null_act _ _ _ _ _ := allIf_map _ (.imp_right (mt (labels_map_mv_eq_univ_iff _ _).1))
  pair _ _ _ := allIf_pair _ _

def T (_ : X.Means p) (j : LabelSetObject X.act) : AddSubgroup N := (X.car j.S).toAddSubgroup

instance (j) : MeanClosed p (h.T j : Set N) := h.car _

def tgt : MeanDiagram p fun j => h.T j where
  map φ := .mk' (fun y => ⟨X.σ φ.1 y, X.map_mem _ φ.2 _ y.2⟩) fun _ _ => Subtype.ext (map_add _ _ _)
  map_id _ y := Subtype.ext (LinearMap.congr_fun X.σ.map_one y.1)
  map_comp _ _ y := Subtype.ext (LinearMap.congr_fun (X.σ.map_mul _ _) y.1)
  isMean _ _ := Subtype.ext (h.σ _ _)

variable [Module (ZMod p) M] [Module (ZMod p) N]

variable {f} in
@[elab_as_elim] theorem ind {j} {P : (h.fam f).FamilyChains j → Prop} (of : ∀ s, lab s ⊆ j.S → ∀ m, P ((h.fam f).of j s m))
    (add : ∀ x y, P x → P y → P (x + y)) (x) : P x := by
  have z : P 0 := by simpa using of [] (by simp) 0
  refine Fam.ind z (fun s _ m k => ?_) add x
  obtain l | rfl := mem_allIf.1 k
  exacts [of s l m, by simpa using z]

variable {f} in
theorem mem_sub_of_labels_subset {j : LabelSetObject X.act} {s} (l : lab s ⊆ j.S) (m) : m ∈ (h.fam f).sub j s := mem_allIf.2 (.inl l)

theorem free : (h.fam f).cx.Free := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := ZMod p) (M := M)
  let fr (s : List (G × W)) : G := (s.map Prod.fst).headD 1
  let ok (s : List (G × W)) := s ≠ [] ∧ ¬ (f ∧ lab s ≠ .univ)
  have okm (γ) {s} (o : ok s) : ok (s.map (X.mv γ)) := ⟨by simpa using o.1, by rw [Ne, labels_map_mv_eq_univ_iff]; exact o.2⟩
  have frm (γ) {s} (o : ok s) : fr (s.map (X.mv γ)) = γ * fr s := by cases s; exacts [(o.1 rfl).elim, rfl]
  clear_value fr
  let B := {s // ok s ∧ fr s = 1} × ι
  refine ⟨B, fun x => ⟨lab x.1.1⟩, fun x => (h.fam f).of _ x.1.1 (b x.2), fun x => ⟨x.1.1.length - 1, Sys.of_mem (by simp)⟩, fun j => ?_⟩
  let I := Σ x : B, (⟨lab x.1.1⟩ : LabelSetObject X.act) ⟶ j
  let ix (s) (o : ok s ∧ lab s ⊆ j.S) (i : ι) : I :=
    ⟨(⟨s.map (X.mv (fr s)⁻¹), okm _ o.1, by simp [frm _ o.1]⟩, i), fr s, by rw [Set.mapsTo_iff_image_subset, ← X.labels_map_mv_eq_image]; simpa using o.2⟩
  let η (s : List (G × W)) (m : M) : I →₀ ZMod p := if o : ok s ∧ lab s ⊆ j.S then (b.repr m).mapDomain (ix s o) else 0
  have co : (h.fam f).IsCo j η := ⟨fun _ => dif_neg (·.1.1 rfl), fun s _ m _ n _ => by
    simp only [η, map_add, Finsupp.mapDomain_add]; split_ifs <;> simp, fun s _ m _ k => by
    obtain k | rfl := mem_allIf.1 k
    exacts [dif_neg (·.1.2 k), by simp [η]]⟩
  have eq (x : I) : (h.fam f).cx.map x.2 ((h.fam f).of _ x.1.1.1 (b x.1.2)) = (h.fam f).of j (x.1.1.1.map (X.mv x.2.1)) (X.ρ x.2.1 (b x.1.2)) :=
    Fam.push_of _ (h.mem_sub_of_labels_subset subset_rfl _)
  simp only [eq]
  replace co : (h.fam f).IsCo j fun s m => η s (X.ρ (fr s)⁻¹ m) := ⟨fun _ => co.nil _, fun s n x a y b => by
    rw [map_add]; exact co.add s n _ (allIf_map (X.ρ _).toAddMonoidHom id a) _ (allIf_map (X.ρ _).toAddMonoidHom id b),
    fun s n x a b => co.null s n _ (allIf_map (X.ρ _).toAddMonoidHom id a) (allIf_map (X.ρ _).toAddMonoidHom id b)⟩
  refine bijective_iff_has_inverse.2 ⟨((h.fam f).sys j).desc fun s m => η s (X.ρ (fr s)⁻¹ m), fun z => ?_, fun z => ?_⟩
  · induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y a b => rw [map_add, map_add, a, b]
    | single x r =>
      have l : lab (x.1.1.1.map (X.mv x.2.1)) ⊆ j.S := by rw [X.labels_map_mv_eq_image]; exact x.2.2.image_subset
      have e : fr (x.1.1.1.map (X.mv x.2.1)) = x.2.1 := by rw [frm _ x.1.1.2.1, x.1.1.2.2, mul_one]
      have o := And.intro (okm x.2.1 x.1.1.2.1) l
      have : ix _ o x.1.2 = x := Sigma.subtype_ext (Prod.ext (Subtype.ext (by simp [ix, e])) rfl) e
      rw [Finsupp.linearCombination_single, map_smul, co.desc_of (h.mem_sub_of_labels_subset l _), e, show η _ _ = _ from dif_pos o]
      simp [this]
  · induction z using h.ind with
    | add x y a b => rw [map_add, map_add, a, b]
    | of s l m =>
      rw [co.desc_of (h.mem_sub_of_labels_subset l _)]
      by_cases o : ok s
      · let φ := (AddMonoidHom.mk' (fun m => (h.fam f).of j s (X.ρ (fr s) m)) fun _ _ => by
          rw [map_add]; exact Fam.of_add (h.mem_sub_of_labels_subset l _) (h.mem_sub_of_labels_subset l _)).toZModLinearMap p
        rw [show η _ _ = _ from dif_pos ⟨o, l⟩, Finsupp.linearCombination_mapDomain]
        have := Finsupp.apply_linearCombination (ZMod p) φ b (b.repr (X.ρ (fr s)⁻¹ m))
        simpa [φ, ix, comp_def] using this.symm
      · rw [show η _ _ = _ from dif_neg (o ·.1), map_zero]
        exact (Sys.of_eq_zero ((or_iff_not_and_not.2 o).imp_right fun k => .inr (mem_allIf.2 (.inl k)))).symm

end CarrierData.Means

def homog {V M : Type} (e : ℤ) (c : List V → M → N) (s : List V) (m : M) : N := if (s.length : ℤ) - 1 + e = 0 then c s m else 0

theorem cob_homog {V M : Type} (e : ℤ) (c : List V → M → N) : cob (homog (e + 1) c) = homog e (cob c) := by
  ext s m
  rw [homog, cob_apply, cob_apply]
  split_ifs with h
  exacts [cob_congr fun t _ l => if_pos (by omega), cob_mem (S := (⊥ : AddSubgroup N)) fun t _ l => if_neg (by omega)]

theorem homog_closed {V M : Type} (e : ℤ) {c : List V → M → N} (h : cob c = 0) : cob (homog e c) = 0 := by
  rw [← sub_add_cancel e 1, cob_homog, h]; ext; simp [homog]

theorem CarrierData.Tot.homog {A c} (t : X.Tot A c) (e) : X.Tot A (homog e c) := by
  constructor <;> intros <;> simp only [EisensteinKronecker₂.homog, List.length_map] <;> split_ifs <;> simp [t.nil, t.add, t.mem, t.eqv, *]

namespace CarrierData.Means
variable [Module (ZMod p) M] [Module (ZMod p) N]

structure Rel (e : ℤ) (g : ∀ j, (h.fam f).FamilyChains j → h.T j) (c : List (G × W) → M → N) : Prop where
  isNat : IsNat (𝟭 _) (h.fam f).cx h.tgt.cx e g
  eq : ∀ j s, lab s ⊆ j.S → ∀ m, (g j ((h.fam f).of j s m)).1 = c s m

variable {h f} {e : ℤ} {g : ∀ j, (h.fam f).FamilyChains j → h.T j} {c : List (G × W) → M → N}

theorem nat_of (n : IsNat (𝟭 _) (h.fam f).cx h.tgt.cx e g) (γ) {j s} (l : lab s ⊆ j.S) (m) :
    (g ⟨.univ⟩ ((h.fam f).of _ (s.map (X.mv γ)) (X.ρ γ m))).1 = X.σ γ (g j ((h.fam f).of j s m)) :=
  let φ : j ⟶ ⟨.univ⟩ := ⟨γ, fun _ _ => trivial⟩
  congrArg Subtype.val ((congrArg (g _) (Fam.push_of φ (h.mem_sub_of_labels_subset l m))).symm.trans (n.nat φ _))

theorem exists_co (n : IsNat (𝟭 _) (h.fam f).cx h.tgt.cx e g) : ∃ c, h.Rel f e g c :=
  ⟨fun s m => g ⟨.univ⟩ ((h.fam f).of _ s m), n, fun j s l m => by simpa using (nat_of n 1 l m).symm⟩

variable (h) in
theorem exists_nat (hf : f → ∀ S ≠ .univ, X.car S = ⊥) (t : X.Tot ⊤ c) (e) : ∃ g, h.Rel f e g (homog e c) := by
  have t' := t.homog e
  let η (j : LabelSetObject X.act) (s m) : h.T j := if l : lab s ⊆ j.S then ⟨_, X.mono l (t'.mem s m)⟩ else 0
  have eq {j s m} (k : m ∈ (h.fam f).sub j s) : (η j s m).1 = homog e c s m := by
    by_cases l : lab s ⊆ j.S
    exacts [by simp [η, l], by simp [η, l, (mem_allIf.1 k).resolve_left l, t'.map_zero]]
  have co (j) : (h.fam f).IsCo j (η j) := ⟨fun m => Subtype.ext ((eq (h.mem_sub_of_labels_subset (by simp) m)).trans (t'.nil m)),
    fun s _ m a n b => Subtype.ext (by rw [AddSubgroup.coe_add, eq a, eq b, eq (add_mem a b), t'.add]), fun s _ m a b => Subtype.ext ((eq a).trans (by
      obtain k | rfl := mem_allIf.1 b
      exacts [(hf k.1 _ k.2).le (t'.mem s m), t'.map_zero s]))⟩
  have : (h.fam f).NatCo (𝟭 _) h.tgt.cx e η := ⟨co, fun j s _ m k => Dg.mem_complex_degree_iff.2 (or_iff_not_imp_left.2 fun n => Subtype.ext ((eq k).trans (if_neg n))),
    fun φ s n m k => Subtype.ext (((eq ((h.fam f).sub_act φ s n m k)).trans (t'.inv φ.1 s m)).trans (congrArg (X.σ φ.1) (eq k).symm))⟩
  exact ⟨fun j => ((h.fam f).sys j).desc (η j), this.isNat, fun j s l m => by rw [(co j).desc_of (h.mem_sub_of_labels_subset l m), eq (h.mem_sub_of_labels_subset l m)]⟩

namespace Rel
variable (r : h.Rel f e g c)
include r

theorem add (j x y) : g j (x + y) = g j x + g j y := r.isNat.add j x y

theorem top (s m) : c s m = g ⟨.univ⟩ ((h.fam f).of _ s m) := (r.eq ⟨.univ⟩ s (Set.subset_univ _) m).symm

theorem tot : X.Tot ⊤ c where
  nil m := by rw [r.top, Fam.of, Sys.of_nil]; exact congrArg Subtype.val (r.isNat.map_zero _)
  add s m n := by
    simp only [r.top]
    rw [Fam.of_add (h.mem_sub_of_labels_subset (Set.subset_univ _) _) (h.mem_sub_of_labels_subset (Set.subset_univ _) _), r.add]; rfl
  mem s m := r.eq ⟨lab s⟩ s subset_rfl m ▸ (g ⟨lab s⟩ _).2
  eqv γ _ s m := by simp only [r.top]; exact nat_of r.isNat γ (Set.subset_univ _) m

theorem homog : homog e c = c := funext₂ fun s m => ite_eq_left_iff.2 fun n => ((r.top s m).trans (congrArg Subtype.val
  ((Dg.mem_complex_degree_iff.1 (r.isNat.deg ⟨.univ⟩ (Sys.of_mem (s := s) (a := m) (n := s.length - 1) (by simp)))).resolve_left n))).symm

theorem eq_d {j s} (l : lab s ⊆ j.S) (m) : (g j (d ((h.fam f).of j s m))).1 = cob c s m := by
  rw [Fam.d_of (h.mem_sub_of_labels_subset l m), cob_apply]
  exact (map_cob ((h.T j).subtype.comp (.mk' (g j) (r.add j))) _ s).trans (cob_congr fun t k _ => r.eq j t ((labels_mono k).trans l) m)

theorem isMap_iff : IsMap (𝟭 _) (h.fam f).cx h.tgt.cx e g ↔ cob c = 0 := by
  refine ⟨fun k => funext₂ fun s m => (r.eq_d (j := ⟨.univ⟩) (Set.subset_univ _) m).symm.trans (congrArg Subtype.val (k.comm _ _).symm),
    fun k => ⟨r.isNat, fun j x => (?_ : g j (d x) = 0).symm⟩⟩
  induction x using h.ind with
  | add x y a b => rw [map_add, r.add, a, b, add_zero]
  | of s l m => exact Subtype.ext ((r.eq_d l m).trans (congrFun₂ k s m))

theorem null_iff (hf : f → ∀ S ≠ .univ, X.car S = ⊥) : Null (𝟭 _) (h.fam f).cx h.tgt.cx e g ↔ ∃ b, X.Tot ⊤ b ∧ c = cob b := by
  constructor
  · rintro ⟨u, n, k⟩
    obtain ⟨b, w⟩ := exists_co n
    exact ⟨b, w.tot, funext₂ fun s m => ((r.top s m).trans (congrArg Subtype.val ((k _ _).trans (zero_add _)))).trans (w.eq_d (Set.subset_univ _) m)⟩
  · rintro ⟨b, t, rfl⟩
    obtain ⟨u, w⟩ := h.exists_nat hf t (e + 1)
    refine ⟨u, w.isNat, fun j x => (?_ : g j x = u j (d x)).trans (zero_add _).symm⟩
    induction x using h.ind with
    | add x y a b => rw [map_add, r.add, a, b, w.add]
    | of s l m => exact Subtype.ext (by rw [w.eq_d l, r.eq j s l, cob_homog, r.homog])

theorem sub {g' c'} (r' : h.Rel f e g' c') : h.Rel f e (fun j x => g j x - g' j x) (c - c') :=
  ⟨r.isNat.sub r'.isNat, fun j s l m => congrArg₂ (· - ·) (r.eq j s l m) (r'.eq j s l m)⟩

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.CarrierData.Means.Rel
