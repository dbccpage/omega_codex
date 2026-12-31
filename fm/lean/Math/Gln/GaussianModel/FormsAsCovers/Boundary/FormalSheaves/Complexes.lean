import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.DegreeNorms
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main

noncomputable section
namespace FormsAsCovers.Boundary.Big
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Cox
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {E F : 𝔸.Large R} {y z : Form 𝒜}

abbrev on (y : Form 𝒜) (E : 𝔸.Large R) : 𝔸.Large R := cone (E.times y.cen y.g)

def onIso (y : Form 𝒜) (e : E ≅ F) : on y E ≅ on y F := (coneCongr e ((𝔸.twist R y.g).mapIso e) (comp_times _).symm).symm

theorem ext_on_mul (y z : Form 𝒜) (E : 𝔸.Large R) : IsExt (on y E) (on (y * z) E) ((𝔸.twist R y.g).obj (on z E)) :=
  have ⟨e, h⟩ := exists_times_mul y z E
  (ext_comp rfl).of_iso (.refl _) (coneCongr (.refl _) e (h.symm.trans (Category.id_comp _).symm)).symm (coneMap ..)

theorem esize_retract (s : Retract E F) : esize E ≤ esize F := by
  simp only [esize_eq_esum_first]
  exact finiteSupportSum_mono fun j => Finset.sum_le_sum fun n _ => by simpa using! (hrank_comp_le_left s.i s.r (n • 𝔸.h) j).trans (hrank_le_tgt ..)

theorem esize_le (k : Kills y (𝟙 E)) : esize E ≤ esize ((𝔸.twist R (-y.g)).obj (on y E)) :=
  have ⟨v, h⟩ := (tri_cone _).desc (𝟙 _) ((Category.comp_id _).trans (kills_id.1 k))
  (esize_iso ((𝔸.twistAdd R _ _ _ (add_neg_cancel y.g) ≪≫ 𝔸.twistZero R).app E)).ge.trans
    (esize_retract (Retract.map ⟨toCone _, v, h⟩ (𝔸.twist R (-y.g))))

variable (𝔸 R) in
def Obj : Type 1 := Quotient (isIsomorphicSetoid (𝔸.Large R))

def cls (E : 𝔸.Large R) : Obj 𝔸 R := Quotient.mk _ E

theorem cls_eq : cls E = cls F ↔ Nonempty (E ≅ F) := Quotient.eq

variable [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {l : Multiset (P → ℝ)} {g g' : G}

def step (u : P → ℝ) : Obj 𝔸 R → Obj 𝔸 R := Quotient.map (on (K.form (K.deg u))) fun _ _ => Nonempty.map (onIso _)

theorem step_comm : LeftCommutative (step (R := R) K) := ⟨fun _ _ => Quotient.ind fun _ => cls_eq.2 ⟨timesComm ..⟩⟩

variable (M : 𝔸.Large R)

def steps (l : Multiset (P → ℝ)) : Obj 𝔸 R := @Multiset.foldr _ _ (step K) (step_comm K) (cls M) l

def iter (l : Multiset (P → ℝ)) : 𝔸.Large R := Quotient.out (steps K M l)

def iterZero : iter K M 0 ≅ M := (cls_eq.1 (Quotient.out_eq _)).some

def iterCons (g l) : iter K M (K.ord g ::ₘ l) ≅ on (K.form g) (iter K M l) := Nonempty.some <| cls_eq.1 <| by
  have h (l) : cls (iter K M l) = steps K M l := Quotient.out_eq _
  have := step_comm (R := R) K
  rw [h, steps, Multiset.foldr_cons, ← steps, ← h]
  exact congrArg (fun g => cls (on (K.form g) (iter K M l))) (K.deg_ord g)

open Classical ZeroObject in
def sheaf (E : 𝔸.Large R) : IsomorphismClass 𝔸 R := if h : isFin _ E then ob ⟨E, h⟩ else ob 0

theorem sheaf_eq (N : 𝔸.Mod R) (e : E ≅ N.obj) : sheaf E = ob N := by
  simpa only [sheaf, N.2.of_iso e.symm, ↓reduceDIte] using ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ e⟩

variable [NeZero r] [Algebra ℚ R] {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) {t : G} (pos : 0 ≤ K.ord t) (one : isFin _ (on (K.form t) M))

structure IsKilledBy (D : P → ℝ) (l : Multiset (P → ℝ)) : Prop where
  eff : (K.sheaves reg R).Eff D
  all : ∀ u ∈ l, (K.sheaves reg R).Eff u
  kills : Kills (K.form (K.deg D)) (𝟙 (iter K M l))

include pos one in
theorem isFin_on_form_iter (k : ℕ) (h : ∀ u ∈ l, (K.sheaves reg R).Eff u) : isFin _ (on (K.form (k • t)) (iter K M l)) := by
  induction l using Multiset.induction with
  | cons u l ih =>
    obtain ⟨e, k⟩ := Multiset.forall_mem_cons.1 h
    obtain ⟨g, -, rfl⟩ := K.of_eff e
    exact (res (K.form g) ⟨_, ih k⟩).2.of_iso (timesComm .. ≪≫ onIso _ (iterCons ..).symm)
  | empty => ?_
  refine .of_iso ?_ (onIso _ (iterZero K M).symm)
  induction k with
  | zero => rw [zero_smul, form_zero]; exact .of_isZero (avoids_iff.1 (avoids_one M))
  | succ k ih => rw [succ_nsmul, K.form_add (by rw [map_nsmul]; exact nsmul_nonneg pos k) pos]; exact (ext_on_mul ..).fin₂ ih (KeepsFin.fin one)

include pos one in
variable {K M reg} in
theorem IsKilledBy.fin {k : ℕ} (h : IsKilledBy K M reg (k • K.ord t) l) : isFin _ (iter K M l) :=
  (esize_le (by simpa only [map_nsmul, deg_ord] using h.kills)).trans_lt (KeepsFin.fin (isFin_on_form_iter K M reg pos one k h.all))

def cones : Cones (K.sheaves reg R) (K.ord t) where
  obj l := (sheaf (iter K M l)).twist (-K.deg l.sum)
  Dies := IsKilledBy K M reg
  eff h := ⟨h.1, h.2⟩
  mono h d le := ⟨⟨d, h.1.2.trans le⟩, h.2, by
    obtain ⟨g, p, rfl⟩ := K.of_eff h.1
    obtain ⟨g', rfl⟩ := K.mem_div.1 d
    exact h.kills.of_dvd ⟨_, by simpa only [deg_ord] using (K.form_sub p le).symm⟩⟩
  self e h := ⟨eff_nsmul e 2, Multiset.forall_mem_cons.2 ⟨e, h⟩, by
    obtain ⟨g, p, rfl⟩ := K.of_eff e
    rw [two_smul, map_add, deg_ord, K.form_add p p]
    exact kills_iso (iterCons ..).symm (Mods.kills_cone ..)⟩
  cons h e := ⟨eff_nsmul h.1 2, Multiset.forall_mem_cons.2 ⟨e, h.2⟩, by
    obtain ⟨g, p, rfl⟩ := K.of_eff h.1
    obtain ⟨g', -, rfl⟩ := K.of_eff e
    have k := K.deg_ord g ▸ h.kills
    rw [two_smul, map_add, deg_ord, K.form_add p p]
    exact kills_iso (iterCons ..).symm (Mods.kills_ext (ext_cone _).rot (kills_twist_obj.2 k) ((kills_shift 1).2 k))⟩
  inf h k d := ⟨eff_nsmul ⟨d, le_inf h.1.2 k.1.2⟩ 2, h.2, by
    obtain ⟨g, p, rfl⟩ := K.of_eff h.1
    obtain ⟨g', p', rfl⟩ := K.of_eff k.1
    obtain ⟨c, e⟩ := K.mem_div.1 d
    have q := (le_inf p p').trans e.ge
    have h := h.kills
    have k := k.kills
    rw [deg_ord, ← K.form_sub q (e.trans_le inf_le_left)] at h
    rw [deg_ord, ← K.form_sub q (e.trans_le inf_le_right)] at k
    rw [← e, two_smul, map_add, deg_ord, K.form_add q q]
    exact kills_sq (K.noZero (by rw [map_sub, map_sub, ← inf_sub, e, sub_self])) h k⟩
  cone {l _ _} h e := by
    obtain ⟨g, -, rfl⟩ := K.of_eff e
    let N : 𝔸.Mod R := ⟨_, h.fin pos one⟩
    change _ = IsomorphismClass.cone (K.form (K.deg _)) _
    rw [sheaf_eq (res (K.form g) N) (iterCons ..), sheaf_eq N (.refl _), IsomorphismClass.cone_twist, cone_isoClass, IsomorphismClass.twist_twist]
    simp
  add {l _ _ _ _} h k := by
    obtain ⟨g, p, rfl⟩ := K.of_eff (h.2 _ (Multiset.mem_cons_self ..))
    obtain ⟨g', p', rfl⟩ := K.of_eff (k.2 _ (Multiset.mem_cons_self ..))
    let X : 𝔸.Mod R := ⟨_, (h.fin pos one).of_iso (iterCons ..)⟩
    let Z : 𝔸.Mod R := ⟨_, (k.fin pos one).of_iso (iterCons ..)⟩
    have e := K.form_add p p' ▸ ext_on_mul (K.form g) (K.form g') (iter K M l)
    let Y : 𝔸.Mod R := ⟨_, e.fin₂ X.2 (KeepsFin.fin Z.2)⟩
    change IsomorphismClass.Ext (IsomorphismClass.twist (K.deg _) _) _ _
    rw [← map_add, sheaf_eq X (iterCons ..), sheaf_eq Y (iterCons ..), sheaf_eq Z (iterCons ..), IsomorphismClass.twist_twist]
    simp only [Multiset.sum_cons, map_add, map_neg, deg_ord, twist_isoClass, ext_ob_iff_isExt, show -g' + -(g + K.deg l.sum) = -(g + g' + K.deg l.sum) by abel]
    exact ((FinPart.isExt_iff (A := X) (B := Y) (C := (tw g).obj Z) |>.2 e).map _).of_iso (.refl _) (.refl _) (twAdd _ (by abel))
  kills {_ l _} h k := by
    obtain ⟨g, p, rfl⟩ := K.of_eff k.1
    rw [sheaf_eq ⟨_, h.fin pos one⟩ (.refl _), twist_isoClass]
    exact (K.killed_ord p).2 (kills_twist_obj.2 (K.deg_ord g ▸ k.kills))
  mass {l k} h := by
    let N : 𝔸.Mod R := ⟨_, h.fin pos one⟩
    have z : Kills (K.form (k • t)) (𝟙 ((tw (-K.deg l.sum)).obj N).obj) := kills_twist_obj.2 (by simpa only [map_nsmul, deg_ord] using! h.kills)
    have le : ((ob N).twist (-K.deg l.sum)).mass ≤ (((ob N).twist (-K.deg l.sum)).cone (K.form (k • t))).mass := by
      simp only [twist_isoClass, cone_isoClass, mass_isoClass]
      exact ENNReal.toReal_mono (ne_of_lt (ObjectProperty.FullSubcategory.property (P := isFin _) _)) (esize_le z)
    change IsomorphismClass.mass _ ≤ IsomorphismClass.mass _
    rw [← map_nsmul, sheaf_eq (res (K.form (k • t)) N) (iterCons ..), sheaf_eq N (.refl _), Multiset.sum_cons, map_add, deg_ord, neg_add_rev]
    rwa [IsomorphismClass.cone_twist, cone_isoClass, IsomorphismClass.twist_twist] at le

variable {K M reg}

theorem IsKilledBy.cancel {D} (p : 0 ≤ K.ord g) (a : Avoids (K.form g) M) (e : (K.sheaves reg R).Eff D) (h : IsKilledBy K M reg (D + K.ord g) l) : IsKilledBy K M reg D l := by
  have (l : Multiset _) (h : ∀ u ∈ l, (K.sheaves reg R).Eff u) : Avoids (K.form g) (iter K M l) := by
    induction l using Multiset.induction with
    | empty => exact (avoidsClass _).iso (iterZero K M).symm a
    | cons u l ih =>
      obtain ⟨e, k⟩ := Multiset.forall_mem_cons.1 h
      obtain ⟨g, -, rfl⟩ := K.of_eff e
      exact (avoidsClass _).iso (iterCons ..).symm ((avoidsClass _).ext₃ (ext_cone _) (ih k) ((ih k).twist _))
  refine ⟨e, h.2, ?_⟩
  obtain ⟨d, q, rfl⟩ := K.of_eff e
  have k := h.kills
  rw [map_add, deg_ord, deg_ord, K.form_add q p, kills_mul] at k
  rw [deg_ord]; exact (this l h.2).eq_zero k

theorem isKilledBy_of_kills (p : 0 ≤ K.ord g) (k : Kills (K.form g) (𝟙 M)) : IsKilledBy K M reg (K.ord g) 0 :=
  ⟨⟨K.mem_div.2 ⟨g, rfl⟩, p⟩, by simp, by rw [deg_ord]; exact kills_iso (iterZero K M).symm k⟩

end FormsAsCovers.Boundary.Big
