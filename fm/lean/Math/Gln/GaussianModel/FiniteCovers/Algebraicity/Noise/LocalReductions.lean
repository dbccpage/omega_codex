import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.LocalTerms
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FiniteModel
open scoped FiniteCoverTheory.Flags

noncomputable section

namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre State FinAb FinElements
variable {G : Type} {W : Ground G} {I : Index} {A B : FinAb I} {T : Type*} [Plots I T]

structure Spot (I : Index) (G : Type) where
  p : I.P
  γ : G
  δ : I.K

instance : Plots I (Spot I G) where
  IsPlot k := (IsPlot fun j => ((k j).p, (k j).δ)) ∧ ∃ γ, ∀ j, (k j).γ = γ
  const k := ⟨Plots.const (k.p, k.δ), k.γ, fun _ => rfl⟩
  comp {_ _ k _} f e h := ⟨Plots.comp (p := fun j => ((k j).p, (k j).δ)) f e h.1, h.2.imp fun _ h _ => h _⟩

@[fun_prop] theorem Internal.spot {p : T → I.P} {δ : T → I.K} (γ : G) (hp : Internal p) (hδ : Internal δ) :
    Internal fun x => Spot.mk (p x) γ (δ x) := ⟨fun h => ⟨(hp.prodMk hδ).plot h, γ, fun _ => rfl⟩⟩

namespace Fibre.State

structure IsMark (n : (W.generic I).State A) : Prop where
  neutral : n.Neutral
  le_one : n ≤ 1

variable {m n : (W.generic I).State A} {n' : (W.generic I).State B}

theorem isMark_bot : (⊥ : (W.generic I).State A).IsMark := ⟨neutral_bot, bot_le⟩
theorem isMark_one : (1 : (W.generic I).State A).IsMark := ⟨neutral_one, le_rfl⟩
theorem IsMark.map (h : n.IsMark) (f : A.Hom B) : (n.map f).IsMark := ⟨h.1.map f, (map_mono h.2).trans (isSelfPairedNoise_one.map f).le_one⟩
theorem IsMark.pull (h : n.IsMark) (f : A.Hom B) (k : n'.IsMark) : (n.pull f n').IsMark := ⟨h.1.pull f k.1, pull_le.trans h.2⟩
theorem IsMark.prod (h : n.IsMark) (k : n'.IsMark) : (n.prod n').IsMark := ⟨h.1.prod k.1, (prod_mono h.2 k.2).trans_eq one_prod_one⟩
theorem IsMark.sup (h : m.IsMark) (k : n.IsMark) : (m ⊔ n).IsMark := ⟨h.1.sup k.1, sup_le h.2 k.2⟩
theorem IsMark.inf (h : m.IsMark) (k : n.IsMark) : (m ⊓ n).IsMark := ⟨h.1.inf k.1, inf_le_left.trans h.2⟩
theorem IsMark.smul (h : n.IsMark) {a : I.K} (k : a ≤ 1) : (a • n).IsMark := ⟨h.1.smul a, (smul_le_smul k h.2).trans_eq State.one_smul⟩
theorem isMark_subgroup (H : ∀ i, AddSubgroup (A i)) : ((W.generic I).subgroup H).IsMark := ⟨neutral_subgroup H, (isSelfPairedNoise_subgroup H).le_one⟩

end Fibre.State

namespace Local

section
variable {φ : Fibre I} {H K : ∀ i, AddSubgroup (A i)} {H' : ∀ i, AddSubgroup (B i)} {x : φ.E A}

theorem exists_ker (H : ∀ i, AddSubgroup (A i)) : ∃ (B : FinAb I) (f : A.Hom B), H = fun i => (f i).ker :=
  ⟨⟨⟨fun i => A i ⧸ H i, A.tame.of_le <| .of_forall fun i => by
    have := I.U_pos i
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exacts [mod_cast Nat.card_pos, Nat.card_le_card_of_surjective _ QuotientAddGroup.mk_surjective]⟩⟩,
    fun i => QuotientAddGroup.mk' (H i), funext fun _ => (QuotientAddGroup.ker_mk' _).symm⟩

theorem mem_subgroup_comap (f : A.Hom B) (h : x ∈ (1 : φ.State A)) :
    x ∈ φ.subgroup (fun i => (H' i).comap (f i)) ↔ f.app x ∈ φ.subgroup H' := by
  obtain ⟨C, g, rfl⟩ := exists_ker H'
  rw [show (fun i => (g i).ker.comap (f i)) = fun i => (g.comp f i).ker from rfl, subgroup_ker, subgroup_ker]
  simp [h, (isSelfPairedNoise_one.map f).le_one (app_mem_map f h)]

theorem mem_subgroup_inf : x ∈ φ.subgroup (fun i => H i ⊓ K i) ↔ x ∈ φ.subgroup H ∧ x ∈ φ.subgroup K := by
  obtain ⟨B, f, rfl⟩ := exists_ker H
  obtain ⟨C, g, rfl⟩ := exists_ker K
  rw [show (fun i => (f i).ker ⊓ (g i).ker) = fun i => (f.prod g i).ker from funext fun i => (AddMonoidHom.ker_prod ..).symm]
  simp only [subgroup_ker, mem_pull, mem_bot, prod_app, pair_eq_zero]
  tauto

theorem internal_subgroup {H : T → ∀ i, AddSubgroup (A i)} (h : Indexed H) : Internal fun x => φ.subgroup (H x) :=
  ⟨fun k => let ⟨g, e⟩ := h.plot k
    ⟨⟨fun i j => (((φ.S i).quot (g i j)) + ((φ.S i).whole (A i) (-1))),
      fun j => Flag.RepresentsFlag.congr (is_subgroup _) ((e j).mono fun i e => by rw [e])⟩,
      1, fun _ => (isSelfPairedNoise_subgroup _).le_one.trans_eq State.one_smul.symm⟩⟩

end

structure Obj (W : Ground G) (A : FinAb I) where
  state : (W.generic I).State A
  mark : (W.generic I).State A
  isMark : mark.IsMark

instance : Plots I (Obj W A) := .induced fun Y => (Y.state, Y.mark)

theorem internal_iff {Y : T → Obj W A} : Internal Y ↔ (Internal fun x => (Y x).state) ∧ Internal fun x => (Y x).mark :=
  ⟨fun h => ⟨⟨fun k => (h.plot k).1⟩, ⟨fun k => (h.plot k).2⟩⟩, fun h => ⟨fun k => ⟨h.1.plot k, h.2.plot k⟩⟩⟩

private theorem map_prod_le {C : FinAb I} {φ : Fibre I} {f : A.Hom B} {g : A.Hom C} {X : φ.State A} {Y : φ.State B} {Z} :
    X.map (f.prod g) ≤ Y.prod Z ↔ X.map f ≤ Y ∧ X.map g ≤ Z := by
  simp [map_le_iff, State.mem_prod, forall_and]

variable (W I) in
@[reducible] def nullity : Nullity I (Spot I G) where
  Obj := Obj W
  Mor f Y Z := Y.state.map f ≤ Z.state ∧ Y.mark.map f ≤ Z.mark
  prod Y Z := ⟨Y.state.prod Z.state, Y.mark.prod Z.mark, Y.isMark.prod Z.isMark⟩
  null k Y H := Y.state.term (k.p, k.γ) k.δ (Y.mark ⊓ (W.generic I).subgroup H)
  mor_id := by simp
  mor_zero := by simp
  mor_sub := by
    simp only [map_le_iff, Hom.sub_app]
    exact fun h k => ⟨fun x m => sub_mem (h.1 x m) (k.1 x m), fun x m => sub_mem (h.2 x m) (k.2 x m)⟩
  mor_comp h k := ⟨(State.map_map _).ge.trans ((State.map_mono k.1).trans h.1), (State.map_map _).ge.trans ((State.map_mono k.2).trans h.2)⟩
  mor_prod := by
    intros
    simp only [map_prod_le]
    tauto
  null_bot {A} k Y := by
    rw [show (fun i => (⊥ : AddSubgroup (A i))) = fun i => (Hom.id A i).ker from rfl, subgroup_ker]
    simp
  null_mono k Y H K h := term_mono (Y.isMark.inf (isMark_subgroup H)).1 (Y.isMark.inf (isMark_subgroup K)).1
    (inf_le_inf_left _ (subgroup_mono h))
  null_prod {A B} k Y Z H K := by
    rw [← term_prod]
    refine congrArg _ (ext_mem fun x => ?_)
    rw [mem_inf, and_congr_right fun h => (mem_subgroup_inf (H := fun i => (H i).comap (Hom.fst A B i))
      (K := fun i => (K i).comap (Hom.snd A B i))).trans (and_congr (mem_subgroup_comap _ ((Y.isMark.prod Z.isMark).2 h))
      (mem_subgroup_comap _ ((Y.isMark.prod Z.isMark).2 h))) |>.trans (Iff.refl _) |> Iff.trans
        (Iff.refl (x ∈ (W.generic I).subgroup (A := A.prod B) fun i => (H i).prod (K i)))]
    simp only [State.mem_prod, mem_inf]
    tauto
  null_split {A B f Y Z} k H K h := by
    have a := Y.isMark.inf (isMark_subgroup H)
    have b := Z.isMark.inf (isMark_subgroup K)
    refine (term_split h.1 a.1 b.1).trans (add_le_add (term_mono (a.pull f b).1 (Y.isMark.inf (isMark_subgroup _)).1 ?_)
      (term_mono ((a.map f).sup b).1 (Z.isMark.inf (isMark_subgroup _)).1 (sup_le ?_ ?_)))
    · simp only [le_iff, mem_pull, mem_inf, mem_subgroup_inf]
      exact fun x m => ⟨m.1.1, m.1.2, (mem_subgroup_comap f (Y.isMark.2 m.1.1)).2 m.2.2⟩
    · simp only [map_le_iff, mem_inf]
      exact fun x m => ⟨map_le_iff.1 h.2 x m.1, (mem_subgroup_comap f (Y.isMark.2 m.1)).1 <|
        subgroup_mono (.of_forall fun i => AddSubgroup.map_le_iff_le_comap.1 le_sup_left) m.2⟩
    · exact inf_le_inf_left _ (subgroup_mono (.of_forall fun _ => le_sup_right))

variable (W I) in
theorem hasFamilies : (nullity W I).HasFamilies where
  nonempty _ := ⟨⊥, ⊥, isMark_bot⟩
  prod h k := internal_iff.2 ⟨internal_prod (internal_iff.1 h).1 (internal_iff.1 k).1, internal_prod (internal_iff.1 h).2 (internal_iff.1 k).2⟩
  null {A J k Y H} hk hY hH := by
    obtain ⟨h, γ, e⟩ := hk.isPlot
    simp only [e]
    exact internal_term γ (internal_iff.1 hY).1 h.internal.fst h.internal.snd (internal_inf (internal_iff.1 hY).2 (internal_subgroup hH))
  pi {A J} n Y h := by
    obtain ⟨a, b⟩ := internal_iff.1 h
    have a' (s) : Internal fun j => (Y s j).state := a.comp (f := fun j => (s, j)) (by fun_prop)
    have b' (s) : Internal fun j => (Y s j).mark := b.comp (f := fun j => (s, j)) (by fun_prop)
    refine ⟨fun s => ⟨.pi n fun j => (Y s j).state, .pi n fun j => (Y s j).mark, neutral_pi (b' s) fun j _ => (Y s j).isMark.1,
      (pi_le_iff (b' s)).2 fun j _ => ((Y s j).isMark.map _).2⟩, internal_iff.2 ⟨internal_pi n a, internal_pi n b⟩, fun s j lt => ?_⟩
    exact ⟨⟨map_le_iff.2 fun x m => (State.mem_pi (a' s)).1 m j lt, map_le_iff.2 fun x m => (State.mem_pi (b' s)).1 m j lt⟩,
      (pi_le_iff (a' s)).1 le_rfl j lt, (pi_le_iff (b' s)).1 le_rfl j lt⟩

theorem dim_split (k) (Y : (hasFamilies W I).model.Noise A) (f : A.Hom B) (Z) :
    (hasFamilies W I).model.dim k (Y.pull f Z) + (hasFamilies W I).model.dim k (Y.map f ⊔ Z) =
      (hasFamilies W I).model.dim k Y + (hasFamilies W I).model.dim k Z := by
  have a : (hasFamilies W I).model.dim k (Y.map f ⊔ Z) + (hasFamilies W I).model.dim k (Y.map f ⊓ Z) =
      (hasFamilies W I).model.dim k (Y.map f) + (hasFamilies W I).model.dim k Z :=
    .trans (congrArg (_ + (nullity W I).dim k ·) (AddSubgroup.ext fun _ => FinModel.Noise.mem_inf (Y := Y.map f) (Y' := Z)))
      ((Y.map f).2.dim_sup Z.2 k)
  have b (Y : (hasFamilies W I).model.Noise A) :
    (hasFamilies W I).model.dim k (Y.map f) + (hasFamilies W I).model.dim k (Y.pull f ⊥) = _ := FinModel.dim_map _ k f Y
  have c := b (Y.pull f Z)
  rw [show (Y.pull f Z).map f = Y.map f ⊓ Z by ext; simp only [FinModel.Noise.mem_map, FinModel.Noise.mem_pull, FinModel.Noise.mem_inf]; grind,
    show (Y.pull f Z).pull f ⊥ = Y.pull f ⊥ by
      ext; simp only [FinModel.Noise.mem_bot, FinModel.Noise.mem_pull]; have := zero_mem Z; grind] at c
  linarith [b Y]

theorem dim_pull (k : Spot I G) (Y : Obj W A) (f : A.Hom B) (Z : Obj W B) :
    (hasFamilies W I).model.dim k (((hasFamilies W I).selfPairedStateNoiseOfObj Y).pull f ((hasFamilies W I).selfPairedStateNoiseOfObj Z)) =
      (Y.state.prod Z.state).term (k.p, k.γ) k.δ ((Y.mark.prod Z.mark).pull (f.coprod (.id B)) ⊥) := by
  let M := (hasFamilies W I).model
  let V : M.Noise (A.prod B) := ((hasFamilies W I).selfPairedStateNoiseOfObj ((nullity W I).prod Y Z)).pull (f.coprod (.id B)) ⊥
  have mem (x : M.E A) (y : M.E B) : pair x y ∈ V ↔ (x ∈ (hasFamilies W I).selfPairedStateNoiseOfObj Y ∧ y ∈ (hasFamilies W I).selfPairedStateNoiseOfObj Z) ∧ -f.app x = y := by
    refine FinModel.Noise.mem_pull.trans (and_congr ((Nullity.mem_sub_prod (S := nullity W I)).trans ?_) (by simp [neg_eq_iff_add_eq_zero]))
    exact and_congr (congrArg (· ∈ (nullity W I).sub Y) (fst_pair x y)).to_iff (congrArg (· ∈ (nullity W I).sub Z) (snd_pair x y)).to_iff
  have a : M.dim k (V.map (.fst A B)) + M.dim k (V.pull (.fst A B) ⊥) = M.dim k V := M.dim_map k _ V
  have b : M.dim k (V.map (.id _)) + M.dim k (V.pull (.id _) ⊥) = M.dim k V := M.dim_map k _ V
  have c : V.pull (.fst A B) ⊥ = V.pull (.id _) ⊥ := by
    ext z
    obtain ⟨x, y, rfl⟩ := exists_pair z
    simp only [FinModel.Noise.mem_pull, FinModel.Noise.mem_bot, mem, fst_pair, Hom.id_app, pair_eq_zero]
    exact and_congr_right fun h => (and_iff_left_of_imp fun e => by rw [← h.2, e, Hom.app_zero, neg_zero]).symm
  have d : V.map (.fst A B) = ((hasFamilies W I).selfPairedStateNoiseOfObj Y).pull f ((hasFamilies W I).selfPairedStateNoiseOfObj Z) := by
    ext x
    rw [FinModel.Noise.mem_pull, FinModel.Noise.mem_map]
    refine ⟨fun ⟨z, h, e⟩ => ?_, fun h => ⟨_, (mem x _).2 ⟨⟨h.1, neg_mem h.2⟩, rfl⟩, fst_pair ..⟩⟩
    obtain ⟨x, y, rfl⟩ := exists_pair z
    obtain ⟨h, rfl⟩ := (mem ..).1 h
    rw [← e, fst_pair]
    exact ⟨h.1, neg_mem_iff.1 h.2⟩
  rw [FinModel.Noise.map_id] at b
  rw [← d, show M.dim k (V.map (.fst A B)) = M.dim k V by linarith [c ▸ a]]
  refine ((hasFamilies W I).dim_ker k _ _).trans (congrArg (term _ _ _) (ext_mem fun x => ?_))
  rw [subgroup_ker, mem_inf, mem_pull, mem_pull]
  exact and_congr_right fun h => and_iff_right ((Y.isMark.prod Z.isMark).2 h)

end Local

structure Local (W : Ground G) (I : Index) extends FinModel I (Spot I G) where
  hat {A : FinAb I} : (W.generic I).State A → Noise A
  mark {A : FinAb I} : (W.generic I).State A → Noise A
  split {A B : FinAb I} (k Y) (f : A.Hom B) (Z) : dim k (pull f Y Z) + dim k (sup (map f Y) Z) = dim k Y + dim k Z
  hom_hat {A B : FinAb I} {f : A.Hom B} {Y Z} : Y.map f ≤ Z → ∀ x ∈ hat Y, hom f x ∈ hat Z
  hom_mark {A B : FinAb I} {f : A.Hom B} {m n} : m.IsMark → n.IsMark → m.map f ≤ n → ∀ x ∈ mark m, hom f x ∈ mark n
  plot_hat {A : FinAb I} : Internal (hat (A := A))
  dim_hat {A : FinAb I} (k) (Y : (W.generic I).State A) : dim k (hat Y) = Y.dim
  dim_mark {A : FinAb I} (k) {n : (W.generic I).State A} : n.IsMark → dim k (mark n) = n.dim
  hat_hat {A B : FinAb I} (k Y) (f : A.Hom B) (Z) :
    dim k (pull f (hat Y) (hat Z)) = (Y.prod Z).term (k.p, k.γ) k.δ (.pull 1 (f.coprod (.id B)) ⊥)
  hat_mark {A : FinAb I} (k) {Y n} : Y ≤ 1 → n.IsMark → dim k (pull (.id A) (hat Y) (mark n)) = Y.term (k.p, k.γ) k.δ n
  mark_mark {A B : FinAb I} (k) {m n} (f : A.Hom B) : m.IsMark → n.IsMark → dim k (pull f (mark m) (mark n)) = (m.pull f n).dim

open Classical Local in
instance : Nonempty (Local W I) :=
  let obj {A : FinAb I} (n : (W.generic I).State A) : Obj W A := if h : n.IsMark then ⟨1, n, h⟩ else ⟨1, ⊥, isMark_bot⟩
  have e {A : FinAb I} {n : (W.generic I).State A} (h : n.IsMark) : obj n = ⟨1, n, h⟩ := dite_eq_left h
  .intro {
    toFinModel := (hasFamilies W I).model
    hat Y := (hasFamilies W I).selfPairedStateNoiseOfObj ⟨Y, 1, isMark_one⟩
    mark n := (hasFamilies W I).selfPairedStateNoiseOfObj (obj n)
    split := Local.dim_split
    hom_hat h _ := Nullity.app_mem_sub (S := nullity W I) ⟨h, (isMark_one.map _).2⟩
    hom_mark a b h _ := Nullity.app_mem_sub (S := nullity W I) (by rw [e a, e b]; exact ⟨(isMark_one.map _).2, h⟩)
    plot_hat := (hasFamilies W I).noise_internal_modelSubobject (internal_iff.2 ⟨internal_id, internal_const _⟩)
    dim_hat {A} k Y := by
      refine ((hasFamilies W I).noise_dim_modelSubobject_eq_null k _).trans (.trans (congrArg (Y.term _ _) (ext_mem fun x => ?_)) term_one)
      rw [show (fun i => (⊤ : AddSubgroup (A i))) = fun i => ((0 : A.Hom A) i).ker by simp, subgroup_ker]
      simp
    dim_mark {A} k n h := by
      refine ((hasFamilies W I).noise_dim_modelSubobject_eq_null k _).trans (.trans ?_ ((neutral_one.term_eq (v := (k.p, k.γ)) (δ := k.δ) h.1).trans one_pair))
      rw [e h]
      refine congrArg (term 1 _ _) (ext_mem fun x => ?_)
      rw [show (fun i => (⊤ : AddSubgroup (A i))) = fun i => ((0 : A.Hom A) i).ker by simp, subgroup_ker]
      simpa using @h.2 x
    hat_hat k Y f Z := (dim_pull k _ f _).trans (by rw [one_prod_one])
    hat_mark {A} k Y n le h := by
      refine (dim_pull k _ _ _).trans ?_
      have : (State.prod 1 n).pull ((Hom.id A).coprod (.id A)) ⊥ = (n.prod ⊥).map ((Hom.fst A A).prod (Hom.coprod (-.id A) (.id A))) := by
        refine ext_mem fun z => ?_
        obtain ⟨x, y, rfl⟩ := exists_pair z
        simp only [mem_pull, State.mem_prod, mem_bot, State.mem_map, prod_app, coprod_app, fst_pair, snd_pair, Hom.id_app, Hom.neg_app,
          pair_inj, ← neg_eq_iff_add_eq_zero]
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨pair x 0, by simpa using a.2⟩
        · rintro ⟨z, a, rfl, rfl⟩
          simp [a, h.2 a.1]
      rw [e h, this, term, flag_shear]
      refine (congrArg (Flag.term · _ _ _) (mor_iff.2 (?_ : Y.map (-.id A) ≤ 1))).symm.trans
        ((Flag.term_move _).trans (Flag.term_oplus.trans (by simp [term])))
      exact (State.map_mono le).trans (isMark_one.map _).2
    mark_mark k m n f a b := by
      refine (dim_pull k _ f _).trans ?_
      have := dim_map_add_ker (m.prod n) (f.coprod (.id _))
      rw [map_coprod, State.map_id, dim_prod] at this
      rw [e a, e b, one_prod_one, neutral_one.term_eq ((a.prod b).pull _ isMark_bot).1, one_pair]
      linarith [m.dim_split f n] }

opaque Ground.reduced (W : Ground G) (I : Index) : Local W I

namespace Fibre.State

def hat (Y : (W.generic I).State A) : (W.reduced I).Noise A := (W.reduced I).hat Y
def mark (n : (W.generic I).State A) : (W.reduced I).Noise A := (W.reduced I).mark n

variable {Y Z m n : (W.generic I).State A} {Y' n' : (W.generic I).State B} {f : A.Hom B} (k : Spot I G)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Local.dim_add (Y : (W.reduced I).Noise A) (f : A.Hom B) (Z) :
    (W.reduced I).dim k (Y.pull f Z) + (W.reduced I).dim k (Y.map f ⊔ Z) = (W.reduced I).dim k Y + (W.reduced I).dim k Z :=
  (W.reduced I).split k Y f Z

@[simp] theorem dim_hat (Y : (W.generic I).State A) : (W.reduced I).dim k Y.hat = Y.dim := (W.reduced I).dim_hat k Y
theorem IsMark.dim_mark (h : n.IsMark) : (W.reduced I).dim k n.mark = n.dim := (W.reduced I).dim_mark k h

theorem dim_hat_pull (Y : (W.generic I).State A) (f : A.Hom B) (Z : (W.generic I).State B) :
    (W.reduced I).dim k (Y.hat.pull f Z.hat) = (Y.prod Z).term (k.p, k.γ) k.δ (.pull 1 (f.coprod (.id B)) ⊥) :=
  (W.reduced I).hat_hat k Y f Z

theorem dim_hat_inf (le : Y ≤ 1) (h : n.IsMark) : (W.reduced I).dim k (Y.hat ⊓ n.mark) = Y.term (k.p, k.γ) k.δ n :=
  (W.reduced I).hat_mark k le h

@[fun_prop] theorem internal_hat {Y : T → (W.generic I).State A} (h : Internal Y) : Internal fun x => (Y x).hat :=
  (W.reduced I).plot_hat.comp h

theorem map_hat_le (h : Y.map f ≤ Y') : Y.hat.map f ≤ Y'.hat := FinModel.Noise.map_le_iff.2 ((W.reduced I).hom_hat h)

@[gcongr] theorem hat_mono (h : Y ≤ Z) : Y.hat ≤ Z.hat := by simpa using map_hat_le (f := .id A) (by simpa using h)

theorem IsMark.map_mark_le (a : n.IsMark) (b : n'.IsMark) (h : n.map f ≤ n') : n.mark.map f ≤ n'.mark :=
  FinModel.Noise.map_le_iff.2 ((W.reduced I).hom_mark a b h)

theorem IsMark.mark_mono (a : m.IsMark) (b : n.IsMark) (h : m ≤ n) : m.mark ≤ n.mark := by
  simpa using a.map_mark_le (f := .id A) b (by simpa using h)

private theorem eq_of_le {Y Z : (W.reduced I).Noise A} (h : Y ≤ Z) (e : ∀ k, (W.reduced I).dim k Z ≤ (W.reduced I).dim k Y) : Y = Z :=
  (W.reduced I).faithful h e

@[simp] theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Local.dim_bot : (W.reduced I).dim k (⊥ : (W.reduced I).Noise A) = 0 := by
  have : (W.reduced I).dim k (.map ⊥ (.id A)) + (W.reduced I).dim k (⊥ ⊓ ⊥) = (W.reduced I).dim k ⊥ := (W.reduced I).dim_map k (.id A) ⊥
  simpa using this

@[simp] theorem hat_bot : (⊥ : (W.generic I).State A).hat = ⊥ := (eq_of_le bot_le (by simp)).symm
@[simp] theorem mark_bot : (⊥ : (W.generic I).State A).mark = ⊥ := (eq_of_le bot_le (by simp [isMark_bot.dim_mark])).symm

theorem IsMark.mark_pull (a : n.IsMark) (f : A.Hom B) (b : n'.IsMark) : (n.pull f n').mark = n.mark.pull f n'.mark :=
  eq_of_le (fun _ h => FinModel.Noise.mem_pull.2 ⟨(a.pull f b).mark_mono a pull_le h,
    (a.pull f b).map_mark_le b (le_pull_iff.1 le_rfl).2 (FinModel.Noise.app_mem_map f h)⟩)
    fun k => (((W.reduced I).mark_mark k f a b).trans ((a.pull f b).dim_mark k).symm).le

theorem IsMark.mark_push (a : n.IsMark) (f : A.Hom B) (b : n'.IsMark) : (n.map f ⊔ n').mark = n.mark.map f ⊔ n'.mark := by
  have c := (a.map f).sup b
  refine (eq_of_le (sup_le (a.map_mark_le c le_sup_left) (b.mark_mono c le_sup_right)) fun k => ?_).symm
  have := Local.dim_add k n.mark f n'.mark
  rw [← a.mark_pull f b, (a.pull f b).dim_mark, a.dim_mark, b.dim_mark] at this
  linarith [n.dim_split f n', c.dim_mark k]

theorem IsMark.mark_map (a : n.IsMark) (f : A.Hom B) : (n.map f).mark = n.mark.map f := by simpa using a.mark_push f isMark_bot
theorem IsMark.mark_sup (a : m.IsMark) (b : n.IsMark) : (m ⊔ n).mark = m.mark ⊔ n.mark := by simpa using a.mark_push (.id A) b

theorem IsMark.mark_inf (a : m.IsMark) (b : n.IsMark) : (m ⊓ n).mark = m.mark ⊓ n.mark :=
  (congrArg _ pull_id.symm).trans (a.mark_pull (.id A) b)

theorem IsMark.hat_eq (a : n.IsMark) (h : n.IsSelfPairedStateNoise) : n.hat = n.mark := by
  have e (k) := ((dim_hat_inf k a.2 a).trans (a.1.term_eq a.1)).trans h.pair_self
  exact (eq_of_le inf_le_left fun k => by rw [e, dim_hat]).symm.trans (eq_of_le inf_le_right fun k => by rw [e, a.dim_mark])

end Fibre.State
end FiniteCoverTheory.DivisibilityMarkings
