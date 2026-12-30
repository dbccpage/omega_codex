import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ClosedFamily
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.SingleLiftBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words
open Boxes (Surface Sheet Reference)
open Ser (C)

set_option backward.isDefEq.respectTransparency false

variable {K F P G G' Arr B J I E : Type} [OpField K] [OpField F] [Consts K F] {Λ Θ : Degrees K F} {𝔠 : Subring F} {Q : Set Site} {w : ℕ}

set_option maxHeartbeats 600000 in
theorem gauge_comap (R : Rule Arr B) {L : Layout G Arr B} {L' : Layout G' Arr B} {j : G' → G} (tag : ∀ m g, L'.tag m g = L.tag m (j g)) (arr : ∀ m a, j (L'.arr m a) = L.arr m a)
    {V} {X : Ops G V} (v : L.Valid X) (l y) : R.gauge L' l y (X.comap j) = R.gauge L l (FreeRing.map j y) X := by
  have valid {V} {X : Ops G V} (v : L.Valid X) : L'.Valid (X.comap j) := fun m g n a => (congrArg (Commute _ <| X.op ·) (arr m a)).mpr (v m (j g) (tag m g ▸ n) a)
  induction l generalizing V with
  | nil =>
    have key (y) : (X.comap j).type (.image y) = X.type (.image (FreeRing.map j y)) := by
      rw [Ops.type_image, Ops.type_image, show (X.comap j).act y = X.act (FreeRing.map j y) from RingHom.congr_fun (g := X.act.comp (FreeRing.map j)) (FreeRing.hom_ext (by simp)) y]
    change (X.comap j).type (.image 1) - (X.comap j).type (.image y) = _; rw [key, key, map_one]; rfl
  | cons m l ih =>
    let s := R.stage L m X
    have u := v.word s (i := ()) rfl
    have one := R.unique (s := R.stage L' m (X.comap j)) (s' := s) R.isLift_stage R.isLift_stage (L'.arr m) (L'.tag m) (i := ()) (i' := ()) (X.op ∘ j) (X.op ∘ j) (r := 1) rfl
      (funext fun a => congrArg X.op (arr m a)) (valid v m) (valid v m) one_pos (one_smul ℝ (X.comap j).type).symm
    rw [one_smul] at one
    have eq : s.word () (X.op ∘ j) (L'.tag m) = (s.word () X.op (L.tag m)).comap j := congrArg (s.word () (X.op ∘ j)) (funext (tag m))
    have := R.type_append (l := [m]) (valid v) (valid u) ((congrArg Ops.type eq).symm.trans one.symm) l
    exact (congrArg (fun t : System G' → ℝ => t (.image 1) - t (.image y)) this).symm.trans (ih u)

theorem moveHom_C (j : Site ↪ Site) (x : F) : move j (C.toRingHom x) = C.toRingHom (move j x) := move_C j x

theorem lies_C {T} {x : F} : Lies T (C.toRingHom x) ↔ Lies T x :=
  have eq (g : 𝔖) : C.toRingHom (g • x) = g • C.toRingHom x := (C (F := F)).map_smul' g x
  ⟨(·.of fun g e => C.injective ((eq g).trans e)), (·.of fun g e => by rw [← eq, e])⟩

variable (L : Letters Arr I E Λ Q) (b : Blocks Q) (part : Fin 3 → Option B)

variable (Θ 𝔠 w) in
structure Contracted : Prop extends AreTwists Λ Θ 𝔠 w where
  mono (c : ℕ) : Λ.sec c ⊆ Λ.sec (c * w)
  arrow (a : Arr) : L.arrow a ∈ L.ring ∨ L.arrow a ∈ 𝔠

variable {L} (h : Contracted Θ 𝔠 w L)

def Contracted.letters : Letters Arr I E (degrees (coarse Λ w) Θ) Q := { L with
  ring := L.ring.map C.toRingHom
  isRing := isRing_cone L.isRing fun c => ⟨c, fun _ m => ⟨h.mono c m, h.step c (h.mono c m)⟩⟩
  const a := ⟨_, L.const a, (moveHom_C ..).symm⟩
  arrow a := C.toRingHom (L.arrow a)
  central a := or_iff_not_imp_left.2 fun n =>
    have out (m) := n (Subring.mem_map.2 ⟨_, m, rfl⟩)
    ⟨h.mem _ (Subring.mem_map.2 ⟨_, (h.arrow a).resolve_left out, rfl⟩), lies_C.2 ((L.central a).resolve_left out).2⟩
  letter i := ⟨_, Subring.mem_map.2 ⟨_, (L.letter i).2, rfl⟩⟩
  comm i a := (congrArg (Commute _) (moveHom_C ..)).mpr ((L.comm i a).map C.toRingHom)
  own i := lies_C.2 (L.own i) }

theorem Contracted.rings_eq (s : Finset ℕ) : s.sup (h.letters.rings b) = (s.sup (L.rings b)).map C.toRingHom := by
  simp only [Finset.sup_eq_iSup, Subring.map_iSup, Letters.rings, letters, Subring.map_map]
  exact iSup_congr fun _ => iSup_congr fun _ => congrArg L.ring.map (RingHom.ext (moveHom_C _))

def oldName : Name K (Ser F) Arr J I E → Name K F Arr J I E
  | .arr m a => .arr m a | .own g => .own g | .shared m p e => .shared m p e | .ring s x => .ring s (Function.extend (C (F := F)).toRingHom id 0 x)

def old : Words.Sym (Name K (Ser F) Arr J I E) (Ser F) → Words.Sym (Name K F Arr J I E) F
  | .op g => .op (oldName g) | .base k _ | .low k => .low k | .up k => .up k

theorem Contracted.value_eq (g : Name K (Ser F) Arr J I E) : h.letters.value b g = C.toRingHom (L.value b (oldName g)) := by
  obtain ⟨m, a⟩ | (a | _ | ⟨m, _, i⟩) | ⟨m, _, e⟩ | ⟨s, x⟩ := g
  · exact (congrArg (move _) (moveHom_C ..)).trans (moveHom_C ..)
  · exact moveHom_C _ (emb K F a)
  · exact (map_zero _).symm
  · exact moveHom_C ..
  · exact moveHom_C ..
  have inj : Function.Injective (C (F := F)).toRingHom := C.injective
  have mem {x} : x ∈ s.sup (h.letters.rings b) ↔ ∃ y ∈ s.sup (L.rings b), C.toRingHom y = x := by rw [h.rings_eq, Subring.mem_map]
  simp only [Letters.value, oldName]
  by_cases e : ∃ y, C.toRingHom y = x
  · obtain ⟨y, rfl⟩ := e
    generalize eq : Function.extend (C (F := F)).toRingHom id 0 (C.toRingHom y) = z
    obtain rfl : y = z := (inj.extend_apply id 0 y).symm.trans eq
    split_ifs with p q q
    exacts [rfl, (q ⟨(mem.1 p.1).elim fun _ k => inj k.2 ▸ k.1, lies_C.1 p.2⟩).elim, (p ⟨mem.2 ⟨_, q.1, rfl⟩, lies_C.2 q.2⟩).elim, (map_zero _).symm]
  rw [ite_eq_right fun k => e ((mem.1 k.1).imp fun _ => And.right)]
  split_ifs; exacts [by rw [Function.extend_apply' _ _ _ e, Pi.zero_apply, map_zero], (map_zero _).symm]

theorem layout_tag_eq_tag_rename (m) (g : Name K (Ser F) Arr J I E) : (layout part).tag m g = (layout part).tag m (oldName g) := by obtain _ | (_ | _ | _) | _ | _ := g <;> rfl

theorem Contracted.letters_setup_eq_toRingHom (s k S) : (h.letters.setup J b part).restrictedSymbolValue s (Letters.late k S) = fun g => C.toRingHom ((L.setup J b part).restrictedSymbolValue s (Letters.late k S) (old g)) := by
  ext (g | _ | _ | _) <;> try exact (map_zero _).symm
  simp only [Setup.restrictedSymbolValue, old, apply_ite C.toRingHom, map_zero]
  classical exact if_congr (and_congr (by cases g <;> rfl) (by simp only [Layout.Within, layout_tag_eq_tag_rename])) (h.value_eq b g) rfl

variable {S : Surface K F P} {r q M : ℕ} {D₀ D₁ : S.Excess} {ρ : Reference S r D₀} {T : Sheet S r D₁} {R : Rule Arr B} {A : Subring F} {x : Words.Sym (Name K F Arr J I E) F → F}

abbrev wordOf {Φ} (R : Rule Arr B) (k n : ℕ) (y : FreeRing (Words.Sym (Name K Φ Arr J I E) Φ)) : Word (Words.Sym (Name K Φ Arr J I E) Φ) := ⟨R, (layout part).levels, .range' k n, y⟩

theorem tag_levels (m) (g : Words.Sym (Name K (Ser F) Arr J I E) (Ser F)) : (layout part).levels.tag m g = (layout part).levels.tag m (old g) := by
  cases g; exacts [layout_tag_eq_tag_rename .., rfl, rfl, rfl]

variable {part}

theorem wordOf_part_eq_part_map {k n y} (fits : (wordOf part R k n (.map old y)).Fits x) (T : Sheet S r D₁) (U V) :
    (wordOf part R k n y).part A (x <| old ·) T U V = (wordOf part R k n (.map old y)).part A x T U V := by
  unfold Word.part Word.of; split_ifs with fin; swap; rfl
  exact gauge_comap R (tag_levels part) (fun _ _ => rfl) (Pair.valid (mkPair _ _ fin) (fits.map T.φ)) ..

theorem Word.Suits.old {k n y D e} (s : (wordOf part R k n (.map old y)).Suits A 𝔠 w q M x ρ T D e) : (wordOf part R k n y).Suits A 𝔠 w q M (x <| old ·) ρ T D e :=
  ⟨s.wide, fun _ => s.letters _, s.tame, fun m g n => s.fits m (Cone.old g) (tag_levels part m g ▸ n), s.cost,
    s.near.imp fun _ => .imp_right (.imp (wordOf_part_eq_part_map s.fits ..).trans_le (wordOf_part_eq_part_map s.fits ..).ge.trans')⟩

theorem freeRing_map_letter_inclusion (y : FreeRing (Orders.Gen K J ℕ (Fin 3 × I))) : FreeRing.map (old (F := F) (Arr := Arr) (E := E)) (.map (.op <| .own ·) y) = .map (.op <| .own ·) y :=
  RingHom.congr_fun (f := (FreeRing.map old).comp (FreeRing.map _)) (FreeRing.hom_ext (by simp [old, oldName])) y

theorem Word.part_eq (W : Word G) {x U V} (fin : Boxes.wordLen A T.φ U V ≠ ⊤) : W.part A x T U V = Boxes.gaugeOf A T.φ W.R W.L W.l W.y x U V :=
  (W.of_eq _ (Boxes.wordPair fin)).trans (Boxes.gaugeOf_eq _ _ _ _ _ fin).symm

end FormsAsCovers.Summit.Far.Cone
