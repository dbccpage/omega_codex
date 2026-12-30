import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Basic
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Basic
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Inside
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open Shtuka₂ Host FiniteCoverTheory.Flags Av
variable {G : Type} [Finite G] {Split : ℕ → Prop}

section
variable {L L' : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice L'] [GaussianFoundations.RankLattice L'] [CompleteSpace L'] {f : GaussianFoundations.Flag.Map L L'} (e : GaussianFoundations.Flag.Map.IsEmb f)
include e

theorem emb_dil (t : ℝ) (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag.map ((t : ℝ) • y) f = ((t : ℝ) • GaussianFoundations.Flag.map y f) := GaussianFoundations.Flag.map_smul y _ t

theorem map_clip_embedding (y : GaussianFoundations.Flag L) (a b : ℝ) : GaussianFoundations.Flag.map (clip y a b) f = clip (GaussianFoundations.Flag.map y f) a b :=
  map_clip f y a b

theorem emb_sup (y z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.map (y ⊔ z) f = GaussianFoundations.Flag.map y f ⊔ GaussianFoundations.Flag.map z f := e.map_sup y z

theorem emb_inf (y z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.map (y ⊓ z) f = GaussianFoundations.Flag.map y f ⊓ GaussianFoundations.Flag.map z f := e.map_inf y z

theorem emb_marking {C : ℕ × G → GaussianFoundations.Flag L} (h : IsMarking Split C) : IsMarking Split fun v => GaussianFoundations.Flag.map (C v) f :=
  h.map (GaussianFoundations.Flag.map · f) (GaussianFoundations.Flag.map_zero _)

@[instance_reducible] def comap [Averages G Split L']
    (cl : ∀ {C : ℕ × G → GaussianFoundations.Flag L}, IsMarking Split C → ∃ y, GaussianFoundations.Flag.map y f = av fun v => GaussianFoundations.Flag.map (C v) f) : Averages G Split L :=
  letI P : Preaverages G L := ⟨fun y => height (GaussianFoundations.Flag.map y f), fun y => Neutral (GaussianFoundations.Flag.map y f),
    fun v y m => J v (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map m f), fun C => Function.invFun (GaussianFoundations.Flag.map · f) (av fun v => GaussianFoundations.Flag.map (C v) f)⟩
  have a {C : ℕ × G → GaussianFoundations.Flag L} (h : IsMarking Split C) : GaussianFoundations.Flag.map (av C) f = av fun v => GaussianFoundations.Flag.map (C v) f := Function.invFun_eq (f := (GaussianFoundations.Flag.map · f)) (cl h)
  have d (C) (y : GaussianFoundations.Flag L) : deg C y = deg (fun v => GaussianFoundations.Flag.map (C v) f) (GaussianFoundations.Flag.map y f) := rfl
  have h (y : GaussianFoundations.Flag L) : height y = height (GaussianFoundations.Flag.map y f) := rfl
  have n (y : GaussianFoundations.Flag L) : Neutral y = Neutral (GaussianFoundations.Flag.map y f) := rfl
  have j (v) (y m : GaussianFoundations.Flag L) : J v y m = J v (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map m f) := rfl
  { P with
    total_one := by linarith [e.rk_top, total_one (L := L')]
    height_dil y p := by simp only [h, emb_dil e, height_dil _ p]
    height_shift y t := by simp only [h, GaussianFoundations.Flag.map_shift, height_shift]
    height_add_le₂ y z := by simp only [h, e.map_add, height_add_le₂]
    height_neutral := height_neutral (L := L')
    neutral_zero := by simp only [n, GaussianFoundations.Flag.map_zero _, neutral_zero]
    neutral_dil p := by simpa only [n, emb_dil e] using neutral_dil p
    neutral_shift t := by simpa only [n, GaussianFoundations.Flag.map_shift] using neutral_shift t
    neutral_flag_add {y z} := by simpa only [n, e.map_add] using neutral_flag_add
    neutral_sup {y z} := by simpa only [n, emb_sup e] using neutral_sup
    neutral_inf {y z} := by simpa only [n, emb_inf e] using neutral_inf
    isClosed_neutral := (isClosed_neutral (L := L')).preimage e.toIsSpec.continuous_map
    J_generic y m p := (J_generic _ _ p).trans (e.pair ..)
    J_eq_of_not_split γ γ' y m := J_eq_of_not_split (L := L') γ γ' _ _
    J_dil v t y m p := by simp only [j, emb_dil e, J_dil _ _ _ p]
    J_zero v y := by simp only [j, GaussianFoundations.Flag.map_zero _, J_zero]
    J_shift v y m a b := by simp only [j, GaussianFoundations.Flag.map_shift, J_shift, e.mean]
    pair_le_J v y m := (e.pair ..).ge.trans (pair_le_J ..)
    J_neutral v y m a b := (J_neutral (L := L') v a b).trans (e.pair ..)
    J_quad v y y' m m' := by simp only [j, ← e.dist_map, J_quad]
    J_add_pair_le v y m m' a b := by simpa only [j, e.map_add, ← e.pair] using J_add_pair_le (L := L') v _ a b
    J_anti := by intros; simp only [j, emb_dil e]; apply Averages.J_anti <;> assumption
    deg_flag_add k a b := by simpa only [d, e.map_add] using deg_flag_add (emb_marking e k) a b
    heightAverageNeTop k := by rw [h, a k]; exact heightAverageNeTop (emb_marking e k)
    deg_average k := by rw [d, ← e.norm, a k, deg_average (emb_marking e k)]
    deg_le k b := by rw [d, ← e.pair, a k]; exact deg_le (emb_marking e k) b
    averageMono k k' l := by
      rw [← e.map_le, a k, a k']
      exact averageMono (emb_marking e k) (emb_marking e k') fun v => (e.map_le).2 (l v) }

end

variable {W : Lin} [World W] [Sheaves W] [Places W]

variable (W) in
structure In (S : System) where
  sub {Ω : Type} [Finite Ω] [Nonempty Ω] : GaussianFoundations.Flag.Map (S.L Ω) (W.Sub Unit)
  embed (Ω : Type) [Finite Ω] [Nonempty Ω] : GaussianFoundations.Flag.Map.IsEmb (sub : GaussianFoundations.Flag.Map (S.L Ω) _)
  iso {Ω Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] (e : Ω ≃ Ξ) : ∃ f, IsEmb f ∧ ∀ X, sub (S.map e X) = f (sub X)
  prod (Ω Ξ : Type) [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] : ∃ φ ψ, IsProd φ ψ ∧
    (∀ X : S.L Ω, sub (S.inl Ξ X) = φ (sub X)) ∧ ∀ X : S.L Ξ, sub (S.inr Ω X) = ψ (sub X)
  clear {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (c) : IsChart q → (GaussianFoundations.Flag.map (S.chart q c) sub).In (GaussianFoundations.Neutral ·)
  system : W.Place → System
  exact (ω) : (system ω).Exact
  hom (ω) : S.Hom (system ω)
  exists_embed (ω) (Ω : Type) [Finite Ω] [Nonempty Ω] : ∃ f : GaussianFoundations.Flag.Map ((system ω).L Ω) (fibreAt ω).L, GaussianFoundations.Flag.Map.IsEmb f ∧
    ∀ X, f ((hom ω).sub X) = (fibreAt ω).red (sub X)

variable {S : System} (I : In W S) {Ω Ω' Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]

abbrev up (y : S.Flag Ω) : GaussianFoundations.Flag (W.Sub Unit) := GaussianFoundations.Flag.map y I.sub

theorem exists_move (e : Ω ≃ Ξ) : ∃ f, IsEmb f ∧ ∀ y, GaussianFoundations.Flag.map (up I y) f = up I (S.move e y) :=
  (I.iso e).imp fun f h => ⟨h.1, fun y => by
    simp only [S.move_eq]
    exact GaussianFoundations.Flag.ext fun t => (h.2 (y t)).symm⟩

variable (Ω Ω') in
theorem exists_oplus : ∃ φ ψ, IsProd φ ψ ∧ ∀ (y : S.Flag Ω) (z : S.Flag Ω'), (GaussianFoundations.Flag.map (up I y) φ + GaussianFoundations.Flag.map (up I z) ψ) = up I (S.oplus y z) := by
  obtain ⟨φ, ψ, p, a, b⟩ := I.prod Ω Ω'
  refine ⟨φ, ψ, p, fun y z => ?_⟩
  simp only [S.oplus_eq_map, (I.embed _).map_add]
  exact congrArg₂ _ (GaussianFoundations.Flag.ext fun t => (a (y t)).symm)
    (GaussianFoundations.Flag.ext fun t => (b (z t)).symm)

variable {𝒟 : PrimeDivisors W Nat.Primes} {K : Cells 𝒟 G} [Terms W K] {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)}

theorem height_map_eq₂ (h : IsEmb φ) (y : GaussianFoundations.Flag (W.Sub Unit)) : height (GaussianFoundations.Flag.map y φ) = height y := by
  simp only [height_eq, GaussianFoundations.Flag.map_apply, NeutralBundleDegrees.ht_emb h]

theorem neutral_map_iff_of_isEmb (h : IsEmb φ) (y : GaussianFoundations.Flag (W.Sub Unit)) : Neutral (GaussianFoundations.Flag.map y φ) ↔ Neutral y := by
  simp only [neutral_iff, GaussianFoundations.Flag.map_apply, NeutralBundleDegrees.ht_emb h]

theorem average_map_embedding (h : IsEmb φ) {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (k : IsMarking K.Split C) : av (fun v => GaussianFoundations.Flag.map (C v) φ) = GaussianFoundations.Flag.map (av C) φ := by
  have a {φ ψ} (p : IsProd φ ψ) {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (k : IsMarking K.Split C) : av (fun v => GaussianFoundations.Flag.map (C v) φ) = GaussianFoundations.Flag.map (av C) φ := by
    simpa [GaussianFoundations.Flag.map_zero _] using averageProd p k .zero
  have l := (isEmb_left (W := W)).embed
  refine l.map_inj.1 ?_
  rw [← a isProd (emb_marking h.embed k)]
  simp only [GaussianFoundations.Flag.map_map]
  exact a (isProd.comp_left h) k

variable (K) in
structure Link (M : Marked G) extends In W M.toSystem where
  split : M.Split = K.Split
  height_up {Ω : Type} [Finite Ω] [Nonempty Ω] (y : M.Flag Ω) : height (up toIn y) = height y
  neutral_up {Ω : Type} [Finite Ω] [Nonempty Ω] {y : M.Flag Ω} : Neutral y → Neutral (up toIn y)
  J_up {Ω : Type} [Finite Ω] [Nonempty Ω] (v : ℕ × G) (y m : M.Flag Ω) : J v (up toIn y) (up toIn m) = J v y m
  average_lift {Ω : Type} [Finite Ω] [Nonempty Ω] {C : ℕ × G → M.Flag Ω} : IsMarking M.Split C →
    av (fun v => up toIn (C v)) = up toIn (av C)

variable (cl : ∀ {Ω} [Finite Ω] [Nonempty Ω] {C : ℕ × G → S.Flag Ω}, IsMarking K.Split C → ∃ y : S.Flag Ω, up I y = av fun v => up I (C v))

def In.marked : Marked G :=
  letI P (Ω) [Finite Ω] [Nonempty Ω] : Averages G K.Split (S.L Ω) := comap (I.embed Ω) cl
  haveI a {Ω} [Finite Ω] [Nonempty Ω] {C : ℕ × G → S.Flag Ω} (h : IsMarking K.Split C) : up I (av C) = av fun v => up I (C v) :=
    Function.invFun_eq (f := up I) (cl h)
  haveI h {Ω} [Finite Ω] [Nonempty Ω] (y : S.Flag Ω) : height y = height (up I y) := rfl
  haveI n {Ω} [Finite Ω] [Nonempty Ω] (y : S.Flag Ω) : Neutral y = Neutral (up I y) := rfl
  haveI j {Ω} [Finite Ω] [Nonempty Ω] (v) (y m : S.Flag Ω) : J v y m = J v (up I y) (up I m) := rfl
  { toSystem := S, Split := K.Split, averages := P
    exact {Ω Ω'} _ _ _ _ X Y := by
      obtain ⟨φ, ψ, p, a, b⟩ := I.prod Ω Ω'
      rw [← (I.embed _).rk_eq, (I.embed _).inf, a, b, (NeutralBundleDegrees.indep p).len_inf, (I.embed _).rk_eq, (I.embed _).rk_eq]
    height_move e y := by
      obtain ⟨f, i, k⟩ := exists_move I e
      rw [h, ← k, height_map_eq₂ i, h]
    height_oplus {Ω Ω'} _ _ _ _ y z := by
      obtain ⟨φ, ψ, p, k⟩ := exists_oplus I Ω Ω'
      rw [h, ← k, h, h, ← height_map_eq₂ p.left (up I y), ← height_map_eq₂ p.right (up I z)]
      exact height_add_le₂ ..
    neutral_chart c k := neutral_iff_val.2 (I.clear c k)
    neutral_move e y := by
      obtain ⟨f, i, k⟩ := exists_move I e
      rw [n, n, ← k, neutral_map_iff_of_isEmb i]
      exact id
    neutral_oplus {Ω Ω'} _ _ _ _ y z := by
      obtain ⟨φ, ψ, p, k⟩ := exists_oplus I Ω Ω'
      rw [n, n, n, ← k, ← neutral_map_iff_of_isEmb p.left (up I y), ← neutral_map_iff_of_isEmb p.right (up I z)]
      exact neutral_flag_add
    J_move v e y m := by
      obtain ⟨f, i, k⟩ := exists_move I e
      rw [j, ← k, ← k, J_emb _ _ _ i, j]
    J_oplus {Ω Ω'} _ _ _ _ v y m y' m' := by
      obtain ⟨φ, ψ, p, k⟩ := exists_oplus I Ω Ω'
      simp only [j, ← k, J_prod _ _ _ _ _ p, (I.embed _).mean]
    average_oplus {Ω Ω'} _ _ _ _ C C' k k' := by
      obtain ⟨φ, ψ, p, e⟩ := exists_oplus I Ω Ω'
      refine (I.embed _).map_inj.1 ((a (k.map₂ k' S.oplus)).trans ?_)
      simp only [← e, a k, a k']
      exact averageProd p (emb_marking (I.embed _) k) (emb_marking (I.embed _) k') }

def In.link : Link K (I.marked cl) := ⟨I, rfl, fun _ => rfl, id, fun _ _ _ => rfl, fun k => (Function.invFun_eq (cl k)).symm⟩

end FiniteCoverTheory.DivisibilityMarkings.Inside
