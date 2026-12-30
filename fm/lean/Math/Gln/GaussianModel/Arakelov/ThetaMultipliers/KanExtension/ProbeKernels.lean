import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.RelationModule
import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.KoszulSystem

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open CategoryTheory GaussianVarieties Finset Matrix Pres Filter
open GaussianVarieties.Jets (kos)
open GaussianVarieties.Heart (Toric toric)

variable {G B R : Type} [AddCommGroup G] [Ring B] [Ring R] [Algebra Qbar R] {𝒯 : Graded G B} {r : ℕ} (ξ : 𝒯.Axes r) (c : Const R 𝒯) {e : G} {g : ℤ}

theorem along_col {ι κ : Type} [Fintype κ] (m : Matrix ι κ (Toric R r)) (v) : (along ξ c e).col m v = m.map (eval ξ c.ring) *ᵥ v :=
  funext (Both.col_apply _ v)

theorem map_pow_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (j k) (v : ι → B) : ((toric R r).pow ι j k).map (eval ξ c.ring) *ᵥ v = ξ.form j ^ k • v := by
  ext; simp [Jets.Scale.pow, mulVec_diagonal, -Algebra.TensorProduct.tmul_pow]

theorem mulVec_pow {ι κ : Type} [Fintype κ] (m : Matrix ι κ B) (j) (k : ℕ) (v : κ → B) : m *ᵥ (ξ.form j ^ k • v) = ξ.form j ^ k • (m *ᵥ v) :=
  funext fun i => congr($(mul_pow_smul (ξ := ξ) m (replicateCol Unit v) j k) i ())

variable {ξ} in
theorem fine_cols (Θ : Tate R r) (reg : ξ.IsRegular) (t : 0 ≤ Θ.t) {P : Pres ξ} (h : ∀ i, e - P.src i - (r + 4) • ξ.unit ∈ ξ.cone) : (cols c e P).Fine 0 Θ.t Θ.T :=
  fine_prod fun i => Θ.fine (reg_along c reg (Set.mem_of_eq_of_mem (by module) (h i))) t

namespace Tate
variable (Θ : Tate R r) (w : ℕ) (a : G)

@[simp] theorem tw_two : Θ.bundle.tw 2 = -1 := show -1 - (min 0 (r + 2) : ℕ) = (-1 : ℤ) by omega
@[simp] theorem tw_one : Θ.bundle.tw 1 = Θ.t := rfl
@[simp] theorem tw_zero : Θ.bundle.tw 0 = Θ.t + Θ.c := rfl

abbrev terms := family (system Θ.bundle ξ c) (ξ.from a)

def covers : family (low Θ.bundle ξ w) (ξ.from a) ⟶ Θ.terms ξ c a := spread _ (cover Θ.bundle ξ c w)

def chain (h : Finset (Fin (r + 1)) × Θ.T.V 0 → B) (U : Finset (Fin (r + 1))) := Θ.gen.map (eval ξ c.ring) *ᵥ fun l => turn (fun V => h (V, l)) U

def stack : (Finset (Fin (r + 1)) → Θ.L.V 0 → B) →+ Finset (Fin (r + 1)) × Fin (r + 1) × Θ.L.V 0 → B :=
  .mk' (fun v i => ξ.form i.2.1 ^ w * turn.symm v i.1 i.2.2) fun _ _ => by ext; simp [mul_add]

variable {ξ c w a}

theorem covers_mulVec (h i) : (val (Θ.covers ξ c w a) *ᵥ h) i = ξ.form i.2.1 ^ w * (Θ.gen.map (eval ξ c.ring) *ᵥ fun l => h (i.1, l)) i.2.2 :=
  (spread_mulVec ..).trans ((sum_congr rfl fun _ _ => mul_assoc ..).trans (Finset.mul_sum ..).symm)

theorem chain_eq (h) : Θ.chain ξ c h = turn fun V => Θ.gen.map (eval ξ c.ring) *ᵥ fun l => h (V, l) :=
  funext fun U => map_zsmul (column (Θ.gen.map (eval ξ c.ring))) _ fun l => h (Uᶜ, l)

theorem stack_chain (h) : Θ.stack ξ w (Θ.chain ξ c h) = val (Θ.covers ξ c w a) *ᵥ h :=
  funext fun i => .trans (by simp [stack, chain_eq]) (Θ.covers_mulVec h i).symm

theorem dominates {P Y : Pres ξ} (u : P ⟶ Θ.terms ξ c a) (q : _ ⟶ Y) : Dominates (Θ.covers ξ c w a ≫ q) (u ≫ q) := fun b h m z => by
  rw [val_comp, ← mulVec_mulVec] at z ⊢
  replace m (i) : (val q *ᵥ h) i ∈ 𝒯.deg (b - (Θ.terms ξ c a).src i) := sum_mem fun l _ => Graded.mul_mem (maps_val q i l) (m l)
  generalize val q *ᵥ h = h at m z
  refine val_mul_mem u (relations_of_local m fun j => ?_)
  obtain ⟨k, _, -, z⟩ := ((mem_relations.1 z).2 j).exists
  obtain ⟨s, t, p, -, e⟩ := Θ.second.out j
  let v (V) := ξ.form j ^ (k + w) • fun l => h (V, l)
  refine ⟨Θ.c + (k + w), Set.mem_of_eq_of_mem (funext fun ⟨V, i⟩ => ?_) (mulVec_mem (h := fun i => (s.map (eval ξ c.ring) *ᵥ v i.1) i.2) (Θ.terms ξ c a).rel_mem
    fun i => sum_mem fun l _ => Graded.mul_mem (eval_mem ξ c.mem (p _ l)) (𝒯.mul_mem' (Graded.pow_mem (ξ.mem j) _) (m _)) (by simp only [tw_zero, tw_one]; module))⟩
  have o : Θ.gen.map (eval ξ c.ring) *ᵥ v V = 0 := (mulVec_pow ..).trans <| funext fun l => by
    have := congr($z (V, j, l)).trans (congrArg (_ * ·) (Θ.covers_mulVec h (V, j, l)))
    exact .trans (by rw [pow_add]; exact mul_assoc ..) (this.symm.trans (by simp [mulVec, dotProduct]))
  have := congr((Matrix.map $e (eval ξ c.ring) *ᵥ v V) i)
  rw [map_pow_mulVec, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, o, mulVec_zero, add_zero] at this
  refine .trans (by rw [pow_add]; exact mul_assoc ..) (this.symm.trans (.trans ?_ (Fintype.sum_prod_type _).symm))
  simp [-mulVec_mulVec]; rfl

theorem cell (fine : ((along ξ c (e - a)).dual Θ.L 0).Fine 1 (Θ.t - (r + 1)) Θ.T) (reg : Reg (cols c e (family (low Θ.bundle ξ w) (ξ.from a))).axial Θ.t) :
    (∀ q, q = 𝟙 _ ∨ q = total _ a → (rels c e (ker (Θ.covers ξ c w a ≫ q))).Fine 1 Θ.t Θ.T) ∧ ∀ g ≥ Θ.t + (r + 1) * Θ.c,
      ∀ u ∈ (rels c e (ker (Θ.covers ξ c w a ≫ 𝟙 _))).deg g, ∃ h : _ → B, (∀ l, h l ∈ 𝒯.deg (e + g • ξ.unit - (Θ.terms ξ c a).src l)) ∧ val (Θ.covers ξ c w a) *ᵥ h = u := by
  let N := along ξ c (e - a)
  let H (g : ℤ) (h : (Θ.terms ξ c a).ι → B) := ∀ l, h l ∈ 𝒯.deg (e + g • ξ.unit - (Θ.terms ξ c a).src l)
  obtain ⟨C, d, act, mem, p, z⟩ := exists_cycles (b := Θ.t) (fine.mono (k' := 1) (by simp))
  replace act (t v U i) : C.act t v U i = v U i * eval ξ c.ring t.unop := congrFun (act t v U) i
  have pow (j) (k : ℕ) (v) : (C.axial.axis j ^ k) v = ξ.form j ^ k • v := by
    rw [Right.axis_pow]; ext; rw [act, MulOpposite.unop_op, map_pow, Heart.toric_axis, eval_axis]; exact ((ξ.central j _).pow_left k).symm
  replace mem (g v) : v ∈ C.deg g ↔ ∀ V, turn.symm v V ∈ (N.dual Θ.L 0).deg (g - #V) := by
    have this (U : Finset (Fin (r + 1))) : g - Fintype.card (Fin (r + 1)) + #U * (1 : ℕ) = g - #Uᶜ := by have := U.card_add_card_compl; omega
    simp only [mem, this]
    exact ⟨fun h V => zsmul_mem (by simpa using h Vᶜ) _, fun h U => turn.apply_symm_apply v ▸ zsmul_mem (h Uᶜ) _⟩
  have entry {g v} (h : v ∈ C.deg g) (V i) : turn.symm v V i ∈ 𝒯.deg (e - a + (g - #V + 1) • ξ.unit) :=
    (congrArg N.deg (by dsimp only; omega)).le (((mem g v).1 h V).1 i trivial)
  have into {g h} (m : H g h) : Θ.chain ξ c h ∈ C.deg g := (mem ..).2 fun V => by
    rw [chain_eq, AddEquiv.symm_apply_apply, ← along_col (e := e - a)]
    exact ⟨(N.hom_col (b := Θ.t) (Θ.first.right.cast (by dsimp only; omega))).mem fun l _ => (mem_along ..).2 (Graded.cast (m _) (by simp only [tw_one]; module)),
      (N.col_col _).trans (by rw [Θ.first.zero, Both.col_zero])⟩
  have onto {g v} (m : v ∈ C.deg g) (j) : ∃ h, H (g + Θ.c) h ∧ Θ.chain ξ c h = (C.axial.axis j ^ Θ.c) v := by
    obtain ⟨s, t, p, -, k⟩ := Θ.first.out j
    refine ⟨fun i => (s.map (eval ξ c.ring) *ᵥ turn.symm v i.1) i.2, fun i => sum_mem fun l _ =>
      Graded.mul_mem (eval_mem ξ c.mem (p _ l)) (entry m ..) (by simp only [tw_one]; module), ?_⟩
    rw [chain_eq, ← AddEquiv.eq_symm_apply, pow]; ext1 V
    have := congr(N.col $k (turn.symm v V))
    rw [Both.col_add, ← Both.col_col, ← Both.col_col, ((mem g v).1 m V).2, map_zero, add_zero, along_col, along_col, along_col, map_pow_mulVec] at this
    exact this.trans (smul_comm _ (∏ j ∈ Vᶜ, RamanujanBound.Koszul.sign j univ) (v Vᶜ))
  have key (q : Θ.terms ξ c a ⟶ Θ.terms ξ c a) {δ} (d : C.Hom C δ) (z : d.ker.Fine 1 Θ.t Θ.T) (comm : ∀ h, δ (Θ.chain ξ c h) = Θ.chain ξ c (val q *ᵥ h)) :
      (rels c e (ker (Θ.covers ξ c w a ≫ q))).Fine 1 Θ.t Θ.T ∧
        ∀ g ≥ Θ.t, (rels c e (ker (Θ.covers ξ c w a ≫ q))).deg g ≤ (C.deg g).map ((Θ.stack ξ w).toIntLinearMap ∘ₗ δ) := by
    let P := ker (Θ.covers ξ c w a ≫ q)
    have value (h) : Θ.stack ξ w (δ (Θ.chain ξ c h)) = val (Θ.covers ξ c w a ≫ q) *ᵥ h := by rw [comm, stack_chain (a := a)]; exact mulVec_mulVec ..
    have linear (t v) : Θ.stack ξ w (δ (C.act t v)) = (rels c e P).act t (Θ.stack ξ w (δ v)) := by
      rw [d.comm]; ext i
      change _ * (_ : ℤ) • C.act t (δ v) _ _ = _ * (_ : ℤ) • δ v _ _ * eval ξ c.ring t.unop
      rw [act, mul_assoc, smul_mul_assoc]
    have rel (h) : P.rel *ᵥ h = val (Θ.covers ξ c w a ≫ q) *ᵥ (h ∘ .inr) := (fromCols_mulVec ..).trans (add_eq_right.2 (by ext; simp [mulVec, dotProduct]))
    have hom : C.Hom (rels c e P) ((Θ.stack ξ w).toIntLinearMap ∘ₗ δ) := ⟨fun {g v} m => relations_of_local
      (fun i => Graded.mul_mem (Graded.pow_mem (ξ.mem _) w) (entry (d.mem m) ..) (by simp only [P, tw_two]; module)) fun j => by
        obtain ⟨h, o, k⟩ := onto m j
        refine ⟨Θ.c, Set.mem_of_eq_of_mem ?_ (mulVec_mem (h := Sum.elim 0 h) P.rel_mem (Sum.rec (fun _ => zero_mem _) fun l => Graded.cast (o l) (by dsimp [P]; module)))⟩
        refine (rels_pow c e P ..).symm.trans (.trans ?_ ((value h).trans (rel (Sum.elim 0 h)).symm))
        rw [k, Right.axis_pow, Right.axis_pow, linear]; rfl, linear⟩
    have ker : hom.ker.Fine 1 Θ.t Θ.T := z.congr (e := 0) rfl fun g l => by
      rw [add_zero]
      refine le_antisymm (fun v ⟨m, k⟩ => ⟨m, turn.symm.map_eq_zero_iff.1 (funext fun V => ?_)⟩) fun v ⟨m, (k : _ = _)⟩ => ⟨m, (congrArg (Θ.stack ξ w) k).trans (map_zero _)⟩
      refine fine.reg.eq_zero (c := w) ((mem ..).1 (d.mem m) V) (fun j => funext fun i => ?_) (by have := V.card_le_univ; simp at this; omega)
      exact (pi_pow (P := N.axial) (e := 0) ..).trans ((along_pow ..).trans (((ξ.central j _).pow_left w).eq.symm.trans (congrFun k (V, j, i))))
    have all (g) := onto_rels (g := g) hom ker.reg p.reg rfl (fun _ => le_rfl) (fun _ _ m _ => m) reg fun g h m => ⟨_, into (m <| .inr ·), (value _).trans (rel h).symm⟩
    exact ⟨Right.Short.quot (S := C) (S₁ := hom.ker) (i := .id) ⟨⟨And.left, fun _ _ => rfl⟩, hom, fun _ _ _ _ => id, fun _ _ => And.right,
      fun _ _ v m => ⟨v, m, rfl⟩, all⟩ ker.mono p, all⟩
  have one := key (𝟙 _) (δ := .id) ⟨id, fun _ _ => rfl⟩ ((C.fine_zero (b := Θ.t)).congr (e := 0) rfl (by simp)) (by simp)
  refine ⟨?_, fun g l u m => ?_⟩
  · rintro _ (rfl | rfl)
    · exact one.1
    refine (key _ d z fun h => funext₂ fun U i => ?_).1
    have this (l) := (congrArg (turn · U) (funext fun V => total_mulVec (system Θ.bundle ξ c) a h (V, l))).trans (turn_mulVec (ξ := ξ) (fun V => h (V, l)) U)
    refine .trans ?_ (congrArg (fun v => (Θ.gen.map (eval ξ c.ring) *ᵥ v) i) (funext this)).symm
    simp [Jets.kos_apply, Both.dual, chain, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, smul_sum, mul_assoc, (ξ.central _ _).eq, -zsmul_eq_mul]
    exact sum_comm
  obtain ⟨v, k, rfl⟩ := one.2 g (by nlinarith) m
  obtain ⟨y, o, rfl⟩ := p.reg.generate k (Θ.resolves.pos.trans_le Θ.le) (by simpa)
  choose h s t using fun j => onto (o j) j
  refine ⟨∑ j, h j, fun l => by simpa using sum_mem fun j (_ : j ∈ univ) => s j l, (map_sum (column _) ..).trans (.trans ?_ (map_sum (Θ.stack ξ w) (fun j => (C.axial.axis j ^ Θ.c) (y j)) univ).symm)⟩
  exact sum_congr rfl fun j _ => by rw [← t, stack_chain (a := a)]; rfl

end Tate
end Arakelov.Theta.Core
