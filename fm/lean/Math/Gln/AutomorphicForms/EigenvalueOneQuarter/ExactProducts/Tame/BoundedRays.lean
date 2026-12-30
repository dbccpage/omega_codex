import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.BoundedLatticeFamilies

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K V ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {L : V → Loc K}

section OnePlace

variable {O : Type} [CommRing O] {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (s : ℝ)

private theorem twist_copy_layer (k n : ℕ) (X : hf.place.Sub ι) :
    twist s (cp hf 0 (layer k n X)) =
      hf.place.ball s ι ⊓ twist (s - k) (cp hf 0 X) ⊔ hf.place.ball (s + n) ι := by
  rw [cp, Action.app_layer, layer, twist_sup, twist_inf, twist_ball, twist_ball, ← twist_add,
    add_zero, ← sub_eq_add_neg, cp]

private theorem continuous_twist_copy : Continuous fun X : hf.place.Sub ι => twist s (cp hf 0 X) :=
  (hf.place.twistHom s).continuous_app.comp (continuous_copy₂ hf 0)

private theorem twist_copy_mapSup (A : hf.place.Sub ι) (t : Matrix κ ι O) (B : hf.place.Sub κ) :
    twist s (cp hf 0 (A.mapSup t B)) = (twist s (cp hf 0 A)).mapSup t (twist s (cp hf 0 B)) :=
  (congrArg (twist s) ((hf.action.hom _).app_mapSup A t B)).trans
    ((hf.place.twistHom s).app_mapSup ..)

private theorem twist_copy_infComap (A : hf.place.Sub ι) (t : Matrix κ ι O) (B : hf.place.Sub κ) :
    twist s (cp hf 0 (A.infComap t B)) = (twist s (cp hf 0 A)).infComap t (twist s (cp hf 0 B)) :=
  (congrArg (twist s) ((hf.action.hom _).app_infComap A t B)).trans
    ((hf.place.twistHom s).app_infComap ..)

private theorem twist_copy_box (U : ι → hf.place.Sub Unit) :
    twist s (cp hf 0 (Sub.box U)) = Sub.box fun i => twist s (cp hf 0 (U i)) :=
  (congrArg (twist s) ((hf.action.hom _).app_box U)).trans ((hf.place.twistHom s).app_box _)

end OnePlace

theorem rayBdd_step (p : ProfileWithHeight) : RayBdd L fun v => (L v).hf.step p := by
  have bdd := ((bdd_ball (L := L) (ι := Unit) fun q : (ℝ × ℕ) × ℝ≥0 => q.1.1).inf
    (bdd_lattice fun q => (Symmetry.copy 0 • q.2 • p.1, q.2 * p.2 - q.1.1))).sup
    (bdd_ball fun q => q.1.1 + q.1.2)
  refine bdd.limit atTop fun q v => ?_
  have pos : (0 : ℝ≥0) < (L v).c := Nat.cast_pos.2 (L v).c_ne.bot_lt
  have lim := ((continuous_twist_copy (L v).hf ((L v).c * q.1)).tendsto _).comp
    (((L v).hf.tendsto_layer p ((L v).c * q.2)).comp (tendsto_id.const_mul_atTop pos))
  refine lim.congr fun ξ => ?_
  simp only [Function.comp_apply, id]
  rw [twist_copy_layer, copy_lattice, IsConvexDegree.twist_lattice]
  congr 3
  · refine Prod.ext ?_ ?_
    · simp [mul_smul, smul_comm (Symmetry.copy 0)]
    · simp [NNReal.smul_def]
      ring
  · push_cast
    ring

theorem rayBdd_bot : RayBdd L fun v => (⊥ : (L v).hf.place.genericFibre.Sub ι) := by
  refine (bdd_ball fun q : ℝ × ℕ => q.1 + q.2).congr fun q v => ?_
  change _ = twist _ (cp _ 0 ((L v).hf.place.ball (((L v).c * q.2 : ℕ) : ℝ) ι))
  rw [copy_ball, twist_ball, Nat.cast_mul, mul_add]

theorem RayBdd.box {S : ι → ∀ v, (L v).hf.place.genericFibre.Sub Unit} (h : ∀ i, RayBdd L (S i)) :
    RayBdd L fun v => Sub.box fun i => S i v := by
  refine (Bdd.pi (.sigmaPUnit ι) h).congr fun q v => ?_
  have box : (Sub.box fun i => S i v).1 ((L v).c * q.2) = .box fun i => (S i v).1 ((L v).c * q.2) :=
    (isLax_ray _).map_box _
  rw [box, twist_copy_box]
  rfl

private theorem bdd_limitRay {X : ∀ v, ℕ → (L v).hf.place.Sub ι}
    (h : Bdd L fun (q : ℝ × ℕ) v => twist ((L v).c * q.1) (cp (L v).hf 0 (X v ((L v).c * q.2))))
    (mono : ∀ v, (∀ q, X v ≤ shift q (X v)) ∨ ∀ q, shift q (X v) ≤ X v) :
    Bdd L fun (q : ℝ × ℕ) v =>
      twist ((L v).c * q.1) (cp (L v).hf 0 (limitRay (X v) ((L v).c * q.2))) := by
  have bdd := ((bdd_ball (L := L) (ι := ι) fun q : (ℝ × ℕ) × ℕ => q.1.1).inf
    (h.comp fun q : (ℝ × ℕ) × ℕ => (q.1.1 - q.2, q.2 + q.1.2 + q.2))).sup
    (bdd_ball fun q => q.1.1 + q.1.2)
  refine bdd.limit atTop fun q v => ?_
  have grow : Tendsto (fun k : ℕ => (L v).c * k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (L v).c_ne.bot_lt) tendsto_id
  have lim := ((continuous_twist_copy (L v).hf ((L v).c * q.1)).tendsto _).comp
    ((tendsto_pi_nhds.1 (tendsto_limitRay (mono v)) ((L v).c * q.2)).comp
      (tendsto_atTop_diagonal.comp grow))
  refine lim.congr fun k => ?_
  simp only [Function.comp_apply, shift]
  rw [twist_copy_layer]
  simp only [Nat.cast_mul, mul_add, mul_sub]

variable {S : ∀ v, (L v).hf.place.genericFibre.Sub ι} {T : ∀ v, (L v).hf.place.genericFibre.Sub κ}

theorem RayBdd.mapSup (h : RayBdd L S) (t : Matrix κ ι (𝓞 K)) (h' : RayBdd L T) :
    RayBdd L fun v => (S v).mapSup (t.map (L v).σ) (T v) :=
  bdd_limitRay (X := fun v n => ((S v).1 n).mapSup (t.map (L v).σ) ((T v).1 n))
    ((Bdd.mapSup h t h').congr fun _ _ => (twist_copy_mapSup ..).symm)
    fun v => .inl ((S v).2.mapSup_le_shift _ (T v).2)

theorem RayBdd.infComap (h : RayBdd L S) (t : Matrix κ ι (𝓞 K)) (h' : RayBdd L T) :
    RayBdd L fun v => (S v).infComap (t.map (L v).σ) (T v) :=
  bdd_limitRay (X := fun v n => ((S v).1 n).infComap (t.map (L v).σ) ((T v).1 n))
    ((Bdd.infComap h t h').congr fun _ _ => (twist_copy_infComap ..).symm)
    fun v => .inr ((S v).2.shift_le_infComap _ (T v).2)

variable (L) in
theorem rayBdd_eval (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) :
    RayBdd L fun v => w.eval (L v).σ (L v).hf.step :=
  ((RayBdd.box fun j => rayBdd_step (w.label j)).infComap w.eqn rayBdd_bot).mapSup w.out rayBdd_bot

theorem RayBdd.bounded_evenSiteLattice (h : RayBdd L S) {I : Type} (m : I → ℕ) :
    Bdd L fun i v => evenSiteLattice (L v).hf (S v) ((L v).c * m i) := by
  refine (Bdd.comp h fun i => (-(m i : ℝ), 2 * m i)).congr fun i v => ?_
  simp only [ExactProducts.evenSiteLattice, Nat.cast_mul, mul_neg, mul_left_comm (L v).c 2]

theorem RayBdd.side (h : RayBdd L S) (s : Bool) {I : Type} (m : I → ℕ) (p : I → ProfileWithHeight) :
    Bdd L fun i v =>
      side (L v).hf s (ExactProducts.evenSiteLattice (L v).hf (S v) ((L v).c * m i)) (((L v).c : ℝ≥0) • p i) :=
  Bdd.op s (h.bounded_evenSiteLattice m) (bounded_copy_lattice 1 p).pow

end ExactProducts
