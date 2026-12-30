import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.EigenvalueGenerators

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Grand Grand.Variety Hall
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength)

variable {K R E V ι : Type} [OpField K] [OpField R] [AddCommGroup E] [Module ℚ E] {C : Type*} [Category C] [Abelian C] [SemiLength C] {X : C} {Y : Pads K E}
  {S Q : Set Site} {deg : V → Val E → ℝ}

theorem exact_of_split {x x' y : X ⟶ X} (h : x ≫ x' ≫ x = x) (c : x ≫ y = y ≫ x) (c' : x' ≫ y = y ≫ x') : RightExact x y ∧ LeftExact x y := by
  have a := RamanujanBound.rank_frobenius x y (cokernel.π x)
  have b := RamanujanBound.rank_frobenius (kernel.ι x) y x
  have p := RamanujanBound.rank_add_le (x' ≫ y ≫ x) ((y ≫ cokernel.π x) ≫ cokernel.desc x (𝟙 X - x' ≫ x) (by simp [h]))
  have q := RamanujanBound.rank_add_le ((y ≫ x) ≫ x') (kernel.lift x (𝟙 X - x ≫ x') (by simp [h]) ≫ kernel.ι x ≫ y)
  replace p := p.trans (add_le_add (RamanujanBound.rank_comp_le_right ..) (RamanujanBound.rank_comp_le_left ..))
  replace q := q.trans (add_le_add (RamanujanBound.rank_comp_le_left ..) (RamanujanBound.rank_comp_le_right ..))
  simp [reassoc_of% c'] at p
  simp [c', reassoc_of% c] at q
  simp only [c, reassoc_of% c, cokernel.condition, comp_zero, RamanujanBound.rank_zero] at a
  rw [← c, kernel.condition_assoc, zero_comp, RamanujanBound.rank_zero, c] at b
  rw [RightExact, LeftExact, rank_desc, rank_lift]; constructor <;> linarith

@[simps] def Words.ofField (j : K →ₒ R) : Words K R := ⟨j.toRingHom, j.map_smul', fun t => ⟨∅, fun g T c _ fix => by
  obtain ⟨x, h⟩ := Set.countable_iff_exists_subset_range.1 t.countable_toSet
  obtain ⟨θ, u, o, e⟩ := OpField.swaps g T x c fix
  exact ⟨θ, u, o, fun _ m => (h m).elim fun n k => k ▸ e n⟩⟩⟩

variable (ρ : R →+* End X)

theorem exact_field {x y : R} (d : x ⫫ y) : RightExact (act ρ x) (act ρ y) ∧ LeftExact (act ρ x) (act ρ y) := by
  obtain ⟨x', h⟩ := OpField.regular x
  obtain ⟨g, e, d'⟩ := d.exists_copy x'
  replace h : x * g • x' * x = x := by simpa only [smul_mul', e] using congrArg (g • ·) h
  exact exact_of_split (x' := act ρ (g • x')) (by simp [h]) (commute_map ρ d.symm).eq (commute_map ρ d'.symm).eq

theorem isPure_field (pos : 0 < len X) : IsPure ρ :=
  have e (x) : rank (act ρ x) = len X * ‖x‖ := RamanujanBound.rank_action ρ x
  ⟨⟨by simp [e], (exact_field ρ · |>.1), (exact_field ρ · |>.2)⟩, pos, fun d => by simp only [e, (OpField.tensor d).2]; ring⟩

theorem isWild_field (c : Q.Countable) {ω : ι → R} (o : ∀ i, Lies Q (ω i)) : IsWild ρ Q fun i => ρ (ω i) := by
  have e {g : GaussianFoundations.Laurent.Sym} (fix : ∀ t ∈ Q, g t = t) (f) : mixed ρ (fun i => ρ (ω i)) g f = ρ (g • FreeRing.lift (Sum.elim id ω) f) := by
    refine RingHom.congr_fun (g := ρ.comp ((MulSemiringAction.toRingHom _ R g).comp (FreeRing.lift (Sum.elim id ω)))) ?_ f
    exact FreeRing.hom_ext (by rintro (a | i) <;> simp [(o _).fixed fix])
  refine ⟨c, fun i => wildOn_of_lies (o i), fun fix f => ?_, fun f => ?_⟩ <;> rw [e (g := 1) fun _ _ => rfl, one_smul]
  · simp [e fix, RamanujanBound.rank_action]
  · exact (exists_lies _).imp fun T h => ⟨h.1, fun x l => (exact_field ρ (l.apart h.2 disjoint_compl_left)).1⟩

def Letter.ofSecMod {j : K →ₒ R} (M : SecMod Y j S deg) : Letter Y (.ofField j) S deg := { M with act_cst v a := by simp [M.act_cst] }

theorem Letter.dominates_self {𝔄 : Type} [QuaternionForms.NRing 𝔄] {W : Words K 𝔄} (ρ : 𝔄 →+* End X) (M : Letter Y W S deg) (v) : M.Dominates ρ M v := by
  have le : M.natural M ≤ (RingHom.fst 𝔄 𝔄).eqLocus (.snd ..) := Subring.closure_le.2 (by rintro b (h | ⟨_, _, _, _, -, -, rfl⟩); exacts [h.1, rfl])
  intro _ _ _ _ a b
  have e : (RingHom.snd 𝔄 𝔄).comp (M.natural M).subtype = (RingHom.fst 𝔄 𝔄).comp (M.natural M).subtype := RingHom.ext fun b => Eq.symm (le b.2)
  exact (congrArg (fun f => rank (Hall.act ρ (M.one v) ≫ cokernel.π (solved (ρ.comp f) a b))) e).le

end FormsAsCovers.Bound.Field
