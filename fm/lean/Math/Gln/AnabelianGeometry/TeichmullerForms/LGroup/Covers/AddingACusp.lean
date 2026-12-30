import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Graph
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.CuspLifting

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
open Function SurfaceGroup

variable {G : Type} [Group G] {h s g n : ℕ}

@[simp] theorem split_a (i : Fin g) : splitLast (n := n) (a i) = a i := lift_a ..

@[simp] theorem split_b (i : Fin g) : splitLast (n := n) (b i) = b i := lift_b ..

@[simp] theorem split_castSucc (i : Fin n) : splitLast (g := g) (c i.castSucc) = c i.castSucc.castSucc := by
  simp [splitLast]

@[simp] theorem split_last :
    splitLast (g := g) (c (.last n)) = c (Fin.last n).castSucc * c (.last (n + 1)) := by simp [splitLast]

@[simp high] theorem fill_castSucc (i : Fin n) : fillLast (g := g) (c i.castSucc) = c i := by simp

@[simp] theorem fill_split (x : SurfaceGroup g (n + 1)) : fillLast (splitLast x) = x :=
  congr($(hom_ext (f := fillLast.comp splitLast) (f' := .id _) (by simp) (by simp)
    (Fin.lastCases (by simp) (by simp))) x)

theorem mem_of_split (V : Subgroup (SurfaceGroup g (n + 2))) (hV : ∀ x, splitLast x ∈ V)
    (hc : c (.last _) ∈ V) : ∀ x, x ∈ V :=
  mem_of_generators V (fun i => by simpa using hV (a i)) (fun i => by simpa using hV (b i))
    (Fin.lastCases hc (Fin.lastCases (by simpa using mul_mem (hV (c (.last n))) (inv_mem hc))
      fun i => by simpa using hV (c i.castSucc)))

theorem exists_hom_split (f : SurfaceGroup g (n + 1) →* G) (z : G) :
    ∃ f' : SurfaceGroup g (n + 2) →* G, (∀ x, f' (splitLast x) = f x) ∧ f' (c (.last _)) = z := by
  refine ⟨lift (f <| a ·) (f <| b ·) (Fin.snoc (Fin.snoc (f <| c ·.castSucc) (f (c (.last n)) * z⁻¹)) z)
    (by simpa [surfaceWord_succ, map_surfaceWord, mul_assoc] using congr(f $relation)), fun x => ?_, by simp⟩
  rw [← MonoidHom.comp_apply]
  congr 1
  exact hom_ext (by simp) (by simp) (Fin.lastCases (by simp) (by simp))

theorem mul_inv_split_mem (V : Subgroup (SurfaceGroup g (n + 2)))
    (hV : ∀ t, splitLast t * c (.last _) * (splitLast t)⁻¹ ∈ V) (x) : x * (splitLast (fillLast x))⁻¹ ∈ V := by
  let W : Subgroup (SurfaceGroup g (n + 2)) :=
    { carrier := {x | ∀ t, splitLast t * x * (splitLast (t * fillLast x))⁻¹ ∈ V}
      one_mem' := by simp
      mul_mem' {x _} hx hy t := by simpa [mul_assoc] using mul_mem (hx t) (hy (t * fillLast x))
      inv_mem' {x} hx t := by simpa [mul_assoc] using inv_mem (hx (t * (fillLast x)⁻¹)) }
  simpa using mem_of_split W (fun x t => by simp [mul_assoc]) (fun t => by simpa using hV t) x 1

theorem IsOld.conj {x : SurfaceGroup g (n + 1)} (hx : IsOld x) (u) : IsOld (u * x * u⁻¹) :=
  hx.imp (by simp) fun ⟨i, t, k, e⟩ => ⟨i, u * t, k, by simp [← e, mul_assoc]⟩

theorem IsOld.split {x : SurfaceGroup g (n + 1)} (hx : IsOld x) : IsOld (splitLast x) :=
  hx.imp (by simp +contextual) fun ⟨i, t, k, e⟩ => ⟨i.castSucc, splitLast t, k, by simp [← e]⟩

theorem isOld_c (i : Fin n) : IsOld (c (g := g) i.castSucc) := .inr ⟨i, 1, 1, by simp⟩

def succ (R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 1))) :
    Subgroup (SurfaceGroup h (s + 2) × SurfaceGroup g (n + 2)) :=
  .closure {p | (∃ x y, (x, y) ∈ R ∧ p = (splitLast x, splitLast y)) ∨ p = (c (.last _), c (.last _)) ∨
    ∃ t ∉ dom R, p = (splitLast t * c (.last _) * (splitLast t)⁻¹, 1)}

variable {R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 1))}

theorem split_mem_succ {x y} (hx : (x, y) ∈ R) : (splitLast x, splitLast y) ∈ succ R :=
  Subgroup.subset_closure (.inl ⟨x, y, hx, rfl⟩)

theorem last_mem_succ : (c (.last _), c (.last _)) ∈ succ R := Subgroup.subset_closure (.inr (.inl rfl))

theorem off_mem_succ {t} (ht : t ∉ dom R) : (splitLast t * c (.last _) * (splitLast t)⁻¹, 1) ∈ succ R :=
  Subgroup.subset_closure (.inr (.inr ⟨t, ht, rfl⟩))

theorem fill_mem_base {x y} (hx : (x, y) ∈ R) : (fillLast x, fillLast y) ∈ base R := ⟨_, hx, rfl⟩

theorem base_succ : base (succ R) = R := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 ((Subgroup.closure_le _).2 ?_))
    fun ⟨x, y⟩ hx => by simpa using fill_mem_base (split_mem_succ hx)
  rintro _ (⟨x, y, hx, rfl⟩ | rfl | ⟨t, -, rfl⟩)
  · simpa
  all_goals simp [Prod.mk_one_one]

theorem fill_mem_of_succ {x y} (hx : (x, y) ∈ succ R) : (fillLast x, fillLast y) ∈ R :=
  base_succ.le (fill_mem_base hx)

theorem exists_mul_split (R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 1))) (x) :
    ∃ u v t, (u, v) ∈ succ R ∧ fillLast u = 1 ∧ x = u * splitLast t := by
  obtain ⟨v, hv⟩ := mem_dom.1 <| mul_inv_split_mem (dom (succ R)) (fun t => by
    by_cases ht : t ∈ dom R
    · exact (mem_dom.1 ht).elim fun _ hy => mem_dom.2 ⟨_, conj_mem (split_mem_succ hy) last_mem_succ⟩
    · exact mem_dom.2 ⟨_, off_mem_succ ht⟩) x
  exact ⟨_, v, fillLast x, hv, by simp, by simp⟩

theorem dom_succ : dom (succ R) = (dom R).comap fillLast := by
  ext x
  simp only [Subgroup.mem_comap, mem_dom]
  refine ⟨fun ⟨y, hy⟩ => ⟨_, fill_mem_of_succ hy⟩, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨u, v, t, hu, e, rfl⟩ := exists_mul_split R x
  exact ⟨_, mul_mem hu (split_mem_succ (x := t) (y := y) (by simpa [e] using hy))⟩

theorem IsGraph.succ_eq_one (hR : IsGraph R) (y) (hy : (1, y) ∈ succ R) : y = 1 := by
  classical
  choose! q hq using fun x => (mem_dom (R := R) (x := x)).1
  obtain ⟨ρ, hρ, hc⟩ := exists_hom_split (G := Equiv.Perm (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 2)))
    ((MulAction.toPermHom (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 2)) _).comp (.inl _ _))
    (.prodCongrRight fun u =>
      .mulLeft (if u ∈ dom R then (splitLast (q u))⁻¹ * c (.last _) * splitLast (q u) else 1))
  have key (p) (hp : p ∈ succ R) : ∀ u v z, (u, v) ∈ R → ρ p.1 (u, (splitLast v)⁻¹ * z) =
      (fillLast p.1 * u, (splitLast (fillLast p.2 * v))⁻¹ * (p.2 * z)) := by
    induction hp using Subgroup.closure_induction with intro u v z hu
    | one => simp
    | mul p p' _ hp' ih ih' =>
      rw [Prod.fst_mul, map_mul, Equiv.Perm.mul_apply, ih' u v z hu,
        ih (_ * u) (_ * v) _ (mul_mem (fill_mem_of_succ hp') hu)]
      simp [mul_assoc]
    | inv p hp ih =>
      rw [Prod.fst_inv, map_inv, Equiv.Perm.inv_eq_iff_eq,
        ih (_ * u) (_ * v) _ (mul_mem (fill_mem_of_succ (x := p.1⁻¹) (y := p⁻¹.2) (inv_mem hp)) hu)]
      simp
    | mem p hp =>
      have hd := mem_dom.2 ⟨v, hu⟩
      obtain ⟨x, y, hx, rfl⟩ | rfl | ⟨t, ht, rfl⟩ := hp
      · simp [hρ, mul_assoc]
      · simp [hc, hd, hR.unique (hq u hd) hu, mul_assoc]
      · simp [hρ, hc, mul_mem_cancel_right hd, ht]
  simpa [hR.eq_one (fillLast y) (by simpa using fill_mem_of_succ hy)] using (key _ hy 1 1 1 R.one_mem).symm

theorem IsGraph.succ (hR : IsGraph R) : IsGraph (succ R) where
  finiteIndex := dom_succ (R := R) ▸ @finiteIndex_comap _ _ _ _ _ _ hR.finiteIndex
  eq_one := hR.succ_eq_one
  surjective y := by
    simpa using mem_of_split ((Covers.succ R).map (.snd _ _))
      (fun y => (hR.surjective y).elim fun _ hx => ⟨_, split_mem_succ hx, rfl⟩) ⟨_, last_mem_succ, rfl⟩ y

namespace IsPointedCover
variable (hR : IsPointedCover R)
include hR

theorem castSucc_mem_succ : (c (Fin.last s).castSucc, c (Fin.last n).castSucc) ∈ succ R := by
  simpa using mul_mem (split_mem_succ hR.last) (inv_mem last_mem_succ)

theorem off_castSucc_mem_succ {t} (ht : t ∉ dom R) :
    (splitLast t * c (Fin.last s).castSucc * (splitLast t)⁻¹, 1) ∈ succ R := by
  simpa [mul_assoc] using mul_mem (split_mem_succ (hR.off t ht)) (inv_mem (off_mem_succ ht))

theorem castSuccCusp_of_mem_succ (x y) (hy : (x, y) ∈ succ R) (hx : IsOld x) : IsOld y := by
  obtain rfl | ⟨i, t, k, rfl⟩ := hx
  · exact .inl (hR.succ_eq_one y hy)
  obtain ⟨u, v, t, hu, e, rfl⟩ := exists_mul_split R t
  suffices ∃ z, IsOld z ∧ (splitLast t * c i.castSucc ^ k * (splitLast t)⁻¹, z) ∈ succ R by
    obtain ⟨z, hz, h⟩ := this
    rw [hR.toIsGraph.succ.unique (y' := v * z * v⁻¹) hy (by simpa [mul_assoc] using conj_mem hu h)]
    exact hz.conj v
  induction i using Fin.lastCases with
  | cast i =>
    have : (t * c i.castSucc ^ k * t⁻¹, fillLast y) ∈ R := by simpa [e] using fill_mem_of_succ hy
    exact ⟨_, (hR.old _ _ this (.inr ⟨i, t, k, rfl⟩)).split, by simpa using split_mem_succ this⟩
  | last =>
    by_cases ht : t ∈ dom R
    · obtain ⟨w, hw⟩ := mem_dom.1 ht
      exact ⟨_, .inr ⟨_, _, k, rfl⟩, conj_mem (split_mem_succ hw) (zpow_mem hR.castSucc_mem_succ k)⟩
    · exact ⟨1, .inl rfl, by simpa using zpow_mem (hR.off_castSucc_mem_succ ht) k⟩

theorem succ_ker (x) (hx : (x, 1) ∈ succ R) : x ∈ Subgroup.closure
    {x | IsOld x ∧ (x, 1) ∈ succ R ∨ ∃ t ∉ dom (succ R), x = t * c (.last _) * t⁻¹} := by
  set K := Subgroup.closure {x | IsOld x ∧ (x, 1) ∈ succ R ∨ ∃ t ∉ dom (succ R), x = t * c (.last _) * t⁻¹}
  have off (t) (ht : t ∉ dom R) : splitLast t * c (.last _) * (splitLast t)⁻¹ ∈ K :=
    Subgroup.subset_closure (.inr ⟨_, by simpa [dom_succ], rfl⟩)
  let N : Subgroup (succ R) := K.comap ((MonoidHom.fst _ _).comp (succ R).subtype)
  have : N.Normal := by
    refine ⟨fun p hp ⟨⟨u, v⟩, hu⟩ => (Subgroup.closure_le (K.comap (MulAut.conj u).toMonoidHom)).2 ?_ hp⟩
    rintro x (⟨ho, hx⟩ | ⟨t, ht, rfl⟩)
    · exact Subgroup.subset_closure (.inl ⟨ho.conj u, by simpa using conj_mem hu hx⟩)
    · exact Subgroup.subset_closure (.inr ⟨u * t, by rwa [mul_mem_cancel_left (mem_dom.2 ⟨v, hu⟩)],
        by simp [mul_assoc]⟩)
  let q := QuotientGroup.mk' N
  let f : R →* _ := (MonoidHom.snd _ _).comp R.subtype
  let ι : R →* succ R :=
    ((splitLast.prodMap splitLast).comp R.subtype).codRestrict _ fun p => split_mem_succ p.2
  have hf : Surjective f := fun y => (hR.surjective y).elim fun _ h => ⟨⟨_, h⟩, rfl⟩
  have ker : f.ker ≤ (q.comp ι).ker := by
    rintro ⟨⟨x, y⟩, hx⟩ (rfl : y = 1)
    refine (QuotientGroup.eq_one_iff _).2 ((Subgroup.closure_le (K.comap splitLast)).2 ?_ (hR.ker x hx))
    rintro x (⟨ho, hx⟩ | ⟨t, ht, rfl⟩)
    · exact Subgroup.subset_closure (.inl ⟨ho.split, by simpa using split_mem_succ hx⟩)
    · simpa using K.mul_mem (Subgroup.subset_closure
        (.inl ⟨(isOld_c _).conj _, hR.off_castSucc_mem_succ ht⟩)) (off t ht)
  obtain ⟨j, hj, hc⟩ := exists_hom_split (f.liftOfSurjective hf ⟨_, ker⟩) (q ⟨_, last_mem_succ⟩)
  have : q = j.comp ((MonoidHom.snd _ _).comp (succ R).subtype) := by
    refine MonoidHom.eq_of_eqOn_dense Subgroup.closure_closure_coe_preimage ?_
    rintro ⟨p, hp⟩ (⟨x, y, hx, rfl : p = _⟩ | (rfl : p = _) | ⟨t, ht, rfl : p = _⟩)
    · exact ((hj y).trans (f.liftOfRightInverse_comp_apply _ _ _ ⟨_, hx⟩)).symm
    · exact hc.symm
    · exact ((QuotientGroup.eq_one_iff (N := N) ⟨_, hp⟩).2 (off t ht)).trans j.map_one.symm
  exact (QuotientGroup.eq_one_iff (N := N) ⟨_, hx⟩).1 (congr($this ⟨_, hx⟩).trans j.map_one)

theorem succ : IsPointedCover (succ R) where
  toIsGraph := hR.toIsGraph.succ
  last := last_mem_succ
  off t ht := by
    obtain ⟨u, v, t, hu, e, rfl⟩ := exists_mul_split R t
    simpa [mul_assoc] using conj_mem hu (off_mem_succ (t := t) (by simpa [dom_succ, e] using ht))
  old := hR.castSuccCusp_of_mem_succ
  cusp := Fin.lastCases ⟨_, isOld_c _, hR.castSucc_mem_succ⟩ fun j =>
    (hR.cusp j).elim fun _ hx => ⟨_, hx.1.split, by simpa using split_mem_succ hx.2⟩
  ker := hR.succ_ker

end IsPointedCover

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
