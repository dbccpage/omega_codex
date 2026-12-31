import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.ControlledTranslations

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Equiv

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} [Fact (G.sites ⊆ P.sitesᶜ)]
  {Ω Ω' R I H : Type} [AddCommGroup H] [Fintype R] [Nonempty R] [Fintype I] {α : AddChar (I → H) (Perm Ω)} {Φ : Z → R → H} {V : Z → Set H} {ρ η η' : ℝ}

def Folner (Φ : R → H) (V : Set H) (ρ : ℝ) : Prop := ∀ v ∈ V, ∃ π : Perm R, pr (fun y => Φ (π y) ≠ Φ y + v) ≤ ρ

theorem commute_char {A M : Type} [AddCommMonoid A] [Monoid M] (α : AddChar A M) (a b) : Commute (α a) (α b) := by
  rw [commute_iff_eq, ← α.map_add_eq_mul, add_comm, α.map_add_eq_mul]

theorem steady_of_folner {B : P.Band} {Y : B.BandFlag} {M : Model G (Ω × (I → R))} (h : Stepwise Φ) (u : (M.restrict .fst).Uses Y)
    (mv : moves (shift M α (h.comp fun φ (y : I → R) i => φ (y i))) Y ≤ η) (rare : Steady (M.restrict .fst) α (fun _ => {0}) (2 * ρ) η' Y)
    (f : ∀ z, B.ψ z ≠ 0 → Folner (Φ z) (V z) ρ) : Steady M (fun h => Lens.fst.perm (α h)) V ρ (2 * η + η') Y := by
  classical
  rintro S _ _ N rfl q hq r
  have (φ : R → H) (v) (e : ∃ π : Perm R, pr (fun y => φ (π y) ≠ φ y + v) ≤ ρ) := e
  choose! π spec using this
  let σ : Perms Z ((Ω × (I → R)) × S) := ⟨_, h.map₂ hq fun φ q => controlledGate fun s => Lens.snd.perm (piCongrRight fun i => π φ (q s i))⟩
  have fix : moves (N.gates σ) Y = 0 := by rw [restrict_restrict] at u; rw [moves, u.fixed fun _ _ _ => rfl, dist_self]
  have he := h.map₂ hq fun φ q (x : (I → R) × S) i => φ (x.1 i) + q x.2 i - φ (π φ (q x.2 i) (x.1 i))
  have small := rare (N := N.restrict (.ofEquiv (prodAssoc ..))) rfl he fun z p i => by
    grw [prob_mono₇ (F := fun x => q z x.2 i ∉ V z ∨ q z x.2 i ∈ V z ∧ Φ z (π (Φ z) (q z x.2 i) (x.1 i)) ≠ Φ z (x.1 i) + q z x.2 i)
      (by simp only [mem_singleton_iff, sub_eq_zero]; tauto), prob_or_le₃, two_mul]
    refine add_le_add ((uniform_snd.prob_comp_eq _).trans_le (r z p i)) ?_
    rw [(Lens.fst.trans (.apply i)).prob_eq_expect_lens_set]
    refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    by_cases m : q z x.2 i ∈ V z
    · simpa [m] using spec _ _ (f z p _ m)
    · simpa [m] using (prob_nonneg₆ _).trans (r z p i)
  set a := shift (N.restrict .fst) α (h.comp fun φ (y : I → R) i => φ (y i))
  set e := shift (N.restrict (.ofEquiv (prodAssoc ..))) α he
  have key : N.gates σ * (a * shift N (fun h => Lens.fst.perm (α h)) hq) = a * N.gates σ * e := gate_ext fun z => by
    simp only [Subgroup.coe_mul, Pi.mul_apply, a, e, shift_apply, Model.gate_restrict_eq_gate_perm, show (N.gates σ).1 z = N.gate (σ.1 z) from rfl, ← map_mul]
    congr 1
    refine Equiv.ext fun x => Prod.ext (Prod.ext ?_ rfl) rfl
    change (α _ * α _) x.1.1 = (α _ * α _) x.1.1
    rw [← α.map_add_eq_mul, ← α.map_add_eq_mul]; congr 2; ext; simp [σ]
  rw [eq_inv_mul_of_mul_eq (eq_inv_mul_of_mul_eq key)]
  grw [moves_mul, moves_mul, moves_mul, moves_mul, moves_inv, moves_inv]; linarith

variable [Linear Z] {T : Target P}

variable (α) in
structure Forced (M : Model G Ω') (l : Lens Ω' Ω) (h : Stepwise Φ) (r : ℕ) (Y Y' : T.B.BandFlag) : Prop where
  uses : M.Uses Y'
  induction {Q : T.B.BandFlag → Prop} : (∀ X X', Q X → Q X' → Q (mid X X')) →
    (∀ (S : Type) [Fintype S] [Nonempty S] (N : Model G (Ω × S)), N.restrict .fst = M.restrict l → ∀ e : S → I → List R, (∀ s i, (e s i).length ≤ r) →
      Q (shift N α (h.comp fun φ s i => ((e s i).map φ).sum) • Y)) → Q Y'
  keeps {H' : Type} {β : (I → H') → Perm Ω} {V ρ η} : (∀ a b, Commute (β b) (α a)) → Steady (M.restrict l) β V ρ η Y →
    Steady M (fun h => l.perm (β h)) V ρ η Y'
  tight {H' : Type} {β : (I → H') → Perm Ω} {x W η} : (∀ y z, Φ y = Φ z) → T.Scale x → T.FunctionalBoundedBy x Y → Size x Y → (∀ a b, Commute (β b) (α a)) →
    Tight T (M.restrict l) β x W η Y → Tight T M (fun h => l.perm (β h)) x W (η + r * x⁻¹ ^ 300) Y'
  steady {V : Z → Set H} {ρ η} : (∀ z, T.B.ψ z ≠ 0 → Folner (Φ z) (V z) ρ) → Steady (M.restrict l) α (fun _ => {0}) (2 * ρ) η Y →
    Steady M (fun h => l.perm (α h)) V ρ (4 * ‖Y‖ / √r + η) Y'

theorem Forced.size {M : Model G Ω'} {l : Lens Ω' Ω} {h : Stepwise Φ} {r b} {Y Y' : T.B.BandFlag} (f : Forced α M l h r Y Y') (s : Size b Y) : Size b Y' :=
  f.induction (fun _ _ => Size.mid) fun _ _ _ _ _ _ _ => s.gate _

variable (α) in
theorem exists_forced' [Fintype Ω] [Nonempty Ω] {M : Model G Ω} {Y : T.B.BandFlag} (u : M.Uses Y) (h : Stepwise Φ) {r : ℕ} (p : 0 < r) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (M' : Model G Ω') (l : _) (Y' : _), M'.restrict l = M ∧ Forced α M' l h r Y Y' := by
  classical
  obtain ⟨M', rfl⟩ := M.exists_extend (Lens.trans .fst .fst : Lens ((Ω × (Fin r → I → R)) × (I → R)) Ω)
  let a : Perms Z (Ω × (I → R)) := ⟨_, h.comp fun φ => controlledGate fun y : I → R => α fun i => φ (y i)⟩
  obtain ⟨s, nd, spec⟩ := exists_forced p M' a u
  let N := M'.restrict .fst
  let g (j : Fin r) : Perms Z (Ω × (Fin r → I → R)) := ⟨_, h.comp fun φ => controlledGate fun y : Fin r → I → R => α fun i => φ (y j i)⟩
  obtain ⟨u', mv⟩ := spec (force ((s.map g).map N.gates) Y) (by
    rw [List.map_map]; congr 2; funext j
    rw [Model.gates_restrict]; exact congrArg N.gates (Subtype.ext (funext fun z => Equiv.ext fun x => by simp [g, a, Lens.apply])))
  have len : s.length ≤ r := by simpa using nd.length_le_card
  have comm {H' : Type} {β : (I → H') → Perm Ω} (c : ∀ a b, Commute (β b) (α a)) : ∀ k ∈ s.map g, ∀ z b, Commute (Lens.fst.perm (β b)) (k.1 z) :=
    List.forall_mem_map.2 fun j _ z b => Equiv.ext fun x => Prod.ext (DFunLike.congr_fun (c _ b) x.1) rfl
  have keeps {H' : Type} {β : (I → H') → Perm Ω} {V ρ η} (c : ∀ a b, Commute (β b) (α a)) (st : Steady (N.restrict .fst) β V ρ η Y) :=
    st.lens.force (comm c)
  refine ⟨_, inferInstance, inferInstance, M', _, _, rfl, u'.of_restrict, fun m k => force_induction m fun t sub => ?_,
    fun c st => (keeps c st).lens, fun {_ _ x _ _} e sc c b m t => ?_, fun f rare => ?_⟩
  · rw [List.map_map] at sub
    obtain ⟨t, l, rfl⟩ := List.sublist_map_iff.1 sub
    convert k _ N rfl (fun y i => t.map (y · i)) (fun _ _ => by simpa using l.length_le.trans len) using 2
    clear sub l
    induction t with
    | nil => exact gate_ext fun z => by
              rw [shift_apply]; change 1 = N.gate (controlledGate fun _ => α 0); rw [α.map_zero_eq_one, ← Pi.one_def, map_one, map_one]
    | cons j t i =>
      rw [List.map_cons, List.prod_cons, i]
      exact (shift_mul N _ (h.comp fun φ (y : Fin r → I → R) i => φ (y j i)) _ fun _ _ => α.map_add_eq_mul ..).symm
  · have := sc.two_le
    refine ((Tight.lens (M := N) (l := .fst) t).force sc c b (List.forall_mem_map.2 fun j _ y z => ?_) (comm m)).lens.mono (by grw [List.length_map, len])
    simp only [g, e y z]
  · refine (steady_of_folner (α := Lens.fst.perm.compAddChar α) h u' (η := 2 * ‖Y‖ / √r) ?_ (keeps (fun _ _ => commute_char ..) rare) f).mono le_rfl
      (le_of_eq (by ring))
    exact (congrArg (moves · _) (shift_lens (α := α) M' .fst _)).trans_le mv

end FiniteCoverTheory.Cost.Marks
