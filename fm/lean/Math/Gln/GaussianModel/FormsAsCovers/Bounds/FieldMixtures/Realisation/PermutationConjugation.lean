import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Realisation.RegisterRankMultiplicativity
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Main
import Gln.GaussianModel.SteinbergForms.Lifting.Amalgam.Subquotients

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Bound.Field.Realise

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent Filter Hall
open RamanujanBound (len rank Length)
open QuaternionForms (NRing)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {N : Lin} [Ranked N] {A : Type} [Ring A]

open SteinbergRankThree.Picard.Slices.Subquot SteinbergForms.Lifting.Amalgam in
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap) in
variable (N) in
theorem exists_unit_object : ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Y : D) (φ : Op N →+* End Y), ∀ x, RamanujanBound.rank (φ x) = ‖x‖ := by
  let W : Obj N := ⟨.unit, ⊥, ⊤, bot_le⟩
  have m (x : Op N) : Maps W W (toMap x) := ⟨fun _ _ => trivial, fun y (h : y = 0) => show _ = 0 by rw [h, map_zero]⟩
  have r (x : Op N) (y) := (m x).rel (x := y) trivial
  refine ⟨Obj N, inferInstance, inferInstance, inferInstance, W, .mk' ⟨⟨fun x => ofMap W W (toMap x), Arrow.ext fun y h => ⟨_, r 1 y, Arrow.id_rel h⟩⟩,
    fun a b => Arrow.ext fun y _ => ⟨_, r _ y, comp_rel (r b y) (r a _)⟩⟩ fun a b => Arrow.ext fun y _ => ⟨_, r _ y, add_rel (r a y) (r b y)⟩,
    fun x => (rank_eq (ofMap W W (toMap x))).trans ?_⟩
  rw [(m x).range_eq]
  change rk ((toMap x).image ⊤ ⊔ ⊥) - rk (⊥ : N.Sub Unit) = rk x.range
  rw [sup_bot_eq, rk_bot, sub_zero]; congr 1; ext; simp [Laurent.unit_fun_eq, Laurent.exists_unit_fun]

variable (N) in
theorem exists_scaled_object {c : ℝ} (pos : 0 < c) :
    ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Y : D) (φ : Op N →+* End Y), ∀ x, RamanujanBound.rank (φ x).asHom = c * ‖x‖ :=
  let ⟨D, _, _, _, Y, φ, h⟩ := exists_unit_object N
  ⟨D, _, _, @Length.mk _ _ _ (Glue.rescale D c pos.le) fun h => RamanujanBound.isZero_of_len ((mul_eq_zero.1 h).resolve_left pos.ne'), Y, φ, fun x => congrArg (c * ·) (h x)⟩

theorem exists_conjugation (s : HasSpectators A) (ρ ρ' : A →+* Op N) (same : ∀ a, ‖ρ a‖ = ‖ρ' a‖) :
    ∃ (M : Lin) (_ : Ranked M) (j : Op N →+* Op M), (∀ x, ‖j x‖ = ‖x‖) ∧ ∃ u, IsUnit u ∧ ∀ a, SemiconjBy u (j (ρ a)) (j (ρ' a)) := by
  obtain ⟨D, _, _, _, Y, φ, r⟩ := exists_unit_object N
  obtain ⟨_, _, h⟩ := exists_genericMap_int (φ.comp ρ) (φ.comp ρ')
  obtain ⟨E, τ, h⟩ := h.exists_self
  have := h.isIso_of_spectators s fun a => (r _).trans ((same a).trans (r _).symm)
  have one : len (E.J.obj Y) = 1 := by simpa [RamanujanBound.len_obj E.J.toFunctor, IsRank.one] using r 1
  let f : Op N ⊕ Bool → End (E.J.obj Y) := Sum.elim (mapAction φ E.J.toFunctor) (cond · τ (inv τ))
  obtain ⟨M, _, g, e⟩ := exists_lin_action (FreeRing.lift f) (by simp [one])
  simp only [one, one_mul] at e
  have key {v w} (h : FreeRing.lift f v = FreeRing.lift f w) : g v = g w := op_eq (by rw [← map_sub, ← e, map_sub, h, sub_self]; exact RamanujanBound.rank_zero)
  refine ⟨M, _, .mk' ⟨⟨fun x => g (.of (.inl x)), (key (by simp [f])).trans g.map_one⟩, fun _ _ => (key (by simp [f])).trans (g.map_mul ..)⟩
    fun _ _ => (key (by simp [f])).trans (g.map_add ..), fun x => (e _).symm.trans ?_, g (.of (.inr true)), isUnit_iff_exists.2 ⟨g (.of (.inr false)), ?_⟩,
    fun a => (g.map_mul ..).symm.trans ((key ?_).trans (g.map_mul ..))⟩
  · rw [FreeRing.lift_of]; exact (RamanujanBound.rank_map E.J.toFunctor _).trans ((one_mul _).trans (r x))
  · simp only [← map_mul, ← g.map_one]; constructor <;> exact key (by simp [f])
  · simp only [map_mul, FreeRing.lift_of]; exact h.comm a

theorem exists_copies [MulSemiringAction Laurent.Sym A] (s : HasSpectators A) (ρ : A →+* Op N) (symm : ∀ (g : Laurent.Sym) a, ‖ρ (g • a)‖ = ‖ρ a‖) :
    ∃ (M : Lin) (_ : Ranked M) (j : Op N →+* Op M), (∀ x, ‖j x‖ = ‖x‖) ∧ ∀ g : Laurent.Sym, ∃ u : (Op M)ˣ, ∀ a, SemiconjBy u.1 (j (ρ a)) (j (ρ (g • a))) := by
  classical
  have stage (t : Finset Laurent.Sym) : ∃ (M : Lin) (_ : Ranked M) (j : Op N →+* Op M), (∀ x, ‖j x‖ = ‖x‖) ∧
      ∀ g, ∃ u : (Op M)ˣ, g ∈ t → ∀ a, SemiconjBy u.1 (j (ρ a)) (j (ρ (g • a))) := by
    induction t using Finset.induction with
    | empty => exact ⟨N, _, .id _, fun _ => rfl, by simp⟩
    | insert g t _ h =>
      obtain ⟨M, _, j, n, h⟩ := h
      obtain ⟨M', _, k, m, _, ⟨u, rfl⟩, e⟩ := exists_conjugation s (j.comp ρ) (j.comp (ρ.comp (MulSemiringAction.toRingHom _ _ g))) (by simp [n, symm])
      refine ⟨M', _, k.comp j, fun x => (m _).trans (n x), fun g' => ?_⟩
      obtain rfl | q := eq_or_ne g' g
      exacts [⟨u, fun _ => e⟩, (h g').elim fun v h => ⟨v.map k.toMonoidHom, fun m a => (h (by simpa [q] using m) a).map k⟩]
  choose M _ j n u e using stage
  obtain ⟨L, _, π, norm, eq⟩ := exists_limit atTop M
  exact ⟨L, _, π.comp (RingHom.pi j), fun x => norm (.of_forall (n · x)), fun g => ⟨(MulEquiv.piUnits.symm (u · g)).map π.toMonoidHom, fun a =>
    (π.map_mul ..).symm.trans (.trans (eq ((eventually_ge_atTop {g}).mono fun t l => e t g (by simpa using l) a)) (π.map_mul ..))⟩⟩

variable {K 𝔄 : Type} [OpField K] [NRing 𝔄] {C : Type*} [Category C] [Abelian C] [RamanujanBound.SemiLength C] {X : C} {ρ : 𝔄 →+* End X}

theorem hasSpectators (W : Words K 𝔄) : HasSpectators 𝔄 := fun μ _ _ _ _ _ b =>
  let ⟨_, c, l⟩ := exists_lies b; let ⟨E, _, _, d, k⟩ := fresh_units W μ c; ⟨E.e, E.mul, E.sum, fun _ _ i => ((l.apply i).apart (k ..) d).comm⟩

theorem multiplies (h : IsPure ρ) {r : 𝔄 → ℝ} (e : ∀ a, RamanujanBound.rank (act ρ a) = len X * r a) : Multiplies r := by
  have n := h.pos.ne'
  have mul {x y : 𝔄} (a : x ⫫ y) : r (x * y) = r x * r y := mul_left_cancel₀ (mul_ne_zero n n) (by have := h.mul a; simp only [e] at this; linarith)
  refine ⟨fun g a => mul_left_cancel₀ n (by simpa only [e] using h.symm g a), mul, fun {x y} E a c b => mul_left_cancel₀ n ?_⟩
  have k (i j s) : cond s y x * E.e i j = E.e i j * cond s y x := by cases s; exacts [(c i j).1.symm, (c i j).2.symm]
  have trans {a b c : ℝ} (l : b ≤ c) (e : a = b) : a ≤ c := e ▸ l
  cases b
  · have p := rank_mat_eq ρ E.mul E.sum (.refl Bool) (.punit false) (.of fun (_ : Unit) s => cond s y x) fun i j _ => k i j
    have q := h.right a
    rw [show RamanujanBound.rank (mat ρ _) = RamanujanBound.rank (biprod.desc (act ρ x) (act ρ y)) from le_antisymm
      (le_of_eq_of_le (congrArg RamanujanBound.rank (by ext _ (_ | _) <;> simp [mat]))
        (RamanujanBound.rank_comp_comp_le (biproduct.desc (f := fun _ => X) (cond · biprod.inr biprod.inl)) _ (biproduct.ι (fun _ => X) ())))
      (trans
        (RamanujanBound.rank_comp_comp_le (biprod.desc (biproduct.ι (fun _ => X) false) (biproduct.ι (fun _ => X) true))
          (mat ρ (.of fun (_ : Unit) s => cond s y x)) (biproduct.π _ ())) (by congr 1; ext <;> simp [mat]))] at p
    simp [RightExact, e, mul a, Function.Embedding.punit, add_comm (_ * y)] at p q
    rw [← map_add, e] at p; simp only [Bool.not_true, Bool.not_false]; linarith
  · have p := rank_mat_eq ρ E.mul E.sum (.punit false) (.refl Bool) (.of fun s (_ : Unit) => cond s y x) fun i j s _ => k i j s
    have q := h.left a
    rw [show RamanujanBound.rank (mat ρ _) = RamanujanBound.rank (biprod.lift (act ρ x) (act ρ y)) from le_antisymm
      (le_of_eq_of_le (congrArg RamanujanBound.rank (by ext (_ | _) <;> simp [mat]))
        (RamanujanBound.rank_comp_comp_le (biproduct.π (fun _ => X) ()) _ (biproduct.lift (f := fun _ => X) (cond · biprod.snd biprod.fst))))
      (trans
        (RamanujanBound.rank_comp_comp_le (biproduct.ι (fun _ => X) ()) (mat ρ (.of fun s (_ : Unit) => cond s y x)) (biprod.lift (biproduct.π _ false) (biproduct.π _ true))) (by congr 1; ext <;> simp [mat]))] at p
    simp [LeftExact, e, mul a, Function.Embedding.punit, add_comm (_ * y)] at p q
    rw [← map_add, e] at p; simp only [Bool.not_true, Bool.not_false]; linarith

end FormsAsCovers.Bound.Field.Realise
