import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Boundary.LimitField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.ClassGroupTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Positions
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
variable {p : ℕ} [Fact p.Prime] {C σ : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] (P : Point V 𝔏 ι) {S : Set (Place p)} {χ : 𝔾 p → Cˣ}
  {x : σ → P.pre.B.Pt} {Q : MvPolynomial (Bool × σ) C}

theorem holds_iff {N : LimitField p} [D.B.Over N.toSubgroup] {g} {δ δ₀ : BlockCharacters D.basic.N D.B N C} (hδ : P.c.IsBlk χ δ)
    (same : ∀ w ≠ D.B.pr N g, δ w = δ₀ w) (hx : ∀ i, P.pre.B.VanishesOutsideSlots (P.pre.at N.toSubgroup (D.B.place g))ᶜ (x i)) (z : Multivectors.Multi δ) :
    P.pre.Holds N.toSubgroup (D.B.place g) x Q (fun x => z (P.E.pos δ x)) ↔ BoundaryIdentity.Holds (D.B.pr N g) (fun i => P.E.pos δ₀ (x i)) Q z := by
  have mem (a : Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP N => v.K) : D.B.place (row a).g ∈ (D.B.place g).prime N ↔ a.1 = D.B.pr N g := by
    rw [place_row, ← D.B.pr_eq_iff_place_mem_prime, Base.PrimesAboveP.prime_of_embedding_eq, eq_comm]
  have off i y (h : P.pre.B.VanishesOutsideSlots (P.pre.at N.toSubgroup (D.B.place g)) y) (a : Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP N => v.K) (n : a.1 ≠ D.B.pr N g) :
      HEq (P.E.pos δ (x i + y) a) (P.E.pos δ₀ (x i) a) := by
    rw [P.E.pos_apply, P.E.pos_apply, Pi.add_apply, h (row a) ((mem a).not.2 n), add_zero, same _ n]
  have on i y (a : Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP N => v.K) (e : a.1 = D.B.pr N g) : P.E.pos δ (x i + y) a = P.E.pos δ y a := by
    rw [P.E.pos_apply, P.E.pos_apply, Pi.add_apply, hx i (row a) (not_not.2 ((mem a).2 e)), zero_add]
  refine ⟨fun h Y X h₁ h₂ => ?_, fun h y hy => h (fun t => P.E.pos δ (y t)) _ (fun b => off _ _ (hy _).2) fun b => on _ _⟩
  choose y inv pos supp using fun t => P.E.exists_pt hδ fun a => if a.1 = D.B.pr N g then Y t a else 0
  have o t : P.pre.B.VanishesOutsideSlots (P.pre.at N.toSubgroup (D.B.place g)) (y t) := fun r => not_imp_comm.1 fun n => by
    obtain ⟨a, k, l, hl, rfl⟩ := supp t r n
    change D.B.place ((row a).g * l⁻¹) ∈ (D.B.place g).prime N
    rw [← Place.prime_eq_of_mem ((mem a).2 (ite_ne_right_iff.1 k).1), D.B.place_mul, inv_inv]; exact ⟨l, hl, rfl⟩
  refine .trans (congrArg (Q.eval ·) (funext fun b => congrArg z (funext fun a => ?_))) (h y fun t => ⟨inv t, o t⟩)
  by_cases e : a.1 = D.B.pr N g
  · rw [on _ _ _ e, pos, h₂ b a e]; exact (if_pos e).symm
  · exact ((h₁ b a e).trans (off _ _ (o _) a e).symm).eq

theorem boundary [Finite σ] {N L : Subgroup (𝔾 p)} {v} (hχ : P.Twist L S χ) (ok : P.Ok N) (wide : P.Wide N S) (le : N ≤ L) (hv : v ∈ pPlaces p)
    (ns : NonSplit N L v) (hx : ∀ i, P.pre.B.VanishesOutsideSlots (P.pre.at N v)ᶜ (x i)) {y : 𝔾 p → ℤ_[p]} (hy : IsHom N S y)
    (ty : TrivAt N (pPlaces p \ v.prime L) y)
    (h : ∀ ψ y' (θ : Chars (Multiplicative ℤ_[p]) C), Toral L S (pPlaces p \ v.prime L) ψ → IsHom N S y' →
      TrivAt N (pPlaces p \ v.prime L) y' → IsOfFinOrder θ → θ ≠ 1 → P.pre.Holds N v x Q (P.z N S (χ * ψ * tw (y + p • y') θ))) :
    P.pre.Holds N v x Q (P.z N S χ) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have hN : P.Twist N S χ := ⟨ok, hχ.level.mono le, hχ.sub, wide, fun a ha b hb => hχ.isChar a (le ha) b (le hb), hχ.cont.mono le,
    fun g h => hχ.small g (le h), fun w n g i h => hχ.unr w n g i (le h)⟩
  obtain ⟨L, rfl⟩ := P.exists_field hχ.ok
  obtain ⟨N, rfl⟩ := P.exists_field ok
  obtain ⟨g, -, rfl⟩ := D.B.exists_place hv
  have := P.isOver ok; have := P.isOver hχ.ok; have := Fact.mk hχ.level; have := Fact.mk hN.level
  obtain ⟨b, χ₀, is⟩ := P.exists_is hχ
  obtain ⟨b, is⟩ : ∃ b, IsTwistOnBranch D χ b (χ₀.comp (Cl.map le subset_rfl)) := by
    have e (g : N.toSubgroup) : χ₀.comp (Cl.map le subset_rfl) (toCl _ S g) = χ₀ (toCl _ S ⟨g, le g.2⟩) :=
      congrArg χ₀ (show Cl.map le subset_rfl (toCl _ S g) = _ by rw [← cl_coe, Cl.map_cl _ _ g.2, cl_of_mem])
    by_cases k : N ≤ D.Kω
    · exact ⟨false, fun _ => rfl, fun g => by rw [e]; simpa [(D.mem_Kω.1 (k g.2)).2] using is.eq ⟨g, le g.2⟩⟩
    · exact ⟨b, (absurd · k), fun g => by rw [e]; exact is.eq ⟨g, le g.2⟩⟩
  have m := D.B.pr_eq_iff_place_mem_prime.1 (D.B.pr N g).prime_of_embedding_eq.symm
  have eL := Place.prime_eq_of_mem (K := L.toSubgroup) (Exists.imp (fun _ => And.imp_left (le ·)) m)
  rw [P.z_eq ok is]; unfold form
  by_cases good : ∀ w, Multivectors.Good (P.blk ok b (χ₀.comp (Cl.map le subset_rfl)) w); swap
  · obtain ⟨θ, fin, ne⟩ := Chars.exists_ne_one (p := p) C (g := Multiplicative.ofAdd (1 : ℤ_[p])) (by simp)
    obtain ⟨Y, hY⟩ := exists_cl_hom (L := N) (S := S) (y := fun g (_ : Unit) => y g)
      ⟨fun a ha b hb => funext fun _ => hy.add a ha b hb, continuousOn_pi.2 fun _ => hy.cont, fun w n g i m => funext fun _ => hy.unr w n g i m⟩
    have := h 1 0 θ ⟨Unit, inferInstance, 0, 1, ⟨by simp, continuousOn_const, by simp⟩, fun _ _ _ _ _ => rfl, rfl⟩
      ⟨by simp, continuousOn_const, by simp⟩ (fun _ _ _ _ _ => rfl) fin (by rintro rfl; exact ne rfl) 0 fun _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    rw [mul_one, smul_zero, add_zero, P.z_eq ok (is.mul (ψ := tw y θ) (ψ₀ := (θ.comp (IsFiniteZpModule.coord ())).comp Y)
      fun g => congrArg (θ.comp (IsFiniteZpModule.coord ())) (hY g))] at this
    obtain ⟨j, -⟩ := (Multivectors.enum_bijective (D.B.pr N g).K).1.2 (IntermediateField.val _)
    refine fun _ _ => .trans (congrArg (Q.eval ·) (funext fun a => (if_neg good).trans (.symm ?_))) this
    rw [form, MultilinearMap.map_coord_zero _ ⟨D.B.pr N g, ⟨0, Nat.succ_pos _⟩, j.2⟩, ite_self]
    rw [P.E.pos_apply, Pi.zero_apply, add_zero, hx _ _ (not_not.2 ?_), map_zero, map_zero]
    change D.B.place (row _).g ∈ (D.B.place g).prime N
    rwa [place_row]
  simp only [if_pos good]
  refine (P.holds_iff (P.isBlk_blk ok is) (fun _ _ => rfl) hx _).2 (BoundaryIdentity.holds (P.mv ok b) (P.mv_wide hN b) (P.mv_wide hχ b).full le ?_ χ₀ _ Q
    (by rw [eL]) hy ty (fun ψ y' θ χ' t a c fin ne e same good => ?_) good)
  · rw [eL, Place.prime_eq_of_mem m]; rintro _ ⟨l, hl, rfl⟩; exact ns l hl
  have is' : IsTwistOnBranch D (χ * ψ * tw (y + p • y') θ) b χ' := ⟨is.branch, fun g => by
    simp only [e, Pi.mul_apply, Units.val_mul, is.eq g, mul_assoc]; rfl⟩
  have := h ψ y' θ t a c fin ne
  rw [P.z_eq ok is'] at this; unfold form at this
  simp only [if_pos good] at this
  exact (P.holds_iff (P.isBlk_blk ok is') same hx _).1 this

end ArtinSoluble.L.Purity₂.Mod.Point
