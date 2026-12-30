import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.TopCohomology
noncomputable section
namespace ArtinAllFields.OperatorCalculus.OperatorSummand
open CategoryTheory HomologicalComplex IsLocalRing ArtinSoluble.CA Polynomial

variable {A B U : Type} [CommRing A] [CommRing B] [CommRing U] {x : A →+* B} {u : (ℕ → A) →+* U} {Y : Cx A} {Z : Cx U} {z : End Y} {i : ℤ}

def hoEnd : End Z →ₐ[U] End ((ho U).obj Z) :=
  .ofLinearMap ((ho U).mapLinearMap U) ((ho U).map_id Z) fun f g => (ho U).map_comp g f

theorem hoEnd_eq (f g : End Z) : Htpy f g ↔ hoEnd f = hoEnd g := htpy_iff

theorem hoEnd_comm (f g : End Z) : Htpy (g ≫ f) (f ≫ g) ↔ Commute (hoEnd f) (hoEnd g) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul]
  exact hoEnd_eq (f * g) (g * f)

theorem hoEnd_unit (f : End Z) : homotopyEquivalences _ _ f ↔ IsUnit (hoEnd f) :=
  (isIso_quotient_map_iff_homotopyEquivalences f).symm.trans (isUnit_iff_isIso (hoEnd f)).symm

theorem htpy_sq {w : Z ⟶ Z} (h : Null (.id U) w) : Htpy (w ≫ w) 0 := by
  have (i : ℤ) : ∃ (a : ∀ j, Z.X i ⟶ Z.X j) (b : ∀ j, Z.X j ⟶ Z.X i), w.f i = a (i - 1) ≫ Z.d _ _ + Z.d _ _ ≫ b (i + 1) := by
    obtain ⟨c, u : IsUnit c, a, b, s, t, e⟩ := h i
    obtain ⟨v, hv⟩ := u.exists_left_inv
    rw [show RingHom.ker (RingHom.id U) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot,
      show s = 0 from ModuleCat.hom_ext (Subsingleton.elim _ _), Limits.zero_comp, sub_zero, sub_sub, sub_eq_zero] at e
    refine ⟨Pi.single (i - 1) (v • a), Pi.single (i + 1) (v • b), ?_⟩
    rw [Pi.single_eq_same, Pi.single_eq_same, Linear.smul_comp, Linear.comp_smul, ← smul_add, ← e, smul_smul, hv, one_smul]
  choose a b e using this
  have : (w - Homotopy.nullHomotopicMap' fun i j _ => b j i) ≫ (w - Homotopy.nullHomotopicMap' fun i j _ => a i j) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    simp only [comp_f, sub_f_apply, e,
      Homotopy.nullHomotopicMap'_f (c := .up ℤ) (k₂ := i - 1) (k₁ := i) (k₀ := i + 1) (sub_add_cancel i 1) rfl]
    rw [add_comm (a i _ ≫ _), add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
    simp
  rw [← this, htpy_iff]
  simp only [Functor.map_comp, Functor.map_sub, HomotopyCategory.eq_of_homotopy _ _ (Homotopy.nullHomotopy' _), Functor.map_zero, sub_zero]

section
variable {w : End Z} (m : Model ⊥ w)

theorem null_compl (s : Sharp (.id U) w) : Null (.id U) ((1 - proj m) * w : End Z) := by
  intro i
  obtain ⟨n, h⟩ := (nil_iff (x := .id U) (z := w) (idem m) m.comm).1 (m.nil.of_ker
    (fun a e => ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.1 e)⟩) fun a u => u.map (RingEquiv.quotientBot U)) i
  obtain ⟨c, q, u : IsUnit c, -, e⟩ := sharp_div (s i) n
  rw [← nq_eq_zero_iff_rankAt_zero, ← u.smul_eq_zero, ← map_smul, ← mul_smul_comm, map_mul, e, ← map_mul, ← mul_assoc, map_mul, h, zero_mul]

variable [IsNoetherianRing U]

theorem comm_proj {f : End Z} (h : Commute (hoEnd f) (hoEnd w)) : Commute (hoEnd (proj m)) (hoEnd f) :=
  ((hoEnd_comm f (proj m)).1 (m.natural m (f := f) ((hoEnd_comm f w).2 h))).symm

theorem exists_inv (s : Sharp (.id U) w) {Q G q : End Z} {c : U} (u : IsUnit c) (e : c • 1 = w * w * q + G * Q) (a : Commute Q G) (b : Commute Q w) :
    ∃ g : End Z, hoEnd (Q * g) = hoEnd (1 - proj m) ∧ hoEnd (g * Q) = hoEnd (1 - proj m) := by
  have z := (hoEnd_eq ((1 - proj m) * w * ((1 - proj m) * w)) 0).1 (htpy_sq (null_compl m s))
  have co {f : End Z} (h : Commute f w) : Commute (hoEnd f) (hoEnd (1 - proj m)) := by
    rw [map_sub, map_one]
    exact (Commute.one_right _).sub_right (comm_proj m (h.map _)).symm
  have id := (idem m).one_sub.map hoEnd
  generalize 1 - proj m = p at *
  rw [map_mul, map_mul, map_zero, (co (.refl w)).mul_mul_mul_comm, id.eq] at z
  obtain ⟨v, hv⟩ := u.exists_left_inv
  have k : hoEnd (v • (p * G) * Q) = hoEnd p := by
    rw [smul_mul_assoc, mul_assoc, ← sub_eq_of_eq_add' e]
    simp only [map_smul, map_mul, map_sub, map_one]
    rw [mul_sub, ← mul_assoc, z, zero_mul, sub_zero, mul_smul_one, smul_smul, hv, one_smul]
  refine ⟨_, .trans ?_ k, k⟩
  simp only [map_smul, map_mul]
  exact ((co b).mul_right (a.map _)).smul_right v

theorem equiv_of_factor {f g : End Z} (c : Commute f g) (e : f * g = w) : homotopyEquivalences _ _ (m.ι ≫ f ≫ m.π) := by
  let a (f : End Z) : End m.P := m.ι ≫ f ≫ m.π
  have h (f g : Z ⟶ Z) (k : Htpy (g ≫ m.π ≫ m.ι) (m.π ≫ m.ι ≫ g)) : Htpy ((m.ι ≫ g ≫ m.π) ≫ m.ι ≫ f ≫ m.π) (m.ι ≫ (g ≫ f) ≫ m.π) :=
    ⟨by simpa [reassoc_of% m.ι_π] using (k.some.compRight (f ≫ m.π)).compLeft m.ι⟩
  have k {f g : End Z} (c : Commute f g) (e : f * g = w) : hoEnd (a f) * hoEnd (a g) = hoEnd (a w) := by
    rw [← map_mul, ← congrArg a e, ← hoEnd_eq]
    exact h f g ((hoEnd_comm (proj m) g).2 (comm_proj m ((e ▸ c.symm.mul_right (.refl g)).map _)))
  exact (hoEnd_unit (a f)).2 ((Commute.isUnit_mul_iff ((k c e).trans (k c.symm (c.eq ▸ e)).symm)).1 (k c e ▸ (hoEnd_unit (a w)).1 m.inv)).1

end

theorem nq_mul_eq_zero_of_rankAt_zero {p f w q G Q : End Y} {c : A} (u : IsUnit c) (e : c • f = w * q + G * Q) (a : RankAt x Q i 0) (b : RankAt x (p * w : End Y) i 0) :
    nq x i (p * f) = 0 := by
  rw [← u.smul_eq_zero, ← map_smul, ← mul_smul_comm, e, mul_add, ← mul_assoc, ← mul_assoc, map_add, map_mul, nq_eq_zero_iff_rankAt_zero.2 b, map_mul, nq_eq_zero_iff_rankAt_zero.2 a,
    zero_mul, mul_zero, add_zero]

theorem exists_compl [IsCNL U] {J : Ideal U} {z : Z ⟶ Z} (m : Model J z) (le : J ≤ maximalIdeal U) {ι : Type} (b : ι → (Z ⟶ Z)) :
    ∃ m' : Model (maximalIdeal U) ((compl (maximalIdeal U)).cx.map z),
      Same (fun f => m'.ι ≫ (compl (maximalIdeal U)).cx.map (b f) ≫ m'.π) fun f => m.ι ≫ b f ≫ m.π := by
  generalize compl (maximalIdeal U) = C
  refine ⟨mapModel m C _ (m.nil.of_ker (fun _ k => ⟨1, (pow_one _).trans ((congrArg (Ideal.Quotient.factor le) k).trans (map_zero _))⟩)
    fun _ k => k.map (Ideal.Quotient.factor le)), ?_⟩
  have := same_coeff C (idCoeff U) fun f => m.ι ≫ b f ≫ m.π
  simp only [C.cx.map_comp] at this
  exact this

theorem exists_retract {w : Z ⟶ Z} (m : Model ⊥ w) {P : Cx U} {I : Type} {a : I → (P ⟶ P)} {b : I → (Z ⟶ Z)} (h : Same a fun f => m.ι ≫ b f ≫ m.π) :
    ∃ (ι : P ⟶ Z) (π : Z ⟶ P), Htpy (ι ≫ π) (𝟙 _) ∧ (∀ f, Htpy (ι ≫ b f ≫ π) (a f)) ∧
      (∀ f : End Z, Commute (hoEnd (proj m)) (hoEnd f) → Htpy (f ≫ π ≫ ι) (π ≫ ι ≫ f)) ∧
      ∀ Q : End Z, (∃ g : End Z, hoEnd (Q * g) = hoEnd (1 - proj m) ∧ hoEnd (g * Q) = hoEnd (1 - proj m)) →
        ∃ g, Htpy (g ≫ Q) (𝟙 _ - π ≫ ι) ∧ Htpy (Q ≫ g) (𝟙 _ - π ≫ ι) := by
  obtain ⟨k, h⟩ := h
  have e : Homotopy ((m.π ≫ k.inv) ≫ k.hom ≫ m.ι) (m.π ≫ m.ι) := (k.homotopyInvHomId.compRight m.ι).compLeft m.π
  have e' : (ho U).map (𝟙 _ - m.π ≫ m.ι) = (ho U).map (𝟙 _ - (m.π ≫ k.inv) ≫ k.hom ≫ m.ι) := by
    rw [Functor.map_sub, Functor.map_sub, htpy_iff.1 ⟨e⟩]
  exact ⟨k.hom ≫ m.ι, m.π ≫ k.inv, ⟨by simpa [reassoc_of% m.ι_π] using k.homotopyHomInvId⟩,
    fun f => ⟨((h f).some.symm.compRight k.inv).trans (k.homotopyHomInvId.compLeftId (a f))⟩,
    fun f c => ⟨(e.compLeft f).trans (((hoEnd_comm _ _).2 c).some.trans (e.symm.compRight f))⟩,
    fun Q ⟨g, p, q⟩ => ⟨g, htpy_iff.2 (p.trans e'), htpy_iff.2 (q.trans e')⟩⟩

variable (u Y) in
def mv : (ℕ → End Y) →+* End ((tens u).cx.obj (pi fun _ : ℕ => Y)) := ((tens u).lift _).map.comp (piEnd fun _ => Y)

theorem mv_smul (c : ℕ → A) (f : ℕ → End Y) : mv u Y (fun n => c n • f n) = u c • mv u Y f :=
  ((tens u).lift (pi fun _ : ℕ => Y)).map_smul c (seq f)

variable [IsCNL B] [IsCNL U] {a : B →+* U} [IsLocalHom a]

theorem unit_pow (M : IsMove ((maximalIdeal B).comap x) u) {c : ℕ → A} (h : ∀ n, IsUnit (x (c n))) (k : ℕ → ℕ) : IsUnit (u fun n => c n ^ k n) :=
  M.unit _ fun n (e : ¬ IsUnit (x _)) => e (map_pow x _ _ ▸ (h n).pow (k n))

variable (M : IsMove ((maximalIdeal B).comap x) u) (e : u.comp (Pi.constRingHom ℕ A) = a.comp x) (h : Riesz ((residue B).comp x) z)
  (s : Sharp u (seq fun n => z ^ n)) (m₀ : Summand x z)
include M e h s

theorem exists_moved : ∃ m : Model ⊥ (mv u Y fun n => z ^ n),
    Same (fun f => (tens a).cx.map (act m₀ f)) fun f => m.ι ≫ (mv u Y fun _ => f) ≫ m.π := by
  have s' : Sharp (.id U) (mv u Y fun n => z ^ n) := ((tens u).lift _).sharp s
  obtain ⟨m, -⟩ := exists_model (J := ⊥) (z := mv u Y fun n => z ^ n) bot_ne_top (s'.riesz.map (Ideal.Quotient.mk ⊥))
  have co (k : ℕ → ℕ) : Commute (mv u Y fun _ => z) (mv u Y fun n => z ^ k n) := (Commute.pi fun _ => .self_pow _ _).map _
  have comm := (hoEnd_comm _ _).2 (comm_proj m ((co fun n => n).map _))
  have inv := equiv_of_factor m (co (· - 1)) (by
    have := mv_smul (u := u) (fun n => if n = 0 then 1 else 0) fun _ => z - 1
    rw [M.zero _ fun k => (Filter.eventually_ne_atTop 0).mono fun n h => by simp [h], zero_smul] at this
    rw [← sub_eq_zero, ← this, ← map_mul, ← map_sub]
    refine congrArg _ (funext fun n => ?_)
    cases n <;> simp [pow_succ'])
  have nil := (nil_iff (x := residue U) (idem m) comm).2 fun i => by
    obtain ⟨N, -, Q, uQ, hQ⟩ := h i
    choose q G k using fun n => bezout z Q n N
    have k : mv u Y (fun n => Q.coeff 0 ^ n • z ^ N) =
      mv u Y ((fun n => z ^ n) * (fun n => aeval z (q n)) + (fun n => aeval z (G n)) * fun _ => z ^ N * aeval z Q) := congrArg _ (funext k)
    rw [mv_smul, map_add, map_mul, map_mul] at k
    obtain ⟨L, hL⟩ := Lift.exists_const ℕ Y
    have z₁ : RankAt (residue U) (mv u Y fun _ => z ^ N * aeval z Q) i 0 := by
      have := L.rankAt (x := (residue U).comp u) (i := i) (r := 0) (z := z ^ N * aeval z Q) (by
        rw [RingHom.comp_assoc, e]
        exact hQ.of_ker (fun _ k => (congrArg (ResidueField.map a) k).trans (map_zero _)) fun _ k => k.map (ResidueField.map a))
      rw [hL] at this
      exact ((tens u).lift _).rankAt this
    have z₂ := (null_compl m s' i).of_ker (y := residue U) (fun _ k => (congrArg (residue U) k).trans (map_zero _)) fun _ k => k.map (residue U)
    refine ⟨N, ?_⟩
    rw [← map_pow]
    exact nq_mul_eq_zero_of_rankAt_zero (unit_pow M (fun _ => uQ.of_map (residue B) _) fun n => n) k z₁ z₂
  obtain ⟨L, hL⟩ := Lift.exists_const ℕ Y
  have k := same_baseChange m₀ L e (by rw [maximalIdeal_comap]; exact h)
  rw [show ⇑L.map = _ from funext hL] at k
  obtain ⟨m', k'⟩ := exists_compl (J := maximalIdeal U) (z := mv u Y fun _ => z) ⟨m.P, m.ι, m.π, m.ι_π, comm, inv, nil⟩ le_rfl
    fun f : End Y => mv u Y fun _ => f
  exact ⟨m, (k m').trans k'⟩

theorem exists_move_equiv : ∃ m : Summand u (seq fun n => z ^ n), Nonempty (HomotopyEquiv ((tens a).cx.obj m₀.P) m.P) := by
  obtain ⟨m, k, -⟩ := exists_moved M e h s m₀
  obtain ⟨m', k', -⟩ := exists_compl m bot_le id
  exact ⟨m', ⟨k.trans k'.symm⟩⟩

theorem move : ∃ (ι : (tens a).cx.obj m₀.P ⟶ (tens u).cx.obj (pi fun _ : ℕ => Y)) (π : _ ⟶ _), Htpy (ι ≫ π) (𝟙 _) ∧
      (∀ f, Htpy (ι ≫ (mv u Y fun _ => f) ≫ π) ((tens a).cx.map (act m₀ f))) ∧
      (∀ f : End Y, Htpy (f ≫ z) (z ≫ f) → Htpy ((mv u Y fun _ => f) ≫ π ≫ ι) (π ≫ ι ≫ mv u Y fun _ => f)) ∧
      ∀ Q : ℕ → A[X], (∀ n, IsUnit (x ((Q n).coeff 0))) → ∃ g,
        Htpy (g ≫ mv u Y fun n => aeval z (Q n)) (𝟙 _ - π ≫ ι) ∧ Htpy ((mv u Y fun n => aeval z (Q n)) ≫ g) (𝟙 _ - π ≫ ι) := by
  obtain ⟨m, k⟩ := exists_moved M e h s m₀
  obtain ⟨ι, π, h₁, h₂, h₃, h₄⟩ := exists_retract m k
  refine ⟨ι, π, h₁, h₂, fun f c => h₃ _ (comm_proj m ?_), fun Q uQ => h₄ _ ?_⟩
  · rw [commute_iff_eq, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← hoEnd_eq]
    exact ⟨(tens u).F.mapHomotopy (htpy_piMap (Y := fun _ : ℕ => Y) fun n => (hoEnd_comm f (z ^ n)).2
      (by rw [map_pow]; exact ((hoEnd_comm z f).1 c).symm.pow_right n)).some⟩
  · choose q G k using fun n => bezout z (Q n) (n + n) 0
    refine exists_inv m (((tens u).lift _).sharp s) (G := mv u Y fun n => aeval z (G n)) (q := mv u Y fun n => aeval z (q n))
      (unit_pow M uQ fun n => n + n) ?_ ((Commute.pi fun n => (Commute.all (Q n) (G n)).map (aeval z)).map _)
      ((Commute.pi fun n => (commute_aeval z (Q n)).symm.pow_right n).map _)
    rw [← map_one (mv u Y), ← mv_smul, ← map_mul, ← map_mul, ← map_mul, ← map_add]
    exact congrArg _ (funext fun n => by simpa [pow_add] using k n)

end ArtinAllFields.OperatorCalculus.OperatorSummand
