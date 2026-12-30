import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.Naturality
namespace ArtinAllFields.OperatorCalculus
open CategoryTheory IsLocalRing HomologicalComplex ArtinAllFields.OperatorCalculus.Mod

variable {R : Type} [CommRing R] [IsNoetherianRing R] {J : Ideal R} {Z Z' Z'' : Cx R} [∀ i, IsAdicComplete J (Z.X i)]
  [∀ i, IsAdicComplete J (Z'.X i)] [∀ i, IsAdicComplete J (Z''.X i)] {z w : Z ⟶ Z} {z' : Z' ⟶ Z'} {z'' : Z'' ⟶ Z''}

theorem Model.natural (m : Model J z) (m' : Model J z') {f : Z ⟶ Z'} (h : Htpy (z ≫ f) (f ≫ z')) :
    Htpy (m.π ≫ m.ι ≫ f) (f ≫ m'.π ≫ m'.ι) :=
  Mod.htpy_iff.2 (natural_of (ho R) Mod.htpy_iff.1 (fun _ _ n => fix_zero (n.imp isHomotopyNilpotent_class_iff.2 isHomotopyNilpotent_class_iff.2)) m m' ((ho R).map f) (Mod.htpy_iff.1 h))

theorem Model.ι_natural (m : Model J z) (m' : Model J z') {f : Z ⟶ Z'} (h : Htpy (z ≫ f) (f ≫ z')) :
    Htpy (m.ι ≫ f) ((m.ι ≫ f ≫ m'.π) ≫ m'.ι) := by
  have : Htpy _ _ := ⟨(m.natural m' h).some.compLeft m.ι⟩
  rwa [reassoc_of% m.ι_π] at this

theorem Model.π_natural (m : Model J z) (m' : Model J z') {f : Z ⟶ Z'} (h : Htpy (z ≫ f) (f ≫ z')) :
    Htpy (f ≫ m'.π) (m.π ≫ (m.ι ≫ f ≫ m'.π)) := by
  have : Htpy _ _ := ⟨(m.natural m' h).some.symm.compRight m'.π⟩
  simpa [m'.ι_π] using this

theorem Model.weakKer (m' : Model J z') (m : Model J z) (m'' : Model J z'') {f : Z' ⟶ Z} {g : Z ⟶ Z''} (h : WeakKer f g)
    (cf : Htpy (z' ≫ f) (f ≫ z)) (cg : Htpy (z ≫ g) (g ≫ z'')) : WeakKer (m'.ι ≫ f ≫ m.π) (m.ι ≫ g ≫ m''.π) := by
  intro W k e
  have a := m.ι_natural m'' cg
  have b := m'.π_natural m cf
  rw [Mod.htpy_iff] at a b e
  obtain ⟨l, hl⟩ := h W (k ≫ m.ι) (by
    rw [Mod.htpy_iff, Category.assoc, Functor.map_comp, a]
    simpa using e =≫ (ho R).map m''.ι)
  refine ⟨l ≫ m'.π, ?_⟩
  rw [Mod.htpy_iff] at hl ⊢
  rw [Category.assoc, Functor.map_comp, ← b, Functor.map_comp, ← Functor.map_comp_assoc, ← hl, ← Functor.map_comp, Category.assoc, m.ι_π,
    Category.comp_id]

def Model.Serves (m : Model J z) (w : Z ⟶ Z) : Prop :=
  Htpy (w ≫ m.π ≫ m.ι) (m.π ≫ m.ι ≫ w) ∧ homotopyEquivalences _ _ (m.ι ≫ w ≫ m.π) ∧
    Nil (Ideal.Quotient.mk J) (End.of (w - w ≫ m.π ≫ m.ι))

def Model.Serves.model {m : Model J z} (h : m.Serves w) : Model J w :=
  { P := m.P, ι := m.ι, π := m.π, ι_π := m.ι_π, comm := h.1, inv := h.2.1, nil := h.2.2 }

theorem Model.serves (m : Model J z) {c : R} (u : IsUnit c) {n : ℕ} (hn : n ≠ 0) (h : Htpy w (c • End.of z ^ n : End Z)) :
    m.Serves w := by
  obtain ⟨co, un, nil⟩ := (serves_iff _ _ _).1 ⟨m.comm, m.inv, m.nil⟩
  have e : cl w = c • cl z ^ n := (cl_eq.2 h).trans ((map_smul clHom c _).trans (congrArg _ (cl_pow z n)))
  have pw (n : ℕ) : IsUnit (press m.ι m.π (cl z ^ n)) := by
    induction n with
    | zero => simp [press_one m.ι_π]
    | succ n ih => rw [pow_succ, press_mul m.ι_π (.inr co)]; exact ih.mul un
  rw [Model.Serves, serves_iff, e]
  refine ⟨(co.pow_right n).smul_right c, by rw [map_smul, Algebra.smul_def]; exact (u.map _).mul (pw n), ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  simpa only [pow_succ', mul_smul_comm, sub_mul, mul_assoc, smul_sub] using
    nil.mul ((((Commute.refl _).sub_left (co.mul_left (.refl _))).pow_right n).smul_right c)

variable [IsLocalRing R]

theorem Model.serves_sandwich (m : Model J z) (hJ : J ≠ ⊤) (s : Sharp (.id R) (End.of z)) {f : Z ⟶ Z}
    (h : homotopyEquivalences _ _ (m.ι ≫ f ≫ m.π)) : m.Serves (z ≫ z ≫ f ≫ z ≫ z) := by
  obtain ⟨co, un, nil⟩ := (serves_iff _ _ _).1 ⟨m.comm, m.inv, m.nil⟩
  have key : cl (m.π ≫ m.ι) * (cl z * cl z) = cl z * cl z := by
    have ee := (idem_cl m.ι_π).one_sub
    have sp (i) := rk_split (z := z) (s i)
    rw [eq_comm, ← sub_eq_zero, ← one_sub_mul]
    rw [← one_sub_mul] at nil
    replace co := (Commute.one_left _).sub_left co
    generalize 1 - cl (m.π ≫ m.ι) = e, cl z = t at ee sp nil co
    have sq : e * t * (e * t) = e * (t * t) := by rw [co.symm.mul_mul_mul_comm, ee.eq]
    obtain ⟨v, hv, sm⟩ := exists_small (x := .id R) Function.surjective_id (e * t)
    rw [← sq, ← hv]
    refine congrArg cl (hom_ext v 0 fun i => (Submodule.bot_smul (A := R) ⊤).le (sm i ?_))
    obtain ⟨q, r⟩ := sp i
    have cq := Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton R t (p := q)) (co.mul_left (.refl _))
    obtain ⟨y, hy⟩ := (nil.mul cq).exists_inv
    rw [← one_mul (e * t), ← hy, mul_assoc y, one_sub_mul, ← cq.right_comm, sq]
    simpa [mul_sub, mul_assoc] using (r.mul e).mul y
  have c₂ := co.mul_right co
  rw [Model.Serves, serves_iff, show cl (z ≫ z ≫ f ≫ z ≫ z) = cl z * cl z * cl f * (cl z * cl z) from rfl, press_mul m.ι_π (.inr c₂),
    press_mul m.ι_π (.inl c₂), press_mul m.ι_π (.inl co), commute_iff_eq, mul_assoc _ _ (cl (m.π ≫ m.ι)), ← c₂.eq,
    ← mul_assoc (cl (m.π ≫ m.ι)) (_ * _), ← mul_assoc (cl (m.π ≫ m.ι)) (_ * _), key, sub_self]
  exact ⟨rfl, ((un.mul un).mul (cl_unit.2 h)).mul (un.mul un), fun i => ⟨1, by rw [pow_one]; exact rk_zero⟩⟩

theorem exists_minimal (P : Cx R) [∀ i, Module.Free R (P.X i)] [∀ i, Module.Finite R (P.X i)] :
    ∃ (Q : Cx R) (a : Q ⟶ P) (b : P ⟶ Q), Minimal Q ∧ (∀ i, Module.Free R (Q.X i) ∧ Module.Finite R (Q.X i)) ∧
      a ≫ b = 𝟙 _ ∧ Htpy (b ≫ a) (𝟙 _) := exists_min P

theorem homotopyEquivalences_of_residue {P Q : Cx R} [∀ i, Module.Free R (P.X i)] [∀ i, Module.Finite R (P.X i)]
    [∀ i, Module.Free R (Q.X i)] [∀ i, Module.Finite R (Q.X i)] {f : P ⟶ Q} (h : QuasiIso ((tens (residue R)).cx.map f)) :
    homotopyEquivalences _ _ f := by
  obtain ⟨P', a, b, mP, fP, ab, ⟨ba⟩⟩ := exists_minimal P
  obtain ⟨Q', a', b', mQ, fQ, ab', ⟨ba'⟩⟩ := exists_minimal Q
  obtain ⟨_, _⟩ := forall_and.1 fP
  obtain ⟨_, _⟩ := forall_and.1 fQ
  have e : HomotopyEquiv P' P := ⟨a, b, .ofEq ab, ba⟩
  have e' : HomotopyEquiv Q Q' := ⟨b', a', ba', .ofEq ab'⟩
  have q {Y Y' : Cx R} (e : HomotopyEquiv Y Y') : QuasiIso ((tens (residue R)).cx.map e.hom) :=
    ((tens (residue R)).F.mapHomotopyEquiv e).quasiIso_hom
  have := isIso_of_minimal mP mQ (e.hom ≫ f ≫ e'.hom) (by rw [Functor.map_comp, Functor.map_comp]; infer_instance)
  have i : IsIso ((ho R).map (e.hom ≫ f ≫ e'.hom)) := inferInstance
  have := Mod.equiv_iff.1 ⟨e, rfl⟩
  have := Mod.equiv_iff.1 ⟨e', rfl⟩
  rwa [Functor.map_comp, Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff, ← Mod.equiv_iff] at i

theorem Model.equiv (m : Model J z) (m' : Model J w) (hJ : J ≠ ⊤) (h : Null (residue R) (z - w)) :
    homotopyEquivalences _ _ (m.ι ≫ m'.π) := by
  refine homotopyEquivalences_of_residue ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
  have e := fib_proj m m' hJ h i
  change IsIso ((fib R i).map (m.ι ≫ m'.π))
  generalize fib R i = F at e
  have a := congrArg F.map m.ι_π
  have b := congrArg F.map m'.ι_π
  simp only [Functor.map_comp] at a b e
  exact ⟨F.map (m'.ι ≫ m.π), by simp [← reassoc_of% e, a], by simp [reassoc_of% e, b]⟩

theorem exists_model [IsAdicComplete (maximalIdeal R) R] (hJ : J ≠ ⊤) (h : Riesz (Ideal.Quotient.mk J) (End.of z)) :
    ∃ m : Model J z, Minimal m.P := by
  have := isLocalHom_of_le_jacobson_bot J ((le_maximalIdeal hJ).trans (maximalIdeal_le_jacobson _))
  choose n h using h
  choose q hq using fun i => rk_split (z := z) (h i)
  obtain ⟨W, w, mo, t, hw, dv⟩ := exists_tiny (lowestCoeffOnePolynomials R) (fun i => ⟨n i, q i, rfl⟩) hq
  obtain ⟨e, v, ee, vz, zv, pw, nil⟩ := exists_proj (z := cl z) mo (by simpa only [hw] using t.solv_cl)
  obtain ⟨P, ι, π, min, fr, ιπ, rfl⟩ : ∃ (P : Cx R) (ι : P ⟶ Z) (π : Z ⟶ P), Minimal P ∧
      (∀ i, Module.Free R (P.X i) ∧ Module.Finite R (P.X i)) ∧ ι ≫ π = 𝟙 P ∧ cl (π ≫ ι) = e := by
    obtain ⟨P, ι, π, fr, ιπ, rfl⟩ := exists_split (J := J) ee fun i => (h i).1.imp fun r h => HomotopyClassRankAt.dvd ⟨_, cl_pow z _, h⟩ (pw (n i))
    obtain ⟨_, _⟩ := forall_and.1 fr
    obtain ⟨Q, a, b, min, fr, ab, ⟨ba⟩⟩ := exists_minimal P
    exact ⟨Q, a ≫ ι, π ≫ b, min, fr, by simp [reassoc_of% ιπ, ab], cl_eq.2 ⟨(ba.compRight ι).compLeft π⟩⟩
  obtain ⟨_, _⟩ := forall_and.1 fr
  have co : Commute (cl (π ≫ ι)) (cl z) := vz ▸ Commute.mul_left (vz.trans zv.symm) (.refl _)
  have one : press ι π (cl (π ≫ ι)) = 1 := by simpa [press_one ιπ] using press_mid (ι := ι) (π := π) 1 1
  obtain ⟨comm, inv, nil⟩ := (serves_iff (J := J) ι π z).2 ⟨co,
    isUnit_iff_exists.2 ⟨press ι π v, by rw [← press_mul ιπ (.inl co), zv, one], by rw [← press_mul ιπ (.inr co), vz, one]⟩,
    fun i => (dv i).elim fun n d => (nil n).imp fun _ k => (hq i).dvd ((map_dvd _ d).trans k)⟩
  exact ⟨{ P, ι, π, ι_π := ιπ, comm, inv, nil }, min⟩

end ArtinAllFields.OperatorCalculus
