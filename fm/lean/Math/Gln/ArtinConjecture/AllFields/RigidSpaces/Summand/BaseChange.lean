import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.Localization
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.OperatorCalculus.OperatorSummand
open CategoryTheory HomologicalComplex IsLocalRing ArtinSoluble.CA

variable {A A' R S : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing S] {x : A →+* R} {Y Y₁ Y₂ : Cx A} {i : ℤ}

abbrev ho (A : Type) [CommRing A] := HomotopyCategory.quotient (ModuleCat.{0} A) (.up ℤ)

theorem htpy_iff {f g : Y ⟶ Y₁} : Htpy f g ↔ (ho A).map f = (ho A).map g :=
  ⟨fun h => HomotopyCategory.eq_of_homotopy _ _ h.some, fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

variable (x Y i) in
def nulls : Ideal (End Y) where
  carrier := {f | RankAt x f i 0}
  zero_mem' := by
    have := null_smul (map_zero x) (𝟙 Y) i
    rwa [zero_smul] at this
  add_mem' a b := RankAt.add (r := 0) (r' := 0) a b
  smul_mem' c _ h := RankAt.postcomp h c

instance : (nulls x Y i).IsTwoSided := ⟨fun b h => RankAt.precomp h b⟩

variable (x i) in
def nq : End Y →ₐ[A] End Y ⧸ nulls x Y i := Ideal.Quotient.mkₐ A _

theorem nq_eq_zero_iff_rankAt_zero {f : End Y} : nq x i f = 0 ↔ RankAt x f i 0 := Ideal.Quotient.eq_zero_iff_mem

theorem nullQuotient_eq_iff_rankAt {f g : End Y} : nq x i f = nq x i g ↔ RankAt x (f - g : End Y) i 0 := Ideal.Quotient.eq

theorem commute_nq_of_htpy {f g : End Y} (h : Htpy (g ≫ f) (f ≫ g)) : Commute (nq x i f) (nq x i g) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul]
  exact nullQuotient_eq_iff_rankAt.2 (h.null x i)

theorem nil_iff {e z : End Y} (id : IsIdempotentElem e) (h : Htpy (z ≫ e) (e ≫ z)) :
    Nil x (z - e * z) ↔ ∀ i, ∃ n : ℕ, nq x i ((1 - e) * z ^ n) = 0 := by
  refine forall_congr' fun i => ?_
  have (n : ℕ) : nq x i ((z - e * z) ^ (n + 1)) = nq x i ((1 - e) * z ^ (n + 1)) := by
    simp only [map_pow, map_mul, map_sub, map_one]
    rw [← one_sub_mul, ((Commute.one_left _).sub_left (commute_nq_of_htpy h)).mul_pow, (id.map (nq x i)).one_sub.pow_succ_eq]
  exact ⟨fun ⟨n, k⟩ => ⟨n + 1, by rw [← this, pow_succ, map_mul, nq_eq_zero_iff_rankAt_zero.2 k, zero_mul]⟩,
    fun ⟨n, k⟩ => ⟨n + 1, by rw [← nq_eq_zero_iff_rankAt_zero, this, pow_succ, ← mul_assoc, map_mul, k, zero_mul]⟩⟩

theorem riesz_compl {e z : End Y} (id : IsIdempotentElem e) (h : Htpy (z ≫ e) (e ≫ z)) (r : Riesz x z) : Riesz x (z - e * z) := by
  have a (i : ℤ) : RankAt x ((z - e * z) ^ 1 - (1 - e) * z : End Y) i 0 := by rw [← nullQuotient_eq_iff_rankAt, pow_one, one_sub_mul]
  have b (i : ℤ) : RankAt x ((1 - e) * z - (z - e * z) * (1 - e) : End Y) i 0 := by
    simp only [← nullQuotient_eq_iff_rankAt, map_mul, map_sub, map_one]
    rw [← one_sub_mul, mul_assoc, ← ((Commute.one_left _).sub_left (commute_nq_of_htpy h)).eq, ← mul_assoc, (id.map (nq x i)).one_sub.eq]
  generalize z - e * z = w at a b
  generalize 1 - e = p at a b
  exact r.of_factor (n := 1) z p a (.inr b)

def Same {ι : Type} (a : ι → (Y ⟶ Y)) (b : ι → (Y₁ ⟶ Y₁)) : Prop := ∃ k : HomotopyEquiv Y Y₁, ∀ f, Htpy (a f ≫ k.hom) (k.hom ≫ b f)

section
variable {ι : Type} {a : ι → (Y ⟶ Y)} {b : ι → (Y₁ ⟶ Y₁)} {c : ι → (Y₂ ⟶ Y₂)}

theorem Same.symm (h : Same a b) : Same b a := by
  obtain ⟨k, h⟩ := h
  refine ⟨k.symm, fun f => ?_⟩
  simp only [htpy_iff, Functor.map_comp] at h ⊢
  exact (CommSq.vert_inv (g := HomotopyCategory.isoOfHomotopyEquiv k) (h := HomotopyCategory.isoOfHomotopyEquiv k) ⟨h f⟩).w

theorem Same.trans (h : Same a b) (h' : Same b c) : Same a c :=
  let ⟨k, h⟩ := h
  let ⟨l, h'⟩ := h'
  ⟨k.trans l, fun f => ⟨((h f).some.compRight l.hom).trans ((h' f).some.compLeft k.hom)⟩⟩

theorem exactAt_of_equiv (k : HomotopyEquiv Y Y₁) (h : Y.ExactAt i) : Y₁.ExactAt i := (exactAt_iff_of_quasiIsoAt k.hom i).1 h

theorem same_coeff [∀ i, Module.Free A (Y.X i)] [∀ i, Module.Finite A (Y.X i)] (C D : Coeff x) (a : ι → (Y ⟶ Y)) :
    Same (fun f => C.cx.map (a f)) fun f => D.cx.map (a f) :=
  have (D : Coeff x) : Same (fun f => (tens x).cx.map (a f)) fun f => D.cx.map (a f) :=
    let ⟨T⟩ := nonempty_cmp D
    ⟨.ofIso (asIso (T.app Y)), fun _ => ⟨.ofEq (T.nat _)⟩⟩
  (this C).symm.trans (this D)

end

def idCoeff (A : Type) [CommRing A] : Coeff (.id A) := { F := 𝟭 _, smul _ _ := rfl, unit := ⟨.refl _⟩ }

theorem free_finite (C : Coeff x) (M : ModuleCat A) [Module.Free A M] [Module.Finite A M] :
    Module.Free R (C.F.obj M) ∧ Module.Finite R (C.F.obj M) := by
  let _ := x.toAlgebra
  obtain ⟨T⟩ := nonempty_cmp C
  have e : TensorProduct A R M ≃ₗ[R] C.F.obj M := (asIso (T.θ.app M)).toLinearEquiv
  exact ⟨.of_equiv e, .equiv e⟩

section
variable {J : Ideal A} {z : Y ⟶ Y} (m : Model J z)

def proj : End Y := m.π ≫ m.ι

theorem idem : IsIdempotentElem (proj m) := by
  change m.π ≫ (m.ι ≫ m.π) ≫ m.ι = _
  rw [m.ι_π]; rfl

def mapModel (C : Coeff x) (K : Ideal R) (h : Nil ((Ideal.Quotient.mk K).comp x) (End.of (z - z ≫ m.π ≫ m.ι))) : Model K (C.cx.map z) where
  P := C.cx.obj m.P
  free i := (free_finite C (m.P.X i)).1
  finite i := (free_finite C (m.P.X i)).2
  ι := C.cx.map m.ι
  π := C.cx.map m.π
  ι_π := by rw [← C.cx.map_comp, m.ι_π, C.cx.map_id]
  comm := by simp only [← Functor.map_comp]; exact ⟨C.F.mapHomotopy m.comm.some⟩
  inv := by
    obtain ⟨e, h⟩ := m.inv
    simp only [← Functor.map_comp, ← h]
    exact ⟨C.F.mapHomotopyEquiv e, rfl⟩
  nil := by
    simp only [← Functor.map_comp, ← Functor.map_sub]
    exact (C.lift Y).nil h

variable (T : Coeff (Ideal.Quotient.mk J))

theorem π_ι (c) : CoefficientHomologyMap T i m.π (CoefficientHomologyMap T i m.ι c) = c := by rw [← HC_comp, m.ι_π, HC_id]

theorem bijective_pow (n : ℕ) : Function.Bijective (CoefficientHomologyMap T i (m.ι ≫ z ≫ m.π) ^ n) :=
  (Module.End.isUnit_iff _).1 (((Module.End.isUnit_iff _).2 (HC_bijective T m.inv)).pow n)

theorem π_eq_zero {c} : CoefficientHomologyMap T i m.π c = 0 ↔ ∃ n : ℕ, (CoefficientHomologyMap T i z ^ n) c = 0 := by
  have k (c) : CoefficientHomologyMap T i m.π (CoefficientHomologyMap T i z c) = CoefficientHomologyMap T i (m.ι ≫ z ≫ m.π) (CoefficientHomologyMap T i m.π c) := by
    simpa only [HC_comp, π_ι] using congr(CoefficientHomologyMap T i m.π ($(HC_htpy (i := i) T m.comm) c))
  refine ⟨fun h => ?_, fun ⟨n, h⟩ => (bijective_pow m T n).1 (by rw [← pow_comm k, h, map_zero, map_zero])⟩
  obtain ⟨n, e⟩ := (nil_iff (z := End.of z) (idem m) m.comm).1 m.nil i
  have : rep i T ((1 - proj m) * End.of z ^ n) c = 0 := HC_null T (nq_eq_zero_iff_rankAt_zero.1 e) c
  rw [map_mul, map_sub, map_one, map_pow] at this
  change (CoefficientHomologyMap T i z ^ n) c - CoefficientHomologyMap T i (m.π ≫ m.ι) ((CoefficientHomologyMap T i z ^ n) c) = 0 at this
  rw [HC_comp, pow_comm k, h, map_zero, map_zero, sub_zero] at this
  exact ⟨n, this⟩

theorem bijective_of_loc {z' : Y₁ ⟶ Y₁} (m' : Model J z') {f : Y ⟶ Y₁} (l : Loc (CoefficientHomologyMap T i f) (CoefficientHomologyMap T i z) (CoefficientHomologyMap T i z')) :
    Function.Bijective (CoefficientHomologyMap T i (m.ι ≫ f ≫ m'.π)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c h => ?_, fun p => ?_⟩
  · rw [HC_comp, HC_comp, π_eq_zero] at h
    rw [← π_ι m T c, π_eq_zero]
    exact l.nil h.choose_spec
  · have k (c) : CoefficientHomologyMap T i m.ι (CoefficientHomologyMap T i (m.ι ≫ z ≫ m.π) c) = CoefficientHomologyMap T i z (CoefficientHomologyMap T i m.ι c) := by
      simpa only [HC_comp, π_ι] using congr($(HC_htpy (i := i) T m.comm) (CoefficientHomologyMap T i m.ι c))
    obtain ⟨n, c, h⟩ := l.surj (CoefficientHomologyMap T i m'.ι p)
    obtain ⟨q, hq⟩ := (bijective_pow m T n).2 (CoefficientHomologyMap T i m.π c)
    obtain ⟨a, ha⟩ := (π_eq_zero m T (c := (CoefficientHomologyMap T i z ^ n) (CoefficientHomologyMap T i m.ι q) - c)).1 (by rw [map_sub, ← pow_comm k, π_ι, hq, sub_self])
    refine ⟨q, ?_⟩
    rw [HC_comp, HC_comp, ← π_ι m' T p, ← sub_eq_zero, ← map_sub, π_eq_zero]
    exact ⟨a + n, by rw [pow_add, Module.End.mul_apply, map_sub, h, ← pow_comm l.comm, ← map_sub, ← pow_comm l.comm, ha, map_zero]⟩

end

theorem quasiIsoAt_of {f : Y ⟶ Y₁} (h : Function.Bijective (H f i)) : QuasiIsoAt f i :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).2 ((ConcreteCategory.isIso_iff_bijective _).2 h)

theorem cuts_generization [IsLocalRing R] [IsLocalRing S] {z : End Y} {j} (g : R →+* S) (c : Cuts ((residue R).comp x) z j)
    (h : Riesz ((Ideal.Quotient.mk ((maximalIdeal S).comap g)).comp x) z) : Cuts ((residue S).comp (g.comp x)) z j := by
  let q := Ideal.Quotient.mk ((maximalIdeal S).comap g)
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  exact (Cuts.of_residue (x := q.comp x) (c.map (ResidueField.map q)) h).map (Ideal.quotientMap (maximalIdeal S) g le_rfl)

variable [IsCNL R] {z : End Y}

theorem complete (x : A →+* R) (Y : Cx A) (i : ℤ) : IsAdicComplete (maximalIdeal R) (((hat x).cx.obj Y).X i) :=
  AdicCompletion.isAdicComplete (M := ((tens x).cx.obj Y).X i) (IsNoetherian.noetherian _)

def act (m : Summand x z) (f : End Y) : m.P ⟶ m.P := m.ι ≫ (hat x).cx.map f ≫ m.π

theorem same_of_loc {Z Z' : Cx R} [∀ i, IsAdicComplete (maximalIdeal R) (Z.X i)] [∀ i, IsAdicComplete (maximalIdeal R) (Z'.X i)]
    {ι : Type} (a : ι → (Z ⟶ Z)) (b : ι → (Z' ⟶ Z')) (z : ι) (m : Model (maximalIdeal R) (a z)) (m' : Model (maximalIdeal R) (b z))
    (θ : Z ⟶ Z') (c : ∀ f, a f ≫ θ = θ ≫ b f)
    (l : ∀ i, Loc (CoefficientHomologyMap (tens (residue R)) i θ) (CoefficientHomologyMap (tens (residue R)) i (a z)) (CoefficientHomologyMap (tens (residue R)) i (b z))) :
    Same (fun f => m.ι ≫ a f ≫ m.π) fun f => m'.ι ≫ b f ≫ m'.π := by
  obtain ⟨k, hk⟩ := homotopyEquivalences_of_residue (f := m.ι ≫ θ ≫ m'.π)
    ⟨fun i => quasiIsoAt_of (bijective_of_loc m (tens (residue R)) m' (l i))⟩
  refine ⟨k, fun f => ?_⟩
  have p := htpy_iff.1 (m.π_natural m' ⟨.ofEq (c z)⟩)
  have q := htpy_iff.1 (m.ι_natural m' ⟨.ofEq (c z)⟩)
  rw [← hk] at p q
  simp only [htpy_iff, Functor.map_comp, Category.assoc] at p q ⊢
  rw [← p, ← reassoc_of% q]
  simp only [← Functor.map_comp, reassoc_of% c]

theorem same_lift {φ : A →+* A'} {Y' : Cx A'} {x' : A' →+* R} (m : Summand x z) (L : Lift φ Y Y') (e : x'.comp φ = x)
    (h : Riesz ((residue R).comp x) z) (m' : Summand x' (L.map z)) : Same (act m) fun f => act m' (L.map f) := by
  have := complete x Y
  have := complete x' Y'
  subst e
  obtain ⟨T₀⟩ := nonempty_cmp (L.C.comp (tens x'))
  have T : Cmp (hat (x'.comp φ)) (L.C.comp (hat x')) := ⟨_, (T₀.comp (compl (maximalIdeal R))).iso⟩
  have n (f : End Y) : L.C.cx.map f ≫ L.e.hom = L.e.hom ≫ L.map f := (L.e.hom_inv_id_assoc _).symm
  have (C : Coeff (x'.comp φ)) (D : Coeff x') (E : Coeff (residue R)) (T : Cmp C (L.C.comp D)) : ∃ θ : C.cx.obj Y ⟶ D.cx.obj Y',
      (∀ f : End Y, C.cx.map f ≫ θ = θ ≫ D.cx.map (L.map f)) ∧ ∀ i, Loc (CoefficientHomologyMap E i θ) (CoefficientHomologyMap E i (C.cx.map z)) (CoefficientHomologyMap E i (D.cx.map (L.map z))) := by
    obtain ⟨θ, c, l⟩ : ∃ θ : C.cx.obj Y ⟶ D.cx.obj (L.C.cx.obj Y), (∀ f : Y ⟶ Y, C.cx.map f ≫ θ = θ ≫ D.cx.map (L.C.cx.map f)) ∧
      ∀ i, Loc (CoefficientHomologyMap E i θ) (CoefficientHomologyMap E i (C.cx.map z)) (CoefficientHomologyMap E i (D.cx.map (L.C.cx.map z))) := ⟨T.app Y, T.nat, (T.comp E).loc h⟩
    refine ⟨θ ≫ D.cx.map L.e.hom, fun f => by rw [reassoc_of% c, ← D.cx.map_comp, n, D.cx.map_comp, Category.assoc], fun i => ?_⟩
    rw [show CoefficientHomologyMap E i (θ ≫ D.cx.map L.e.hom) = CoefficientHomologyMap E i (D.cx.map L.e.hom) ∘ₗ CoefficientHomologyMap E i θ from LinearMap.ext (HC_comp E _ _)]
    exact (l i).comp (HC_bijective E ⟨.ofIso (D.cx.mapIso L.e), rfl⟩) fun c => by rw [← HC_comp, ← HC_comp, ← D.cx.map_comp, n, D.cx.map_comp]
  obtain ⟨θ, c, l⟩ := this _ _ (tens _) T
  exact same_of_loc (fun f : End Y => (hat (x'.comp φ)).cx.map f) (fun f => (hat x').cx.map (L.map f)) z m m' θ c l

theorem exists_min (h : Riesz ((residue R).comp x) z) : ∃ m : Summand x z, Minimal m.P :=
  have := complete x Y
  exists_model (maximalIdeal.isMaximal R).ne_top (((hat x).lift Y).riesz (x := residue R) h)

theorem same_baseChange [IsCNL S] {φ : A →+* A'} {Y' : Cx A'} {x' : A' →+* S} {g : R →+* S} (m : Summand x z) (L : Lift φ Y Y')
    (e : x'.comp φ = g.comp x) (h : Riesz ((Ideal.Quotient.mk ((maximalIdeal S).comap g)).comp x) z) (m' : Summand x' (L.map z)) :
    Same (fun f => (tens g).cx.map (act m f)) fun f => act m' (L.map f) := by
  have r : Riesz ((residue S).comp (g.comp x)) z := h.map (Ideal.quotientMap (maximalIdeal S) g le_rfl)
  obtain ⟨m₀, -⟩ := exists_min r
  refine Same.trans ?_ (same_lift m₀ L e r m')
  unfold act
  unfold Summand at m
  generalize hat x = C at m ⊢
  have n : Nil ((residue S).comp g) (End.of (C.cx.map z - C.cx.map z ≫ m.π ≫ m.ι)) := fun i =>
    (cuts_generization (x := .id R) (j := i - 1) g ⟨m.nil.riesz, fun i _ => m.nil i, (m.nil _).imp fun _ k => k.mono zero_le_one⟩
      (riesz_compl (z := End.of (C.cx.map z)) (idem m) m.comm ((C.lift Y).riesz h))).above i (by omega)
  refine Same.trans ?_ (same_lift m₀ (C.lift Y) rfl r (mapModel m (hat g) _ n)).symm
  have := same_coeff (tens g) (hat g) fun f : End Y => m.ι ≫ C.cx.map f ≫ m.π
  simp only [(hat g).cx.map_comp] at this
  exact this

end ArtinAllFields.OperatorCalculus.OperatorSummand
