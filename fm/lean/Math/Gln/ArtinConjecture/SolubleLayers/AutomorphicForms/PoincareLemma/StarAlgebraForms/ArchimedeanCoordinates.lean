import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.DeRhamResolution
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PoincareLemma.StarAlgebraForms.Cone
noncomputable section
namespace ArtinSoluble.X.PoincareLemmaSymmetricSpace
open NumberField Function ArtinGalois.Fam ArtinGalois.HarmonicFormComparison InfinitePlace.Completion
open scoped Classical Matrix Matrix.Norms.Operator ComplexConjugate ContDiff
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

@[simp] theorem conjEmbedding_conjEmbedding (ι) : cj D (cj D ι) = ι := RingHom.ext fun _ => Complex.conj_conj _

theorem cmType_conjEmbedding_iff (ι) : Phi D j (cj D ι) ↔ ¬ Phi D j ι := by
  have := B.nE; have := B.tcE
  have e (ι) : Phi D j ι ↔ ι.comp (IntermediateField.inclusion D.hEK).toRingHom = j.comp (algebraMap B.E _) :=
    ⟨fun h => RingHom.ext fun x => h _ x.2, fun h x m => RingHom.congr_fun h ⟨x, m⟩⟩
  have k (a b : B.E →+* ℂ) : ComplexEmbedding.conjugate a = b ↔ a ≠ b :=
    have n : ComplexEmbedding.conjugate a ≠ a := IsTotallyComplex.complexEmbedding_not_isReal a
    ⟨fun h => h ▸ n.symm, fun h => ((Nat.card_eq_two_iff' a).1 (by rw [Nat.card_eq_fintype_card, Embeddings.card]; exact B.dE)).unique n h.symm⟩
  rw [e, e]; exact k (ι.comp _) _

variable {D} in
theorem all {P : (D.K →+* ℂ) → Prop} (a : ∀ ι : EmbeddingsInPhi D j, P ι.1) (b : ∀ ι : EmbeddingsInPhi D j, P (cj D ι.1)) (ι) : P ι :=
  if h : Phi D j ι then a ⟨ι, h⟩ else conjEmbedding_conjEmbedding D ι ▸ b ⟨_, (cmType_conjEmbedding_iff D j ι).2 h⟩

theorem place_bij : Bijective fun ι : EmbeddingsInPhi D j => InfinitePlace.mk ι.1 :=
  ⟨fun a b e => Subtype.ext ((InfinitePlace.mk_eq_iff.1 e).resolve_right fun e : cj D _ = _ => (cmType_conjEmbedding_iff D j a.1).1 (e ▸ b.2) a.2), fun w =>
    w.mk_embedding ▸ all j (P := fun ι => ∃ a : EmbeddingsInPhi D j, InfinitePlace.mk a.1 = .mk ι) (⟨·, rfl⟩) (fun ι => ⟨ι, (InfinitePlace.mk_conjugate_eq ι.1).symm⟩) _⟩

def ev (ι : D.K →+* ℂ) : RamanujanSelberg.Ad D.K →+* ℂ := (ArtinGalois.HarmonicFormComparison.ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _))

include j in
theorem conjEmbedding_ne₂ (ι) : cj D ι ≠ ι := fun e => by simpa [e] using cmType_conjEmbedding_iff D j ι

include j in
theorem eval_conjEmbedding (ι a) : ev D (cj D ι) a = conj (ev D ι a) := by
  have k (ι w) (h : InfinitePlace.mk ι = w) : ev D ι a = (if w.embedding = ι then extensionEmbedding w else (starRingEnd ℂ).comp (extensionEmbedding w)) (a.1 w) := by
    subst h; rfl
  rw [k ι _ rfl, k (cj D ι) _ (InfinitePlace.mk_conjugate_eq ι)]
  obtain e | (e : _ = cj D ι) := InfinitePlace.embedding_mk_eq ι <;> simp [e, conjEmbedding_ne₂ D j ι, (conjEmbedding_ne₂ D j ι).symm]

theorem ev_bij : Bijective fun a : RamanujanSelberg.Ad D.K => (fun ι : EmbeddingsInPhi D j => ev D ι.1 a, a.2) := by
  have k (ι) : Bijective (ArtinGalois.HarmonicFormComparison.ext D ι) := by
    have := bijective_extensionEmbedding_of_isComplex (InfinitePlace.isComplex_mk_iff.2 (conjEmbedding_ne₂ D j ι))
    unfold ArtinGalois.HarmonicFormComparison.ext; split_ifs
    exacts [this, star_involutive.bijective.comp this]
  exact ((Bijective.piMap fun ι : EmbeddingsInPhi D j => k ι.1).comp
    (Equiv.piCongrLeft (fun w : InfinitePlace D.K => w.Completion) (.ofBijective _ (place_bij D j))).symm.bijective).prodMap bijective_id

abbrev ArchimedeanMatrixAlgebra₄ : Type := EmbeddingsInPhi D j → Matrix (Fin D.N) (Fin D.N) ℂ

def cd : RamanujanSelberg.G D.K D.N →* (ArchimedeanMatrixAlgebra₄ D j)ˣ := Units.map (Pi.ringHom fun ι : EmbeddingsInPhi D j => (ev D ι.1).mapMatrix).toMonoidHom

def IsInf (h : RamanujanSelberg.G D.K D.N) : Prop := ∀ a b, (h.val a b).2 = if a = b then 1 else 0

theorem exists_up : ∃ up : (ArchimedeanMatrixAlgebra₄ D j)ˣ →* RamanujanSelberg.G D.K D.N, ∀ g h, h = up g ↔ cd D j h = g ∧ IsInf D h := by
  let f := (Pi.ringHom fun ι : EmbeddingsInPhi D j => (ev D ι.1).mapMatrix (m := Fin D.N)).prod
    (RingHom.mapMatrix (α := RamanujanSelberg.Ad D.K) (RingHom.snd _ (IsDedekindDomain.FiniteAdeleRing (𝓞 D.K) D.K)))
  choose s hs using (ev_bij D j).2
  let e := MulEquiv.ofBijective f.toMonoidHom ⟨fun x y e => Matrix.ext fun a b => (ev_bij D j).1 (congrArg (fun z => (fun ι => z.1 ι a b, z.2 a b)) e),
    fun z => ⟨.of fun a b => s (fun ι => z.1 ι a b, z.2 a b),
      Prod.ext (funext fun ι => Matrix.ext fun a b => congrArg (·.1 ι) (hs (fun ι => z.1 ι a b, _))) (Matrix.ext fun a b => congrArg (·.2) (hs (_, _)))⟩⟩
  refine ⟨Units.map (e.symm.toMonoidHom.comp (.inl _ _)), fun g h => ?_⟩
  rw [Units.ext_iff, Units.ext_iff]
  exact e.eq_symm_apply.trans (Prod.ext_iff.trans (and_congr_right' Matrix.ext_iff.symm))

def up : (ArchimedeanMatrixAlgebra₄ D j)ˣ →* RamanujanSelberg.G D.K D.N := (exists_up D j).choose

theorem eq_up {g h} : h = up D j g ↔ cd D j h = g ∧ IsInf D h := (exists_up D j).choose_spec g h
@[simp] theorem archCoord_section (g) : cd D j (up D j g) = g := ((eq_up D j).1 rfl).1
theorem isInf_up (g) : IsInf D (up D j g) := ((eq_up D j).1 rfl).2

theorem twistedComponent_cmType (ι : EmbeddingsInPhi D j) (h) : (twistedInfiniteCoordinate D j ι.1 h).1 = (cd D j h).1 ι := by rw [twistedInfiniteCoordinate, if_pos ι.2]; rfl

theorem twistedComponent_conj (ι : EmbeddingsInPhi D j) (h) : (twistedInfiniteCoordinate D j (cj D ι.1) h).1 = star ((cd D j h)⁻¹.1 ι) := by
  rw [twistedInfiniteCoordinate, if_neg fun h => (cmType_conjEmbedding_iff D j _).1 h ι.2]; exact Matrix.ext fun a b => eval_conjEmbedding D j ι.1 (h⁻¹.1 b a)

def co : ArchimedeanMatrixAlgebra₄ D j ≃L[ℝ] RealLieAlgebraCoordinates D j := .refl ℝ _

theorem lieComponent_cmType (a) (ι : EmbeddingsInPhi D j) : rl D j (co D j a) ι.1 = a ι := dif_pos ι.2

theorem lieComponent_conj (a) (ι : EmbeddingsInPhi D j) : rl D j (co D j a) (cj D ι.1) = -star (a ι) := by simp [rl, cmType_conjEmbedding_iff, ι.2]; rfl

theorem co_symm (Y ι a b) : (co D j).symm Y ι a b = Y ι a b := rfl

def cx : Cx (ArchimedeanMatrixAlgebra₄ D j) (ComplexLieAlgebraCoordinates D) where
  r := ⟨⟨fun a => rl D j (co D j a), fun a b => funext (all j (by simp [-map_add, lieComponent_cmType]) (by simp [-map_add, lieComponent_conj, add_comm]))⟩,
    fun c a => funext (all j (by simp [↓lieComponent_cmType]) (by simp [↓lieComponent_conj]))⟩
  re Z := (co D j).symm (Y1 D j Z)
  im Z := (co D j).symm (Y2 D j Z)
  dec Z := by
    refine funext (all j ?_ ?_) <;> intro ι <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, lieComponent_cmType, lieComponent_conj] <;>
      ext a b <;> simp [co_symm, Y1, Y2, map_ofNat] <;> field_simp <;> ring
  re_eq a b := by ext ι u v; simp [co_symm, Y1, lieComponent_cmType, lieComponent_conj]
  im_eq a b := by ext ι u v; simp [co_symm, Y2, lieComponent_cmType, lieComponent_conj]; field_simp; ring

@[simp] theorem r_phi (a) (ι : EmbeddingsInPhi D j) : (cx D j).r a ι.1 = a ι := lieComponent_cmType D j a ι
@[simp] theorem realForm_conj (a) (ι : EmbeddingsInPhi D j) : (cx D j).r a (cj D ι.1) = -star (a ι) := lieComponent_conj D j a ι

theorem rep_map_commutator (a b) : (cx D j).r (a * b - b * a) = (cx D j).r a * (cx D j).r b - (cx D j).r b * (cx D j).r a :=
  funext (all j (by simp) (by simp [-map_sub]))

theorem skew {Z : ComplexLieAlgebraCoordinates D} (h : ∀ ι, Z (cj D ι) = Z ι) (b) : star (cond b ((cx D j).re Z) ((cx D j).im Z)) = -cond b ((cx D j).re Z) ((cx D j).im Z) := by
  cases b <;> ext ι u v <;> simp [cx, co_symm, Y1, Y2, h, map_ofNat] <;> ring

theorem r_skew {a : ArchimedeanMatrixAlgebra₄ D j} (h : star a = -a) : ∀ ι, (cx D j).r a (cj D ι) = (cx D j).r a ι :=
  have e (ι) : star (a ι) = -a ι := congrFun h ι
  all j (by simp [e]) (by simp [e])

open NormedSpace in
theorem ex_eq (a) : ex D j (co D j a) = up D j (expUnit₂ a) := by
  have e (ι) : (expUnit₂ a).1 ι = exp (a ι) := Pi.coe_exp a ι
  have k : IsInfM D j _ (ex D j (co D j a)) := Classical.epsilon_spec ⟨_, isInf_up D j (expUnit₂ a), all j (fun ι => by simp only [twistedComponent_cmType, lieComponent_cmType, archCoord_section, e]) fun ι => by
    simp only [twistedComponent_conj, lieComponent_conj, archCoord_section, Matrix.star_eq_conjTranspose]
    rw [← Matrix.conjTranspose_neg, Matrix.exp_conjTranspose, Matrix.exp_neg, ← e]
    exact congrArg _ (Matrix.inv_eq_left_inv (congrFun (expUnit₂ a).inv_mul ι)).symm⟩
  exact (eq_up D j).2 ⟨Units.ext (funext fun ι => by simpa only [twistedComponent_cmType, lieComponent_cmType, e] using k.2 ι.1), k.1⟩

theorem smooth_iff_contDiff_expU {F} : IsSmoothAtInfinity₂ D j F ↔ ∀ x, ContDiff ℝ ∞ fun a => F (x * up D j (expUnit₂ a)) := forall_congr' fun x => by
  simp only [← ex_eq]; exact (co D j).contDiff_comp_iff.symm

theorem rightDeriv_eq_fderiv (F a x) : rightDerivative₃ D j F (co D j a) x = fderiv ℝ (fun a => F (x * up D j (expUnit₂ a))) 0 a := by
  simp only [← ex_eq]
  exact (DFunLike.congr_fun ((co D j).comp_right_fderiv (f := fun Y => F (x * ex D j Y)) (x := 0)) a).symm

theorem dC_eq_fderiv_add_I_mul_fderiv (F Z x) : dC D j F Z x = fderiv ℝ (fun a => F (x * up D j (expUnit₂ a))) 0 ((cx D j).re Z) +
    Complex.I * fderiv ℝ (fun a => F (x * up D j (expUnit₂ a))) 0 ((cx D j).im Z) := by rw [← rightDeriv_eq_fderiv, ← rightDeriv_eq_fderiv]; rfl

theorem unitary_and_ad_eq_of_inUnitaryCompactSubgroup {κ h} (a : InUnitaryCompactSubgroup D κ) (b : IsInfK D j κ h) : (cd D j h).1 * star (cd D j h).1 = 1 ∧
    ∀ X, ad D κ ((cx D j).r X) = (cx D j).r ((cd D j h).1 * X * star (cd D j h).1) := by
  have e (ι : EmbeddingsInPhi D j) : (cd D j h).1 ι = κ ι.1 := by rw [← twistedComponent_cmType, b.2]
  have i (ι) : (κ ι).1⁻¹ = star (κ ι).1 := Matrix.inv_eq_left_inv (a ι).2.1
  exact ⟨funext fun ι => by simpa [e] using (a ι.1).2.2, fun X => funext (all j (by simp [ad, e, i]) (by simp [ad, e, i, (a _).1, mul_assoc]))⟩

theorem inUnitaryCompactSubgroup_of_mul_star_eq_one {k : (ArchimedeanMatrixAlgebra₄ D j)ˣ} (u : k.1 * star k.1 = 1) : InUnitaryCompactSubgroup D (twistedInfiniteCoordinate D j · (up D j k)) := by
  have m (ι) : k.1 ι ∈ Matrix.unitaryGroup _ ℂ := Matrix.mem_unitaryGroup_iff.2 (congrFun u ι)
  refine all j ?_ ?_ <;> simp [Units.ext_iff, twistedComponent_cmType, twistedComponent_conj, Units.inv_eq_of_mul_eq_one_right u, m]

open scoped ComplexOrder MatrixOrder in
theorem cone (g : (ArchimedeanMatrixAlgebra₄ D j)ˣ) : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : (ArchimedeanMatrixAlgebra₄ D j)ˣ, k.1 * star k.1 = t • (g.1 * star g.1) + (1 - t) • 1 := by
  rintro t ⟨t0, t1⟩
  obtain rfl | t1 := t1.eq_or_lt
  · exact ⟨g, by simp⟩
  have P (ι) : (t • (g.1 ι * star (g.1 ι)) + (1 - t) • 1).PosDef :=
    .posSemidef_add ((Matrix.posSemidef_self_mul_conjTranspose _).smul t0) (Matrix.PosDef.one.smul (sub_pos.2 t1))
  choose k u e using fun ι => CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.1 (P ι).isStrictlyPositive
  exact ⟨(Pi.isUnit_iff.2 u).unit, (funext e).symm⟩

end ArtinSoluble.X.PoincareLemmaSymmetricSpace
