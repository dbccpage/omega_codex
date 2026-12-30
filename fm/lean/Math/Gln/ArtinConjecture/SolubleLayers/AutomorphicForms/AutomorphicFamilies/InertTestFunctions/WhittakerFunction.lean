import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.ProperSection
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.ShearInvariance
noncomputable section
namespace ArtinSoluble.X.OutI
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
open scoped Classical
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QL G) {N : ℕ}

namespace InertWhittakerFunction
open ArtinGaloisProofs.InertUnramifiedVector ArtinGaloisProofs.WhittakerOfAverage
open QL (Tri)

theorem solve {ι A B : Type} [TopologicalSpace A] [TopologicalSpace B] [Zero B] (l : ι → ℕ) (hl : ∀ p, l p < N) (S : (ι → A) → (ι → B) → ι → B)
    (c : Continuous S.uncurry) (h : ∀ a b x y p, (∀ q, l q < l p → a q = b q ∧ x q = y q) → S a x p = S b y p) :
    ∃ y : (ι → A) → ι → B, Continuous y ∧ (∀ a b p, (∀ q, l q < l p → a q = b q) → y a p = y b p) ∧ ∀ b p, S b (y b) p = y b p := by
  suffices ∀ n, ∃ y : (ι → A) → ι → B, Continuous y ∧ (∀ a b p, (∀ q, l q < l p → a q = b q) → y a p = y b p) ∧ ∀ b p, l p < n → S b (y b) p = y b p by
    simpa only [hl, true_imp_iff] using this N
  intro n
  induction n with
  | zero => exact ⟨0, continuous_const, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y, cy, loc, fix⟩ := ih
    exact ⟨fun b => S b (y b), c.comp (continuous_id.prodMk cy), fun a b p e => h _ _ _ _ p fun q m => ⟨e q m, loc a b q fun r k => e r (k.trans m)⟩,
      fun b p m => h _ _ _ _ p fun q k => ⟨rfl, fix b q (by omega)⟩⟩

def im (z : Q.x.K) : Q.y.K := cAt Q (z - Q.σ z)
def re (z : Q.x.K) : Q.x.K := (z + Q.σ z) / 2

theorem σ_re (z) : Q.σ (re Q z) = re Q z := by rw [re, map_div₀, map_add, σσ, map_ofNat, add_comm]

theorem re_add (z) : re Q z + Q.δv * Q.e.f (im Q z) = z := by
  have a := δv_ne Q
  have b := left_ne_zero_of_mul (two_δ_ne Q)
  rw [im, cAt_spec, map_sub, σσ, re]; field_simp; ring

def real (y : Tri N → Q.x.K) : Matrix (Fin N) (Fin N) Q.x.K := of fun i j => if i = j then 1 else if h : i < j then re Q (y ⟨(i, j), h⟩) else 0

theorem real_tri (y : Tri N → Q.x.K) : (real Q y).BlockTriangular id := fun i j (h : j < i) => (if_neg h.ne').trans (dif_neg h.not_gt)

theorem act_real (y : Tri N → Q.x.K) : Q.act 1 (real Q y) = 1 := by
  have : Q.entrywiseConjugate (real Q y) = real Q y := Matrix.ext fun i j => by
    rw [conjMatrix_apply, real, of_apply]; split_ifs
    exacts [map_one _, σ_re Q _, map_zero _]
  rw [QL.act, this, Matrix.mul_one, nonsing_inv_mul]
  rw [det_of_upperTriangular (real_tri Q y)]; simp [real]

theorem mul_diag {R : Type} [CommRing R] {A B : Matrix (Fin N) (Fin N) R} (a : A.BlockTriangular id) (b : B.BlockTriangular id) (i) :
    (A * B) i i = A i i * B i i :=
  Fintype.sum_eq_single i fun _ n => n.lt_or_gt.elim (fun h => mul_eq_zero_of_left (a h) _) fun h => mul_eq_zero_of_right _ (b h)

theorem exists_shear {u : Matrix (Fin N) (Fin N) Q.x.K} (hu : u.BlockTriangular id) (h1 : ∀ i, u i i = 1) :
    ∃ d : (Tri N → Q.y.K) → Tri N → Q.y.K, Continuous d ∧ (∀ a b p, (∀ q, len q < len p → a q = b q) → d a p = d b p) ∧
      (∀ b (p : Tri N), p.1.1.val + 1 = p.1.2.val → d b p = im Q (u p.1.1 p.1.2)) ∧ ∀ b, Q.act 1 (Q.unipotentQuotientRepresentative b * u) = Q.act 1 (Q.unipotentQuotientRepresentative (b + d b)) := by
  have ci : Continuous fun (y : Tri N → Q.x.K) p => im Q (y p) :=
    continuous_pi fun p => cont_cAt Q _ ((continuous_apply p).sub (Q.cont.comp (continuous_apply p)))
  have cr : Continuous (real Q (N := N)) := continuous_matrix fun i j => by
    simp only [real, of_apply]; split_ifs
    exacts [continuous_const, ((continuous_id.add Q.cont).div_const 2).comp (continuous_apply _), continuous_const]
  obtain ⟨y, cy, loc, fix⟩ := solve (ι := Tri N) len (fun p => (Nat.sub_le _ _).trans_lt p.1.2.2)
    (fun b y p => u p.1.1 p.1.2 + ∑ t ∈ Finset.Ioo p.1.1 p.1.2, (Q.unipotentQuotientRepresentative b p.1.1 t * u t p.1.2 - real Q y p.1.1 t * Q.unipotentQuotientRepresentative (b + fun p => im Q (y p)) t p.1.2))
    (continuous_pi fun p => continuous_const.add (continuous_finsetSum _ fun t _ => (((continuous_unipotentSection₃ Q).fst'.matrix_elem _ _).mul continuous_const).sub
      ((cr.snd'.matrix_elem _ _).mul (((continuous_unipotentSection₃ Q).comp (continuous_fst.add ci.snd')).matrix_elem _ _))))
    fun a b x y p h => congrArg (u p.1.1 p.1.2 + ·) (Finset.sum_congr rfl fun t m => by
      obtain ⟨l, r⟩ := Finset.mem_Ioo.1 m
      have e := h ⟨(p.1.1, t), l⟩ (by simp only [len]; omega)
      have f := h ⟨(t, p.1.2), r⟩ (by simp only [len]; omega)
      simp only [deltaUnitriangular_apply, real, of_apply, dif_pos l, dif_pos r, Pi.add_apply, e, f])
  refine ⟨fun b p => im Q (y b p), ci.comp cy, fun a b p h => congrArg (im Q) (loc a b p h), fun b p h => congrArg (im Q) ?_, fun b => ?_⟩
  · rw [← fix]
    exact add_eq_left.2 (Finset.sum_eq_zero fun t m => by have := Finset.mem_Ioo.1 m; omega)
  suffices Q.unipotentQuotientRepresentative b * u = real Q (y b) * Q.unipotentQuotientRepresentative (b + fun p => im Q (y b p)) by rw [this, ← ArtinGaloisProofs.TestFunctionAverage.act_mul, act_real]
  have p1 (b : Tri N → _) (i) : Q.unipotentQuotientRepresentative b i i = 1 := if_pos rfl
  have r1 (i) : real Q (y b) i i = 1 := if_pos rfl
  refine Matrix.ext fun i j => ?_
  obtain h | rfl | h := lt_trichotomy i j
  · have e := fix b ⟨(i, j), h⟩
    simp only [Finset.sum_sub_distrib] at e
    have f : real Q (y b) i j + Q.unipotentQuotientRepresentative (b + fun p => im Q (y b p)) i j = Q.unipotentQuotientRepresentative b i j + y b ⟨(i, j), h⟩ := by
      simp only [real, of_apply, deltaUnitriangular_apply, if_neg h.ne, dif_pos h, Pi.add_apply, map_add]
      linear_combination re_add Q (y b ⟨(i, j), h⟩)
    rw [mul_split Q _ _ (deltaUnitriangular_blockTriangular Q b) hu (p1 b) h1 ⟨(i, j), h⟩, mul_split Q _ _ (real_tri Q _) (deltaUnitriangular_blockTriangular Q _) r1 (p1 _) ⟨(i, j), h⟩]
    linear_combination e - f
  · rw [mul_diag (deltaUnitriangular_blockTriangular Q b) hu, mul_diag (real_tri Q _) (deltaUnitriangular_blockTriangular Q _), p1, p1, h1, r1]
  · rw [(deltaUnitriangular_blockTriangular Q b).mul hu h, (real_tri Q _).mul (deltaUnitriangular_blockTriangular Q _) h]

theorem unipotentCharacter_add {u : Matrix (Fin N) (Fin N) Q.x.K} (b d : Tri N → Q.y.K) (h : ∀ p : Tri N, p.1.1.val + 1 = p.1.2.val → d p = im Q (u p.1.1 p.1.2)) :
    Q.inertBaseUnipotentCharacter (b + d) = Q.inertBaseUnipotentCharacter b * Q.Dx.ψ (∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0) := by
  have one (z) : Q.Dy.ψ (im Q z) = Q.Dx.ψ z := by
    obtain ⟨a, e⟩ := (Q.fix _).1 (σ_re Q z)
    conv_rhs => rw [← re_add Q z, AddChar.map_add_eq_mul, ← e, Q.triv, _root_.one_mul]
    exact Q.psiF _
  have e : (∑ p : Tri N, if p.1.1.val + 1 = p.1.2.val then u p.1.1 p.1.2 else 0) = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun p n => if_neg fun e => n ⟨⟨p, by omega⟩, rfl⟩) fun _ => rfl
  rw [← e, QL.inertBaseUnipotentCharacter, QL.inertBaseUnipotentCharacter]
  induction (Finset.univ : Finset (Tri N)) using Finset.induction with
  | empty => simp
  | insert p s n ih =>
    simp only [Finset.sum_insert n]
    split_ifs with a
    · simp only [Pi.add_apply] at ih
      simp only [Pi.add_apply, AddChar.map_add_eq_mul, Circle.coe_mul, h p a, one, ih]; ring
    · simpa only [zero_add] using ih

theorem cont {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (g : Q.x.G N) :
    Continuous fun b : Tri N → Q.y.K => Φ (Q.act 1 (Q.unipotentQuotientRepresentative b * g.val)) * starRingEnd ℂ (Q.inertBaseUnipotentCharacter b) :=
  (cont_act Q hΦ _ ((continuous_unipotentSection₃ Q).matrix_mul continuous_const) fun b => by rw [det_mul, det_deltaUnitriangular, _root_.one_mul]; exact isUnits_det_units g).mul (continuous_conj_unipotentChar Q)

end InertWhittakerFunction

theorem whittakerTransform_left {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (u g : Q.x.G N)
    (hu : u.val.BlockTriangular id) (h1 : ∀ i, u.val i i = 1) :
    Q.InertWhittakerOfTestFunction Φ (u * g) = (Q.Dx.ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Q.InertWhittakerOfTestFunction Φ g := by
  have := Q.Dy.haar
  have : BorelSpace Q.y.K := ⟨rfl⟩
  obtain ⟨d, c, loc, adj, e⟩ := InertWhittakerFunction.exists_shear Q hu h1
  have m := ArtinGaloisProofs.InertUnramifiedVector.shear Q.Dy.dx _ (fun b p => -d b p) c.neg fun a b p h => congrArg Neg.neg (loc a b p h)
  simp only [sub_neg_eq_add] at m
  change MeasurePreserving (fun b => b + d b) _ _ at m
  conv_rhs => rw [QL.InertWhittakerOfTestFunction, ← m.map_eq, integral_map m.aemeasurable (InertWhittakerFunction.cont Q hΦ g).aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  beta_reduce
  rw [Units.val_mul, ← Matrix.mul_assoc, ← ArtinGaloisProofs.TestFunctionAverage.act_mul, e, ArtinGaloisProofs.TestFunctionAverage.act_mul, InertWhittakerFunction.unipotentCharacter_add Q b _ (adj b), _root_.map_mul,
    ← Circle.coe_inv_eq_conj, Circle.coe_inv, ← _root_.mul_assoc (Φ _), ← div_eq_mul_inv, mul_div_cancel₀ _ (Circle.coe_ne_zero _)]

theorem whittakerTransform_integrable {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (g : Q.x.G N) :
    Integrable (fun b : QL.Tri N → Q.y.K => Φ (Q.act 1 (Q.unipotentQuotientRepresentative b * g.val)) * starRingEnd ℂ (Q.inertBaseUnipotentCharacter b))
      (Measure.pi fun _ => Q.Dy.dx) := by
  have := Q.Dy.haar
  have : BorelSpace Q.y.K := ⟨rfl⟩
  have c : Continuous fun s => Q.act s g⁻¹.val := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine (InertWhittakerFunction.cont Q hΦ g).integrable_of_hasCompactSupport (.of_support_subset_isCompact ((hΦ.2.2.1.isCompact.image c).image (ArtinGaloisProofs.WhittakerOfAverage.cont_rec Q))
    fun b h => ⟨_, ⟨_, subset_tsupport Φ (left_ne_zero_of_mul h), ?_⟩, ArtinGaloisProofs.WhittakerOfAverage.rec_X Q b⟩)
  beta_reduce
  rw [ArtinGaloisProofs.TestFunctionAverage.act_mul, Units.mul_inv_cancel_right, QL.act, Matrix.mul_one, ArtinGaloisProofs.InertUnramifiedVector.X_inv]

end ArtinSoluble.X.OutI
