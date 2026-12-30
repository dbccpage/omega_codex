import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.FaceUnit
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.WildIdeles
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.CharacterIntegralUnit
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing MC _root_.ArtinAllFields.Cx ArtinAllFields.Cx.Lc
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (v : B.PrimesAboveP F.K)

open IsDedekindDomain NumberField in
theorem place_eq_inducedPlace {K : IntermediateField ℚ Qb} [NumberField K] {g : GQ} {𝒦 : L.PField p} {w : RamanujanSelberg.Pl K} {e : w.adicCompletion K ≃+* 𝒦} (c : IsHomeomorph e)
    (h : ∀ x : K, (e (algebraMap K _ x) : PadicAlgCl p) = B.j (g x)) : w = C.Zeta.pl K (B.toZ.inducedPlace g) :=
  HeightOneSpectrum.ext <| w.isMaximal.eq_of_le (HeightOneSpectrum.isPrime _).ne_top fun x hx => (B.toZ.ind_inducedPlace g _).2 <| by
    have t := (c.continuous.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((FinitePlace.norm_lt_one_iff_mem K w x).2 hx))
    simp only [Function.comp_def, map_pow, map_zero, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at t
    exact (congrArg norm ((L.Op.CentralCharacterReciprocity.emb_eq B g _).trans (h x).symm)).trans_lt t

def localIdele₃ (u : v.Kˣ) : (Af 𝔫.K)ˣ := letI := 𝔬.alg; 𝔬.𝔰.X.inc v u

theorem localIdele_spec₂ : ∃ (π : Af 𝔫.K →+* v.K) (w : Pl 𝔫.K), w = Sh.FieldType₂.under 𝔫.fld (B.toZ.inducedPlace (toAbsoluteGalois p v.emb)) ∧ An.BlockExistence.IsCompletionAt π w ∧
    ∀ u, π (localIdele₃ 𝔬 v u).1 = u ∧ part {w} (localIdele₃ 𝔬 v u) = localIdele₃ 𝔬 v u := by
  let _ := 𝔬.alg
  have c : An.BlockExistence.IsCompletionAt (𝔬.𝔰.X.π v) (𝔬.𝔰.X.pl v) := by
    convert An.BlockExistence.IsCompletionAt.of_equiv (𝔬.𝔰.X.iso v) (𝔬.𝔰.X.homeo v).continuous using 1
    exact RingHom.ext fun x => 𝔬.𝔰.X.π_eq v x
  obtain ⟨-, -, h⟩ := An.Core.frame_spec (B := B) 𝔬.𝔰.X c (𝔬.π_eq v) (𝔬.π_eq v)
  exact ⟨𝔬.𝔰.X.π v, 𝔬.𝔰.X.pl v, place_eq_inducedPlace (B := B) (g := toAbsoluteGalois p v.emb) (𝔬.𝔰.X.homeo v) fun x => by rw [← 𝔬.π_eq, 𝔬.𝔰.X.π_eq]; rfl, c, fun u => ⟨(h u).1, (h u).2.1⟩⟩

theorem part_wild_idl (u) : part (wild p 𝔫.K) (localIdele₃ 𝔬 v u) = localIdele₃ 𝔬 v u := by
  obtain ⟨π, w, -, c, h⟩ := localIdele_spec₂ 𝔬 v
  rw [← (h u).2, part_part, Set.inter_singleton_of_mem (c.wild p)]

theorem exists_inertia_toH_idl_eq (S : F.Lev) {u : v.Kˣ} (n : ‖u.1‖ = 1) : ∃ s : v.K.fixingSubgroup, L.HasDeg s.1 0 ∧
    𝔫.toH S (localIdele₃ 𝔬 v u) = S.loc (B.place v.emb) (B.dec v.emb s.1) ∧ eps p .univ ℤ_[p] (localIdele₃ 𝔬 v u) = fixingCyclotomicCharacter s := by
  obtain ⟨π, w, e, c, h⟩ := localIdele_spec₂ 𝔬 v
  replace e : w = 𝔫.pl (F.prime (.ofQ p (B.toZ.inducedPlace (toAbsoluteGalois p v.emb)))) 0 := e.trans (𝔫.gen_const _ 0).symm
  have pr : F.prime (.ofQ p (B.toZ.inducedPlace (toAbsoluteGalois p v.emb))) = F.prime (B.place v.emb) := by
    refine F.prime_eq_iff.2 ⟨(ofAbsGaloisRat p (toAbsoluteGalois p v.emb))⁻¹ * v.emb, (An.BlockExistence.mem_G 𝔫).2 (by simp), ?_⟩
    rw [B.place_eq, mul_smul, smul_inv_smul, ← B.toZ.place_mul, one_mul]; rfl
  rw [pr] at e; subst e
  obtain ⟨g, a, b, i, -⟩ := An.BlockExistence.exists_sym 𝔫 S pr (h u).2 (part_wild_idl 𝔬 v u)
  replace n : ‖π (localIdele₃ 𝔬 v u).1‖ = ‖π 1‖ := by rw [(h u).1, n, map_one, norm_one]
  specialize i ((le_antisymm ((c.le_iff p _ _).1 n.le) ((c.le_iff p _ _).1 n.ge)).trans (map_one _))
  obtain ⟨γ, k, e⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime (B.place v.emb))).symm
  have I : γ * g.1.1 * γ⁻¹ ∈ (γ • (F.prime (B.place v.emb)).place).I := Place.conj_mem_I_smul.2 i
  rw [← S.loc_smul k, e] at a
  rw [e] at I
  obtain ⟨s, d⟩ := B.mem_D.1 (Place.I_le_D _ I)
  have m : γ * g.1.1 * γ⁻¹ ∈ F.G := mul_mem (mul_mem k g.1.2) (inv_mem k)
  rw [← d] at a I m
  refine ⟨⟨s, (B.fixingSubgroup_fld F.K v.emb).ge m⟩, B.dec_mem_I.1 I, a, b.trans (.trans ?_ (B.eps_dec (g := v.emb) (s := s)))⟩
  rw [d, map_mul, map_mul, map_inv, mul_inv_cancel_comm]; rfl

theorem cenWt_eq (a) {x : (Af 𝔫.K)ˣ} (h : part (wild p 𝔫.K) x = x) : cenWt 𝔫 a x = (eps p .univ ℤ_[p] x ^ ∑ i : Fin (a + 1), i.1)⁻¹ := by
  have e : eps p .univ ℤ_[p] x = eps p 𝔫.X.P ℤ_[p] x * eps p 𝔫.X.Pᶜ ℤ_[p] x := by simp only [eps, MonoidHom.comp_apply, ← map_mul, part_mul_compl, part_univ]
  change 𝔫.X.wt (wild p 𝔫.K) (1 : Fin (a + 1) → _ →* ℤ_[p]ˣ) (fun _ => x) = _
  simp only [Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, Pi.evalMonoidHom_apply, h,
    Pi.one_apply, MonoidHom.one_apply, one_mul, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e, mul_pow,
    show ∑ i : Fin (a + 1), i.rev.1 = ∑ i : Fin (a + 1), i.1 from Equiv.sum_comp Fin.revPerm Fin.val]

open ArtinAllFieldsProofs.DistributionProduct.ProdKap in
theorem sum_exps {N} (w : Fin N → ℤ) : ∑ i : Fin N, (i.1 + 1 : ℕ) * exps w i = ∑ i, w i + (∑ i : Fin N, i.1 : ℕ) := by
  let f (n : ℕ) : ℤ := n * if h : n < N then w ⟨n, h⟩ + n else 0
  have (i : Fin N) : (i.1 + 1 : ℕ) * exps w i = w i + i + (f i - f (i + 1)) := by
    simp only [f, exps, dif_pos i.2]; split_ifs <;> push_cast <;> ring
  simp only [this, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range fun i => f i - f (i + 1), Finset.sum_range_sub']; simp [f]

def toK : (L.Loc.Z2 p)ˣ →* v.Kˣ := Units.map (L.Vec.ofUnramifiedQuadraticIntegers (𝔬.M v)).toMonoidHom

theorem det_cen (N) [NeZero N] (z) : (L.Vec.cen N (𝔬.M v) z).det = toK 𝔬 v z ^ N := Units.ext <| by
  rw [Matrix.GeneralLinearGroup.val_det_apply, L.Vec.GroupRingFactorisation.coe_cen, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; rfl

theorem cens_mulSingle (z) : 𝔬.blockCentres (Pi.mulSingle v z) = (localIdele₃ 𝔬 v (toK 𝔬 v z.1), localIdele₃ 𝔬 v (toK 𝔬 v z.2)) := by
  let _ := 𝔬.alg
  have (y : B.PrimesAboveP F.K → (L.Loc.Z2 p)ˣ) (t) (e : y v = t) (h : ∀ u ≠ v, y u = 1) : 𝔬.𝔰.cen y = 𝔬.𝔰.X.inc v (toK 𝔬 v t) := by
    subst e; exact Fintype.prod_eq_single v fun u n => by rw [h u n, MonoidHom.map_one]; exact map_one (𝔬.𝔰.X.inc u)
  exact Prod.ext (this _ _ (by simp) (by simp +contextual)) (this _ _ (by simp) (by simp +contextual))

variable {R : Type} [CommRing R] [IsCNL R] [PComplete p R] [Algebra (L.Loc.Z2 p) R]

open ArtinAllFieldsProofs.DistributionProduct.ProdKap in
theorem ref_cen_eq_eps_zpow {N} [NeZero N] (w : Fin N → ℤ) (z) :
    An.ref R w (L.Vec.cen N (𝔬.M v) z) = padicIntHom p R (eps p .univ ℤ_[p] (localIdele₃ 𝔬 v (toK 𝔬 v z)) ^ (-(∑ i, w i + (∑ i : Fin N, i.1 : ℕ)))).1 := by
  obtain ⟨π, _, -, c, h⟩ := localIdele_spec₂ 𝔬 v
  have this (k : ℤ) (n : ℕ) : cycHom (𝔬.M v) k n z = L.Vec.toUnramifiedQuadraticIntegers (eps p .univ ℤ_[p] (localIdele₃ 𝔬 v (toK 𝔬 v z)) ^ (-(n * k))).1 := by
    rw [← An.Core.cyc_eps c 𝔫.X (h _).2, (h _).1, ← inv_zpow', zpow_mul, zpow_natCast, ← Units.val_inv_eq_inv_val]; rfl
  rw [reference_cen, ← sum_exps, ← Finset.sum_neg_distrib, ← padicIntHom_unique ((algebraMap (L.Loc.Z2 p) R).comp L.Vec.toUnramifiedQuadraticIntegers)]
  simp only [this, ← map_prod, ← Units.coe_prod]
  generalize eps p .univ ℤ_[p] (localIdele₃ 𝔬 v (toK 𝔬 v z)) = x
  have (f : Fin N → ℤ) : x ^ ∑ i, f i = ∏ i, x ^ f i := map_prod (zpowersHom _ x) (fun i => Multiplicative.ofAdd (f i)) Finset.univ
  rw [this]; rfl

theorem ref_cen_eq_cenWt_mul {S : F.Lev} {a} {w : Fin (a + 1) → ℤ} {d : S.H →* Rˣ}
    (wt : ∀ s : v.K.fixingSubgroup, L.HasDeg s.1 0 → (d (S.loc (B.place v.emb) (B.dec v.emb s.1))).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ ∑ i, w i).1) (z) :
    An.ref R w (L.Vec.cen (a + 1) (𝔬.M v) z) = padicIntHom p R (cenWt 𝔫 a (localIdele₃ 𝔬 v (toK 𝔬 v z))).1 * (d (𝔫.toH S (localIdele₃ 𝔬 v (toK 𝔬 v z)))⁻¹).1 := by
  obtain ⟨s, i, e, k⟩ := exists_inertia_toH_idl_eq 𝔬 v S (u := toK 𝔬 v z) (L.Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers (𝔬.M v) z)
  rw [d.map_inv, Units.eq_mul_inv_iff_mul_eq, ref_cen_eq_eps_zpow, cenWt_eq a (part_wild_idl ..), e, k, wt s i, ← RingHom.map_mul, ← Units.val_mul, ← zpow_add, ← zpow_natCast, ← zpow_neg]
  exact congrArg (fun n : ℤ => padicIntHom p R (fixingCyclotomicCharacter s ^ n).1) (by ring)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
